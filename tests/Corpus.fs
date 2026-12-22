// On-disk test corpus loader. Test sources live in tests/corpus/**/*.blade —
// one file per test, one directory per sublist — instead of being embedded in
// the Test_*.fs modules (audit §2.3 / plan Phase 0.1: the corpus doubles as
// the differential oracle for the rewrite, so it must be real files).
//
// File format (written originally by the one-shot corpus dump):
//   line 1:  // TEST: <exact test name>     — REQUIRED. Names carry semantics:
//            a name ending in "(rejects)" marks an intentional reject-probe,
//            so silent name loss would corrupt pass/fail classification.
//   line 2:  // MODULE: <module file name>  — multi-file tests only.
//   rest:    the Blade source, verbatim (EXPECT comments intact).
// Files run in filename order — keep the NNN_ prefix so corpus order is
// stable and diffs against recorded runs stay meaningful.
module Blade.Tests.Corpus

open System
open System.IO

/// Root of the .blade corpus. Prefer the source tree relative to the working
/// directory (so corpus edits take effect without a rebuild when running from
/// the repo root), falling back to the copy deployed next to the binary
/// (Blade.fsproj copies tests/corpus/** to the output dir). Resolved lazily
/// so non-test commands (`blade run` etc.) never touch it.
let private corpusRoot : Lazy<string> =
    lazy
        let candidates =
            [ Path.Combine(".", "tests", "corpus")
              Path.Combine(AppContext.BaseDirectory, "tests", "corpus") ]
        match candidates |> List.tryFind Directory.Exists with
        | Some d -> d
        | None ->
            failwith $"""Test corpus not found. Looked in: {(candidates |> List.map Path.GetFullPath |> String.concat " ; ")}"""

/// Split a .blade file into its directive lines and source body.
/// Returns (testName, moduleName option, source).
let private parseBladeFile (path: string) : string * string option * string =
    let text = File.ReadAllText(path)
    let nl = text.IndexOf('\n')
    if nl < 0 || not (text.StartsWith("// TEST: ")) then
        failwith $"corpus file {path}: first line must be '// TEST: <name>'"
    let name = text.Substring(9, nl - 9).TrimEnd('\r')
    // The name is load-bearing, not decoration: "(rejects)" / "(aborts)"
    // suffixes decide which classification arm the runner takes, so a blank name
    // would silently demote a probe to an ordinary test.
    if String.IsNullOrWhiteSpace name then
        failwith $"corpus file {path}: '// TEST:' has an empty name (the name carries the (rejects)/(aborts) probe markers)"
    let rest = text.Substring(nl + 1)
    if rest.StartsWith("// MODULE: ") then
        let nl2 = rest.IndexOf('\n')
        let modName = rest.Substring(11, (if nl2 < 0 then rest.Length else nl2) - 11).TrimEnd('\r')
        (name, Some modName, (if nl2 < 0 then "" else rest.Substring(nl2 + 1)))
    else
        (name, None, rest)

/// The .blade files of a directory in deterministic (ordinal filename) order.
///
/// BOTH "no such directory" and "directory with no .blade files" are hard
/// failures, and for the same reason. A MISSING directory already failed loudly;
/// an EXISTING but EMPTY one silently produced zero tests, and a category that
/// contributes zero tests reports "0 passed, 0 failed" — a green line that
/// asserts nothing. That is the shape a mistyped corpus path, an interrupted
/// `git mv`, or a stale deployed copy takes, and it is indistinguishable from a
/// healthy run at the summary level. So the empty case says so instead.
///
/// Note this is safe for the multi-file corpus: `multiFileCategory` calls this
/// per TEST subdirectory (each of which does hold .blade files) and never on the
/// category directory itself, which legitimately holds only subdirectories.
let private bladeFiles (dir: string) : string[] =
    if not (Directory.Exists dir) then
        failwith $"corpus category directory missing: {(Path.GetFullPath dir)}"
    let files = Directory.GetFiles(dir, "*.blade")
    if Array.isEmpty files then
        failwithf "corpus category directory has no .blade files: %s (an empty category would report '0 passed, 0 failed' and assert nothing)"
            (Path.GetFullPath dir)
    Array.sortInPlaceWith (fun (a: string) (b: string) -> String.CompareOrdinal(Path.GetFileName a, Path.GetFileName b)) files
    files

/// Load a single-file test category: tests/corpus/<dirName>/*.blade
/// as the (name, source) list the runners consume.
let category (dirName: string) : (string * string) list =
    bladeFiles (Path.Combine(corpusRoot.Value, dirName))
    |> Array.map (fun f ->
        let (name, _, source) = parseBladeFile f
        (name, source))
    |> Array.toList

/// Every SINGLE-FILE category on disk, in ordinal name order: the corpus root's
/// subdirectories that hold at least one .blade DIRECTLY.
///
/// That predicate is the whole of the multi-file exclusion, and it is exact
/// rather than approximate: a multi-file category holds only per-test
/// subdirectories, never a bare .blade, so it cannot match -- and `category`
/// treats an existing-but-empty directory as a hard failure, which is what a
/// coarser filter would walk straight into.
///
/// DISCOVERED, not listed. A sweep built from this picks up a new corpus
/// category the moment one appears; a static list would go quietly stale, and
/// the failure mode of a stale sweep is the one this repository cares most
/// about -- coverage that silently stops growing while the summary line stays
/// green.
let singleFileCategories () : string list =
    Directory.GetDirectories corpusRoot.Value
    |> Array.filter (fun d -> Directory.GetFiles(d, "*.blade").Length > 0)
    |> Array.map Blade.Nullness.fileName
    |> Array.sortWith (fun a b -> String.CompareOrdinal(a, b))
    |> Array.toList

/// Load a multi-file test category: tests/corpus/<dirName>/<test>/*.blade,
/// one subdirectory per test, one .blade per module file (NN_ order prefix,
/// module file name from the // MODULE: directive).
let multiFileCategory (dirName: string) : (string * (string * string) list) list =
    let catDir = Path.Combine(corpusRoot.Value, dirName)
    if not (Directory.Exists catDir) then
        failwith $"corpus category directory missing: {(Path.GetFullPath catDir)}"
    let dirs = Directory.GetDirectories(catDir)
    // Same rule as bladeFiles: a multi-file category with no test subdirectories
    // yields zero tests and a vacuous green "0 passed, 0 failed".
    if Array.isEmpty dirs then
        failwithf "multi-file corpus category %s has no test subdirectories (an empty category would report '0 passed, 0 failed' and assert nothing)"
            (Path.GetFullPath catDir)
    Array.sortInPlaceWith (fun (a: string) (b: string) -> String.CompareOrdinal(Path.GetFileName a, Path.GetFileName b)) dirs
    dirs
    |> Array.map (fun testDir ->
        let parts =
            bladeFiles testDir
            |> Array.map (fun f ->
                let (name, modOpt, source) = parseBladeFile f
                match modOpt with
                | Some m -> (name, (m, source))
                | None -> failwith $"corpus file {f}: multi-file test lacks '// MODULE: <name>'")
        if Array.isEmpty parts then
            failwith $"corpus test directory {testDir} has no .blade files"
        let (testName, _) = parts[0]
        (testName, parts |> Array.map snd |> Array.toList))
    |> Array.toList

/// Every MULTI-FILE category on disk: the corpus root's subdirectories that
/// hold NO .blade directly (each test is a subdirectory of module files).
/// The complement of `singleFileCategories`, so the two together are every
/// directory under tests/corpus -- which is what the wiring check
/// (CliSelfTests' corpus-wiring block) asserts is consumed by some runner.
let multiFileCategories () : string list =
    Directory.GetDirectories corpusRoot.Value
    |> Array.filter (fun d -> Directory.GetFiles(d, "*.blade").Length = 0)
    |> Array.map Blade.Nullness.fileName
    |> Array.sortWith (fun a b -> String.CompareOrdinal(a, b))
    |> Array.toList

/// Corpus NUMBERS used twice in one directory: (directory, number, the
/// entries carrying it) -- a single-file category's `.blade` files, a
/// multi-file category's test subdirectories. A number names one test in
/// docs, commit messages and gap rows (`functions/656`), so two files under
/// one number make every such citation ambiguous (deep review R6). The
/// corpus-wiring block refuses any.
let duplicateNumbers () : (string * string * string list) list =
    [ for d in Directory.GetDirectories corpusRoot.Value |> Array.sortWith (fun a b -> String.CompareOrdinal(a, b)) do
        let entries =
            if Directory.GetFiles(d, "*.blade").Length > 0 then
                Directory.GetFiles(d, "*.blade") |> Array.map Blade.Nullness.fileName
            else Directory.GetDirectories d |> Array.map Blade.Nullness.fileName
        let numbered =
            entries |> Array.choose (fun n ->
                let m = System.Text.RegularExpressions.Regex.Match(n, @"^(\d+)_")
                if m.Success then Some (int (m.Groups[1].Value), n) else None)
        for (num, group) in numbered |> Array.groupBy fst |> Array.sortBy fst do
            if group.Length > 1 then
                yield (Blade.Nullness.fileName d, sprintf "%03d" num, group |> Array.map snd |> Array.sort |> List.ofArray) ]

/// The WHOLLY-NEGATIVE categories: every file in them is meant to be refused,
/// and their `// TEST:` names carry no "(rejects)" marker (the marker would be
/// noise on every line) -- yet the runner's classifier keys on exactly that
/// marker. THE one definition: the default suite (RunAll.allTests), the
/// standalone `blade test <key>` arms (CliSelfTests) and the interpreter
/// differential (InterpDiff) all read it. It used to be three hand lists that
/// disagreed (two named display-errors, InterpDiff's did not, so `blade test
/// interp display-errors` scored every correct refusal as a failure).
///
/// `diagnostics` is here for the lanes that sweep every directory (the
/// interpreter differential); the default suite leaves it to its own strict
/// block (tests/Test_DiagCorpus.fs), which also checks spans and requires
/// every produced diagnostic to be pinned.
let rejectOnlyCategories : Set<string> =
    Set.ofList [ "diagnostics"; "display-errors"; "mutability-errors"; "unit-errors" ]

/// Mark every test "(rejects)" (idempotently), for a reject-only category.
let asRejectProbes (tests: (string * string) list) : (string * string) list =
    tests
    |> List.map (fun (name, source) ->
        (if name.EndsWith "(rejects)" then name else name + " (rejects)"), source)

/// A single-file category's tests AS ITS CONSUMERS MUST CLASSIFY THEM: the
/// reject-only categories come back marked (see rejectOnlyCategories).
let categoryTests (dirName: string) : (string * string) list =
    let tests = category dirName
    if rejectOnlyCategories.Contains dirName then asRejectProbes tests else tests

/// THE SMOKE SAMPLE (`blade test smoke`; the CI `smoke` lane runs it on every
/// push and pull request). A DETERMINISTIC slice of the single-file corpus on
/// the default lane, the reject probes included: from every single-file
/// directory, its FIRST file (ordinal filename order) and every file whose
/// number is a multiple of `smokeStride`. The rule reads only file names, so
/// the sample is the same on every machine and moves only when the corpus
/// does; a new directory is represented the moment it exists (its first
/// file), and the corpus-wiring block fails if one is not. About 370 programs
/// of the corpus's ~4750 at stride 15.
let smokeStride = 15

/// One directory's part of the sample, names as written.
let private smokeTests (dir: string) : (string * string) list =
    let numberOf (f: string) =
        let m = System.Text.RegularExpressions.Regex.Match(Blade.Nullness.fileName f, @"^(\d+)_")
        if m.Success then Some (int (m.Groups[1].Value)) else None
    bladeFiles (Path.Combine(corpusRoot.Value, dir))
    |> Array.mapi (fun i f -> (i, f))
    |> Array.filter (fun (i, f) -> i = 0 || (match numberOf f with Some n -> n % smokeStride = 0 | None -> false))
    |> Array.map (fun (_, f) -> let (name, _, source) = parseBladeFile f in (name, source))
    |> Array.toList

/// The sample, per directory in discovery order: (directory, tests), each
/// directory's tests classified as its consumers classify them
/// (categoryTests: a reject-only directory comes back marked "(rejects)").
let smokeSample () : (string * (string * string) list) list =
    singleFileCategories ()
    |> List.map (fun dir ->
        let tests = smokeTests dir
        (dir, if rejectOnlyCategories.Contains dir then asRejectProbes tests else tests))

/// Which tests of a single-file directory a differential walks: all of them,
/// or the smoke sample's (`blade test integration`).
type Slice =
    | EveryFile
    | SmokeFiles

/// A directory's tests under a slice, names as written (`category`).
let sliceTests (slice: Slice) (dirName: string) : (string * string) list =
    match slice with
    | EveryFile -> category dirName
    | SmokeFiles -> smokeTests dirName
