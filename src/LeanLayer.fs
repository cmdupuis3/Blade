// Where the Lean proof layer is on this machine (docs/proofs.md "The Lean
// layer"): the `lake` program, the project `proofs/lean`, Mathlib's prebuilt
// objects and the built library. `blade doctor` reports it and `blade test
// proof-bridge` and the verification flags run Lean through it.
module Blade.LeanLayer

open System
open System.IO
open System.Diagnostics

/// A Lean that can check a file against the built library.
type Layer =
    { /// The `lake` program: on PATH, or elan's copy under the home directory.
      Lake: string
      /// `proofs/lean`. Every command runs there: elan picks the toolchain by
      /// the `lean-toolchain` file of the working directory, and may have no
      /// default one for any other folder.
      Project: string
      /// First line of `lean --version`.
      Version: string
      /// Built modules of the library `BladeProofs`.
      Modules: int }

let private elanBin () : string =
    Path.Combine(Environment.GetFolderPath(Environment.SpecialFolder.UserProfile), ".elan", "bin")

/// The directory that holds `proofs/lean/lakefile.toml`, searched upward from
/// the binary and then from the working directory.
let private projectDir () : string option =
    let rec up (dir: string) : string option =
        let candidate = Path.Combine(dir, "proofs", "lean")
        if File.Exists(Path.Combine(candidate, "lakefile.toml")) then Some candidate
        else
            match Blade.Nullness.directoryOf dir with
            | Some parent when parent <> dir -> up parent
            | _ -> None
    [ AppContext.BaseDirectory.TrimEnd(Path.DirectorySeparatorChar, '/'); Directory.GetCurrentDirectory() ]
    |> List.tryPick up

/// Run `lake <args>` in `project`, with elan's folder on the child's PATH
/// (`lake env lean` starts `lean` by name): Ok (exit code, stdout, stderr), or
/// Error when it did not start or did not end within `timeoutMs`.
let private runIn (lake: string) (project: string) (args: string list) (timeoutMs: int) : Result<int * string * string, string> =
    try
        let psi = ProcessStartInfo(lake)
        for a in args do psi.ArgumentList.Add a
        psi.WorkingDirectory <- project
        psi.RedirectStandardOutput <- true
        psi.RedirectStandardError <- true
        psi.UseShellExecute <- false
        psi.CreateNoWindow <- true
        let current = match psi.Environment.TryGetValue "PATH" with | true, v -> v |> Option.ofObj |> Option.defaultValue "" | _ -> ""
        psi.Environment["PATH"] <- current + string Path.PathSeparator + elanBin ()
        use proc = Blade.Nullness.startProcess psi
        let out = Blade.Runtime.readToEndOffPool proc.StandardOutput
        let err = Blade.Runtime.readToEndOffPool proc.StandardError
        if not (proc.WaitForExit timeoutMs) then
            (try proc.Kill true with _ -> ())
            let command = String.concat " " args
            Error $"`lake {command}` did not end within {timeoutMs / 1000} s"
        else
            Ok (proc.ExitCode, out.Result, err.Result)
    with ex when not (Blade.Failure.mustSurface ex) -> Error ex.Message

/// Run `lake <args>` in the layer's project.
let run (layer: Layer) (args: string list) (timeoutMs: int) : Result<int * string * string, string> =
    runIn layer.Lake layer.Project args timeoutMs

/// (modules of the library with a built object, modules). An object can be
/// older than its source; `lake build --no-build` tells, in several seconds.
let private modules (project: string) : int * int =
    let sources = Path.Combine(project, "BladeProofs")
    let objects = Path.Combine(project, ".lake", "build", "lib", "lean", "BladeProofs")
    let files = if Directory.Exists sources then Directory.GetFiles(sources, "*.lean", SearchOption.AllDirectories) else [||]
    let built = files |> Array.filter (fun f -> File.Exists(Path.ChangeExtension(Path.Combine(objects, Path.GetRelativePath(sources, f)), ".olean")))
    built.Length, files.Length

/// Finding the tool must not start elan (it may download a toolchain).
let private locate () =
    match Blade.Build.resolveTool "lake" |> Option.orElse (Blade.Build.resolveTool (Path.Combine(elanBin (), "lake"))) with
    | None -> Error "`lake` is neither on PATH nor in ~/.elan/bin"
    | Some lake ->
        match projectDir () with
        | None -> Error "no proofs/lean above the working directory or the program"
        | Some project -> Ok (lake, project)

/// The small replay project builds the same two source modules as the full
/// library. Run from the directory with the version pin. `lake lean` checks
/// import freshness and builds missing objects without fetching Mathlib.
let replayRunner () =
    locate ()
    |> Result.bind (fun (lake, project) ->
        if File.Exists(Path.Combine(project, "replay", "lakefile.toml")) then
            Ok (fun file -> runIn lake project [ "-d"; "replay"; "lean"; file ] 600000)
        else Error "no proofs/lean/replay/lakefile.toml for transpose replay")

/// The full library, or the first thing it lacks. Check the files before
/// starting Lake so a health report cannot install a toolchain.
let find () : Result<Layer, string> =
    match locate () with
    | Error why -> Error why
    | Ok (lake, project) ->
        let mathlib = Path.Combine(project, ".lake", "packages", "mathlib", ".lake", "build", "lib", "lean", "Mathlib", "Init.olean")
        let built, sources = modules project
        if not (File.Exists mathlib) then
            Error "Mathlib's prebuilt objects are absent (`lake exe cache get` in proofs/lean fetches them)"
        elif built < sources || sources = 0 then
            Error $"the library is not built: {built} of {sources} modules (`lake build` in proofs/lean)"
        else
            match runIn lake project [ "env"; "lean"; "--version" ] 60000 with
            | Ok (0, out, _) ->
                Ok { Lake = lake; Project = project; Version = (out.Split('\n')[0]).Trim(); Modules = built }
            | Ok (code, out, err) ->
                Error $"`lake env lean --version` ended with exit code {code} in proofs/lean: {(out + err).Trim()}"
            | Error why -> Error $"`lake env lean --version` did not run in proofs/lean: {why}"

/// The full bridge also needs up-to-date objects for the Mathlib proofs.
let current () : Result<Layer, string> =
    find ()
    |> Result.bind (fun layer ->
        match run layer [ "build"; "--no-build" ] 600000 with
        | Ok (0, _, _) -> Ok layer
        | Ok _ -> Error "the built library is older than its sources or incomplete (`lake build` in proofs/lean)"
        | Error why -> Error why)

// Only integers from checked IR enter the Lean source. Subject names, tags,
// source text and paths are never interpolated into a command or term.
let private numbers (xs: int list) = "[" + (xs |> List.map string |> String.concat ",") + "]"

let private leanSide (side: TransposeReplay.Side) =
    let swaps = side.Swaps |> List.map (fun (i, j) -> $"Blade.StructuralCalls.op.Swap {i} {j}") |> String.concat ","
    $"(⟨{side.Root}, {numbers side.Axes}, {numbers side.ResultAxes}, [{swaps}]⟩ : Blade.TransposeReplay.Side)"

let internal replayTerm (w: TransposeReplay.Witness) =
    $"Blade.TransposeReplay.accepts {leanSide w.Source} {leanSide w.Replacement}"

let private marker i = $"blade-transpose-v2 {i}"

/// Instantiate the soundness theorem for each actual pair. The kernel
/// discharges the closed acceptance premise, without running native_decide.
let internal replayFile (ws: TransposeReplay.Witness list) =
    let lines =
        [ yield "import BladeProofs.TransposeReplay"
          for (i, w) in List.indexed ws do
              yield $"example : Blade.TransposeReplay.Normalization {leanSide w.Source} {leanSide w.Replacement} := by"
              yield "  apply Blade.TransposeReplay.accepted_normalization"
              yield "  decide +kernel"
              yield $"#eval IO.println \"{marker i}\"" ]
    String.concat "\n" lines + "\n"

let internal replayResult count (code: int, stdout: string, stderr: string) =
    let seen =
        stdout.Split('\n') |> Array.map _.Trim() |> Array.filter (fun s -> s.StartsWith "blade-transpose-")
        |> Array.toList
    if code <> 0 then Error $"Lean exited with {code}: {(stdout + stderr).Trim()}"
    elif count = 0 || seen <> List.init count marker then Error "missing, duplicate or unexpected Lean replay results"
    else Ok ()

let verifyTransposes (ws: TransposeReplay.Witness list) : Result<unit, string> =
    if ws.IsEmpty then Error "no eligible nonempty dense transpose rewrites to check"
    else
        replayRunner ()
        |> Result.bind (fun checkFile ->
            let dir = Directory.CreateTempSubdirectory("blade_transpose_")
            let file = Path.Combine(dir.FullName, "TransposeChecks.lean")
            try
                File.WriteAllText(file, replayFile ws)
                checkFile file |> Result.bind (replayResult ws.Length)
            finally
                if File.Exists file then File.Delete file
                dir.Delete())

/// The optimizer prepends entries. Freeze one ordered batch per compilation
/// before choosing a backend, starting code generation or consulting a cache.
let review mode =
    let sites = (OptimizePlans.plans ()).ProofSites |> List.rev
    let check ws =
        try verifyTransposes ws
        with ex when not (Blade.Failure.mustSurface ex) -> Error ex.Message
    ProofObligations.assess check mode sites

let summary (report: ProofObligations.Report) =
    let eligible, unsupported, rejected = ProofObligations.counts report
    let result =
        match report.Outcome with
        | ProofObligations.Disabled -> $"{eligible} IR-checked"
        | ProofObligations.NoObligations -> "no eligible rewrites"
        | ProofObligations.Checked -> $"{eligible} kernel-checked"
        | ProofObligations.Failed _ -> "verification failed"
    $"transpose-normal-form: {result}, {unsupported} unsupported, {rejected} rejected by the IR guard"

/// Every applied site is either an eligible witness or an explicit exclusion.
/// A guard rejection did not alter the IR. A failed batch certifies no sites.
let coverageJson (report: ProofObligations.Report) =
    let eligible, unsupported, rejected = ProofObligations.counts report
    let state, checkedCount =
        match report.Outcome with
        | ProofObligations.Disabled -> "off", 0
        | ProofObligations.NoObligations -> "no-obligations", 0
        | ProofObligations.Checked -> "kernel-checked", eligible
        | ProofObligations.Failed _ -> "failed", 0
    let quote = Blade.Effects.Decisions.jsonString
    let exclusions =
        report.Sites |> List.choose (fun site ->
            let entry (status: string) why =
                Some $"""{{"subject":{quote site.Subject},"status":"{status}","reason":{quote why}}}"""
            match site.Evidence with
            | ProofObligations.Supported _ -> None
            | ProofObligations.Unsupported why -> entry "unsupported" why
            | ProofObligations.Rejected why -> entry "rejected" why)
        |> String.concat ","
    $"""{{"scope":"transpose-normal-form","status":"{state}","applied":{eligible + unsupported},"eligible":{eligible},"kernel_checked":{checkedCount},"unsupported":{unsupported},"rejected":{rejected},"exclusions":[{exclusions}]}}"""

/// One entry per occurrence. Neither the human plan nor the decision
/// collector's deduplicated text is used as an input to the checker.
let transposeJson (report: ProofObligations.Report) =
    let ws = ProofObligations.transposes report.Sites
    let verified = report.Outcome = ProofObligations.Checked
    let quote = Blade.Effects.Decisions.jsonString
    let sideJson (s: TransposeReplay.Side) =
        let swaps = s.Swaps |> List.map (fun (i, j) -> $"[{i},{j}]") |> String.concat ","
        $"""{{"root":{s.Root},"axes":{numbers s.Axes},"result_axes":{numbers s.ResultAxes},"swaps":[{swaps}]}}"""
    let status = if verified then "kernel-checked" else "ir-checked"
    let entry i (w: TransposeReplay.Witness) =
        let elem = quote (Blade.IRPrint.ppIRType w.ElementType)
        $"""{{"site":{i},"schema":2,"subject":{quote w.Subject},"element_type":{elem},"source":{sideJson w.Source},"replacement":{sideJson w.Replacement},"status":"{status}","theorem":"Blade.TransposeReplay.accepted_normalization","property":"named axes, structural reads and fresh logical copies","trusted":"IR projection, type and binding identity, eager swap allocation"}}"""
    "[" + (ws |> List.mapi entry |> String.concat ",") + "]"
