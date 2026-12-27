/// No test writes into the checkout (deep review card T4).
///
/// What a test makes goes under `generated_cpp_tests/` of the working directory, or into a folder of its own under the
/// system's temporary directory. A test that wrote anywhere else rewrote tracked files in the past (gaps G363, G813),
/// and an ignored one is not seen by `git status`. So `blade test` lists what git calls changed, untracked or ignored
/// before the run and after it, and a file that came or changed in between is a failure.
///
/// A person edits while the suite runs. Files a person writes (sources, corpus programs, pages) are therefore not
/// counted when git does not ignore them, except under `tests/fixtures/`, whose files are data.
module Blade.Tests.CheckoutGuard

open System
open System.IO
open Blade.Tests.TestHarness

/// The parts of the tree a test could write into: these folders, and the files and folders directly in the root.
let private folders = [ "tests"; "examples"; "docs"; "stdlib"; "protocol" ]
/// What stands in the root without being anybody's mistake: the build, the harness's own folder, the editors'.
let private expectedInRoot = [ "bin"; "obj"; "generated_cpp_tests"; "oracle"; "node_modules" ]
let private writtenByPeople =
    set [ ".fs"; ".fsx"; ".fsproj"; ".blade"; ".md"; ".ipynb"; ".json"; ".hpp"; ".h"; ".cpp"; ".c"; ".sh"; ".py"; ".yml"; ".toml" ]

/// Does a line of `git status --porcelain --ignored` (its two letters, its path) count against the tests?
let counts (status: string) (path: string) : bool =
    let parts = path.TrimEnd('/').Split '/'
    let inRoot = parts.Length = 1
    let place =
        if inRoot then not (parts[0].StartsWith ".") && not (List.contains parts[0] expectedInRoot)
        else List.contains parts[0] folders && not (parts |> Array.exists (fun p -> p = "bin" || p = "obj" || p = "__pycache__"))
    let byAPerson =
        status <> "!!" && not (path.StartsWith "tests/fixtures/")
        && writtenByPeople |> Set.exists (fun (ext: string) -> path.EndsWith ext)
    place && not byAPerson

/// The files that count, each with its size and time. None without git or outside a checkout.
let private listed () : (string * Map<string, int64 * int64>) option =
    TestMap.repoRoot ()
    |> Option.bind (fun root ->
        match TestMap.git root [ "--no-optional-locks"; "-c"; "core.quotepath=off"; "status"; "--porcelain"; "--untracked-files=all"; "--ignored=matching" ] with
        | Error _ -> None
        | Ok lines ->
            let stamp (path: string) =
                let f = FileInfo(Path.Combine(root, path))
                if f.Exists then (f.Length, f.LastWriteTimeUtc.Ticks) else (0L, 0L)
            lines
            |> List.choose (fun line ->
                if line.Length < 4 then None
                else
                    let status, path = line.Substring(0, 2), line.Substring(3).Trim '"'
                    // re-pinning the emission pins is a request to write them
                    let repinned = path.StartsWith "tests/fixtures/llvm/" && LlvmTests.goldenUpdateEnabled ()
                    if counts status path && not repinned then Some (path, stamp path) else None)
            |> Map.ofList
            |> fun files -> Some (root, files))

/// Run `f`, then fail when it left files behind in the checkout: a block with one failure for each, and exit code 1.
let watching (f: unit -> int) : int =
    match listed () with
    | None -> f ()
    | Some (_, before) ->
        let code = f ()
        match listed () with
        | None -> code
        | Some (_, after) ->
            match after |> Map.toList |> List.filter (fun (path, stamp) -> Map.tryFind path before <> Some stamp) |> List.map fst with
            | [] -> code
            | files ->
                let block = "Checkout"
                printHeader "Checkout (a test wrote outside generated_cpp_tests/)"
                for path in files do resultLine Fail path "came or changed while the tests ran"
                printGrandTotal [ { Block = block; Passed = 0; Failed = files.Length; Skipped = 0; FailedNames = files } ]
                1
