/// `blade test python`: the Python package's own suite (python/tests, pytest), run against THIS compiler
/// (docs/plans/plan-python-interop.md). Standalone only: it needs a Python with NumPy and pytest, and skips
/// without one, and it builds about ten libraries with g++.
module Blade.Tests.PythonTests

open System
open System.Diagnostics
open System.IO
open System.Text.RegularExpressions
open Blade
open Blade.Tests.TestHarness

let private blockName = "Python Package Tests"

/// The checkout's `python` directory, from the working directory or the binary upwards.
let private packageDir () : string option =
    let rec up (dir: string option) =
        match dir with
        | None -> None
        | Some d when File.Exists (Path.Combine(d, "python", "pyproject.toml")) -> Some (Path.Combine(d, "python"))
        | Some d -> up (Nullness.directoryOf d)
    [ Environment.CurrentDirectory; AppContext.BaseDirectory.TrimEnd(Path.DirectorySeparatorChar) ] |> List.tryPick (fun d -> up (Some d))

/// (exit code, stdout, stderr), or None when the program cannot be started.
let private runPython (python: string) (workDir: string) (args: string list) : (int * string * string) option =
    try
        let psi = ProcessStartInfo(python)
        args |> List.iter psi.ArgumentList.Add
        psi.WorkingDirectory <- workDir
        psi.RedirectStandardOutput <- true
        psi.RedirectStandardError <- true
        psi.UseShellExecute <- false
        psi.CreateNoWindow <- true
        psi.Environment["BLADE_EXE"] <- Path.Combine(AppContext.BaseDirectory, "Blade" + Platforms.exeExtension)
        psi.Environment["PYTHONUTF8"] <- "1"
        use proc = Nullness.startProcess psi
        let out = Runtime.readToEndOffPool proc.StandardOutput
        let err = Runtime.readToEndOffPool proc.StandardError
        proc.WaitForExit()
        Some (proc.ExitCode, out.Result, err.Result)
    with :? ComponentModel.Win32Exception -> None

let runPythonTests () : BlockResult =
    printHeader blockName
    let finish (passed: int) (failed: string list) (skipped: int) =
        printFooter blockName [ $"{passed} passed"; $"{failed.Length} failed"; $"{skipped} skipped" ]
        { Block = blockName; Passed = passed; Failed = failed.Length; Skipped = skipped; FailedNames = failed }
    let skip (why: string) =
        printfn "SKIP: %s" why
        finish 0 [] 1
    match packageDir () with
    | None -> skip "no python/pyproject.toml above the working directory or the compiler (not a checkout)"
    | Some dir ->
        let candidates =
            match Knobs.raw Knobs.python with
            | Nullness.NonBlank p -> [ p ]
            | _ -> if Platforms.os = Platforms.Windows then [ "python"; "python3" ] else [ "python3"; "python" ]
        let ready = candidates |> List.tryFind (fun p -> match runPython p dir [ "-c"; "import numpy, pytest" ] with Some (0, _, _) -> true | _ -> false)
        match ready with
        | None ->
            let tried = String.concat ", " candidates
            skip $"no Python with numpy and pytest (tried {tried}; BLADE_PYTHON names one)"
        | Some python ->
            match runPython python dir [ "-m"; "pytest"; "-q"; "-rfE"; "--tb=short"; "-p"; "no:cacheprovider"; "tests" ] with
            | None -> finish 0 [ $"{python} could not be started again" ] 0
            | Some (code, out, err) ->
                let count (word: string) =
                    let m = Regex.Match(out, $@"(\d+) {word}\b", RegexOptions.RightToLeft)
                    if m.Success then int m.Groups[1].Value else 0
                let failed =
                    [ for m in Regex.Matches(out, @"^(?:FAILED|ERROR) (\S+)", RegexOptions.Multiline) -> m.Groups[1].Value ]
                // A run that ended without naming a failing test (a collection error, a dead interpreter) is still one.
                let failed = if failed.IsEmpty && code <> 0 then [ $"pytest exited with {code}" ] else failed
                if not failed.IsEmpty then printfn "%s\n%s" (out.TrimEnd()) (err.TrimEnd())
                finish (count "passed") failed (count "skipped")
