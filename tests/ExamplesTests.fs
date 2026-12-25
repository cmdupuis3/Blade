// The example programs as tests (`blade test examples`; `blade test --examples`
// adds them to the full suite). docs/plans/plan-test-tiers.md, decision D5: the
// examples stay where they are.
//
// Each `examples/*.blade` and `examples/physics/*.blade` is run by a child
// `blade run <file> --print-form test` FROM ITS OWN DIRECTORY -- several load
// data by a path relative to it, which is why they are no corpus tests -- and
// judged by the harness's own pin checker (Expect.checkExpectedValues). A
// program with no `// EXPECT:` pin passes on exit 0 and says so. The scripts
// beside the examples (tools/) are not run.
//
// Opt-in: some of the programs are long. Needs g++ (Skipped without it) and a
// checkout (the examples are not deployed beside the binary).
module Blade.Tests.ExamplesTests

open System
open System.IO
open System.Diagnostics
open System.Threading.Tasks
open Blade
open Blade.Tests.TestHarness

/// `examples/` of the working directory, else of the checkout the binary sits in.
let private examplesRoot () : string option =
    let isRoot (dir: string) = Directory.Exists(Path.Combine(dir, "examples", "physics"))
    let rec up (dir: string) : string option =
        if isRoot dir then Some dir
        else
            match Nullness.directoryOf dir with
            | Some parent when parent <> dir -> up parent
            | _ -> None
    [ Directory.GetCurrentDirectory(); AppContext.BaseDirectory.TrimEnd(Path.DirectorySeparatorChar, '/') ]
    |> List.tryPick up
    |> Option.map (fun dir -> Path.GetFullPath(Path.Combine(dir, "examples")))

/// Programs in flight at once: each is a front end, a g++ and a program that
/// may open a thread team of its own.
let private inFlight = 4

let private timeoutMs = 900000

/// (exit code, stdout, stderr) of `blade run` on one example.
let private runExample (exe: string) (file: string) : Result<int * string * string, string> =
    try
        let psi = ProcessStartInfo(exe)
        for a in [ "run"; file; "--print-form"; "test" ] do psi.ArgumentList.Add a
        psi.RedirectStandardOutput <- true
        psi.RedirectStandardError <- true
        psi.UseShellExecute <- false
        psi.CreateNoWindow <- true
        psi.WorkingDirectory <- (Nullness.directoryOf file |> Option.defaultValue "")
        use proc = Nullness.startProcess psi
        let out = Runtime.readToEndOffPool proc.StandardOutput
        let err = Runtime.readToEndOffPool proc.StandardError
        if proc.WaitForExit timeoutMs then Ok (proc.ExitCode, out.Result, err.Result)
        else
            (try proc.Kill true with _ -> ())
            Error $"timed out after {timeoutMs / 1000} s"
    with ex -> Error ex.Message

/// The verdict on one example and its detail.
let private judge (exe: string) (file: string) : Outcome * string =
    let expected = Expect.parseExpectedValues (File.ReadAllText file)
    match runExample exe file with
    | Error why -> Fail, why
    | Ok (0, out, _) ->
        match Expect.rawPointerLine out with
        | Some line -> Fail, $"prints a raw pointer: {line}"
        | None ->
            match Expect.checkExpectedValues expected out with
            | Error problems -> Fail, String.concat "; " problems
            | Ok () when expected.IsEmpty -> Pass, "no pins: ran to exit 0"
            | Ok () -> Pass, $"{expected.Length} pins"
    | Ok (code, _, err) ->
        let first =
            err.Replace("\r\n", "\n").Split('\n')
            |> Array.tryFind (fun l -> l.Contains "BL" || l.Contains "rror")
            |> Option.defaultValue ""
        Fail, $"exit {code}: {first.Trim()}"

let runExamplesTests () : BlockResult =
    let blockName = "Examples"
    printHeader "Examples (examples/ and examples/physics/, run where they sit)"
    let skipBlock (why: string) =
        printfn "Skipped: %s" why
        { Block = blockName; Passed = 0; Failed = 0; Skipped = 1; FailedNames = [] }
    match examplesRoot () with
    | None -> skipBlock "no examples/ directory above the working directory or the binary (a deployed copy has none)."
    | Some _ when not Build.capabilities.Value.HasGpp -> skipBlock "g++ not found (cannot compile the examples)."
    | Some root ->
    let exe =
        match Environment.ProcessPath with
        | null -> Blade.Failure.unreachable "examples tests" "the test process has no executable path"
        | p -> p
    let files =
        [| root; Path.Combine(root, "physics") |]
        |> Array.collect (fun dir -> Directory.GetFiles(dir, "*.blade") |> Array.sort)
    let verdicts = Array.create files.Length (Fail, "not run")
    Parallel.For(0, files.Length, ParallelOptions(MaxDegreeOfParallelism = inFlight), fun i ->
        let watch = Stopwatch.StartNew ()
        verdicts[i] <- judge exe files[i]
        Timings.recordTest (Path.GetRelativePath(root, files[i])) watch.Elapsed.TotalSeconds) |> ignore
    let mutable passed = 0
    let mutable failed = 0
    let mutable names = []
    for i in 0 .. files.Length - 1 do
        let name = Path.GetRelativePath(root, files[i]).Replace('\\', '/')
        let (outcome, detail) = verdicts[i]
        resultLine outcome name detail
        match outcome with
        | Pass -> passed <- passed + 1
        | _ ->
            failed <- failed + 1
            names <- names @ [ name ]
    printFooter blockName [ $"{passed} passed"; $"{failed} failed"; "0 skipped" ]
    { Block = blockName; Passed = passed; Failed = failed; Skipped = 0; FailedNames = names }
