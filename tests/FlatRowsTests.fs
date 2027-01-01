// Dense arrays without a table of row pointers (decision G1285, BLADE_FLAT_ROWS=1, off by default).
//
// The switch changes how the C++ lane stores a dense array. In a reproducible build no value moves (in another one
// g++ may fuse or pack a fold differently, and last digits may). So each program here is built twice, reproducibly,
// with the switch on and off, and prints the same text. The plan must say that the switch was
// taken, and in the first program no table of a dense array may be left. A program whose kernels run on a device or
// on several ranks keeps its tables, and its plan says so.
//
// Needs g++, Skipped without (the plan and the text are checked all the same).
module Blade.Tests.FlatRowsTests

open System
open System.IO
open System.Diagnostics
open Blade
open Blade.Lowering
open Blade.ZarrProvider
open Blade.Tests.TestHarness

let private pinEnv (name: string) (value: string | null) =
    let prior = Environment.GetEnvironmentVariable(name)
    Environment.SetEnvironmentVariable(name, value)
    { new IDisposable with
        member _.Dispose() = Environment.SetEnvironmentVariable(name, prior) }

/// Corpus programs, each for a part of the emitter that names, makes, frees or hands on a dense array.
let private programs =
    [ "memfree/9602_dense_arrays_of_rank_two_and_three.blade"                // each place such a type is written
      "memfree/686_small_arrays_live_in_the_frame.blade"                     // small ones in the frame
      "memfree/8203_arrays_held_to_the_end_of_a_call.blade"                  // `frame_pools` and owned moves
      "memfree/007_deferred_in_rec.blade"                                    // recursive arrays and their windows
      "loops/1574_captured_row_handed_back_in_a_nested_kernel.blade"         // rows of an array, captured
      "failure-contract/456_a_lambda_reading_a_module_fallback_in_an_arm.blade" // `<|:>` at rank 1
      "math/129_float32_marker_ops.blade"                                    // routines that take a table
      "ppl/151_spectra_result_feeds_moments.blade" ]                         // ... those of a transform

let private runProc (exe: string) (timeoutMs: int) =
    let psi = ProcessStartInfo(exe, "")
    psi.RedirectStandardOutput <- true
    psi.RedirectStandardError <- true
    psi.UseShellExecute <- false
    psi.CreateNoWindow <- true
    use proc = Blade.Nullness.startProcess psi
    let o = Blade.Runtime.readToEndOffPool proc.StandardOutput
    let e = Blade.Runtime.readToEndOffPool proc.StandardError
    if proc.WaitForExit(timeoutMs) then Ok (proc.ExitCode, o.Result, e.Result)
    else
        (try proc.Kill(true) with ex when not (Blade.Failure.mustSurface ex) -> ())
        Error "timed out"

let runFlatRowsTests () : BlockResult =
    let blockName = "Flat rows (BLADE_FLAT_ROWS)"
    printHeader blockName
    let work = Path.Combine(Path.GetTempPath(), "blade_flat_rows_" + Guid.NewGuid().ToString("N"))
    Directory.CreateDirectory work |> ignore
    CodeGen.deployRuntimeHeaders work
    let mutable passed, failed, skipped = 0, 0, 0
    let mutable names : string list = []
    let fail (n: string) (detail: string) =
        failed <- failed + 1
        names <- names @ [ n ]
        resultLine Fail n detail
    let pass (n: string) (detail: string) =
        passed <- passed + 1
        resultLine Pass n detail
    let skip (n: string) (detail: string) =
        skipped <- skipped + 1
        resultLine Skip n detail
    use _blas = pinEnv "BLADE_BLAS" "0"
    use _llvm = pinEnv "BLADE_LLVM" null
    use _repro = pinEnv "BLADE_FP_REPRO" "1"
    use _contract = pinEnv "BLADE_FP_CONTRACT" "off"
    let mutable stemN = 0
    /// The C++ and the plan's `flat-rows` record, with the switch as given.
    let emit (switch: string | null) (src: string) : Result<string * Effects.Decision list, string> =
        use _f = pinEnv "BLADE_FLAT_ROWS" switch
        try
            Effects.Decisions.start ()
            match lower src with
            | Error e -> ignore (Effects.Decisions.drain ()); Error ("lower: " + e)
            | Ok ir ->
                stemN <- stemN + 1
                let (cpp, _) = CodeGen.genSelfContainedProgramFromIR ir "flat_rows"
                CodeGen.takeUnhandledIRNodeDiagnostics () |> ignore
                Ok (cpp.Replace("\r\n", "\n"), Effects.Decisions.drain () |> List.filter (fun d -> d.Rule = "flat-rows"))
        with ex when not (Blade.Failure.mustSurface ex) ->
            ignore (Effects.Decisions.drain ())
            Error ("codegen raised: " + ex.Message)
    /// What the program prints (without the line that holds a time); Error (is it a skip, why).
    let run (cpp: string) : Result<string list, bool * string> =
        stemN <- stemN + 1
        let file = Path.Combine(work, $"flat_{stemN}.cpp")
        File.WriteAllText(file, cpp)
        match Build.compileCpp file work with
        | Error f ->
            let text = Build.BuildFailure.text f
            Error (Build.BuildFailure.isSkip f, "compile: " + text.Substring(0, min 400 text.Length))
        | Ok exe ->
            match runProc exe 120000 with
            | Ok (0, out, _) -> Ok (out.Replace("\r\n", "\n").Split '\n' |> Array.filter (fun l -> not (l.Contains " completed in ")) |> List.ofArray)
            | Ok (code, _, err) -> Error (false, $"exit {code}: {err.Trim()}")
            | Error e -> Error (false, e)
    /// `src` prints the same with the switch on and off; `text`: what the C++ with it on must hold.
    let same (name: string) (src: string) (text: string option) =
        match emit "1" src, emit null src with
        | Error e, _ | _, Error e -> fail name e
        | Ok (flat, plan), Ok (tables, noPlan) ->
            let applied = plan |> List.exists (fun d -> d.Outcome = Effects.Applied)
            if not applied then fail name "the plan does not say that the switch was taken"
            elif not noPlan.IsEmpty then fail name "the plan speaks of the switch when it is off"
            elif tables.Contains "DenseArray<" then fail name "an array without a table, with the switch off"
            elif text |> Option.exists (fun t -> not (flat.Contains t)) then fail name $"no `{text.Value}` in the text"
            else
                match run flat, run tables with
                | Error (true, e), _ | _, Error (true, e) -> skip name e
                | Error (false, e), _ -> fail name ("switch on: " + e)
                | _, Error (false, e) -> fail name ("switch off: " + e)
                | Ok a, Ok b when a = b -> pass name $"{a.Length} lines"
                | Ok a, Ok b ->
                    let both = min a.Length b.Length
                    let differs = List.zip (List.truncate both a) (List.truncate both b) |> List.tryFind (fun (x, y) -> x <> y)
                    fail name (match differs with Some (x, y) -> $"{x} | {y}" | None -> $"{a.Length} lines and {b.Length}")
    for rel in programs do
        let path = Path.Combine("tests", "corpus", rel)
        let name = $"flat_rows: {rel} prints the same with and without the tables"
        if not (File.Exists path) then fail name "corpus file not found"
        else
            let text = File.ReadAllText path
            same name (text.Substring(text.IndexOf '\n' + 1)) None
    // the window of a streamed array: beside a resident one, and beside a second window under a kernel that gives rows
    (let store = Path.Combine(work, "store")
     let variable (name: string) (start: float) : ZarrWrite.WriteVar =
        { Name = name; DimNames = Some [ "row"; "col" ]; Shape = [ 5L; 3L ]; Chunks = [ 2L; 2L ]; FillValue = FillFloat 0.0
          Data = ZarrWrite.WF64 [| for i in 0 .. 4 do for j in 0 .. 2 -> start + float (10 * i + j) |]; OmitChunks = []; Blade = None }
     ZarrWrite.writeStoreV2 store [ variable "A" 0.0; variable "B" 100.0 ]
     let place = store.Replace('\\', '/')
     for (how, kernel) in [ ("read", "a + 2.0 * b"); ("stream", "[a, b]") ] do
        let src =
            $"import zarr as z\nlet s = z.load(\"{place}\")\nlet A = s.vars.A |> z.stream\nlet B = s.vars.B |> z.{how}\n"
            + $"let out = method_for(zip(A, B)) <@> lambda(a: Float64, b: Float64) -> {kernel} |> compute\n"
        same $"flat_rows_window: a streamed array beside one bound with .{how}" src (Some "flat_window("))
    (let name = "flat_rows_text: no table of a dense array is left in memfree/9602"
     let text = File.ReadAllText (Path.Combine("tests", "corpus", "memfree", "9602_dense_arrays_of_rank_two_and_three.blade"))
     match emit "1" (text.Substring(text.IndexOf '\n' + 1)) with
     | Error e -> fail name e
     | Ok (cpp, _) ->
        let left = Text.RegularExpressions.Regex.Matches(cpp, @"(?<!Dense)Array<[a-z_0-9]+, [2-9]>|promote<[a-z_0-9]+, [2-9]>") |> Seq.map (fun m -> m.Value) |> Seq.distinct |> List.ofSeq
        if left.IsEmpty then pass name "" else fail name (String.concat " | " left))
    // the default build has folds and row loops of its own; its last digits are not compared
    (let name = "flat_rows_default: the text of the default build compiles and runs"
     use _repro = pinEnv "BLADE_FP_REPRO" null
     use _contract = pinEnv "BLADE_FP_CONTRACT" null
     let text = File.ReadAllText (Path.Combine("tests", "corpus", "memfree", "9602_dense_arrays_of_rank_two_and_three.blade"))
     match emit "1" (text.Substring(text.IndexOf '\n' + 1)) with
     | Error e -> fail name e
     | Ok (cpp, _) ->
        match run cpp with
        | Ok out -> pass name $"{out.Length} lines"
        | Error (true, e) -> skip name e
        | Error (false, e) -> fail name e)
    (let name = "flat_rows_ranks: kernels split across ranks keep the tables"
     let src =
        "type I = Idx<4>\ntype J = Idx<3>\nlet a: Array<Float64 like I, J> = method_for(range<I>, range<J>) <@> lambda(i, j) -> Float64(i + j) |> compute\n"
        + "let b = method_for(a) <@> lambda(x) where mpi -> x * 2.0 |> compute\n"
     match emit "1" src with
     | Error e -> fail name e
     | Ok (cpp, plan) ->
        let declined = plan |> List.exists (fun d -> match d.Outcome with Effects.Declined why -> why.Contains "ranks" | _ -> false)
        if declined && not (cpp.Contains "DenseArray<") then pass name "" else fail name $"{plan.Length} record(s)")
    (try Directory.Delete(work, true) with ex when not (Blade.Failure.mustSurface ex) -> ())
    printFooter blockName [ $"{passed} passed"; $"{failed} failed"; $"{skipped} skipped" ]
    { Block = blockName; Passed = passed; Failed = failed; Skipped = skipped; FailedNames = names }
