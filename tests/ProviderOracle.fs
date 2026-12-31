/// The second lane of the provider tests (deep review card T3).
///
/// The programs of `blade test zarr`, `csv`, `netcdf` and `icechunk` that read a stream or write a store ran in the
/// C++ lane alone, against numbers written by hand. This runs each of them in the interpreter too, on the same stores,
/// and compares the printed values and every store the program wrote: the interpreter hands back the cells of each
/// `alias.write` (Interp.Run.runProgramWithStores touches no file), and the provider's F# reader reads back what the
/// compiled program put on disk.
///
/// A test emits through `Emit` and runs through `Run`; the program is found by its label, which is the executable's
/// name. A program the interpreter does not run is counted and named, never passed over in silence: `Finish` fails
/// when fewer programs were compared than the test says there are.
module Blade.Tests.ProviderOracle

open System
open System.IO
open System.Collections.Generic
open Blade
open Blade.Types
open Blade.IR
open Blade.ProviderRegistry

/// The interpreter's budget for one program: a store of a million cells is compared in seconds, no more.
let private limits = { Interp.Value.defaultLimits with MaxSteps = 100_000_000L }

let private codeOf (text: string) : string option =
    let m = Text.RegularExpressions.Regex.Match(text, @"\bBL\d{4}\b")
    if m.Success then Some m.Value else None

/// The cells of a written variable, read back by its provider's F# reader, in the order `StoreWrite.Cells` has.
let private readBack (spec: ProviderWriteSpec) : Result<ProviderPayload, string> =
    match tryFind spec.Provider with
    | None -> Error $"provider '{spec.Provider}' is not registered"
    | Some provider ->
        let packed = spec.SourceType.IndexTypes |> List.tryFind (fun ix -> ix.Symmetry <> SymNone && ix.Rank >= 2)
        let reader =
            match packed with
            | Some ix when ix.Symmetry = SymWreath -> provider.ReadWreathPool
            | Some _ -> provider.ReadPackedPool
            | None -> Some provider.ReadVarData
        // a CSV file holds one unnamed table
        let varName = if spec.Provider = CsvProvider.spec.Name then CsvProvider.DataVarName else spec.VarName
        match reader with
        | None -> Error $"provider '{spec.Provider}' has no reader for this layout"
        | Some read -> read spec.FilePath varName |> Result.map _.Payload

/// The first cell that differs. A CSV reads back whole numbers as integers, so the two kinds are compared by value;
/// floats to 1e-9 (the compiled program is the default build, whose sums are reordered).
let private cellsDiffer (wanted: ProviderPayload) (stored: ProviderPayload) : string option =
    let floats = function PFloats xs -> xs | PInts xs -> xs |> Array.map float | PNats (xs, _) -> xs |> Array.map float
    let count = function PFloats xs -> xs.Length | PInts xs -> xs.Length | PNats (xs, _) -> xs.Length
    if count wanted <> count stored then Some $"the interpreter writes {count wanted} cells, the store holds {count stored}"
    else
    match wanted, stored with
    | PInts a, PInts b ->
        Seq.zip a b |> Seq.tryFindIndex (fun (x, y) -> x <> y)
        |> Option.map (fun i -> $"cell {i}: the interpreter writes {a[i]}, the store holds {b[i]}")
    | PNats (a, _), PNats (b, _) ->
        Seq.zip a b |> Seq.tryFindIndex (fun (x, y) -> x <> y)
        |> Option.map (fun i -> $"cell {i}: the interpreter writes {a[i]}, the store holds {b[i]}")
    | _ ->
        let a, b = floats wanted, floats stored
        let same (x: float) (y: float) = x = y || abs (x - y) <= 1e-9 * max (abs x) (abs y) || max (abs x) (abs y) < 1e-12
        Seq.zip a b |> Seq.tryFindIndex (fun (x, y) -> not (same x y))
        |> Option.map (fun i -> $"cell {i}: the interpreter writes {a[i]:R}, the store holds {b[i]:R}")

type Oracle(check: string -> bool -> string -> unit) =
    let programs = Dictionary<string, IRProgram>()
    let notCompared = ResizeArray<string>()
    let mutable compared = 0
    let mutable stores = 0

    let compare (label: string) (interp: Interp.Run.InterpResult) (writes: Interp.Run.StoreWrite list) (exitCode: int) (output: string) =
        let name = $"{label}: the interpreter agrees"
        let (printed, errors) =
            match output.IndexOf "\n[stderr]: " with
            | -1 -> (output, "")
            | i -> (output.Substring(0, i), output.Substring i)
        // a store that is missing or damaged stops this lane as a read it cannot do: the compiled program must stop too,
        // or have read only the part that is there
        let unreadable = interp.ExitCode = Interp.Run.ExitUnsupported && interp.Stderr.Contains "provider read of '" && interp.Stderr.Contains "' from '"
        if unreadable && exitCode <> 0 then
            compared <- compared + 1
            check name true ""
        elif interp.ExitCode = Interp.Run.ExitUnsupported || interp.StepBudgetExceeded then
            notCompared.Add $"{label}: {interp.Stderr.Trim()}"
        // a file the system refused to write: the interpreter writes none
        elif exitCode <> 0 && errors.Contains "cannot write" then notCompared.Add $"{label}: {errors.Trim()}"
        elif exitCode <> 0 || interp.ExitCode <> 0 then
            compared <- compared + 1
            // a reader's message without a code ("Zarr error: ...") says only that both must stop
            let codesAgree = match codeOf errors, codeOf interp.Stderr with Some a, Some b -> a = b | _ -> true
            check name (exitCode <> 0 && interp.ExitCode <> 0 && codesAgree)
                $"the compiled program exits {exitCode} ({errors.Trim()}), the interpreter {interp.ExitCode} ({interp.Stderr.Trim()})"
        else
            compared <- compared + 1
            match LlvmTests.compareRunsLabeled "interpreter" "compiled" 3 interp.Stdout printed with
            | Error diffs -> check name false (String.concat "; " diffs)
            | Ok () -> check name true ""
            // of two writes to one variable the store keeps the last
            for w in writes |> List.rev |> List.distinctBy (fun w -> (w.Spec.FilePath, w.Spec.VarName)) do
                stores <- stores + 1
                let name = $"{label}: the store holds the interpreter's `{w.Spec.VarName}`"
                match readBack w.Spec with
                | Error e -> check name false $"cannot read '{w.Spec.FilePath}' back: {e}"
                | Ok stored ->
                    match cellsDiffer w.Cells stored with
                    | Some why -> check name false why
                    | None -> check name true ""

    /// Remember the program an executable of this name is built from.
    member _.Note (ir: IRProgram) (label: string) : unit = programs[label] <- ir

    member this.Emit (ir: IRProgram) (label: string) : string * string list =
        this.Note ir label
        CodeGen.genSelfContainedProgramFromIR ir label

    /// Run the executable, and its program in the interpreter over the stores the executable sees (relative paths are
    /// read from its folder). The interpreter goes first: a program may write over a store it reads.
    member _.Run (exe: string) : Result<int * string, Build.BuildFailure> =
        let label = Nullness.fileStem exe
        let folder = Nullness.directoryOf (Path.GetFullPath exe)
        match programs.TryGetValue label with
        | false, _ ->
            notCompared.Add $"{label}: no program was emitted under this name"
            Build.runExecutable exe
        | true, ir ->
            let (interp, writes) = SourceBase.within folder (fun () -> Interp.Run.runProgramWithStores ir label limits)
            let result = Build.runExecutable exe
            match result with
            | Ok (exitCode, output) -> SourceBase.within folder (fun () -> compare label interp writes exitCode output)
            | Error _ -> ()
            result

    /// The tally, and a failure when fewer runs or stores were compared than expected (only asked where g++ is there).
    member _.Finish (what: string) (minRuns: int) (minStores: int) : unit =
        printfn "\n--- %s in the interpreter: %d runs and %d written stores compared, %d runs not ---" what compared stores notCompared.Count
        for line in notCompared do printfn "  not compared: %s" line
        if Build.capabilities.Value.HasGpp then
            check $"{what}: at least {minRuns} runs and {minStores} written stores were compared with the interpreter"
                (compared >= minRuns && stores >= minStores) $"{compared} runs, {stores} stores"
