// What `blade test integration` runs, samples and leaves out, and which source
// files each block answers for (docs/testing.md).
//
// The integration run is the default suite without its few slow blocks, plus a
// fixed sample of the three differentials. Its end, and `blade test affected`,
// read this table to say which of the blocks it did NOT run in full a change
// calls for. The "Tier Wiring" block (CliSelfTests.fs) fails when a test key has
// no row here, when a row names no key, or when a source prefix matches no file,
// so a new block cannot be left out silently.
//
// The table is ADVICE about where to look next, not a proof: a compiler change
// can break a block it does not name. The full suite and the full differentials
// stay the ground truth, run once per round and nightly.
module Blade.Tests.TestMap

open System
open System.IO
open System.Diagnostics
open Blade

/// Where a key's block stands in the integration run.
type Place =
    /// All of it runs there.
    | Whole
    /// A fixed corpus sample of it runs there.
    | Sampled
    /// Not run there.
    | Left

/// One `blade test <key>`: its place, and the repo-relative path prefixes of
/// the files it is the test of (only read for Sampled and Left keys).
type Row = { Key: string; Place: Place; Sources: string list }

let private whole (keys: string list) = keys |> List.map (fun k -> { Key = k; Place = Whole; Sources = [] })
let private sampled (key: string) (sources: string list) = { Key = key; Place = Sampled; Sources = sources }
let private left (key: string) (sources: string list) = { Key = key; Place = Left; Sources = sources }

let private generator = [ "src/CodeGen"; "src/EmitCpp.fs" ]
let private optimizer = [ "src/Optimize"; "src/OrbitFold.fs"; "src/CostModel.fs"; "src/SameCellReturn.fs"; "src/EarlyPoolRelease.fs" ]

let rows : Row list =
    // ---- the differentials: a corpus sample runs in the integration run
    [ sampled "opt-diff" (optimizer @ [ "src/Lowering.fs"; "src/IR"; "src/Grad"; "src/CodeGen"; "src/TypeCheckInferRecArray.fs" ])
      sampled "interp" ([ "src/Interp/"; "src/Lowering.fs"; "src/IR"; "src/cpp/blade_runtime.hpp"; "src/cpp/rand_runtime.hpp" ] @ generator)
      sampled "llvm" [ "src/EmitLlvm.fs"; "src/SimplexBlocksCore.fs"; "src/cpp/blade_llvm"; "src/cpp/blade_tiles.h"; "src/cpp/blade_tile_core.h"; "src/cpp/blade_shortest.h"; "src/cpp/blade_member.h" ]
      // ---- slow blocks of the default suite
      left "cell-epilogue" (optimizer @ generator @ [ "src/EmitLlvm.fs"; "src/cpp/blade_fold_lanes.hpp" ])
      left "orbit-scatter" [ "src/OrbitFold.fs"; "src/OptimizeOrbit.fs"; "src/CodeGenFusion.fs"; "src/EmitLlvm.fs"; "src/cpp/blade_orbit_scatter.hpp" ]
      left "rec-step" [ "src/OptimizeSliceWrites.fs"; "src/OptimizeRecFold.fs"; "src/CodeGenBinding.fs"; "src/cpp/blade_band_pipeline.hpp" ]
      left "owned-move" [ "src/CodeGenLoopNest.fs"; "src/CodeGenExprSupport.fs"; "src/CodeGenBinding.fs"; "src/cpp/nested_array_utilities.hpp" ]
      left "small-storage" (generator @ [ "src/OptimizeEscape.fs"; "src/OptimizeSmallStorage.fs" ])
      left "flat-rows" (generator @ [ "src/cpp/nested_array_utilities.hpp"; "src/cpp/nested_array_types.hpp" ])
      left "nan-poison" (generator @ [ "src/NanPoison.fs"; "src/Interp/"; "src/StaticEval.fs"; "src/cpp/blade_runtime.hpp"; "tests/nan-poison/" ])
      left "cli" ([ "src/Cli"; "src/Main.fs"; "src/Build.fs"; "src/ModuleResolve.fs"; "src/PrintSelection.fs"; "src/PrintForm.fs"; "src/Toolchain.fs"; "src/cpp/blade_member.h" ] @ optimizer)
      // ---- opt-in lanes
      left "omp-coverage" (generator @ [ "src/LoopLength.fs"; "src/OptimizeSliceWrites.fs"; "src/cpp/blade_fold_lanes.hpp"; "src/cpp/blade_orbit_scatter.hpp" ])
      left "omp-reduce" (generator @ [ "src/LoopLength.fs"; "src/OrbitFold.fs"; "src/cpp/blade_fold_lanes.hpp" ])
      left "opt-diff-licensed" optimizer
      sampled "zarr" [ "src/CodeGenBinding.fs"; "src/providers/ZarrProvider.fs"; "src/providers/ProviderRegistry.fs"; "src/ProviderStatics.fs"; "src/ProviderDesugar.fs"; "src/OptimizeStream"; "src/OptimizeSort.fs"; "src/OptimizePrivateSpool.fs"; "src/CodeGenPrivateSpool.fs"; "src/CodeGenCuda.fs"; "src/cpp/blade_private_spool.hpp"; "src/cpp/blade_external_sort.hpp"; "src/cpp/blade_tilecache.hpp" ]
      left "netcdf" [ "src/providers/NetcdfProvider.fs"; "src/providers/ProviderRegistry.fs"; "src/ProviderStatics.fs" ]
      left "csv" [ "src/providers/CsvProvider.fs"; "src/providers/ProviderRegistry.fs"; "src/ProviderStatics.fs" ]
      left "icechunk" [ "src/providers/Icechunk"; "src/ProviderDesugar.fs"; "src/CodeGenTiles.fs"; "src/TileKey.fs" ]
      left "mpi" [ "src/CodeGenCuda.fs"; "src/CodeGenLoopNest.fs"; "src/Platforms.fs" ]
      left "hybrid" [ "src/CodeGenCuda.fs"; "src/CodeGenLoopNest.fs"; "src/Platforms.fs" ]
      left "cuda" [ "src/CodeGenCuda.fs"; "src/cpp/blade_linalg_cuda.hpp"; "src/cpp/blade_dll_panic.hpp" ]
      // The library build's ledger and failure capture ride on the allocator and
      // the fold header: a change there can break a library and no program.
      left "python" [ "python/"; "src/CodeGenLibrary.fs"; "src/cpp/blade_library"; "src/cpp/nested_array_utilities.hpp"; "src/cpp/blade_fold_lanes.hpp"; "src/cpp/blade_portability.hpp" ]
      left "docs" [ "docs/"; "CLAUDE.md"; "src/Parser"; "src/Lexer.fs"; "stdlib/" ]
      left "examples" [ "examples/"; "stdlib/" ]
      left "stack-guard" [ "src/StackGuard.fs"; "src/Runtime.fs"; "src/Failure.fs"; "Blade.fsproj" ]
      left "borrow-oracle" [ "src/OptimizePrivateMemo.fs"; "src/Interp/"; "src/OptimizeStorage.fs" ]
      left "borrow-gen" [ "src/OptimizePrivateMemo.fs"; "src/OptimizeStorage.fs" ]
      left "program-gen" [ "src/TypeCheck"; "src/Lowering.fs"; "src/CodeGen"; "src/EmitLlvm.fs"; "src/Interp/"; "src/Optimize" ]
      // ---- whole-corpus forms of blocks whose fast part runs
      left "emitter-names" [ "src/CodeGenEmitterNames.fs"; "src/CodeGenState.fs" ]
      left "ir-traversal" [ "src/IR.fs" ]
      left "proof-bridge"
          [ "src/ProofLinks.fs"; "src/LeanLayer.fs"; "src/StructuralTransform.fs"; "src/IRStorage.fs"
            "src/Deduce.fs"; "src/TypeCheck.fs"; "src/TypeCheckSupport.fs"; "src/TypeCheckInferApply.fs"
            "src/OptimizePrivateMirror.fs"; "src/Lowering.fs"; "proofs/lean/"; "src/TypeCheckInferArith.fs"
            "src/CodeGen.fs"; "src/CodeGenBinding.fs"; "src/CodeGenExpr.fs"; "src/CodeGenLoopNest.fs"; "src/CodeGenState.fs"
            "src/StructuralReplay.fs"; "src/BackendProjection.fs"; "src/KernelReplay.fs"; "src/BackendReplay.fs"; "src/TypedAst.fs"; "src/TypeEnv.fs"; "src/TypeCheckInfer.fs"; "tests/corpus/structural-identity/"
            "src/TransposeReplay.fs"; "src/ProofObligations.fs"; "src/ComputationReplay.fs"; "src/OptimizeTranspose.fs"; "src/OptimizePlans.fs"; "src/Types.fs"
            "src/IR.fs"; "src/Cli.fs"; "src/CliCommands.fs"; "Blade.fsproj"
            "tests/corpus/index-types/546_"; "tests/corpus/index-types/547_"; "tests/corpus/index-types/553_"
            "tests/corpus/index-types/554_"; "tests/corpus/index-types/555_"; "tests/corpus/index-types/556_"
            "tests/corpus/index-types/551_"; "tests/corpus/index-types/558_"; "tests/corpus/index-types/559_"
            "tests/corpus/index-types/560_"; "tests/corpus/index-types/561_"; "tests/corpus/index-types/562_"
            "tests/corpus/index-types/568_" ]
      // ---- other instruments, never called for by a change
      left "--llvm-backend" []
      left "--llvm" []
      left "llvm-bench" []
      left "diff-oracle" []
      left "timing" [] ]
    @ whole
        [ "smoke"; "harness-integrity"; "strict-pins"; "validation-codes"; "ring-prover"; "proof-links"; "corpus-wiring"; "surfacing"; "surface"
          "ide-serve"; "ide-eval"; "ide-cells"; "ide-references"; "linalg"; "linalg-empty"; "build-lines"; "row-tile"; "syrk-tile"; "fold-lanes"; "vector-math"
          "doctor"; "closure-capture"; "setup"; "multifile"; "module-resolve"; "shapespec"; "flatpath"
          "instance-guards"; "access"; "private-memo-plan"; "zarr-sample"; "rand-mirror"; "pch"; "optimize"; "lapack"; "normalize"; "display-frames"
          "gr-render"; "unify"; "validate-arrow"; "type-structure"; "attrs"; "subst"; "shape"; "spans"
          "diagnostics"; "rep-differential"; "rep-check"; "rep-reject"; "oracles"; "orbrank"; "treerank"
          "sympower"; "polyoracle"; "lietables"; "permspec"; "permoracle"; "structidx"; "structidxoracle"
          "pgspec"; "pgoracle"; "alloc"; "orbwreath"; "omp-pragma"; "print-form"; "run-record"
          "provider-desugar" ]

/// A block's own test file: editing it calls for the block too.
let private testFiles : Map<string, string> =
    Map.ofList
      [ "opt-diff", "tests/OptDiff.fs"
        "interp", "tests/InterpDiff.fs"
        "llvm", "tests/LlvmTests.fs"
        "cell-epilogue", "tests/CellEpilogueTests.fs"
        "orbit-scatter", "tests/OrbitScatterTests.fs"
        "rec-step", "tests/RecStepTests.fs"
        "owned-move", "tests/OwnedMoveTests.fs"
        "flat-rows", "tests/FlatRowsTests.fs"
        "nan-poison", "tests/NanPoisonTests.fs"
        "small-storage", "tests/SmallStorageTests.fs"
        "opt-diff-licensed", "tests/OptDiff.fs"
        "zarr", "tests/ZarrTests.fs"
        "netcdf", "tests/NetcdfTests.fs"
        "csv", "tests/CsvTests.fs"
        "icechunk", "tests/IcechunkTests.fs"
        "mpi", "tests/MpiTests.fs"
        "hybrid", "tests/HybridTests.fs"
        "docs", "tests/DocTests.fs"
        "examples", "tests/ExamplesTests.fs"
        "stack-guard", "tests/StackGuardTests.fs"
        "private-memo-plan", "tests/PrivateMemoTests.fs"
        "borrow-oracle", "tests/BorrowOracle.fs"
        "borrow-gen", "tests/BorrowGen.fs"
        "program-gen", "tests/ProgramGen.fs"
        "emitter-names", "tests/EmitterNameTests.fs"
        "ir-traversal", "tests/IRWalkerCensus.fs"
        "proof-bridge", "tests/ProofBridgeTests.fs"
        "omp-coverage", "tests/OmpTests.fs"
        "omp-reduce", "tests/OmpTests.fs"
        "cuda", "tests/CudaTests.fs"
        "python", "tests/PythonTests.fs" ]

/// Every path prefix that calls for a row.
let sourcesOf (row: Row) : string list =
    row.Sources @ (Map.tryFind row.Key testFiles |> Option.toList)

/// The repository the working directory, else the binary, sits in.
let repoRoot () : string option =
    let rec up (dir: string) : string option =
        if File.Exists(Path.Combine(dir, "Blade.fsproj")) then Some dir
        else
            match Nullness.directoryOf dir with
            | Some parent when parent <> dir -> up parent
            | _ -> None
    [ Directory.GetCurrentDirectory(); AppContext.BaseDirectory.TrimEnd(Path.DirectorySeparatorChar, '/') ]
    |> List.tryPick up

/// The Sampled and Left rows some of `files` (repo-relative, `/`) call for,
/// each with the files that do.
let calledFor (files: string list) : (Row * string list) list =
    rows
    |> List.choose (fun row ->
        if row.Place = Whole then None
        else
            match files |> List.filter (fun f -> sourcesOf row |> List.exists (fun s -> f.StartsWith(s, StringComparison.Ordinal))) with
            | [] -> None
            | hits -> Some (row, hits))

/// The stdout lines of `git <args>` in `root`, or why there are none.
let internal git (root: string) (args: string list) : Result<string list, string> =
    try
        let psi = ProcessStartInfo("git")
        for a in args do psi.ArgumentList.Add a
        psi.WorkingDirectory <- root
        psi.RedirectStandardOutput <- true
        psi.RedirectStandardError <- true
        psi.UseShellExecute <- false
        psi.CreateNoWindow <- true
        use p = Nullness.startProcess psi
        let out = Runtime.readToEndOffPool p.StandardOutput
        let err = Runtime.readToEndOffPool p.StandardError
        if not (p.WaitForExit 30000) then
            (try p.Kill true with _ -> ())
            Error "git did not answer within 30 s"
        elif p.ExitCode <> 0 then Error (err.Result.Trim())
        else
            Ok (out.Result.Replace("\r\n", "\n").Split('\n') |> Array.filter (fun l -> l <> "") |> List.ofArray)
    with ex -> Error ex.Message

/// Files changed since this branch left `reference`: committed, uncommitted
/// and untracked.
let changedSince (root: string) (reference: string) : Result<string list, string> =
    match git root [ "merge-base"; reference; "HEAD" ] with
    | Error e -> Error e
    | Ok [] -> Error $"no common commit with {reference}"
    | Ok (start :: _) ->
        match git root [ "diff"; "--name-only"; start ], git root [ "ls-files"; "--others"; "--exclude-standard" ] with
        | Ok tracked, Ok untracked -> Ok (tracked @ untracked |> List.distinct)
        | Error e, _ | _, Error e -> Error e

/// Print the blocks a change calls for beyond the integration run.
let printAffected (reference: string) : unit =
    let command (row: Row) = $"blade test {row.Key}"
    let changed =
        match repoRoot () with
        | None -> Error "not inside a Blade checkout"
        | Some root -> changedSince root reference
    match changed with
    | Error why ->
        printfn "Not run in full here (could not read the change against %s: %s):" reference why
        for row in rows do
            if row.Place <> Whole && not row.Sources.IsEmpty then
                printfn "  %-32s %s" (command row) (if row.Place = Sampled then "(sampled here)" else "")
    | Ok [] -> printfn "No file differs from %s." reference
    | Ok files ->
        match calledFor files with
        | [] -> printfn "%d changed file(s) against %s; none calls for a block the integration run leaves out." files.Length reference
        | called ->
            printfn "%d changed file(s) against %s. Beyond the integration run they call for:" files.Length reference
            for (row, hits) in called do
                let shown = hits |> List.truncate 3 |> String.concat ", "
                let more = if hits.Length > 3 then $", {hits.Length - 3} more" else ""
                printfn "  %-32s %s%s%s" (command row) (if row.Place = Sampled then "(sampled here) " else "") shown more
