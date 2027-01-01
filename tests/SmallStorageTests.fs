// Small arrays in the frame (gap G685): the two halves of the decision, each alone, and what they say of each other over
// a part of the corpus.
//
// An array of fixed shape lives in the frame of its call when the IR allows it (OptimizeSmallStorage) and the C++
// emitter has marked its free as a plain one (CodeGenState.plainFreeMark, heldFreeMark). Each half has been wrong while
// the other held (gap G641's holders, guard-combinators/463), and a hole in one shows in no value then. So:
//   * the IR's half: every kind of node whose type is a cell's, while it stands for an array or for something that
//     waits, holds storage to it;
//   * the emitter's half: with the IR allowing everything, only the mark decides;
//   * over some folders of the corpus (`counted`): the arrays that the IR lets into the frame and the emitter does not
//     mark are counted. Such an array stays on the heap, `blade plan` names it, and each program below is explained in
//     row G685 of the register. A count that moves is a hole, or a new form that wants an explanation: read it before
//     you change the pin.
//
// No toolchain.
module Blade.Tests.SmallStorageTests

open System
open System.IO
open Blade
open Blade.Types
open Blade.IR
open Blade.Lowering
open Blade.Tests.TestHarness

/// The folders that are counted. Another one is added with its programs, each explained in row G685.
let private counted : string list = [ "memfree" ]

/// The disagreements of those folders, by program. Two kinds, and each array below was looked up in the emitted text.
let private disagreements : (string * int) list =
    [ // the emitter gives the array's memory to the returned one or to a later one, which the IR does not know
      "memfree/012_objectfor_fn_temp.blade", 1
      "memfree/037_same_cell_return_cpp_scalar_param_snapshot.blade", 1
      "memfree/042_same_cell_return_temporaries_never_shadow.blade", 1
      "memfree/101_pm01_barrier_chain_five.blade", 1
      "memfree/105_return_reuse_scalar_snapshot.blade", 1
      "memfree/106_same_cell_return_owned.blade", 1
      "memfree/678_scratch_reuse_after_a_reassignment.blade", 1
      // the numbers that a map gives whose kernel stores its rows: the emitter frees nothing of such a map
      "memfree/078_retaining_row_kernel_keeps_operand.blade", 1
      "memfree/085_retaining_lambda_kernel_blocks_scratch_reuse.blade", 1
      "memfree/086_retained_pool_declines_the_owned_move.blade", 1
      "memfree/9605_rows_that_a_kernel_stores.blade", 4 ]

/// The IR's half: the kinds of node that would pass for a number by their type.
let private kinds () : (string * IRExpr) list =
    let f64 = IRTScalar ETFloat64
    let axis : IRIndexType =
        { Id = 0; Rank = 1; Extent = IRLit (IRLitInt 3L); Symmetry = SymNone; Tag = None; IxKind = IxKPlain; Kind = SDimension; Dependencies = [] }
    let x = IRVar (1, mkArrayArrow [ axis ] f64 None)
    let f = IRVar (2, mkFuncArrow [ f64 ] f64)
    let yes = IRLit (IRLitBool true)
    let mapped = IRFunctorMap (f, x)
    [ "`f <$> x`", mapped
      "`x >>= f`", IRBind (x, f)
      "a range", IRRange ([ axis ], None)
      "a reversed range", IRVirtualReverse axis
      "a guard over a `<$>`", IRGuard (yes, mapped)
      "a choice of them", IRChoice (mapped, mapped)
      "a fallback of them", IRFallback (mapped, mapped)
      "`pure` of one", IRPure mapped
      "a computed `<$>`", IRCompute mapped
      "a join", IRParallel (mapped, mapped, None)
      "a fusion", IRFusion (mapped, mapped)
      "a zip", IRZip [ mapped; mapped ]
      "a sequence", IRSequence [ mapped ]
      "a mask over one", IRMask (mapped, f)
      "a transpose of one", IRTranspose (mapped, 0, 1)
      "a reversal of one", IRReverse (mapped, 0)
      "a negation of one", IRArrayNegate mapped
      "a number plus one", IRBinOp (IRElementwise, IRAdd, IRLit (IRLitFloat 1.0), mapped, SrcLoc.Nowhere)
      "the negative of one", IRUnaryOp (IRNeg, mapped)
      "a tuple with one", IRTuple [ IRLit (IRLitInt 1L); mapped ]
      "a member that is one", IRTupleProj (IRTuple [ IRLit (IRLitInt 1L); mapped ], 1, false)
      "a block that ends in one", IRLet (9, IRLit (IRLitInt 1L), mapped)
      "an `if` with one", IRIf (yes, IRLit (IRLitFloat 1.0), mapped)
      "a fold of a matrix's `<$>`", IRReduce (mapped, f, None)
      "a grouping", IRGroupKeys [ x ]
      "a segmentation", IRSegments ([ 0L; 3L ], None)
      "a Reynolds kernel", IRReynolds (f, false) ]

let runSmallStorageTests () : BlockResult =
    let blockName = "Small storage"
    printHeader blockName
    let mutable passed, failed = 0, 0
    let mutable names : string list = []
    let judge (name: string) (ok: bool) (detail: string) =
        if ok then passed <- passed + 1 else (failed <- failed + 1; names <- names @ [ name ])
        resultLine (if ok then Pass else Fail) name detail
    // ---- the IR's half
    (let empty = OptimizeEscape.namesOf [] [] []
     let through = kinds () |> List.filter (fun (_, e) -> OptimizeEscape.isNumber empty e) |> List.map fst
     let total = (kinds ()).Length
     judge "nodes with the type of a cell hold storage" through.IsEmpty (if through.IsEmpty then $"{total} kinds" else String.concat ", " through)
     let one = IRLit (IRLitFloat 1.0)
     let numbers = [ one; IRBinOp (IRElementwise, IRAdd, one, one, SrcLoc.Nowhere); IRTuple [ one; one ]; IRIf (IRLit (IRLitBool true), one, one) ]
     judge "numbers are numbers" (numbers |> List.forall (OptimizeEscape.isNumber empty)) "")
    // ---- the emitter's half: the IR allows every array, and the mark alone decides
    (let body (mark: string -> string) : (int * CodeGenSmallStorage.CppItem) list =
        let item : CodeGenSmallStorage.CppItem =
            { Name = Some "f"; Forward = "static double f(double k);"
              Lines =
                [ "static double f(double k) {"
                  "    static constexpr const size_t x_extents[1] = { 3 };"
                  "    Array<double, 1> x = { allocate<typename promote<double, 1>::type, nullptr>(x_extents), x_extents };"
                  "    __fr_pools->hold(x, 3, nullptr, [=](const auto& x) { deallocate<typename promote<double, 1>::type, nullptr>(x.data, x.extents); });" + mark "x"
                  "    double r = x[0LL];"
                  "    return r;"
                  "}" ] }
        [ (0, item) ]
     let everything : CodeGenSmallStorage.Decisions = { Array = (fun _ _ -> Ok ()); Result = (fun _ _ -> true) }
     let inFrame (mark: string -> string) =
        CodeGenSmallStorage.settleCpp everything Map.empty (body mark)
        |> List.exists (fun (_, it) -> it.Lines |> List.exists (fun l -> l.Contains "blade_fixed_cells"))
     judge "the holder on the call's stack may keep an array of the frame" (inFrame CodeGenState.heldFreeMark) ""
     judge "any other holder refuses it, whatever the IR says" (not (inFrame CodeGenState.keptFreeMark)) ""
     judge "a holder nobody named refuses it" (not (inFrame (fun _ -> ""))) "")
    // ---- the two against each other
    let root = Path.Combine("tests", "corpus")
    if not (Directory.Exists root) then judge "the corpus" false "tests/corpus not found"
    else
        let mutable read = 0
        let found =
            [ for file in counted |> List.collect (fun d -> Directory.GetFiles(Path.Combine(root, d), "*.blade") |> List.ofArray) |> List.sortWith (fun a b -> String.CompareOrdinal (a, b)) do
                let src = File.ReadAllText file
                if src.Contains "function" && not (src.Contains "// ERROR") && not (src.Contains "// MODULE") then
                    try
                        try
                            Effects.Decisions.start ()
                            match lower (src.Substring (src.IndexOf '\n' + 1)) with
                            | Error _ -> ()
                            | Ok ir ->
                                read <- read + 1
                                CodeGen.genSelfContainedProgramFromIR ir "small_storage" |> ignore
                                CodeGen.takeUnhandledIRNodeDiagnostics () |> ignore
                                let n =
                                    Effects.Decisions.drain ()
                                    |> List.filter (fun d -> d.Rule = "stack-cells")
                                    |> List.sumBy (fun d ->
                                        let why = match d.Outcome with Effects.Declined why when d.Evidence |> List.forall (fun e -> not (e.StartsWith "left on the heap")) -> [ why ] | _ -> []
                                        why @ d.Evidence |> List.filter (fun e -> e.Contains CodeGenSmallStorage.irLetsIt) |> List.length)
                                if n > 0 then yield (Path.GetRelativePath(root, file).Replace('\\', '/'), n)
                        with ex when not (Blade.Failure.mustSurface ex) -> ()
                    finally Effects.Decisions.drain () |> ignore ]
        let moved =
            [ for (f, n) in found do
                match List.tryFind (fun (g, _) -> g = f) disagreements with
                | Some (_, m) when m = n -> ()
                | Some (_, m) -> yield $"{f}: {n} for {m}"
                | None -> yield $"{f}: {n}, not listed"
              for (g, m) in disagreements do
                if not (found |> List.exists (fun (f, _) -> f = g)) then yield $"{g}: none for {m}" ]
        let total = found |> List.sumBy snd
        judge "arrays the IR lets into the frame and the emitter does not mark" moved.IsEmpty
            (if moved.IsEmpty then $"{total} in {found.Length} of {read} programs, as listed" else String.concat " | " moved)
    printFooter blockName [ $"{passed} passed"; $"{failed} failed" ]
    { Block = blockName; Passed = passed; Failed = failed; Skipped = 0; FailedNames = names }
