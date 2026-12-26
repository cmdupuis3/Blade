// The private mirror, rule private-mirror v1: a certified pair space under a
// declared dense layout is compiled as its triangle and reconstructed.
module Blade.OptimizePrivateMirror

open Blade.Types
open Blade.IR
open Blade.IRLoopStructure
open Blade.OptimizeGates

// ---------------------------------------------------------------------------
// THE PRIVATE MIRROR (docs/plans/plan-identity-transpose-compute.md, "What to
// implement in Blade" steps 3 to 5, option B; formalism 8.3 "Private
// mirrors"; proof link private-mirror: `b_forward`, `b_exact`, `b_context`)
//
// A declared DENSE layout fixes the layout AND the elaboration of the value
// it annotates: `let G: Array<Float64 like I, I> = method_for(Q, Q) <@> k |>
// compute` is the dense application, every pair evaluated, in the typed tree.
// Where the pair law is PROVED exact and the kernel cannot fail
// (TypeCheckInferApply.privateMirrorCertificate), the second operand's
// identity carries the certificate (Types.AIDMirror), and `selectModule`,
// the FIRST pass of the optimizer in Lowering, turns the certified application
//
//     IRCompute (IRApplyCombinator dense)
//
// into its private twin
//
//     IRDecompact (IRCompute (IRApplyCombinator packed), 0)
//
// the inclusive triangle (the packed nest the same-array spelling has, the
// two operands ONE group, each still read by position) and the existing
// compact-to-dense conversion. The type of the node is unchanged: the twin's
// packed pool is a temporary no program can name.
//
// WHY FIRST. Every later pass and every plan Lowering makes -- the row and
// assembly destinations, pool reuse, early release, compute and call
// elision -- must see the form the emitters will emit. A first version
// selected at the emitters' entry, after those plans; a Codex review found a
// function whose return was mirrored while its caller, by the row-destination
// plan made for the dense form, had dropped the copy of its result. Selected
// first, the twin is exactly the two nodes a user can write by hand, which
// every plan already handles.
//
// THE INTERPRETER EVALUATES EVERY PAIR. The optimizer runs before the
// interpreter / emitter split, so the interpreter would be handed the twin
// too. `denseForInterpreter`, called at the interpreter's entry, turns a twin
// that is still intact back into the dense application (the twin keeps its
// certificate: its second identity is `AIDRelated (a, AIDMirror (a, b))`).
// `blade test interp` therefore compares every pair evaluated against the
// triangle and its mirror, and `blade test opt-diff` compares the two
// compiled forms through the gate (BLADE_PRIVATE_MIRROR).
//
// What the certificate is a fact about. Not the node's spelling: the VALUE of
// the application, the function (i, j) -> R(i, j), is symmetric bit for bit,
// and evaluating a cell cannot fail or write. The selection reads the node's
// shape, straight from lowering, and fails closed:
//   * WHERE. The whole value of a TOP-LEVEL BINDING, or the whole RETURN of
//     a DECLARED function (a name the program declares, nothing captured):
//     there the binding path or the statement-shaped return arm materializes
//     the twin and the conversion as it does for the same two nodes written
//     by hand. A top-level triangle lives as every top-level array does; a
//     function's is freed before the return (the returned conversion copies
//     it into its own pool: CodeGenLoopNest.computeScopeEscapes -- until
//     2026-12-21 that operand was pinned and leaked per call, measured with
//     the sanitizer build, which is why returns were first left dense). A
//     certified application anywhere else stays dense and says so: a
//     block-local binding, an `if` or `match` arm, a tuple member, a call
//     argument, a kernel's or a lifted lambda's body (a Codex review found
//     both emitters refuse the conversion's inline form in the first two).
//   * WHAT. The identities still name the certified pair (the anchor is the
//     first operand's identity), the kernel resolves to one callable carrying
//     the `comm` group, and the node's own loop metadata is what the
//     IRLoopStructure functions give its own identities; the twin's is then
//     what the same functions give the grouped pair.
// ---------------------------------------------------------------------------

/// `[private-mirror v1]` -- the rule name of every record here and in
/// TypeCheckInferApply.privateMirrorCertificate.
let privateMirrorRule = "private-mirror"

/// THE WORK A PAIR MUST COST before the mirror is scheduled, in cells of
/// kernel arithmetic (the row length times the kernel's row folds). The
/// mirror saves one kernel evaluation per pair below the diagonal and pays
/// for a packed temporary and the compact-to-dense conversion, whose
/// mirrored half was a gather through a sorted pair per cell. Measured
/// 2026-12-20 on this host with that conversion (medians of interleaved
/// runs, default build, dense time / mirrored time):
///
///     rows of      33     65     97    131    257
///     (Q, Q)   n =  601   0.94   1.39   1.77   2.16   2.67
///     (Q, Q)   n = 2001   0.87   1.19   1.40   2.06   2.57
///     (Q, -Q)  n =  601   0.84   0.95   1.17   1.35
///     (Q, -Q)  n = 2001   0.76   0.84   1.08   1.33
///
/// and 2026-12-21 with the conversion's MIRROR FILL (the stored half of each
/// dense row copied forward, the mirrored half copied out of the dense upper
/// triangle in tiles; CodeGenExpr.materializeDecompactForm):
///
///     rows of       1      3      5      9     17     33     65    131
///     (Q, Q)   n =  151   0.59   0.56          1.32          1.28
///     (Q, Q)   n =  601   0.88   0.89          1.73          2.61          2.90
///     (Q, Q)   n = 2001   0.63   0.72   1.07   1.06   1.30   1.23   1.88   2.44
///     (Q, -Q)  n =  601   1.03   1.42          0.90          0.83          1.84
///     (Q, -Q)  n = 2001   0.62   1.01   0.83   0.77   1.08   1.06   1.16   1.49
///
/// That is the C++ lane. The LLVM lane, the same day (its dense pair nest is
/// two to three times faster than the C++ lane's at short rows, and its
/// mirrored form is held at short rows by the packed tile kernel, not by the
/// conversion -- a mirror fill emitted there changed nothing measurable and
/// was not kept):
///
///     rows of       5      9     17     33    131
///     (Q, Q)   n =  601   0.56   0.73   1.08   1.90
///     (Q, Q)   n = 2001   0.32   0.42   0.73   1.38   2.30
///
/// One array twice (its triangle takes the packed tile) breaks even near 5
/// to 9 cells in the C++ lane and near 25 in the LLVM lane; the selection is
/// made before the lanes split, so its threshold is 32, where both win. An
/// array beside its negation (the general packed nest, and a negated copy of
/// the operand either way) is within the noise of 1 up to 65 cells and wins
/// at 131: it keeps 128. Each threshold is where its case was measured to
/// win in every lane, never where the algebra first allows it.
let minPairWork = 32L

/// `minPairWork` for a pair space over an array beside its NEGATION.
let minRelativePairWork = 128L

/// The certified pair of an application's identities: (the first operand's
/// identity, the second operand's own identity), when the certificate's
/// anchor is still the first operand.
[<return: Struct>]
let (|CertifiedPair|_|) (identities: ArrayIdentity list) : struct (ArrayIdentity * ArrayIdentity) voption =
    match identities with
    | [ a; AIDMirror (anchor, b) ] when sameIdentity anchor a -> ValueSome (struct (a, b))
    | _ -> ValueNone

/// The compile-time length of the rows a certified kernel folds: the
/// innermost axis of both operands, when both are one literal extent.
let rowLength (info: ApplyInfo) : int64 option =
    let last (at: IRArrayType) =
        match List.tryLast at.IndexTypes with
        | Some { Extent = IRLit (IRLitInt m) } -> Some m
        | _ -> None
    match info.ArrayTypes |> List.map last with
    | [ Some m; Some m' ] when m = m' -> Some m
    | _ -> None

/// Does an application carry a mirror certificate at all (valid or not)?
let private marked (info: ApplyInfo) : bool =
    info.Identities |> List.exists (function AIDMirror _ -> true | _ -> false)

/// THE PRIVATE TWIN of a certified dense application: the same application
/// with its two operands one storage / iteration group (the packed inclusive
/// triangle), or why this node cannot take it.
let private twinOf (callableOf: IRId -> IRCallable option) (info: ApplyInfo) : Result<ApplyInfo, string> =
    match info.Identities with
    | CertifiedPair (a, b) ->
        let plain (ix: IRIndexType) = ix.IxKind = IxKPlain && ix.Symmetry = SymNone && ix.Rank <= 1
        // The kernel's groups as every lane reads them: off the lifted
        // callable the kernel slot names (the program's own function list --
        // no emitter has installed its callable table yet).
        let groups =
            match info.Kernel with
            | IRVar (kid, _) ->
                (match callableOf kid with
                 | Some c when c.AntisymGroups.IsEmpty && c.Params.Length = 2 -> Some c.CommGroups
                 | _ -> None)
            | _ -> None
        (match groups, info.ArrayTypes, info.OutputType with
         | None, _, _ -> Error "the kernel no longer resolves to one two-parameter callable with its declared `comm` groups"
         | Some groups, [ atL; atR ], ArrayElem outArr ->
             let own = [ a; b ]
             if info.Arrays.Length <> 2 then
                 Error "the application no longer has exactly two operands"
             elif info.IsCoIteration || not info.SharedIndexTypes.IsEmpty || info.HasReynolds then
                 Error "the application is a co-iteration or a `reynolds` application"
             elif info.KernelInputRanks <> [ 1; 1 ] || info.KernelOutputRank <> 0 || not info.KernelTDims.IsEmpty then
                 Error "the kernel is no longer a scalar-valued kernel of two rows"
             elif not (groups |> List.exists (fun g -> List.contains 0 g && List.contains 1 g)) then
                 Error "the kernel's `comm` group over its two parameters is gone"
             elif atL.IsVirtual || atR.IsVirtual
                  || not (atL.IndexTypes |> List.forall plain) || not (atR.IndexTypes |> List.forall plain) then
                 Error "an operand is no longer a stored array over plain axes"
             elif not (match outArr.IndexTypes with
                       | [ i; j ] -> plain i && plain j && i.Extent = j.Extent
                       | _ -> false) then
                 Error "the declared layout is not one dense square over the two operands' outer axis"
             elif (rowLength info).IsNone then
                 Error "the rows' length is not a compile-time constant any more"
             // The dense node's own metadata is what these functions give
             // its own identities: the inputs below are then the ones type
             // checking used, and the twin differs in the grouping alone.
             elif computeAllSymcomStates own info.ArrayTypes groups info.SDimsPerArray <> info.SymcomStates
                  || computeTriangularLevels info.ArrayTypes own groups info.SDimsPerArray <> info.TriangularLevels
                  || computePartialProductSpeedup info.ArrayTypes own groups info.SDimsPerArray <> info.SpeedupFactor then
                 Error "the application's loop structure is not the one its operand types give (another plan rewrote it)"
             else
             match atL.IndexTypes |> List.tryFind (fun ix -> ix.Kind = SDimension) with
             | None -> Error "the first operand has no outer axis"
             | Some rep ->
                 // One group for storage and iteration; the second identity
                 // keeps the certificate, which is how the interpreter's
                 // entry recognizes a private twin.
                 let grouped = [ a; AIDRelated (a, AIDMirror (a, b)) ]
                 Ok { info with
                        Identities = grouped
                        Loop = (match info.Loop with
                                | IRMethodFor m when m.Identities.Length = 2 -> IRMethodFor { m with Identities = grouped }
                                | loop -> loop)
                        SymcomStates = computeAllSymcomStates grouped info.ArrayTypes groups info.SDimsPerArray
                        TriangularLevels = computeTriangularLevels info.ArrayTypes grouped groups info.SDimsPerArray
                        SpeedupFactor = computePartialProductSpeedup info.ArrayTypes grouped groups info.SDimsPerArray
                        OutputType = mkArrayArrow [ { rep with Rank = 2; Symmetry = SymSymmetric } ] outArr.ElemType None }
         | _ -> Error "the application no longer has two array operands and an array result")
    | _ -> Error "the certificate's anchor is no longer the first operand"

/// The layout descriptor of an applied mirror, as `blade plan` prints it
/// (the plan's "Legible index types and traversal").
let private descriptor (info: ApplyInfo) : string list =
    let shown = Blade.IRPrint.ppIRType info.OutputType
    [ $"Result      {shown} (as declared)"
      "Storage     private inclusive upper triangle in (i, j), a temporary"
      "Partner     (j, i)"
      "Read        the stored cell itself on reflected cells (the pair law is exact: nothing is negated or conjugated)"
      "Production  the representatives (i, j) with i <= j, stored in packed row-major order; scheduled as the same-array pair space is (the packed nest, or its packed tile over groups of rows): forward streams over operand rows and packed rows, each operand row a contiguous run of its storage"
      "Conversion  the existing compact-to-dense conversion, its mirror fill: the stored half of each dense row copied forward from its packed row, then the mirrored half copied out of the dense upper triangle in tiles of 32 rows (the one stream that is not forward: the conversion's own schedule)"
      (match rowLength info with
       | Some m -> $"Work        rows of {m} cells: one kernel evaluation saved per pair below the diagonal, above the measured break-even of the reconstruction ({minPairWork} cells of arithmetic for one array twice, {minRelativePairWork} beside a negation)"
       | None -> "Work        rows of unknown length")
      "Lanes       the compiled lanes; the interpreter evaluates every pair" ]

/// Select the private mirror in one module (the FIRST optimizer pass of
/// Lowering): a certified computed application that is the whole value of a
/// top-level binding, or the whole return of a declared function, becomes its
/// twin when BLADE_PRIVATE_MIRROR is on and the node has the certified shape;
/// every application carrying a certificate records what happened to it.
/// `programFuncs` are the program's callables (the kernel slot names one).
let selectModule (programFuncs: IRCallable list) (modul: IRModule) : IRModule =
    let anyMarked (e: IRExpr) =
        existsIRExpr (function
            | IRApplyCombinator info -> marked info
            | _ -> false) e
    let anywhere =
        (modul.Bindings |> List.exists (fun b -> anyMarked b.Value))
        || (modul.Functions |> List.exists (fun f -> anyMarked f.Body))
    if not anywhere then modul else
    let record (owner: string) (info: ApplyInfo) (outcome: Blade.Effects.DecisionOutcome) (evidence: string list) =
        if Blade.Effects.Decisions.active () then
            let subject = info.Identities |> List.map identityText |> String.concat ", "
            Blade.Effects.Decisions.record
                { Rule = privateMirrorRule; Version = 1; Span = declSpanOf owner
                  Subject = subject; Outcome = outcome; Evidence = evidence }
    let asDeclared = [ "every pair is evaluated, as declared" ]
    let enabled = privateMirrorEnabled ()
    let callables =
        let d = System.Collections.Generic.Dictionary<IRId, IRCallable>()
        for f in programFuncs do d[f.Id] <- f
        for f in modul.Functions do d[f.Id] <- f
        d
    let callableOf (id: IRId) = match callables.TryGetValue id with | true, c -> Some c | _ -> None
    // Every marked application strictly inside `e` keeps the dense form.
    let declineInside (owner: string) (e: IRExpr) : unit =
        e |> existsIRExpr (function
            | IRApplyCombinator info when marked info ->
                record owner info
                    (Blade.Effects.Declined
                        (if enabled then "the computed application is not the whole value of a top-level binding or of a declared function's return: only there is the reconstruction materialized (by the binding path, or by the return that copies it out and frees the triangle)"
                         else "disabled by BLADE_PRIVATE_MIRROR"))
                    asDeclared
                false
            | _ -> false)
        |> ignore
    let select (owner: string) (e: IRExpr) : IRExpr =
        match e with
        | IRCompute (IRApplyCombinator info) when marked info ->
            info.Arrays |> List.iter (declineInside owner)
            if not enabled then
                record owner info (Blade.Effects.Declined "disabled by BLADE_PRIVATE_MIRROR") asDeclared
                e
            else
                (match twinOf callableOf info with
                 | Ok twin ->
                     record owner info Blade.Effects.Applied (descriptor info @ [ Blade.ProofLinks.evidence "private-mirror" ])
                     IRDecompact (IRCompute (IRApplyCombinator twin), 0)
                 | Error why ->
                     record owner info (Blade.Effects.Declined why) asDeclared
                     e)
        | _ ->
            declineInside owner e
            e
    { modul with
        Bindings = modul.Bindings |> List.map (fun b -> { b with Value = select b.Name b.Value })
        Functions =
            modul.Functions |> List.map (fun f ->
                // A DECLARED function's whole return (a name the program
                // declares, nothing captured); a lifted lambda's or a nested
                // function's body is a kernel or a local.
                if f.Captures.IsEmpty && (declSpanOf f.SourceName).StartLine > 0 then
                    { f with Body = select f.SourceName f.Body }
                else
                    declineInside f.SourceName f.Body
                    f) }

/// THE DENSE APPLICATION of a private twin that is still intact: the
/// application with each operand its own group again (the certificate back
/// on the second identity), its loop metadata what the IRLoopStructure
/// functions give those identities, and the layout the conversion gave.
let private denseOf (callableOf: IRId -> IRCallable option) (twin: ApplyInfo) (denseType: IRType) : ApplyInfo option =
    match twin.Identities, twin.Kernel with
    | [ a; AIDRelated (a', AIDMirror (anchor, b)) ], IRVar (kid, _) when sameIdentity a a' && sameIdentity anchor a ->
        (match callableOf kid with
         | Some c when c.AntisymGroups.IsEmpty ->
             let groups = c.CommGroups
             let certified = [ a; AIDMirror (a, b) ]
             let own = [ a; b ]
             Some { twin with
                      Identities = certified
                      Loop = (match twin.Loop with
                              | IRMethodFor m when m.Identities.Length = 2 -> IRMethodFor { m with Identities = certified }
                              | loop -> loop)
                      SymcomStates = computeAllSymcomStates own twin.ArrayTypes groups twin.SDimsPerArray
                      TriangularLevels = computeTriangularLevels twin.ArrayTypes own groups twin.SDimsPerArray
                      SpeedupFactor = computePartialProductSpeedup twin.ArrayTypes own groups twin.SDimsPerArray
                      OutputType = denseType }
         | _ -> None)
    | _ -> None

/// A private twin as the lowered program holds it: the node `selectModule`
/// made, or the same two nodes after Lowering lifted the packed application
/// into its own `let` (`let t = <packed> in decompact(t, 0)`). Answers the
/// twin's application and the conversion node (whose type is the layout).
[<return: Struct>]
let (|PrivateTwin|_|) (e: IRExpr) : struct (ApplyInfo * IRExpr) voption =
    let certified (info: ApplyInfo) =
        match info.Identities with
        | [ _; AIDRelated (_, AIDMirror _) ] -> true
        | _ -> false
    match e with
    | IRDecompact (IRCompute (IRApplyCombinator twin), 0) when certified twin -> ValueSome (struct (twin, e))
    | IRLet (tid, IRCompute (IRApplyCombinator twin), (IRDecompact (IRVar (rid, _), 0) as conversion))
        when rid = tid && certified twin -> ValueSome (struct (twin, conversion))
    | _ -> ValueNone

/// The program as the INTERPRETER evaluates it: every private twin that is
/// still intact (PrivateTwin) is the dense application again, every pair
/// evaluated. A twin another pass has rewritten further is left as that pass
/// left it (its value is the same; only the independence of this one
/// comparison is lost).
let denseForInterpreter (program: IRProgram) : IRProgram =
    let isTwin (e: IRExpr) =
        match e with
        | PrivateTwin _ -> true
        | _ -> false
    let anywhere =
        program.Modules |> List.exists (fun m ->
            (m.Bindings |> List.exists (fun b -> existsIRExpr isTwin b.Value))
            || (m.Functions |> List.exists (fun f -> existsIRExpr isTwin f.Body)))
    if not anywhere then program else
    let callables =
        let d = System.Collections.Generic.Dictionary<IRId, IRCallable>()
        for m in program.Modules do
            for f in m.Functions do d[f.Id] <- f
        d
    let callableOf (id: IRId) = match callables.TryGetValue id with | true, c -> Some c | _ -> None
    let restore (e: IRExpr) : IRExpr =
        e |> rewriteTopDown (fun node ->
            match node with
            | PrivateTwin (twin, conversion) ->
                (match denseOf callableOf twin (typeOf conversion) with
                 | Some dense -> ValueSome (IRCompute (IRApplyCombinator dense))
                 | None -> ValueNone)
            | _ -> ValueNone)
    { program with
        Modules =
            program.Modules |> List.map (fun m ->
                { m with
                    Bindings = m.Bindings |> List.map (fun b -> { b with Value = restore b.Value })
                    Functions = m.Functions |> List.map (fun f -> { f with Body = restore f.Body }) }) }
