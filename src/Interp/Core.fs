// Blade tree-walking interpreter: scalar-subset IR evaluator (Milestone M0).
//
// The differential twin of CodeGen: walks the typed Blade IR and produces the
// same runtime values the emitted C++ computes, so a later printer can make
// the interpreter's output byte-match the compiled binaries. M0 covers the
// scalar core (literals, arithmetic/comparison/logic, complex scalars,
// let/sequence/assign/for-range/if/match with all pattern forms, tuples,
// structs, variant construction+dispatch, function calls, closures with
// captures, recursion, and runtime constraint guards). Array/loop-object/
// reduction/deferred nodes are M2+ and raise InterpUnsupported carrying the
// offending IR case name.
//
// Every semantic decision here was pinned against how CodeGen emits the same
// node, so the interpreter cannot silently drift:
//   * scalar/complex arithmetic delegates wholesale to Numerics (never
//     reimplemented) -- bit-exact promotion/wraparound/complex rules live there;
//   * `&&`/`||` short-circuit (CodeGen.fs:782); IRIf evaluates only the taken
//     branch (ternary, CodeGen.fs:1202);
//   * IRMatch is first-match with guard fall-through, each case in a fresh
//     scope so a partial-then-failed bind doesn't leak (chained
//     `cond ? body : rest`, CodeGen.fs:1749+);
//   * IRForRange evaluates both bounds once, then runs a single reused int64
//     counter lo to hi-1 (EmitCpp.forLoopFrom:26);
//   * IRConstraintCheck panics with the exact code/message/span the C++
//     blade_rt::panic call carries (CodeGen.fs:7166, cpp/blade_runtime.hpp:29).
//
// Compiled inside Blade.fsproj after Interp/RandMirror.fs. Depends on Value.fs
// (value universe + env/limits/panic scaffolding) and Numerics.fs (scalar
// arithmetic). Consumes the concrete IR (Blade.IR): IRExpr (IR.fs:46),
// IRCallable (IR.fs:239), IRPattern (IR.fs:361), IRModule (IR.fs:1755).
module Blade.Interp.Core

open System.Collections.Generic
open Blade.Types
open Blade.IR
open Blade.IRLoopStructure
open Blade.IRStorage
open Blade.IRLift
open Blade.IRMono
open Blade.IRPrint
open Blade.IRValidate
open Blade.Interp.Value

module N = Blade.Interp.Numerics

// Interpreter state.

/// Raised for any node/feature deferred past M0 (arrays, loop objects,
/// reductions, deferred computations, ...). Carries the IR case name so the
/// caller can report precisely which construct is not yet interpreted.
exception InterpUnsupported of feature: string

/// Control-flow signal for IRBreakIf (the rec-array `while` guard): thrown by
/// the break-if arm, caught ONLY by the enclosing IRForRange arm, which stops
/// iterating -- the twin of the C++ `break` genForRangeBinding emits. Escaping
/// a loop entirely (an IRBreakIf outside any for-range) is a compiler bug and
/// surfaces as an unhandled exception rather than being silently swallowed.
exception InterpBreak

/// Runtime bridge from the scalar Core evaluator down to the M2 loop/array
/// layer (Interp/Loops.fs). Core must stay free of a *compile-time* dependency
/// on Loops, because Loops calls back into Core.evalExpr for kernel bodies --
/// a cycle the fsproj file order forbids -- so Run.fs installs these two
/// closures at startup and Core reaches them via `InterpState.Hooks`. With
/// `Hooks = None` every routed node raises InterpUnsupported (M0 parity).
/// The shapes are the M2 contract: Interp/Loops.fs's `evalArrayNode`/`force`
/// must match these signatures.
type InterpHooks = {
    /// Evaluate any node Core classifies as loop/array *machinery*: IRCompute
    /// (the force), the reduce family, IRContains -- NOT IRArrayLit (it
    /// materializes eagerly via ArrayOps in evalExpr). The IRExpr is passed
    /// verbatim; Loops owns input forcing, buildLoopNestCodeGen, output
    /// allocation, and the fill/fold.
    EvalArrayNode: InterpState -> Env -> IRExpr -> Value
    /// Force a VDeferred / VLoopObj to a concrete Value, mirroring
    /// genComputeBinding.resolveComputation + dispatch, including the (4)
    /// double-consumer memoization. Called whenever Core needs a concrete
    /// value out of a suspended computation (e.g. a deferred array feeding
    /// IRIndex / IRExtent / IRRank).
    Force: InterpState -> Env -> Value -> Value
    /// `Force` for ONE CELL READ (an IRIndex whose result is a scalar): the
    /// value is read and dropped, never kept, so a private-memo slot may serve
    /// it in place (InterpState.MemoSlots); `Force` hands a slot out as a copy.
    ForceCell: InterpState -> Env -> Value -> Value
}

/// One interpreter run's mutable accounting plus the shared read-only tables.
/// Steps/Depth/Cells are the live budgets, Callables is the id->callable
/// table (built once by makeState, includes let-alias entries so
/// `let f = <lambda>` references resolve), and Err accumulates panic text
/// for the caller to flush to stderr. `Cells` is allocated but not
/// incremented in M0 (no arrays are materialized yet); it is here so the
/// array milestone can charge allocations without changing this record's shape.
and InterpState = {
    Limits: InterpLimits
    mutable Steps: int64
    mutable Depth: int
    mutable Cells: int64
    Callables: Dictionary<IRId, IRCallable>
    /// The declared fields of each struct of the program, from its own type table (the lookups of IR.fs
    /// answer only in the flow that lowered it, and a harness interprets in another).
    StructFields: Dictionary<string, (string * IRType) list>
    Err: System.Text.StringBuilder
    // Shadow call stack (M1): the differential twin of cpp/blade_runtime.hpp's
    // `thread_local Frame stack[64]` + `int depth`. CodeGen emits
    // `BLADE_FRAME("<blade-name>", nullptr, 0)` at every user function/lambda
    // body entry (CodeGen.fs:9342, 9392) -- file/line always nullptr/0, so a
    // frame prints only its name, pushed/popped in evalCall with the same
    // string CodeGen pushes (IRCallable.SourceName). `FrameNames`
    // holds the outermost 64 (header caps storage at `if (depth < 64) store`);
    // `FrameDepth` keeps counting past 64, so the panic-time `min(depth, 64)`
    // slice matches the header byte-for-byte.
    FrameNames: string[]
    mutable FrameDepth: int
    // Module-global scope (M1, capturing-function arc): the root env holding
    // the module's evaluated top-level bindings. Call frames chain to it as
    // their parent -- a function body may reference module-level bindings
    // directly (CodeGen emits such functions as main-local [&]-capturing
    // lambdas), and with globally-unique IRIds a root-parented lookup
    // resolves exactly the binding the C++ capture references. Set by Run.fs
    // after envNew, before any binding is evaluated.
    mutable Global: Env option
    /// Fresh-id source for synthetic callables minted while forcing (e.g.
    /// applyFunctorWrappers registers inline-wrapped kernels into the AsyncLocal
    /// AnalysisContext buildLoopNestCodeGen resolves). Seeded past the module's
    /// id space (mirroring CodeGen.genMainProgram) so a synthetic id can never
    /// hijack a real binding/param id. One builder / run.
    Builder: IRBuilder
    /// The installed loop/array backend (Interp/Loops.fs), or None for a pure
    /// scalar run. Set once by Run.fs immediately after makeState. When None,
    /// every loop/array-machinery node raises InterpUnsupported (M0 parity).
    mutable Hooks: InterpHooks option
    /// Assignable block-level array lets (IRModule.MutableArrayLets). A let
    /// whose id is here and whose initializer references an existing array
    /// deep-copies the store at bind time -- the differential twin of
    /// CodeGen's fresh-alloc + pool-copy path (genVarAliasBinding), so
    /// mutations through the binding never corrupt the source array.
    MutableArrayLets: Set<IRId>
    /// Reference-keyed index from a module-level binding's Value expression
    /// object to its binding id (forced-deferred print parity). A root-cell
    /// VDeferred always carries the binding's own Value node as its payload,
    /// so a reference hit in Loops.force means "the deferred payload of
    /// module binding <id> is being forced" -- the value-space twin of
    /// forceDeferredArrayInput's IRVar arm. Sub-expression VDeferreds miss
    /// the index and are ignored. Built once by makeState over the merged module.
    DeferredBindingIndex: Dictionary<IRExpr, IRId>
    /// Module-level deferred bindings actually FORCED during evaluation.
    /// Print consults this: a deferred binding that ended up materialized
    /// auto-prints (mirroring genPrintStatements' forcedDeferredIdsCell); one
    /// that stayed deferred prints nothing. Populated by Loops.force.
    ForcedDeferred: HashSet<IRId>
    /// How many CALLABLE BODIES are executing: every call (`evalCall`: a named
    /// function, a lambda, a block-local function, a read helper, a hoisted
    /// kernel part, at any depth) and every kernel body the traversals
    /// evaluate inline (Loops.evalKernelBody: map and fold kernels, join legs,
    /// composition and `<$>` stages, sort and group_by keys). A module-level
    /// deferred map forced while it is positive is evaluated PRIVATELY -- not
    /// memoized into its root cell, not registered in ForcedDeferred, so not
    /// printed -- because a callable body is a function body (gap G75,
    /// formalism 10.2; the owner's rule (c) and "Read privately", lead
    /// rulings L12, L14, L18, L22): a capture entry of a deferred map is only
    /// the marker "this body names it", never a force where the closure is
    /// formed or at a traversal's prelude.
    mutable FunctionCallDepth: int
    /// The PRIVATE operands of the fold being evaluated (gap G243;
    /// Loops.resolveFusedArraySource), by binding id: a later private operand
    /// whose map reads an EARLIER one reads its private value -- the C++ lane's
    /// `<fold>__in<id>` temporary -- so it is neither re-evaluated nor forced
    /// under its own name (it stays deferred and does not print). Saved and
    /// cleared per fold. Kernel CAPTURES are unaffected: a capture forces under
    /// its own name (G214, the user decision of 2026-11-13).
    mutable PrivateOperandVals: Map<IRId, BladeArray>
    /// The evaluation reading of an uncomputed array binding
    /// (BLADE_INTERP_READING, the borrow oracle's instrument). ReadingToday
    /// leaves every schedule below as it is.
    Reading: DeferReading
    /// Reading B's clock: how many writes the run has executed. A value
    /// evaluated at write count n reads the inputs every later evaluation at
    /// the same count would read. THE CLASS of interpreter paths that change
    /// existing storage or rebind a name, and where each is counted:
    ///   * IRAssign (evalAssign: a name rebound, a dense / compact / sparse
    ///     element, a struct field), which every surface write lowers to: an
    ///     element or whole write, `+=` (a parser desugar), a write through a
    ///     view, alias or `mut` parameter (the callee's own IRAssign), a let
    ///     rec buffer's rows (the rec desugar's assignments), the AD sweeps
    ///     (synthesized source, so their accumulations are IRAssign too);
    ///   * an IRForRange counter, rebound in place per trip.
    /// Not counted, because no suspension can observe them: every other
    /// writeCell in the interpreter fills storage it allocated for its own
    /// result (map outputs, folds' accumulators, sort / set-op / linear-algebra
    /// results are copies); a kernel's parameter cells are rebound per cell,
    /// but a parameter is a fresh binding of each invocation that the
    /// interpreter merely implements by reusing one cell, so a suspension
    /// formed in one invocation reading the value of that invocation is the
    /// language's reading; provider writes are not interpreted at all.
    mutable WriteEpoch: int64
    /// Reading B's reuse table: a suspension (by reference) -> the write count
    /// it was evaluated at and its value. Reused only at the same count, and
    /// only filled when the evaluation itself wrote nothing.
    ReadMemo: Dictionary<Value, struct (int64 * Value)>
    /// THE PRIVATE MEMO (rule `private-memo v1`, gate BLADE_PRIVATE_MEMO; lead
    /// rulings L13, L16, L18, L19; m_scratch EMISSION.md section 6): every
    /// member of an alias class the planner ADMITTED (`OptimizePrivateMemo`,
    /// read once when the state is built, in the flow that runs the program).
    /// Empty: no map is memoized (the gate is off, the planner declined every
    /// map, or the flow holds no plan or another program's) and every private use evaluates the map
    /// afresh, as a named function body always did. Each member keeps its OWN
    /// slot (an alias's private evaluation reads its root through the root's
    /// slot), so a slot only ever holds the value of the binding it is keyed
    /// by.
    MemoPlans: Set<IRId>
    /// A plan table this run IGNORED because it is not this program's (lead
    /// ruling L27; memoPlansOf): the first plan that does not belong, by its
    /// map. None: the table was this program's, or empty. The test harnesses
    /// assert it is None (Run.InterpResult.IgnoredPlanTable).
    IgnoredPlan: string option
    /// The slots: binding id -> (the write count it was filled at, its value). The
    /// interpreter has no threads, so the plan's three fill modes are one
    /// here: LAZY -- the first executed private forcing use fills the slot
    /// (a failing fill raises there, in that statement, and leaves no slot),
    /// a later one reads it. A slot is read only at the write count it was
    /// filled at, and filled only by an evaluation that itself wrote nothing
    /// (lead ruling L24): the interpreter is the REFERENCE lane and does not
    /// rest on the planner's legality proof (the borrow judgment, L19), which
    /// the compiled lanes do rely on -- were its reuse to rest on the same
    /// proof, `blade test interp` could never see a planner defect. With the
    /// guard a slot cannot differ from a fresh evaluation whatever the plan
    /// says; the planner's admission is a performance gate here, nothing more.
    /// Reading A only (BLADE_INTERP_READING=use keeps its own per-write-count
    /// reuse, ReadMemo). Held to the end of the run (L16).
    MemoSlots: Dictionary<IRId, struct (int64 * Value)>
    /// BLADE_NAN_POISON=trace: is every operation looked at, the last one that made a
    /// NaN out of operands that are none, in words, and how many did.
    NanTrace: bool
    mutable NanOrigin: string
    mutable NansMade: int64
}

/// The header's fixed frame-store size (cpp/blade_runtime.hpp: `Frame stack[64]`).
[<Literal>]
let FrameCap = 64

/// The private memo's admitted maps for THIS program: every alias-class member
/// of the plans in the current flow's table (`OptimizePrivateMemo.allPlans`),
/// and the table ignored, if one was. The table is ambient (an AsyncLocal), so
/// a flow that did not lower this program reads an empty or a FOREIGN table. A
/// foreign one is IGNORED (lead ruling L27): the memo is off for the run --
/// sound, the write-count guard holds whatever the table says -- and the state
/// records the first plan that does not belong (`InterpState.IgnoredPlan`), so
/// a test harness can assert that its transport carried the right table. Never
/// an error: ids and names are not program identity (a re-lowered notebook cell
/// reuses both), and a user's session must not reach an internal error. A plan
/// belongs when its map -- its id, under the name the plan gives it, declared at
/// the span the plan records (`MapSpan`, read against the declaration table this
/// program carries, `IRProgram.DeclSpans`, which Run installs before the state is
/// built), and every member of its alias class -- is a top-level binding of this
/// program. (A merged multi-module program names an imported binding
/// `Module.name`.)
let private memoPlansOf (modul: IRModule) : Set<IRId> * string option =
    let names = modul.Bindings |> List.map (fun b -> (b.Id, b.Name)) |> Map.ofList
    let thisProgramsMap (p: Blade.OptimizePlans.PrivateMemoPlan) =
        match Map.tryFind p.MapId names with
        | Some n when n = p.MapName || n.EndsWith ("." + p.MapName) ->
            let declared =
                let s = Blade.IR.declSpanOf n
                if s.StartLine > 0 then s else Blade.IR.declSpanOf p.MapName
            declared = p.MapSpan
            && p.AliasClass |> List.forall names.ContainsKey
        | _ -> false
    let plans = Blade.OptimizePrivateMemo.allPlans ()
    match plans |> List.tryFind (fun p -> not (thisProgramsMap p)) with
    | Some foreign ->
        (Set.empty, Some $"`{foreign.MapName}` (id {foreign.MapId}, declared at line {foreign.MapSpan.StartLine})")
    | None -> (plans |> List.collect _.AliasClass |> Set.ofList, None)

/// Build the interpreter state for a lowered module: the callables table
/// (reusing IRPrint.buildCallablesTableForModule so let-bound lambda aliases resolve
/// exactly as they do at codegen) plus zeroed budgets.
/// Under an explicit evaluation reading (the borrow oracle runs two readings
/// in one process, so it does not go through the knob); `makeState` below
/// reads the knob.
let makeStateWith (reading: DeferReading) (modul: IRModule) (limits: InterpLimits) : InterpState =
    let table = buildCallablesTableForModule modul
    let dict = Dictionary<IRId, IRCallable>()
    for kv in table do dict[kv.Key] <- kv.Value
    let builder = IRBuilder()
    // Keep synthetic-callable ids minted during forcing disjoint from the
    // module's own ids (same floor CodeGen uses -- see CodeGen.genMainProgram's
    // `builder.EnsureAtLeast(0x40000000)`).
    builder.EnsureAtLeast(max 0x40000000 (Blade.IRLift.highestId modul + 1))
    let (memoPlans, ignoredPlan) = memoPlansOf modul
    { Limits = limits
      Steps = 0L
      Depth = 0
      Cells = 0L
      Callables = dict
      StructFields =
        (let fields = Dictionary<string, (string * IRType) list>()
         for t in modul.Types do
             match t with
             | IRTDStruct (name, fs) -> fields[name] <- fs
             | _ -> ()
         fields)
      Err = System.Text.StringBuilder()
      FrameNames = Array.create FrameCap ""
      FrameDepth = 0
      Global = None
      Builder = builder
      Hooks = None
      MutableArrayLets = modul.MutableArrayLets
      DeferredBindingIndex =
        // Reference identity, deliberately: the SAME Value node stored into a
        // root VDeferred must hit; a structurally-equal node elsewhere must not.
        let d = Dictionary<IRExpr, IRId>(HashIdentity.Reference)
        for b in modul.Bindings do
            d[b.Value] <- b.Id
            // A let-chain binding that defers holds its FINAL value as the
            // payload (evalBinding's letChainDefers arm), the node
            // peelLetChain returns by reference -- index that one too.
            match b.Value with
            | IRLet _ -> d.TryAdd(snd (peelLetChain b.Value), b.Id) |> ignore
            | _ -> ()
        d
      ForcedDeferred = HashSet<IRId>()
      FunctionCallDepth = 0
      PrivateOperandVals = Map.empty
      Reading = reading
      WriteEpoch = 0L
      // keyed on the suspension OBJECT: every use of one binding reads the
      // same VDeferred out of its cell (Value's own equality is reference
      // equality too; the comparer says so here, where it matters)
      ReadMemo = Dictionary<Value, struct (int64 * Value)>(HashIdentity.Reference)
      // the plan answers for every member of an admitted alias class
      MemoPlans = memoPlans
      IgnoredPlan = ignoredPlan
      MemoSlots = Dictionary<IRId, struct (int64 * Value)>()
      NanTrace = (Blade.Knobs.nanPoisonMode () = Blade.Knobs.NanTrace)
      NanOrigin = ""
      NansMade = 0L }

/// `makeStateWith` under the reading BLADE_INTERP_READING selects now.
let makeState (modul: IRModule) (limits: InterpLimits) : InterpState =
    makeStateWith (deferReadingFromKnob ()) modul limits

// Shadow call stack push/pop + panic-time capture, mirroring blade_runtime.hpp.
// Push at Blade function-body entry, pop on normal exit. On a panic the frames
// are read (capturedFrames) BEFORE unwinding: evalCall does NOT pop in a
// finally, so an escaping InterpPanic leaves the live call chain intact --
// exactly as the C++ side, where blade_rt::panic reads the stack and exits
// without running the RAII Scope destructors.

/// Push a frame (`Scope` ctor: `if (depth < 64) stack[depth] = ...; ++depth`).
let private pushFrame (st: InterpState) (name: string) : unit =
    if st.FrameDepth < FrameCap then st.FrameNames[st.FrameDepth] <- name
    st.FrameDepth <- st.FrameDepth + 1

/// Pop a frame (`Scope` dtor: `--depth`).
let private popFrame (st: InterpState) : unit =
    st.FrameDepth <- st.FrameDepth - 1

/// The live shadow-stack frames at panic time, innermost first -- the order
/// blade_rt::panic walks them (`for (i = min(depth,64)-1; i >= 0; --i)`).
let capturedFrames (st: InterpState) : string list =
    let d = min st.FrameDepth FrameCap
    [ for i in (d - 1) .. -1 .. 0 -> st.FrameNames[i] ]

// Small value coercions (loop bounds, complex components, truthiness).
// Numerics owns the bit-critical arithmetic coercions (private asF64/asI64);
// these are the few extra projections the evaluator itself needs, following
// the same C++ rules (truncate-toward-zero, nonzero-is-true) but never
// touching arithmetic results.

let private toBoolV (v: Value) : bool =
    match v with
    | VBool b -> b
    | VInt n -> n <> 0L
    | VInt32 n -> n <> 0
    | VNat32 n -> n <> 0u
    | VNat64 n -> n <> 0UL
    | _ -> false

/// C++ `x != 0` over any scalar -- the choice `<|>` pick test (exprToCpp
/// binds the left operand to a temporary first, CodeGen.fs:1589). Distinct
/// from toBoolV, the bool-context projection (floats are never bool contexts,
/// but ARE compared against zero by choice).
let private valueNonZero (v: Value) : bool =
    match v with
    | VBool b -> b
    | VInt n -> n <> 0L
    | VInt32 n -> n <> 0
    | VNat32 n -> n <> 0u
    | VNat64 n -> n <> 0UL
    | VFloat f -> f <> 0.0
    | VFloat32 f -> f <> 0.0f
    | VComplex (r, i) -> r <> 0.0 || i <> 0.0
    | VComplex64 (r, i) -> r <> 0.0f || i <> 0.0f
    | _ -> false

/// Integer projection for loop bounds / counters -- C++ `(int64_t)x` truncates
/// toward zero on float sources.
let private toI64 (v: Value) : int64 =
    match v with
    | VInt n -> n
    | VInt32 n -> int64 n
    | VNat32 n -> int64 n
    | VNat64 n -> int64 n
    | VFloat f -> int64 f
    | VFloat32 f -> int64 (float f)
    | VBool b -> if b then 1L else 0L
    | VChar c -> int64 (int c)
    | _ -> 0L

/// Float projection for complex-literal components (checkExpr guarantees these
/// are float-typed, so this is a widening, not a lossy cast).
let private toF64 (v: Value) : float =
    match v with
    | VFloat f -> f
    | VFloat32 f -> float f
    | VInt n -> float n
    | VInt32 n -> float n
    | VNat32 n -> float n
    | VNat64 n -> float n
    | VChar c -> float (int c)
    | VBool b -> if b then 1.0 else 0.0
    | VComplex (r, _) -> r
    | VComplex64 (r, _) -> float r
    | _ -> nan

/// The IRExpr union case name (e.g. "IRZip"), for InterpUnsupported messages.
let private nodeName (e: IRExpr) : string =
    let case, _ =
        Microsoft.FSharp.Reflection.FSharpValue.GetUnionFields(e, typeof<IRExpr>)
    case.Name

// Tuple projection (flat vs. structural), mirroring CodeGen.fs:1219.
// IRTupleProj carries isFlat: structural (`std::get<i>`) indexes the immediate
// tuple; flat indexes leaves of the fully-flattened nested tuple. Leaf
// counting matches IR.flattenTupleLeaves exactly (only tuples recurse).

let rec private countLeaves (v: Value) : int =
    match v with
    | VTuple els -> els |> Array.sumBy countLeaves
    | _ -> 1

let private projectStruct (v: Value) (i: int) : Value =
    match v with
    | VTuple els when i >= 0 && i < els.Length -> els[i]
    | _ -> raise (InterpPanic ("BL8003", "tuple projection index out of range", None, 0))

let rec private projectFlat (v: Value) (flatIdx: int) : Value =
    match v with
    | VTuple els ->
        let mutable offset = 0
        let mutable result = None
        let mutable i = 0
        while result.IsNone && i < els.Length do
            let c = countLeaves (els[i])
            if flatIdx < offset + c then
                match els[i] with
                | VTuple _ -> result <- Some (projectFlat (els[i]) (flatIdx - offset))
                | leaf -> result <- Some leaf
            offset <- offset + c
            i <- i + 1
        match result with
        | Some r -> r
        | None -> raise (InterpPanic ("BL8003", "tuple projection index out of range", None, 0))
    | leaf -> leaf   // flat index into a leaf: the value is itself the sole leaf

/// The tuple with one projected member replaced (a new tuple: values are never
/// written in place). `update` gets the member, addressed as projectStruct /
/// projectFlat address it.
let rec private replaceProjected (isFlat: bool) (update: Value -> Value) (v: Value) (i: int) : Value =
    match v with
    | VTuple els when not isFlat && i >= 0 && i < els.Length ->
        VTuple (els |> Array.mapi (fun k e -> if k = i then update e else e))
    | VTuple els when isFlat && i >= 0 && i < countLeaves v ->
        let starts = els |> Array.scan (fun acc e -> acc + countLeaves e) 0
        VTuple (els |> Array.mapi (fun k e ->
            if i >= starts[k] && i < starts[k + 1] then replaceProjected true update e (i - starts[k]) else e))
    | VTuple _ -> raise (InterpPanic ("BL8003", "tuple projection index out of range", None, 0))
    | leaf -> update leaf

// Variant construction, mirroring Lowering.fs:164-176 / 654-655. A
// payload-less variant constructor (`North`) lowers to a bare IRParam whose
// type is the sum type (IRTNamed); a payload constructor (`Some x`) lowers to
// IRApp(IRParam("Some", _, FuncElem(_, IRTNamed _)), [x]). The runtime tag is
// `hash constructorName`, the same derivation IRPatVariant stores, so
// construction and dispatch agree (F# `hash` of a string is stable within a
// process). Qualified references (TExprQualified -> IRParam with a dotted
// name) also spell as IRParam, so a name containing '.' is never a constructor.

let private variantResultName (ty: IRType) : string option =
    match ty with
    | IRTNamed tn -> Some tn
    | FuncElem (_, IRTNamed tn) -> Some tn
    | _ -> None

// A constructor declared by a non-main module carries the dotted IDENTITY
// `A.Red` (D11, Types.TypeOrigins), so "no dot" is not the test: a registered
// constructor identity is one, any other dotted name a qualified value.
let private isCtorName (name: string) =
    not (name.Contains ".") || Blade.Types.TypeOrigins.isQualified name

// Pattern literal comparison (IRPatLit): value-level, IEEE/ordinal exact.

let private litMatches (lit: IRLit) (v: Value) : bool =
    match lit, v with
    | IRLitInt n, VInt m -> n = m
    | IRLitInt n, VInt32 m -> n = int64 m
    | IRLitInt n, VNat32 m -> n = int64 m
    | IRLitInt n, VNat64 m -> uint64 n = m
    | IRLitInt n, VChar c -> n = int64 (int c)
    | IRLitFloat f, VFloat g -> f = g
    | IRLitFloat f, VFloat32 g -> f = float g
    | IRLitFloat32 f, VFloat32 g -> f = g
    | IRLitFloat32 f, VFloat g -> float f = g
    | IRLitBool a, VBool b -> a = b
    | IRLitString a, VString b -> System.String.Equals(a, b, System.StringComparison.Ordinal)
    | IRLitUnit, VUnit -> true
    | _ -> false

// M2 defer/force plumbing (formalism 4): classification + backend routing.
// The interpreter keeps CodeGen's DeferredComputations map IMPLICIT in the
// value domain: a deferred binding's cell holds VDeferred(expr, env), a loop
// object's cell holds VLoopObj. `evalBinding` decides which, mirroring
// CodeGen.genBinding / computeDeferredIds exactly so the interpreter's cell
// contents stay in lock-step with Print.

/// True when an OPERAND expression is (or aliases) a deferred computation --
/// the value-space mirror of CodeGen.computeDeferredIds' inner
/// `isDeferred ids e` (a combinator/compose/parallel/... form, or an IRVar
/// whose bound cell already holds a VDeferred). By induction over
/// module-ordered bindings this coincides with `Set.contains id deferredIds`.
/// `inner` names the deferred lets of an enclosing let CHAIN that are not yet
/// bound in `env` (letChainDefers); it is empty for a plain binding.
let private isDeferredOperandIn (inner: Set<IRId>) (env: Env) (e: IRExpr) : bool =
    match e with
    | IRChoice _ when Blade.IRLift.isScalarChoice e -> false
    | IRApplyCombinator _ | IRComposeApply _ | IRParallel _ | IRFusion _
    | IRFunctorMap _ | IRChoice _ | IRFallback _ | IRComposeObj _ | IRComposeMeth _
    | IRBind _ | IRZip _ | IRSequence _ -> true
    | IRVar (id, _) when Set.contains id inner -> true
    | IRVar (id, _) ->
        match envTryFind env id with
        | Some cell -> cell.V.IsVDeferred
        | None -> false
    | _ -> false

/// Whether a top-level binding VALUE defers (its cell holds VDeferred) rather
/// than materializes -- an exact port of CodeGen.computeDeferredIds' per-binding
/// `shouldDefer` (CodeGen.fs:9865-9886), so a binding is VDeferred iff Print
/// would skip it. IRMethodFor/IRObjectFor are NOT deferred here (evalBinding
/// treats them as loop objects -- VLoopObj -- before consulting this).
let private isDeferredOperand (env: Env) (e: IRExpr) : bool =
    isDeferredOperandIn Set.empty env e

/// May evaluating the guard `guard(cond, body)` write storage (the shared write
/// analysis, following deferred names through the environment)? Its condition is
/// then read once, before the body (G762): the C++ lane's genComputeGuardBinding.
let internal guardMayWrite (env: Env) (cond: IRExpr) (body: IRExpr) : bool =
    let facts : Blade.Optimize.WriteFacts =
        { Resolve = resolveCallable
          OuterLet = (fun id ->
              match envTryFind env id with
              | Some { V = VDeferred (e, _) } -> Some e
              | _ -> None)
          CopiedLet = (fun _ -> false)
          UnknownIsWrite = true
          KeepsNothing = (fun _ -> false)
          MovesInto = (fun _ -> None)
          Callbacks = (fun _ -> None) }
    Blade.Optimize.exprMayWriteWith facts cond || Blade.Optimize.exprMayWriteWith facts body

let private shouldDeferBindingIn (inner: Set<IRId>) (env: Env) (ty: IRType) (value: IRExpr) : bool =
    let isDeferredOperand (env: Env) (e: IRExpr) = isDeferredOperandIn inner env e
    // Mirror computeDeferredIds' resultIsArray rule: an array-typed combinator is a
    // deferred computation whatever its operands (materializes only at |> compute);
    // scalar `<|>` / guard stay eager ternaries.
    let resultIsArray = match stripUnits ty with ArrayElem _ -> true | _ -> false
    match value with
    | IRApplyCombinator _ | IRComposeApply _ | IRParallel _ | IRFusion _ -> true
    | IRZip _ -> true
    | IRComposeObj _ -> true
    // f >> g is a function VALUE (applied via applyValue, never forced through
    // the Loops backend) -- defer so the eager branch doesn't force it. The
    // binding is function-typed, so Print skips it on both sides regardless.
    | IRCompose _ -> true
    | IRBind (comp, _) -> resultIsArray || isDeferredOperand env comp
    | IRComposeMeth (left, right) -> resultIsArray || isDeferredOperand env left || isDeferredOperand env right
    | IRFunctorMap (_, inner) -> resultIsArray || isDeferredOperand env inner
    | IRChoice (left, right) -> resultIsArray || isDeferredOperand env left || isDeferredOperand env right
    // <|:> always defers at binding level (CodeGen.genFallbackBinding /
    // computeDeferredIds agree) -- its operands are arrays, never scalars.
    | IRFallback _ -> true
    | IRGuard (_, body) ->
        // WALKER: spine -- follows a nested `guard` chain to its leaf body; default isDeferredOperand(leaf) = "the leaf's own deferral", safe because shouldDeferBindingIn then mirrors CodeGen computeDeferredIds' guard arm
        let rec leafIsDeferred e =
            match e with
            | IRGuard (_, inner) -> leafIsDeferred inner
            | _ -> isDeferredOperand env e
        resultIsArray || leafIsDeferred body
    | IRSequence elems -> resultIsArray || (elems |> List.exists (isDeferredOperand env))
    | IRTuple elems ->
        elems |> List.forall (Blade.IRLift.isDeferredTupleMember (fun id -> isDeferredOperand env (IRVar (id, IRTUnit))))
    | IRTupleProj ((IRVar _ as parent), _, _) -> isDeferredOperand env parent
    | IRVar _ -> isDeferredOperand env value
    | _ -> false

let private shouldDeferBinding (env: Env) (ty: IRType) (value: IRExpr) : bool =
    shouldDeferBindingIn Set.empty env ty value

/// A let CHAIN binding value (IRLift hoists an inline operand of a deferred
/// binding into lets: `method_for(T(0)) <@> k` binds the row first) defers
/// exactly when its FINAL value does, counting the chain's own deferred lets
/// -- the twin of CodeGen.computeDeferredIds' IRLet arm, which mirrors
/// genLetChainBinding (inner lets as temporaries, then the final value under
/// the binding's name).
let private letChainDefers (env: Env) (ty: IRType) (value: IRExpr) : bool =
    match value with
    | IRLet _ ->
        let (lets, finalExpr) = peelLetChain value
        let inner =
            lets |> List.fold (fun acc (id, lty, v) ->
                if shouldDeferBindingIn acc env lty v then Set.add id acc else acc) Set.empty
        shouldDeferBindingIn inner env ty finalExpr
    | _ -> false

/// Route a node Core classifies as loop/array *machinery* (the force, reductions,
/// nest-consuming reads) to the installed Loops backend. With no backend it is an
/// unimplemented feature -- the same InterpUnsupported skip M0 produced.
let private evalArrayNode (st: InterpState) (env: Env) (expr: IRExpr) : Value =
    match st.Hooks with
    | Some h -> h.EvalArrayNode st env expr
    | None -> raise (InterpUnsupported (nodeName expr))

/// Force a value to concrete form when it is a suspended computation / loop
/// object (delegating to the Loops backend); a concrete value passes through.
/// Used wherever an array-op arm needs a real array out of a deferred input.
let private forceValue (st: InterpState) (env: Env) (v: Value) : Value =
    match v with
    | VDeferred _ | VLoopObj _ ->
        match st.Hooks with
        | Some h -> h.Force st env v
        | None -> raise (InterpUnsupported "force (no loop/array backend installed)")
    | _ -> v

/// An EnumIdx admissible value -> the interpreter Value used to compare against a
/// key array's element (Case-2 EnumIdx reverse lookup).
let private enumValueToValue (ev: EnumValue) : Value =
    match ev with
    | EVInt n -> VInt n
    | EVString s -> VString s

/// The IRTGroupKeys type of a function-body `let gk = group_keys(...)`, read
/// back off the body's typed references to the grouping. The value twin of
/// CodeGen.groupKeysTypeInScope, and load-bearing for the same reason: that
/// type picks the bucketing regime, and the regimes answer different questions
/// (dynamic discovery buckets in first-occurrence order over the observed keys;
/// positional bucketing uses the declared Idx<N>, empty groups included). Both
/// lanes must read it from the same place or the diff gate is comparing two
/// different groupings. `None` -> dynamic, matching the C++ fallback.
let private groupKeysTypeInScope (id: IRId) (scope: IRExpr) : IRType option =
    let rec scan (e: IRExpr) : IRType option =
        match e with
        | IRVar (vid, (IRTGroupKeys _ as ty)) when vid = id -> Some ty
        | ExprShape (children, _) -> children |> List.tryPick scan
    scan scope

/// A scalar the IR types Float32, carried at Float32 width. Array stores are
/// double-backed (ArrayOps.storeOfElemType), so a Float32 element or a fold
/// over one can reach an operator as a VFloat; the arithmetic contract's
/// Float32 rules (libm intrinsics and `^` evaluated in double and rounded
/// once to float -- docs/formalism.md section 2.4) key on the value's width,
/// so the operands of those operators are narrowed to what the IR says the
/// compiled lane holds: a `float`.
let private asDeclaredWidth (e: IRExpr) (v: Value) : Value =
    match v with
    | VFloat f ->
        (match typeOf e with
         | IRTScalar ETFloat32 -> VFloat32 (float32 f)
         | IRTUnitAnnotated (IRTScalar ETFloat32, _) -> VFloat32 (float32 f)
         | _ -> v)
    // A Complex64 node computed through the Complex128 path (a complex
    // intrinsic: the double function, each part rounded once).
    | VComplex (r, i) ->
        (match stripUnits (typeOf e) with
         | IRTScalar ETComplex64 -> VComplex64 (float32 r, float32 i)
         | _ -> v)
    | _ -> v

/// A scalar value converted to the WIDTH a declared type names, as C++
/// converts at a typed declaration, a parameter or a return (`int32_t mx =
/// 2147483647L`, a Float64 passed to a `float`): Int64 -> Int32 wraps, a
/// double -> float rounds once, a Complex128 -> Complex64 rounds each part;
/// the widenings are exact. Anything that is not a numeric scalar of another
/// width passes through.
let coerceScalarTo (ty: IRType) (v: Value) : Value =
    let rec elemOf (t: IRType) =
        match t with
        | IRTScalar et -> Some et
        | Tagged inner -> elemOf inner
        | _ -> None
    match elemOf ty, v with
    | Some ETInt32, VInt n -> VInt32 (int32 n)
    | Some ETNat32, VInt n -> VNat32 (uint32 n)
    | Some ETNat32, VInt32 n -> VNat32 (uint32 n)
    | Some ETNat64, VInt n -> VNat64 (uint64 n)
    | Some ETNat64, VInt32 n -> VNat64 (uint64 (int64 n))
    | Some ETInt64, VInt32 n -> VInt (int64 n)
    | Some ETFloat32, VFloat f -> VFloat32 (float32 f)
    | Some ETFloat64, VFloat32 f -> VFloat (float f)
    | Some ETComplex64, VComplex (r, i) -> VComplex64 (float32 r, float32 i)
    | Some ETComplex128, VComplex64 (r, i) -> VComplex (float r, float i)
    | _ -> v

/// THE EXTENT OF A DEFERRED ARRAY WITHOUT EVALUATING IT (gap G218, the user
/// decision of 2026-11-13; formalism 10.2: a deferred value is evaluated where
/// its CELLS are read). `v` is the operand's unforced value: a VDeferred whose
/// type carries a static extent at `dim` answers it (the compiled lanes'
/// renderExtentExpr literal); anything else -- a stored array, a runtime
/// extent (gap G234) -- answers None and the caller forces as before.
let deferredStaticExtent (v: Value) (arrExpr: IRExpr) (dim: int) : int64 option =
    match v with
    | VDeferred _ ->
        (match stripUnits (typeOf arrExpr) with
         | ArrayElem at when dim >= 0 && dim < at.IndexTypes.Length -> Blade.IRPrint.tryEvalIntIR (at.IndexTypes[dim].Extent)
         | _ -> None)
    | _ -> None

// The evaluator.

/// BLADE_NAN_POISON=trace: note a NaN that `args` did not bring (blade_rt::nan_traced).
let private noteNan (st: InterpState) (result: Value) (args: Value list) (text: string list -> string) (loc: SrcLoc) : unit =
    if N.isNanValue result && not (args |> List.exists N.isNanValue) then
        // (an infinity as C++ and Blade print it, not .NET's "Infinity")
        let num (x: float) =
            if System.Double.IsInfinity x then (if x > 0.0 then "inf" else "-inf")
            else
                let s = sprintf "%g" x
                if s.IndexOfAny [| '.'; 'e'; 'i'; 'n'; 'f' |] >= 0 then s else s + ".0"
        let shown (v: Value) = match v with VComplex _ | VComplex64 _ -> (let re, im = N.asComplex v in $"({num re}, {num im})") | v -> num (toF64 v)
        st.NansMade <- st.NansMade + 1L
        let at = match loc.Span.File with Some f when loc.Span.StartLine > 0 -> $" at {f}:{loc.Span.StartLine}" | _ -> ""
        st.NanOrigin <- text (args |> List.map shown) + at

/// What a guard over a String, a tuple or a struct is where its condition is false (IR.guardZeroWith).
let internal guardZero (st: InterpState) (ty: IRType) : IRExpr option =
    guardZeroWith (fun name -> match st.StructFields.TryGetValue name with | true, fields -> Some fields | _ -> None) ty

/// Evaluate an IR expression to a runtime value. One step charged per entry;
/// exceeding the step budget raises a loud panic (there is no matching C++
/// output -- a runaway is a diagnostic, not a value).
// WALKER: evaluator -- interprets every IR node; default raises InterpUnsupported(nodeName) = "not interpreted", safe because test interp / REPL then skip (M0 parity) or fall back to the compiled lane
let rec evalExpr (st: InterpState) (env: Env) (expr: IRExpr) : Value =
    // TAILCALLS-OFF: grows with the depth of nested expressions and of the program's own recursion; the stack
    // guard answers with the run-time panic BL8017 (the PROGRAM ran out of stack), never a dead process.
    if not (Blade.StackGuard.sufficient ()) then raise (InterpPanic ("BL8017", Blade.StackGuard.programOverflowMessage, None, 0))
    st.Steps <- st.Steps + 1L
    if st.Steps > st.Limits.MaxSteps then
        raise (InterpPanic ("BL8005", StepBudgetMessage, None, 0))
    match expr with
    | IRLit lit ->
        match lit with
        | IRLitInt n -> VInt n            // Blade's default integer is Int64; narrower
        | IRLitFloat f -> VFloat f        // int contexts coerce through arithmetic, not here
        | IRLitFloat32 f -> VFloat32 f    // width reconciled at lowering (lowerLiteralValued)
        | IRLitBool b -> VBool b
        | IRLitString s -> VString s
        | IRLitUnit -> VUnit

    | IRVar (id, _) ->
        // Locals (let / param / loop var / capture) win; otherwise the id names
        // a callable (top-level function or lifted lambda) -- reify it as a
        // closure, capturing the current frame's cells for its free vars.
        match envTryFind env id with
        | Some cell -> cell.V
        | None ->
            match st.Callables.TryGetValue id with
            | true, callable -> makeClosure env callable
            | _ -> raise (InterpPanic ("BL8004", $"unbound variable (id {id})", None, 0))

    | IRParam (name, _, ty) ->
        // Bare IRParam in value position: a nullary variant constructor. (Real
        // function parameters are referenced as IRVar of their VarId, never as
        // this expression form.)
        match variantResultName ty with
        | Some tn when isCtorName name -> VVariant (tn, hash name, None)
        | _ -> raise (InterpUnsupported $"IRParam '{name}' (qualified or partially-applied reference)")

    | IRComplex (re, im) ->
        let rv = asDeclaredWidth re (evalExpr st env re)
        let iv = asDeclaredWidth im (evalExpr st env im)
        // Float32 parts build a Complex64 (std::complex<float>), as typeOf says.
        (match typeOf expr with
         | IRTScalar ETComplex64 ->
             let f (v: Value) = match v with VFloat32 x -> x | v -> float32 (toF64 v)
             VComplex64 (f rv, f iv)
         | _ -> VComplex (toF64 rv, toF64 iv))

    // fma(a, b, c): ONE rounding. Math.FusedMultiplyAdd is the hardware fma
    // where the CPU has it and a correctly-rounded software fma otherwise,
    // which is exactly the contract of the std::fma the compiled lane calls
    // -- so this node is bit-identical across lanes under ANY BLADE_FP_CONTRACT
    // (the one arithmetic node for which that is true by construction).
    | IRFma (a, b, c) ->
        let av = evalExpr st env a
        let bv = evalExpr st env b
        let cv = evalExpr st env c
        (match typeOf expr with
        // Three Float32 operands: fmaf, ONE rounding of the exact a*b+c to
        // float (std::fma(float, float, float), llvm.fma.f32). Never the
        // double fma rounded again -- the exact product-sum needs more than
        // 53 bits, so that would double-round.
        | IRTScalar ETFloat32 ->
            let f (v: Value) = match v with VFloat32 x -> x | v -> float32 (toF64 v)
            VFloat32 (System.MathF.FusedMultiplyAdd (f av, f bv, f cv))
        | _ -> VFloat (System.Math.FusedMultiplyAdd (toF64 av, toF64 bv, toF64 cv)))

    // ONE ADDRESSED SAMPLE (D13): the fill's own transform at one address --
    // RandMirror's `_at` draw of a single sample at index `i`, which is the
    // compiled lane's `blade_rand::<kind>_one` (rand_runtime.hpp: the fill at
    // n = 1). Operands cast as codegen casts them.
    | IRRandAt (kind, args, weights) ->
        let vals = args |> List.map (evalExpr st env)
        match vals with
        | key :: stream :: index :: pars ->
            let key, stream, index = toI64 key, toI64 stream, toI64 index
            match weights with
            | Some (wExpr, k) ->
                let w =
                    match evalExpr st env wExpr with
                    | VArray ba ->
                        (match ba.Data with
                         | SFloat data when data.Length = k -> data
                         | _ -> raise (InterpUnsupported "rand.categorical_at weights are not a dense Float64 pool of the pinned extent"))
                    | _ -> raise (InterpUnsupported "rand.categorical_at weights did not evaluate to an array")
                VInt ((RandMirror.drawsCategoricalAt kind key stream index w 1)[0])
            | None ->
                // A Float32 sample (the _f32 kind): the Float64 sample of the same address, converted (RandMirror.f32Of).
                let (baseKind, is32) = Blade.Rand.Elaborate.splitWidth kind
                let d =
                    match (if pars.IsEmpty then RandMirror.drawAtOneUnchecked baseKind key stream index else None) with
                    | Some v -> v
                    | None -> (RandMirror.drawsAt baseKind key stream index (pars |> List.map toF64) 1)[0]
                if is32 then VFloat32 (RandMirror.f32Of baseKind d) else VFloat d
        | _ -> raise (InterpUnsupported "malformed IRRandAt")

    // `&&` / `||` short-circuit exactly like the emitted C++ (CodeGen.fs:782):
    // the right operand is not evaluated when the left decides the result.
    | IRBinOp (_, IRAnd, l, r, _) ->
        if toBoolV (evalExpr st env l) then VBool (toBoolV (evalExpr st env r))
        else VBool false
    | IRBinOp (_, IROr, l, r, _) ->
        if toBoolV (evalExpr st env l) then VBool true
        else VBool (toBoolV (evalExpr st env r))
    | IRBinOp (_, op, l, r, loc) ->
        // Left-to-right operand evaluation, then Numerics' bit-exact dispatch
        // (promotion / wraparound / complex coercion / string concat). Array
        // operands never reach here: Lowering's lowerArrayBinOpsModule rewrites
        // every array-typed binop into a method_for co-iteration combinator,
        // so this arm only ever sees scalars.
        // Operands are taken at the width the IR declares (a Float32 read
        // that reached here double-backed is narrowed), and a bare integer
        // LITERAL beside an Int32 operand adapts to Int32 (formalism 2.4:
        // "`i32 + 1` is Int32" -- IR.typeOf's literal rule; the C++ lane
        // renders it as an int, the LLVM lane as an i32), so the operation
        // wraps at 32 bits and compares at 32 bits.
        let lv = asDeclaredWidth l (evalExpr st env l)
        let rv = asDeclaredWidth r (evalExpr st env r)
        let lv, rv =
            match l, lv, r, rv with
            | IRLit (IRLitInt n), VInt _, _, VInt32 _ when Blade.IR.fitsInt32 n -> VInt32 (int32 n), rv
            | _, VInt32 _, IRLit (IRLitInt n), VInt _ when Blade.IR.fitsInt32 n -> lv, VInt32 (int32 n)
            | IRLit (IRLitInt n), VInt _, _, VNat32 _ when Blade.IR.fitsNat32 n -> VNat32 (uint32 n), rv
            | _, VNat32 _, IRLit (IRLitInt n), VInt _ when Blade.IR.fitsNat32 n -> lv, VNat32 (uint32 n)
            | _ -> lv, rv
        let res = N.evalBinOpAt loc op lv rv
        if st.NanTrace then
            noteNan st res [ lv; rv ] (fun shown ->
                match op with
                | IRMath2 name -> $"{mathBaseName name}({shown[0]}, {shown[1]})"
                | _ -> $"""{shown[0]} {(operatorFunctionName op).Trim('(', ')')} {shown[1]}""") loc
        (match op with
         | IRMath2 _ -> asDeclaredWidth expr res
         | _ -> res)

    | IRUnaryOp ((IRMath name) as op, e) ->
        let v = asDeclaredWidth e (evalExpr st env e)
        let res = asDeclaredWidth expr (N.evalUnaryOp op v)
        if st.NanTrace then noteNan st res [ v ] (fun shown -> $"{mathBaseName name}({shown[0]})") SrcLoc.Nowhere
        res
    // (the origin is read behind the operand, which may make the program's first NaN)
    | NanTested (test, e) when st.NanTrace ->
        let v = evalExpr st env e
        (try N.evalUnaryOp test v
         with InterpPanic ("BL8018", msg, file, line) when st.NanOrigin <> "" -> raise (InterpPanic ("BL8018", $"{msg} (made by {st.NanOrigin})", file, line)))
    // does an array hold a NaN (NanPoison.scanned): the internal isnan of its cells
    | IRUnaryOp (IRIsNan, e) when (match stripUnits (typeOf e) with ArrayElem _ -> true | _ -> false) ->
        let rec holds (store: Store) =
            match store with
            | SFloat a -> a |> Array.exists System.Double.IsNaN
            | SFloat32 a -> a |> Array.exists System.Single.IsNaN
            | SComplex a -> a |> Array.exists (fun struct (r, i) -> System.Double.IsNaN r || System.Double.IsNaN i)
            | SComplex64 a -> a |> Array.exists (fun struct (r, i) -> System.Single.IsNaN r || System.Single.IsNaN i)
            | SObj a -> a |> Array.exists N.isNanValue
            | SNested rows | SRagged (rows, _, _) -> rows |> Array.exists holds
            | SInt _ | SInt32 _ | SNat32 _ | SNat64 _ | SBool _ -> false
        (match forceValue st env (evalExpr st env e) with
         | VArray a -> VBool (holds a.Data)
         | VCompound c -> VBool (holds c.Data)
         | VSparse s -> VBool (holds s.Data)
         | _ -> raise (InterpUnsupported "a NaN scan of a value that is no array"))
    | IRUnaryOp (op, e) ->
        N.evalUnaryOp op (evalExpr st env e)

    | IRBeginPoolScope _ | IRReleasePools _ -> VUnit
    | IRLet (id, value, body) ->
        // SSA ids are globally unique, so binding into the current frame (rather
        // than a child scope) is safe and matches the flat env model.
        let v =
            match value with
            // `let gk = group_keys(k)` inside a function body: intercepted here
            // for the same reason evalBinding intercepts the module-level form
            // -- the bucketing regime lives in the IRTGroupKeys type, not in the
            // node -- with the type recovered from this let's SCOPE rather than
            // from a binding record it does not have.
            | IRGroupKeys keys ->
                let ty = groupKeysTypeInScope id body |> Option.defaultValue IRTUnit
                buildGroupKeysValue st env keys ty
            | IRSegments (offsets, _) -> segmentsValue offsets
            | IRSegmentsGrid bounds -> segmentsGridValue bounds
            // reading A (BLADE_INTERP_READING=binding): an uncomputed array
            // value is evaluated where it is bound
            | _ when st.Reading = ReadingAtBinding -> forceAtBinding st (evalExpr st env value)
            | _ -> evalExpr st env value
        // Copy semantics for assignable array lets initialized from an
        // existing array (`let mut a = Z` -- st.MutableArrayLets): deep-copy
        // the store so mutations through `a` never corrupt `Z`, mirroring
        // CodeGen's fresh-alloc + pool-copy (genVarAliasBinding). Only an
        // IRVar initializer aliases; EVERY storage class copies its cells --
        // dense, compact, ragged, dependent-index and grouped stores too
        // (formalism 2.7; design-finding note 2).
        let v =
            match value, v with
            | IRVar _, VCompound cv when Set.contains id st.MutableArrayLets ->
                VCompound { cv with Data = copyStore cv.Data }
            // A keyed array: its own cells, the immutable key table shared.
            | IRVar _, VSparse sv when Set.contains id st.MutableArrayLets ->
                VSparse { sv with Data = copyStore sv.Data }
            | IRVar _, VArray ba when Set.contains id st.MutableArrayLets ->
                VArray (copyBladeArray ba)
            // A block / function-body assignable alias of a DEFERRED array is
            // a forcing use of its source, the copy made here (CodeGen's
            // genVarAliasBinding: only a MODULE-LEVEL alias is the same
            // deferred value, formalism 10.2). A source that is a module
            // binding is registered as forced exactly when the C++ lane's
            // force registers it: at module level (not inside a function).
            | IRVar (_, vty), VDeferred _ when Set.contains id st.MutableArrayLets
                                               && (match stripUnits vty with ArrayElem _ -> true | _ -> false) ->
                (match forceValue st env v with
                 | VArray ba -> VArray (copyBladeArray ba)
                 | VCompound cv -> VCompound { cv with Data = copyStore cv.Data }
                 | VSparse sv -> VSparse { sv with Data = copyStore sv.Data }
                 | fv -> fv)
            | _ -> v
        envBind env id v |> ignore
        evalExpr st env body

    | IRIf (cond, thenBr, elseBr) ->
        if toBoolV (evalExpr st env cond) then evalExpr st env thenBr
        else evalExpr st env elseBr

    | IRMatch (scrutinee, cases) ->
        let sv = evalExpr st env scrutinee
        evalMatch st env sv cases

    // A tuple ALL of whose members are deferred computations is itself a
    // deferred tuple (CodeGen's isWhollyDeferredTuple): its members stay
    // computations, forced only where a projection reads one. Any other tuple
    // is a VALUE (formalism 10.2, "Deferred members of a tuple value", gap
    // G61): each deferred array member is evaluated AT CONSTRUCTION, at its
    // own position, left to right with the other members, as `|> compute`
    // evaluates it (a copy; the binding it names is not registered or
    // memoized) -- and a member naming a deferred TUPLE has its members
    // evaluated the same way (G58).
    | IRTuple exprs ->
        // A deferred VALUE: a suspension, or -- for a tuple bound by a LOCAL
        // let (a block or body let evaluates `(g, g)` to a VTuple of
        // suspensions, where a module binding holds one VDeferred) -- a tuple
        // all of whose members are deferred values, recursively. The twin of
        // IRLift.isWhollyDeferredTupleOf's deferred NAME (Codex third look of
        // W4-1, finding 1: `{ let p = (g, g); let q = (p, p); 7 }` forced g
        // through q's value-tuple arm, which the base never did).
        let rec isDeferredValue (v: Value) =
            match v with
            | VDeferred _ -> true
            | VTuple vs -> vs.Length > 0 && vs |> Array.forall isDeferredValue
            | _ -> false
        let isDeferredMember =
            Blade.IRLift.isDeferredTupleMember (fun id ->
                match envTryFind env id with
                | Some cell -> isDeferredValue cell.V
                | None -> false)
        if exprs |> List.forall isDeferredMember then
            VTuple (exprs |> List.map (evalExpr st env) |> Array.ofList)
        else
            VTuple (exprs |> List.map (fun e -> forceTupleMember st (evalExpr st env e)) |> Array.ofList)

    | IRTupleProj (e, i, isFlat) ->
        let v = evalExpr st env e
        match v with
        // A projection of a wholly DEFERRED tuple (a module `let pair =
        // (delayed, delayed)` read inside a function body: G190 (d), round 4
        // wave 8) reads ONE member -- that member's own value, still deferred
        // where it is -- as the compiled lanes resolve it; it used to project
        // the suspension itself (BL8003 "tuple projection index out of range").
        | VDeferred (IRTuple es, denv) when not isFlat && i >= 0 && i < es.Length ->
            evalExpr st denv (es[i])
        | VDeferred _ ->
            let v' = forceValue st env v
            if isFlat then projectFlat v' i else projectStruct v' i
        | _ -> if isFlat then projectFlat v i else projectStruct v i

    | IRTupleCons (head, tail) ->
        let h = evalExpr st env head
        match evalExpr st env tail with
        | VTuple els -> VTuple (Array.append [| h |] els)
        | other -> VTuple [| h; other |]

    | IRTupleDecons tuple ->
        evalExpr st env tuple   // decons is a no-op; projection does the work

    | IRStructLit (typeName, fields) ->
        // (a field has the width its struct declares, as in C++: a folded static's `1` in a Nat field)
        let declared = match st.StructFields.TryGetValue typeName with | true, fields -> fields | _ -> []
        let atField (n: string) (v: Value) =
            match declared |> List.tryFind (fun (f, _) -> f = n) with
            | Some (_, ty) -> coerceScalarTo ty v
            | None -> v
        let fs = fields |> List.map (fun (n, e) -> (n, atField n (forceLiteralMember st env (evalExpr st env e)))) |> Array.ofList
        VStruct (typeName, fs)

    | IRFieldAccess (obj, field) ->
        match evalExpr st env obj with
        | VStruct (_, fields) ->
            match fields |> Array.tryFind (fun (n, _) -> n = field) with
            | Some (_, v) -> v
            | None -> raise (InterpPanic ("BL8003", $"no field '{field}' on struct", None, 0))
        | _ -> raise (InterpUnsupported "IRFieldAccess on non-struct value")

    // Inline object_for application (`A [op] B` outer product, etc.) is an
    // array-producing binding form, not a callable application -- route it to the
    // Loops backend (materializeObjectForApp) rather than evalApp, whose callee
    // would be a VLoopObj it cannot invoke.
    | IRApp (IRObjectFor _, _, _) ->
        evalArrayNode st env expr

    | IRApp (func, args, _) ->
        evalApp st env func args

    | IRAssign (target, value) ->
        let v = evalExpr st env value
        // A scalar variable keeps its declared width (C++'s assignment
        // conversion into `int32_t` / `float`).
        let v = match target with IRVar (_, ty) -> coerceScalarTo ty v | _ -> v
        // A range assigned is kept, so it is the array of its positions (G1150); the lift names it bare.
        let v = match v with VDeferred (IRRange _, _) -> forceValue st env v | _ -> v
        evalAssign st env target v
        // reading B's clock (InterpState.WriteEpoch): counted in every reading,
        // read only by reading B
        st.WriteEpoch <- st.WriteEpoch + 1L
        VUnit

    | IRForRange (vid, lo, hi, body) ->
        // Bounds evaluated ONCE before the loop; one reused int64 counter cell
        // from lo to hi-1 (EmitCpp.forLoopFrom emits `for (int64_t k = lo;
        // k < hi; k++)`). The body sees the counter via IRVar(vid).
        let loV = toI64 (evalExpr st env lo)
        let hiV = toI64 (evalExpr st env hi)
        let cell = envBind env vid (VInt loV)
        let mutable i = loV
        // InterpBreak = the C++ `break` genForRangeBinding emits for IRBreakIf
        // (the rec-array while guard): it unwinds to HERE, ending this loop and
        // resuming after it. The handler wraps the whole loop rather than each
        // trip -- one guarded region per loop execution instead of one per
        // iteration -- and being per loop LEVEL it still stops only the
        // innermost enclosing loop when they nest.
        (try
            while i < hiV do
                cell.V <- VInt i
                // the counter is rebound in place: reading B's clock counts it
                // as a write (InterpState.WriteEpoch)
                st.WriteEpoch <- st.WriteEpoch + 1L
                evalExpr st env body |> ignore
                i <- i + 1L
         with InterpBreak -> ())
        VUnit

    | IRBreakIf cond ->
        if toBoolV (evalExpr st env cond) then raise InterpBreak
        else VUnit

    | IRReplayRow _ ->
        // Run.fs skips every print-replay binding (IR.isRecReplayBinding):
        // the interpreter keeps the trajectory whole and prints it as written.
        Blade.Failure.internalError "interpreter" "a print-replay row reached the interpreter (its binding is skipped)"

    | IRConstraintCheck (cond, code, message, span) ->
        // `if (!(cond)) blade_rt::panic(code, message, file, line)`
        // (CodeGen.fs:7166). File is nullptr when empty, line 0 when unset --
        // reproduced here so Run.fs can render the identical stderr line.
        if toBoolV (evalExpr st env cond) then VUnit
        else
            let fileOpt = match span.File with Some f when f <> "" -> Some f | _ -> None
            let line = if span.StartLine > 0 then span.StartLine else 0
            let message = if code = "BL8018" && st.NanOrigin <> "" then $"{message} (made by {st.NanOrigin})" else message
            raise (InterpPanic (code, message, fileOpt, line))

    | IRRank arr ->
        // Rank is static in CodeGen (from the type). Scalars are rank 0; a
        // concrete array reports its loop-level count. A deferred input is forced
        // first (via the backend) so an unmaterialized array still ranks.
        // G218: the rank of a DEFERRED array is its type's, nothing evaluated
        let v0 = evalExpr st env arr
        match v0, typeOf arr with
        | VDeferred _, ArrayElem at -> VInt (int64 (at.IndexTypes |> List.sumBy (_.Rank)))
        | _ ->
        (match forceValue st env v0 with
         | v when (N.scalarElem v).IsSome -> VInt 0L
         | VArray ba -> VInt (int64 ba.Extents.Length)
         | _ -> raise (InterpUnsupported "IRRank"))

    // ---- M2 deferred-computation forms (formalism 4). The suspended (expr, env)
    //      pair IS the deferral, mirroring the DeferredComputations entry
    //      genBinding creates; a downstream IRCompute / combinator forces it via
    //      Hooks.Force. evalBinding intercepts these at binding level too --
    //      this arm covers sub-expression / aliased occurrences: `replicate(2, x)`
    //      at a function's tail is an array too, not its last member (G867).
    | IRApplyCombinator _ | IRComposeApply _ | IRParallel _ | IRFusion _
    | IRFunctorMap _ | IRZip _ | IRComposeObj _ | IRComposeMeth _
    | IRBind _ | IRSequence _ ->
        VDeferred (expr, env)

    // ---- pure(v): the identity monadic unit -- renders as just its inner value
    //      (exprToCppCore IRPure -> inner, CodeGen.fs:1291; typeOf sees through).
    | IRPure e -> evalExpr st env e

    // ---- f >> g function composition: a VALUE (C++ emits a lambda,
    //      CodeGen.fs:1384-1388). Held suspended; applyValue unwraps it at the
    //      call site as g(f(args)). Never forced through the Loops backend --
    //      shouldDeferBinding lists it so compose bindings skip the eager-branch
    //      force (function-typed bindings print nothing on both sides).
    | IRCompose _ -> VDeferred (expr, env)

    // ---- M2 choice / guard in EXPRESSION position. Over a computation operand
    //      they defer exactly like the combinator forms above. Over scalars
    //      they are the EAGER exprToCpp ternaries (CodeGen.fs:1589/1598):
    //        a <|> b            ->  auto l = a; l != 0 ? l : b   (a evaluated once)
    //        guard(p, body)     ->  (p ? body : zero)   (body NOT evaluated
    //                               when p is false)
    //      Without these arms a scalar guard/choice inside arithmetic reached
    //      Numerics as a VDeferred operand -- BL8010 (guard-combinators/006).
    | IRChoice (left, right) ->
        if isDeferredOperand env left || isDeferredOperand env right then
            VDeferred (expr, env)
        // An ARRAY choice over stored or computed arrays (gap G592; a tuple
        // member, a function-body let) decides cell by cell: the force does.
        elif (match stripUnits (typeOf left) with ArrayElem _ -> true | _ -> false) then
            evalArrayNode st env (IRCompute expr)
        else
            let lv = evalExpr st env left
            if valueNonZero lv then lv else evalExpr st env right
    // <|:> allocated-fallback: array-level only (typecheck rejects scalars);
    // always a deferred computation here, forced (and currently refused) in
    // Loops.forceExpr.
    | IRFallback _ -> VDeferred (expr, env)
    | IRGuard (cond, body) ->
        // Defer iff the guard's LEAF body is a computation -- genGuardBinding's
        // leafIsComputation recursion (CodeGen.fs:9019, nested guards peel).
        // WALKER: spine -- follows a nested `guard` chain to its leaf body; default isDeferredOperand(leaf) = "the leaf's own deferral", safe because evalExpr's IRGuard arm then mirrors genGuardBinding.leafIsComputation (same list)
        let rec leafIsComp e =
            match e with
            | IRGuard (_, inner) -> leafIsComp inner
            | _ -> isDeferredOperand env e
        if leafIsComp body then VDeferred (expr, env)
        elif (match stripUnits (typeOf body) with ArrayElem _ -> true | _ -> false) then
            // An ARRAY-valued guard over a stored or computed array (lane x3; a
            // block / function-body let, a tuple member): formalism 10.4,
            // `guard(p, c)` is c where p holds, else the zero-filled array of c's
            // shape and element type -- never a scalar 0.0. The body is read
            // first and the condition after it, as Loops.forceGuard's concrete
            // arm and the C++ lane's genGuardedComputation do; where one of them
            // may write, the condition is read first (G762), in both lanes too.
            // A body of STATIC shape runs only where the condition holds (G790).
            let shape = Blade.IRLift.staticGuardShape (typeOf body)
            let first = if shape.IsSome || guardMayWrite env cond body then Some (toBoolV (evalExpr st env cond)) else None
            match first, shape with
            | Some false, Some (at, axes) -> VArray (ArrayOps.allocDense at.ElemType at.IndexTypes (Array.ofList axes))
            | _ ->
            let bodyVal = evalExpr st env body
            if (match first with Some p -> p | None -> toBoolV (evalExpr st env cond)) then bodyVal
            else
                guardZeroCells st env bodyVal
        elif toBoolV (evalExpr st env cond) then evalExpr st env body
        else
            // The false arm: the renderer's type-appropriate zero, derived from
            // the body's STATIC type (the body is not evaluated), CodeGen.fs:1377.
            match typeOf body with
            | t when (guardZero st t).IsSome -> evalExpr st env (guardZero st t).Value
            | IRTScalar ETBool -> VBool false
            | IRTScalar ETInt64 | IRTScalar ETInt32 -> VInt 0L
            | IRTScalar ETNat32 -> VNat32 0u
            | IRTScalar ETNat64 -> VNat64 0UL
            | IRTIdxTagged (IRTScalar (ETInt64 | ETInt32), _) -> VInt 0L
            | _ -> VFloat 0.0

    // ---- M2 loop objects: method_for / object_for -- provenance the `<@>` apply
    //      reads later (no code, like genBinding's IRMethodFor/IRObjectFor arms).
    | IRMethodFor _ | IRObjectFor _ ->
        VLoopObj { Provenance = expr; Captured = env }

    // ---- M2 the force (IRCompute) + reduce family + membership -> Loops backend
    //      (the nest machinery). None = InterpUnsupported, i.e. M0-parity skip.
    | IRCompute _ | IRReduce _ | IRReduceCompute _ | IRProdSum _ | IRContains _ ->
        evalArrayNode st env expr

    // ---- display.emit: the IR's one EFFECTFUL expression (docs/display-frames.md).
    //      Buffered rather than written, because the interpreter assembles all
    //      of stdout after every binding has evaluated -- Run.execProgram
    //      flushes the buffer ahead of the binding prints, which is exactly
    //      where the compiled binary's std::cout writes land (inside main()'s
    //      body, before the timing line). Same bytes, same order, both lanes.
    | IRDisplayEmit (head, quoted, dataExpr, metaTail, idOpt) ->
        (match evalExpr st env dataExpr, idOpt with
         | VString s, None -> VBool (Blade.Display.Frame.emit head quoted s metaTail)
         // display.emit_id: the frame's meta.id is this second runtime String.
         // A live sink (ide serve) may intercept a STREAM-mime frame here
         // instead of buffering it; with no sink -- every other lane -- the
         // line is buffered exactly like emit's.
         | VString s, Some idExpr ->
             (match evalExpr st env idExpr with
              | VString idText -> VBool (Blade.Display.Frame.emitId head quoted s metaTail idText)
              | _ -> raise (InterpUnsupported "display.emit_id: id did not evaluate to a String"))
         | _ -> raise (InterpUnsupported "display.emit: payload did not evaluate to a String"))

    // ---- display.json_array / display.json_num: JSON text of a numeric
    //      array / scalar. Formatting parity is the contract:
    //      CppFormat.formatFloatShortest is the byte-exact mirror of the C++
    //      helpers' shortest round-trip rendering (blade_display::jsonfloat
    //      in Blade.Display.Frame.cppRuntime), so the differential gate pins
    //      the two lanes together exactly as it does for prints.
    | IRDisplayJson (rank, dataExpr, maskExpr) ->
        (match forceValue st env (evalExpr st env dataExpr) with
         | VArray ba ->
             // the second form: `null` where the Bool array is false
             let shown : int64 list -> bool =
                 match maskExpr |> Option.map (evalExpr st env >> forceValue st env) with
                 | None -> fun _ -> true
                 | Some (VArray m) ->
                     if m.Extents <> ba.Extents then
                         raise (InterpPanic ("BL8011", "co-iteration extent mismatch", None, 0))
                     fun at -> toBoolV (ArrayOps.readCell m at)
                 | Some _ -> raise (InterpUnsupported "display.json_array: the mask did not evaluate to an array")
             let cell (at: int64 list) (render: unit -> string) = if shown at then render () else "null"
             // Frame.jsonNumber is the non-finite guard -- NaN/+-Inf go out as
             // `null`, everything else as the shortest round-trip rendering.
             // Its C++ mirror is blade_display::jsonval.
             let jsonF (x: float) =
                 Blade.Display.Frame.jsonNumber (Blade.Interp.CppFormat.formatFloatShortest x) x
             // A Float32 renders the FLOAT's shortest digits (jsonfloat<float>).
             let jsonF32 (x: float32) =
                 Blade.Display.Frame.jsonNumber (Blade.Interp.CppFormat.formatFloat32Shortest x) (float x)
             let elemStr (store: Store) (i: int) : string =
                 match store with
                 | SFloat a -> jsonF (a[i])
                 | SFloat32 a -> jsonF32 (a[i])
                 | SInt a -> string (a[i])
                 | SInt32 a -> string (a[i])
                 | SNat32 a -> string (a[i])
                 | SNat64 a -> string (a[i])
                 | SObj vs ->
                     (match vs[i] with
                      | VFloat f -> jsonF f
                      | VFloat32 f -> jsonF32 f
                      | VInt n -> string n
                      | VInt32 n -> string n
                      | VNat32 n -> string n
                      | VNat64 n -> string n
                      | _ -> raise (InterpUnsupported "display.json_array: non-numeric element"))
                 | _ -> raise (InterpUnsupported "display.json_array: unsupported element store")
             let sb = System.Text.StringBuilder()
             (match rank, ba.Data with
              | 1, store ->
                  let n = int (ba.Extents[0])
                  sb.Append '[' |> ignore
                  for i in 0 .. n - 1 do
                      if i > 0 then sb.Append ',' |> ignore
                      sb.Append(cell [ int64 i ] (fun () -> elemStr store i)) |> ignore
                  sb.Append ']' |> ignore
              | 2, SNested rows ->
                  let nr = int (ba.Extents[0])
                  let nc = int (ba.Extents[1])
                  sb.Append '[' |> ignore
                  for i in 0 .. nr - 1 do
                      if i > 0 then sb.Append ',' |> ignore
                      sb.Append '[' |> ignore
                      for j in 0 .. nc - 1 do
                          if j > 0 then sb.Append ',' |> ignore
                          sb.Append(cell [ int64 i; int64 j ] (fun () -> elemStr (rows[i]) j)) |> ignore
                      sb.Append ']' |> ignore
                  sb.Append ']' |> ignore
              | 2, store ->
                  // Flat row-major backing (computed rank-2 results).
                  let nr = int (ba.Extents[0])
                  let nc = int (ba.Extents[1])
                  sb.Append '[' |> ignore
                  for i in 0 .. nr - 1 do
                      if i > 0 then sb.Append ',' |> ignore
                      sb.Append '[' |> ignore
                      for j in 0 .. nc - 1 do
                          if j > 0 then sb.Append ',' |> ignore
                          sb.Append(cell [ int64 i; int64 j ] (fun () -> elemStr store (i * nc + j))) |> ignore
                      sb.Append ']' |> ignore
                  sb.Append ']' |> ignore
              | r, _ -> raise (InterpUnsupported $"display.json_array: unsupported rank {r}"))
             VString (sb.ToString())
         | _ -> raise (InterpUnsupported "display.json_array: operand did not evaluate to an array"))

    | IRDisplayNum dataExpr ->
        (match asDeclaredWidth dataExpr (forceValue st env (evalExpr st env dataExpr)) with
         | VFloat f -> VString (Blade.Display.Frame.jsonNumber (Blade.Interp.CppFormat.formatFloatShortest f) f)
         | VFloat32 f -> VString (Blade.Display.Frame.jsonNumber (Blade.Interp.CppFormat.formatFloat32Shortest f) (float f))
         | VInt n -> VString (string n)
         | VInt32 n -> VString (string n)
         | VNat32 n -> VString (string n)
         | VNat64 n -> VString (string n)
         | _ -> raise (InterpUnsupported "display.json_num: operand did not evaluate to a numeric scalar"))

    // ---- display.json_string: a String as a quoted, escaped JSON string.
    //      Frame.jsonString is the shared implementation; the compiled lane
    //      calls blade_display::jsonstr, its generated mirror.
    | IRDisplayStr dataExpr ->
        (match forceValue st env (evalExpr st env dataExpr) with
         | VString s -> VString (Blade.Display.Frame.jsonString s)
         | _ -> raise (InterpUnsupported "display.json_string: operand did not evaluate to a String"))

    // ---- group_by(vals, gk) -> a ragged (CSR) array. Materializes via the Loops
    //      backend (it reads the VGroupKeys from `gk` + gathers the values).
    //      group_keys itself is intercepted at BINDING level (evalBinding) where
    //      the IRTGroupKeys type drives the Case-1/2/3 bucketing.
    | IRGroupBy _ ->
        evalArrayNode st env expr

    // ---- group_keys deliberately has NO arm here. Both of its legal positions
    //      are intercepted one layer up -- evalBinding for a module binding, the
    //      IRLet arm above for a function-body let -- because both need the
    //      IRTGroupKeys type the bare node does not carry. A group_keys reaching
    //      expression position is an indirection BL3017 should already have
    //      refused, and the loud InterpUnsupported is the right answer for it:
    //      guessing a regime here would answer a different question than the
    //      compiled lane, silently.

    // ---- group_bucket(gk) -> a dense rank-1 Int64 array over the source index
    //      space. Same backend route as group_by: it reads the VGroupKeys.
    | IRGroupBucket _ ->
        evalArrayNode st env expr

    // ---- ungroup(G) -> the rows of a segment-grouped array over the source
    //      axis (docs/plans/structural/07 §3.3). Same backend route.
    | IRUngroup _ | IRUngroupRows _ | IRUngroupGrid _ ->
        evalArrayNode st env expr

    // ---- extents(gk) -> a dense rank-1 Int64 array of per-group sizes.
    | IRGroupSizes _ ->
        evalArrayNode st env expr

    // ---- M2 dense array literal: materialize eagerly via ArrayOps (no nest, no
    //      backend needed). Elements evaluate left-to-right, then pack/nest. A
    //      ROW that is a deferred map (`[e, a]`) is forced (forceLiteralMember).
    | IRArrayLit (elements, arrType) ->
        evalArrayLitNamed st env "an array literal" elements arrType

    // ---- M2 virtual-array sources (range / reverse / blocked): no standalone
    //      store -- consumed only as nest inputs (ArraySource.SVirtual). The
    //      suspended (expr, env) lets the Loops backend read the IRRange /
    //      IRVirtualReverse descriptor when it wires the nest.
    | IRRange _ | IRVirtualReverse _ ->
        VDeferred (expr, env)

    // ---- M2 indexing / currying / poly-index over a concrete array. Force a
    //      deferred array input first, then delegate to ArrayOps (state-free -- it
    //      takes only the array + evaluated indices).
    | IRIndex (arrExpr, indices, _) ->
        // a read whose result is a SCALAR keeps nothing of the array, so a
        // private-memo slot may serve it in place (ForceCell); a partial read
        // is a view of the array's storage and takes the copying force
        let av = evalExpr st env arrExpr
        let forced =
            match av with
            | VDeferred _ | VLoopObj _ ->
                let cellRead =
                    match (try Some (stripUnits (typeOf expr)) with ex when not (Blade.Failure.mustSurface ex) -> None) with
                    | Some (ArrayElem _) | None -> false
                    | Some _ -> true
                (match st.Hooks with
                 | Some h when cellRead -> h.ForceCell st env av
                 | _ -> forceValue st env av)
            | _ -> av
        (match forced with
         | VArray ba ->
             let idxVals = indices |> List.map (evalExpr st env)
             ArrayOps.indexArray ba idxVals
         | VCompound _ | VSparse _ -> evalTabulatedIndex st env forced indices
         | _ -> evalArrayNode st env expr)   // streamed / non-array source -> backend
    | IRCurry (arrExpr, idxExpr, _) ->
        (match forceValue st env (evalExpr st env arrExpr) with
         | VArray ba -> ArrayOps.curryArray ba (toI64 (evalExpr st env idxExpr))
         | _ -> raise (InterpUnsupported "IRCurry on non-array"))
    | IRPolyIndex (packExpr, idxExpr) ->
        let packV = evalExpr st env packExpr
        let iV = toI64 (evalExpr st env idxExpr)
        (match packV with
         | VTuple _ | VArray _ -> ArrayOps.polyIndex packV iV
         | _ -> raise (InterpUnsupported "IRPolyIndex on non-pack"))
    | IRPolyTail _ ->
        raise (InterpUnsupported "IRPolyTail on non-monomorphized parameter pack")

    // ---- M2 extent: read the concrete array's static shape (formalism 0.9).
    //      A rank-1 compound has no `.extents` -- its sole axis's runtime extent
    //      is the compact index's cardinality (popcount), the `extents(f)`
    //      overload for compounds (genExtentExpr, CodeGen.fs:2127).
    | IRExtent (arrExpr, dim) ->
        // G218 (the user decision of 2026-11-13): an extent read of a DEFERRED
        // map reads its static shape without evaluating it -- what both
        // compiled lanes render (renderExtentExpr: a literal from the type);
        // a runtime-shaped deferred map is still forced (gap G234)
        // an inline tuple projection (`extents(t[0])` over a wholly deferred
        // tuple) answers from its type BEFORE projecting: projecting would
        // force the member (Codex diff review round 1); a projection is pure
        let projStatic =
            match arrExpr with
            | IRTupleProj _ -> deferredStaticExtent (VDeferred (arrExpr, env)) arrExpr dim
            | _ -> None
        match projStatic with
        | Some n -> VInt n
        | None ->
        let v0 = evalExpr st env arrExpr
        match v0 with
        // a waiting range answers from its bounds: its cells are never built (gap G1011)
        | VDeferred (IRRange (ixs, offset), renv) when dim >= 0 && dim < ixs.Length && ixs |> List.forall (fun ix -> ix.IxKind = IxKPlain && ix.Rank = 1) ->
            VInt (List.item dim (fst (evalRangeBounds st renv ixs offset)))
        | _ ->
        match deferredStaticExtent v0 arrExpr dim with
        | Some n -> VInt n
        | None ->
        (match forceValue st env v0 with
         | VArray ba when dim >= 0 && dim < ba.Extents.Length ->
             // G295: `dim` is a RECORD position; Extents is by PHYSICAL axis
             // (a compact group spans several) -- the compiled lanes' rule
             let axis =
                 if ba.Extents.Length > ba.IndexTypes.Length then
                     recordPhysicalAxis ba.IndexTypes dim |> Option.defaultValue dim
                 else dim
             VInt (ba.Extents[if axis < ba.Extents.Length then axis else dim])
         | v ->
             match ArrayOps.tabulatedExtent v dim with
             | Some n -> VInt n
             | None -> raise (InterpUnsupported "IRExtent"))

    // ---- Compound-halo window read `w(o)`: the COORDINATE of the present cell at
    //      ordinal (center + o) -- IRHaloUnhash's `w[(o)][0]` over the compound's
    //      rank_to_tuple table (CodeGen.fs:3051). The window value is a VTuple
    //      (coordinate column, center ordinal), bound by materializeCompoundHaloMap.
    | IRHaloUnhash (winExpr, off) ->
        (match forceValue st env (evalExpr st env winExpr) with
         | VTuple [| VArray col; VInt center |] -> ArrayOps.readCell col [ center + off ]
         | _ -> raise (InterpUnsupported "IRHaloUnhash: window is not a compound-halo window"))

    // ---- M4 wave-1 eager set/reshape ops (mask / sort / set-ops / transpose).
    //      MATERIALIZE a fresh array (forcing deferred inputs first; sort/mask
    //      also call a kernel), so route to the Loops backend like IRReduce /
    //      IRContains. Semantics pinned to CodeGen's materialize*Form emitters:
    //      mask = Bool PRESENCE array (NOT filtering), sort = stable ascending by
    //      key, set-ops = unordered_set first-occurrence, transpose = hard swap.
    | IRMask _ | IRFiltered _ | IRSort _ | IRUnique _ | IRIntersect _ | IRUnion _ | IRTranspose _ ->
        evalArrayNode st env expr

    // ---- Rank-changing assembly (formalism 2.6): stack adds a fresh leading
    //      axis over same-shaped operands; join concatenates along a dimension.
    //      Both materialize a fresh dense pool by copying their operands,
    //      mirroring CodeGen's materialize{Stack,Join}Form.
    | IRStack _ | IRJoin _ | IRSubset _ ->
        evalArrayNode st env expr

    // ---- Symmetry producers: decompact fission, gram A.B^H, whole-array
    //      negate/conjugate. Like the eager set/reshape ops these MATERIALIZE a
    //      fresh array, so route to the Loops backend (mirrors CodeGen's
    //      materialize{Decompact,Gram,Negate/Conjugate}Form emitters).
    | IRDecompact _ | IRGram _ | IRGramApply _ | IRMatmul _ | IRSolve _ | IRArrayNegate _ | IRArrayConjugate _ ->
        evalArrayNode st env expr

    // ---- eigh: same materializing family, but its value is a TUPLE (Q, LAM)
    //      rather than one array, so the Loops backend returns a VTuple here.
    //      Reachable only when the LAPACK gate was on at elaboration; gate
    //      off, `math.eigh` is synthesized Blade source and this node never exists.
    | IREigh _ | IRLu _ | IRLuSolve _ ->
        evalArrayNode st env expr

    // A typed `zero` (codegen's IRZero arm makes the same three-way decision).
    // IRMono.resolveTypedZerosModule has already replaced every zero that has
    // a value (IR.zeroValueOf: scalars, "", struct / tuple / array composites);
    // `zeroLiteralOf` is consulted again only for safety. What remains with no
    // value (a sum type, a composite with such a part) is the refusal codegen
    // records as BL7004; anything else is codegen's untyped C++ `0` (an
    // index-tagged integer stays one, a still-open variable takes that pass's
    // Float64 fallback).
    | IRZero ty ->
        match zeroLiteralOf ty, zeroHasNoValueMessage ty with
        | Some lit, _ -> evalExpr st env lit
        | None, Some refusal -> raise (InterpPanic ("BL7004", refusal, None, 0))
        | None, None ->
            match ty with
            | IRTIdxTagged _ -> VInt 0L
            | _ -> VFloat 0.0
    // Lowering.resolveUnseededSeedsModule replaces every one before the
    // optimizer (gap G74): reaching the interpreter is an internal error.
    | IRUnseededSeed _ -> raise (InterpUnsupported "internal: an unresolved unseeded-fold seed (IRUnseededSeed)")
    // The guarded seed evaluates its seed; the fold it seeds tests its cell
    // count (Loops' IRReduceCompute arm; design-finding note 4).
    | IRNonEmptySeed s -> evalExpr st env s

    // The let-rec buffer whose zero fill the desugar proved dead (IR.IRUninit;
    // formalism 7.5). The compiled lanes leave it unfilled; zeros here are
    // what the old fill wrote, and no read can tell them apart -- every cell
    // is written before it is read, which is the license the node carries.
    | IRUninit (ArrayElem ({ IndexTypes = { Extent = IRSparseKeys (SkDomain plan) } :: trailing } as at)) ->
        let keys = Blade.Types.enumerateDomain plan |> Array.ofList
        let rankOf, card = ArrayOps.buildSparseIndex keys
        let extents = trailing |> List.map (fun ix -> Option.get (Blade.IRPrint.tryEvalIntIR ix.Extent)) |> Array.ofList
        let pool = ArrayOps.allocDense at.ElemType [] [| Array.fold (*) card extents |]
        VSparse { ElemType = at.ElemType; IndexTypes = at.IndexTypes; LeadRank = plan.Levels.Length
                  Keys = keys; RankOf = rankOf; Cardinality = card; TrailingExtents = extents
                  Data = ArrayOps.tabulatedStore extents pool.Data }
    | IRUninit (ArrayElem at) ->
        let extents =
            at.IndexTypes
            |> List.map (fun ix ->
                match Blade.IRPrint.tryEvalIntIR ix.Extent with
                | Some n -> n
                | None -> raise (InterpUnsupported "IRUninit over a runtime extent"))
            |> Array.ofList
        VArray (ArrayOps.allocDense at.ElemType at.IndexTypes extents)

    | other ->
        // Anything still uninterpreted (compound / group / provider forms, ...):
        // later milestones.
        raise (InterpUnsupported (nodeName other))

/// The array a guard is where its condition is false: the shape of its computed body, every
/// cell the zero of the cells' type (formalism 10.4).
and internal guardZeroCells (st: InterpState) (env: Env) (body: Value) : Value =
    let zeros (elemType: IRType) (cells: Store) : Store =
        match guardZero st elemType with
        | None -> zeroedStore cells
        | Some zero ->
            let cell = evalExpr st env zero
            let rec filled (s: Store) =
                match s with
                | SObj a -> SObj (Array.create a.Length cell)
                | SNested rows -> SNested (Array.map filled rows)
                | SRagged (rows, lens, offsets) -> SRagged (Array.map filled rows, Array.copy lens, offsets)
                | s -> zeroedStore s
            filled cells
    match body with
    | VArray a when a.Data.IsSRagged || (guardZero st a.ElemType).IsSome -> VArray { a with Data = zeros a.ElemType a.Data }
    | VArray a -> VArray (ArrayOps.allocDense a.ElemType a.IndexTypes a.Extents)
    | VCompound cv -> VCompound { cv with Data = zeros cv.ElemType cv.Data }
    | VSparse sv -> VSparse { sv with Data = zeros sv.ElemType sv.Data }
    | _ -> raise (InterpUnsupported "guard: an array-typed body evaluated to no array")

/// One member of a tuple VALUE, evaluated (gap G61): a deferred array
/// member is computed now, through the explicit-compute path (Loops'
/// IRCompute arm -> forceExpr, which neither memoizes into a root cell nor
/// registers a module binding as forced -- `(g, 1.0)` is `(g |> compute,
/// 1.0)`); a nested tuple's deferred members likewise (a deferred tuple
/// member, G58, forces to a tuple of computations). A function value
/// (a suspended `f >> g`) and a loop object are values already.
and internal forceTupleMember (st: InterpState) (v: Value) : Value =
    match v with
    | VDeferred (IRCompose _, _) -> v
    | VDeferred (e, denv) ->
        (match evalArrayNode st denv (IRCompute e) with
         | VDeferred _ as still -> still   // no force form: leave it (never loop)
         | r -> forceTupleMember st r)
    | VTuple vs when vs |> Array.exists (fun x -> x.IsVDeferred || x.IsVTuple) ->
        VTuple (vs |> Array.map (forceTupleMember st))
    | v -> v

/// An array literal's value. `owner` is the name its messages give it: the
/// binding's, where one is known, as genArrayLiteral's sourceName is.
///
/// A COMPUTED row (not a nested bracket) must have the lengths the literal's type
/// declares: the value-space twin of genArrayLiteral's guard on each copied axis
/// (BL8006, with the same words). Nested brackets are checked statically. Rows are
/// compared after all of them are evaluated, as the generated code copies them.
and internal evalArrayLitNamed (st: InterpState) (env: Env) (owner: string) (elements: IRExpr list) (arrType: IRArrayType) : Value =
    // Declared lengths, one per rank component; None = not a literal, not guarded
    // (nor is a ragged or dependent literal: its rows have lengths of their own).
    let declared =
        if Blade.CodeGen.isRaggedArrayType arrType || Blade.CodeGen.isDepIdxArrayType arrType then []
        else
            arrType.IndexTypes |> List.collect (fun ix ->
                List.replicate (max 1 ix.Rank) (match ix.Extent with IRLit (IRLitInt n) -> Some n | _ -> None))
    let rows = ResizeArray<int list * int64[]>()
    // WALKER: evaluator -- walks only IRArrayLit nesting (codegen walkLeaves twin); default = "a cell or a computed row", safe because evalExpr evaluates it and a row's lengths are compared below
    let rec literal (path: int list) (elements: IRExpr list) (arrType: IRArrayType) : Value =
        if not (Blade.StackGuard.sufficient ()) then raise (InterpPanic ("BL8017", Blade.StackGuard.programOverflowMessage, None, 0))
        elements
        |> List.mapi (fun i e ->
            match e with
            | IRArrayLit (cells, t) -> literal (path @ [ i ]) cells t
            | _ ->
                match forceLiteralMember st env (evalExpr st env e) with
                // A stored row's cells are COPIED, as the generated code copies them: a
                // later write to the literal never reaches the row it was built from.
                | VArray row ->
                    rows.Add (path @ [ i ], row.Extents)
                    VArray (copyBladeArray row)
                | v -> v)
        |> ArrayOps.arrayLitFromValues arrType
        |> VArray
    let value = literal [] elements arrType
    for (path, extents) in rows do
        declared |> List.skip (min path.Length declared.Length) |> List.iteri (fun j d ->
            match d with
            | Some n when j < extents.Length && extents[j] <> n ->
                let at = path |> List.map (sprintf "[%d]") |> String.concat ""
                raise (InterpPanic ("BL8006", $"array literal row {at} of '{owner}' has extent {extents[j]} in dim {j}, but the declared type expects {n}", None, 0))
            | _ -> ())
    value

/// One member of an array or struct LITERAL. A literal is an eager array
/// operation, so a whole deferred map in it (`[e, a]`, `P { v = e }`) is forced
/// under its own name (formalism 10.2), as CodeGen's
/// collectDeferredPositionalReads notes it; a tuple member evaluates its copies.
/// A function value (a suspended `f >> g`) is a value already.
and private forceLiteralMember (st: InterpState) (env: Env) (v: Value) : Value =
    match v with
    | VDeferred (IRCompose _, _) -> v
    | VDeferred _ -> forceValue st env v
    | VTuple _ -> forceTupleMember st v
    | v -> v

/// Reading A (BLADE_INTERP_READING=binding): the value a binding holds, with
/// every uncomputed ARRAY in it evaluated now -- a suspension of array (or
/// computation) type is forced; a deferred tuple has each member evaluated,
/// recursively. A function value (`f >> g`, a composed loop object) and a
/// loop object stay as they are: they are recipes, not borrowers (COMMON R2).
and forceAtBinding (st: InterpState) (v: Value) : Value =
    let forceable (e: IRExpr) =
        match (try Some (stripUnits (typeOf e)) with _ -> None) with
        | Some (ArrayElem _) | Some (IRTComputation _) | Some (IRTTuple _) -> true
        | _ -> false
    match v with
    | VDeferred (IRCompose _, _) | VDeferred (IRComposeObj _, _) -> v
    | VDeferred (IRTuple es, denv) ->
        VTuple (es |> List.map (fun e -> forceAtBinding st (evalExpr st denv e)) |> Array.ofList)
    | VDeferred (e, denv) when forceable e ->
        (match forceValue st denv v with
         | VDeferred _ as still -> still   // no force form: leave it (never loop)
         | r -> forceAtBinding st r)
    | VTuple vs when vs |> Array.exists (fun x -> x.IsVDeferred || x.IsVTuple) ->
        VTuple (vs |> Array.map (forceAtBinding st))
    | v -> v

/// Reify a callable id as a closure value, snapshotting the current frame's
/// cells for each declared capture (by CaptureInfo.Id -- the free var's original
/// VarId). Top-level functions have no captures, so this yields an empty map.
and makeClosure (env: Env) (callable: IRCallable) : Value =
    let captures =
        callable.Captures
        |> List.choose (fun c ->
            match envTryFind env c.Id with
            | Some cell -> Some (c.Id, cell)
            | None -> None)
        |> Map.ofList
    VClosure (callable, captures)

/// Apply an IRApp. A variant constructor in function position builds a variant;
/// otherwise the callee evaluates to a closure and we invoke it.
and evalApp (st: InterpState) (env: Env) (func: IRExpr) (args: IRExpr list) : Value =
    match func with
    | IRParam (ctorName, _, ty) when isCtorName ctorName && (variantResultName ty).IsSome ->
        let tn = (variantResultName ty).Value
        let argVals = args |> List.map (evalExpr st env)
        let payload =
            match argVals with
            | [] -> None
            | [v] -> Some v
            | vs -> Some (VTuple (Array.ofList vs))   // multi-arg ctor: payload tuple
        VVariant (tn, hash ctorName, payload)
    | _ ->
        // Callee first, then arguments left-to-right. (C++ leaves argument
        // evaluation order unspecified; M0 operands are pure apart from panics,
        // so this only fixes which panic surfaces first.)
        let fv = evalExpr st env func
        // A `group_by` result passed as an ARGUMENT to a callable: codegen
        // refuses it (CodeGenExpr's IRApp arm -- no function signature carries
        // the group_keys side state its row lengths live in), so decline here
        // rather than run a shape the compiled lane gives no meaning. Keyed on
        // the same static test (the argument's IR type is a group_by record).
        (match fv with
         | VClosure _ when args |> List.exists (fun a ->
                               match typeOf a with
                               | ArrayElem at -> Blade.TypeLower.isGroupedRaggedShape at.IndexTypes
                               | _ -> false) ->
             raise (InterpUnsupported "a group_by result passed as a function argument (refused by codegen: no function signature carries the group_keys side state)")
         | _ -> ())
        // A deferred ARRAY argument is forced AT THE CALL, before the callee
        // runs -- the C++ lane's positional-read pre-pass materializes a bare
        // deferred call argument under its own name at the call statement
        // (printed at module level). Forcing it later, inside the callee's
        // body, would count as a function-body force (FunctionCallDepth, gap
        // G75) and drop the print.
        let argVals =
            args |> List.map (fun a ->
                let v = evalExpr st env a
                match v with
                | VDeferred (IRCompose _, _) -> v
                | VDeferred _ when (match stripUnits (typeOf a) with ArrayElem _ -> true | _ -> false) ->
                    forceValue st env v
                | _ -> v)
        applyValue st fv argVals

/// Apply an already-evaluated callee value. A composed function (`f >> g`,
/// held as a suspended IRCompose -- see the evalExpr arm) unwraps here:
/// CodeGen renders composition as `[&](auto... a){ return g(f(a...)); }`
/// (CodeGen.fs:1384), so application is g-of-f with f evaluated first; chains
/// (left-assoc IRCompose nests, Lowering.fs:335-341) recurse naturally.
and applyValue (st: InterpState) (fv: Value) (argVals: Value list) : Value =
    match fv with
    | VClosure (callable, captures) -> evalCall st callable captures argVals
    | VDeferred (IRCompose (fEx, gEx), denv) ->
        let inner = applyValue st (evalExpr st denv fEx) argVals
        applyValue st (evalExpr st denv gEx) [inner]
    | _ -> raise (InterpUnsupported "IRApp callee is not a callable")

/// Invoke a callable in a FRESH frame: captured cells bound by reference (so
/// mutation through the closure is visible to the definer), then parameters
/// bound positionally to the evaluated arguments. The frame has no parent --
/// a callable body reaches only its params, its captures, and other callables
/// (via the id->callable table), never the caller's locals.
and evalCall (st: InterpState) (callable: IRCallable) (captures: Map<IRId, ValueRef>) (args: Value list) : Value =
    // A HoistFrame helper (a kernel-invariant hoist, a G239 read helper) is
    // inline code of its caller: it is not a call level against the depth
    // budget either (it never recurses).
    // TAILCALLS-OFF: one interpreter call level per Blade call; guarded by StackGuard (BL8017, located at the
    // calling function's declaration by the handler below), and by the call-depth budget under it.
    if not (Blade.StackGuard.sufficient ()) then raise (InterpPanic ("BL8017", Blade.StackGuard.programOverflowMessage, None, 0))
    if callable.HoistFrame.IsNone then st.Depth <- st.Depth + 1
    if st.Depth > st.Limits.MaxDepth then
        // the SAME line as the stack guard and the compiled lanes (the budget, InterpLimits.MaxDepth, is a
        // ceiling on the same failure, not a different one)
        raise (InterpPanic ("BL8017", Blade.StackGuard.programOverflowMessage, None, 0))
    // Shadow-stack frame at body entry, named by the Blade function -- the SAME
    // string CodeGen pushes via BLADE_FRAME (CodeGen.fs:9342/9392). Pushed AFTER
    // the depth guard (an over-budget call never ran a C++ body, so it pushed no
    // frame) and NOT popped on an exception path: an escaping InterpPanic must
    // leave this frame live so Run.fs's formatPanic can print it, matching
    // blade_rt::panic reading the stack before exit.
    // The name the program wrote (IRCallable.SourceName): a specialization or
    // an array instance prints as its declaration, as CodeGen's frame does.
    // A kernel-invariant hoist helper (IRCallable.HoistFrame) is code the
    // per-cell evaluation ran INLINE here -- this interpreter's nests push no
    // kernel frame -- so it pushes none either, and is located as inline code
    // is (the anonymous rule below; gap G151).
    let inlineHoist = callable.HoistFrame.IsSome
    if not inlineHoist then pushFrame st callable.SourceName
    // Chain the frame to the module-global scope: function bodies may read
    // module-level bindings directly (main-local capturing lambdas in C++).
    // Globally-unique IRIds make this exact -- no accidental shadowing.
    let frame =
        match st.Global with
        | Some g -> envChild g
        | None -> envNew ()
    captures |> Map.iter (fun id cell -> envBindRef frame id cell)
    let ps = callable.Params
    if List.length ps <> List.length args then
        raise (InterpPanic ("BL8002",
                            $"arity mismatch calling '{callable.Name}' (expected {(List.length ps)}, got {(List.length args)})",
                            None, 0))
    List.iter2 (fun (p: IRParam) (a: Value) -> envBind frame p.VarId (coerceScalarTo p.Type a) |> ignore) ps args
    // EVERY callable body is a function body (see FunctionCallDepth; rule (c),
    // L12, L14, L18, L22): a lambda's, a block-local function's and a read
    // helper's too, whatever its captures. Not restored on a panic path: an
    // escaping InterpPanic ends the run.
    st.FunctionCallDepth <- st.FunctionCallDepth + 1
    // THE GUARD LOCATION RULE (gap G76), the compiled lanes' `declPanicArgs` /
    // `declLocArgs`: an unlocated runtime GUARD (empty reduce, key / shape /
    // extent check, non-exhaustive match) raised in the body of a callable the
    // PROGRAM NAMED -- a function, or a lambda a `let` binds -- is located at
    // that name's recorded declaration, the innermost winning; one with NO
    // recorded declaration (a block-local function or let-bound lambda) is
    // located nowhere, as the compiled lanes print no `-->` for it (line -1
    // marks "deliberately unlocated", which Run.fs's binding fallback does not
    // overwrite); an ANONYMOUS lambda or section (`lambda in s`, `(+) in s`)
    // leaves it to its enclosing declaration. The frame stays pushed.
    let anonymous = isAnonymousCallable callable
    let result =
        try
            let r = evalExpr st frame callable.Body
            // A function body hands its caller a VALUE: a returned deferred
            // ARRAY (a projected member of a module tuple: G190 (d), round 4
            // wave 8; a lambda returning a captured module map: S5 A.2 row
            // 14, L22 "a function result is a value") is forced HERE, while
            // the force is still private (FunctionCallDepth > 0), never at the
            // caller as a module force that would register and print the map
            // (Codex diff review).
            match r with
            | VDeferred (e, _) when (try (match stripUnits (typeOf e) with ArrayElem _ -> true | _ -> false) with ex when not (Blade.Failure.mustSurface ex) -> false) ->
                forceValue st frame r
            // ... and so are the waiting members of a returned tuple
            | VDeferred (IRTuple _, _) | VTuple _ -> forceTupleMember st r
            | r -> r
        with
        | InterpPanic (code, msg, None, 0) when not anonymous ->
            let s = Blade.IR.guardSpanOf callable.Name callable.SourceName
            if s.StartLine > 0 && s.File.IsSome then raise (InterpPanic (code, msg, s.File, s.StartLine))
            else raise (InterpPanic (code, msg, None, -1))
    st.FunctionCallDepth <- st.FunctionCallDepth - 1
    if not inlineHoist then popFrame st
    if not inlineHoist then st.Depth <- st.Depth - 1
    // A NAMED function converts at `return` to its declared type's width, as
    // its C++ declaration does; a lifted lambda (`__lambda_<id>`, a C++
    // `auto` return) returns its body's own width -- no conversion.
    if callable.Name.StartsWith "__lambda" then result
    else coerceScalarTo callable.RetType result

/// First-match with guard fall-through. Each candidate case gets a fresh child
/// scope so that a pattern which partially binds and then fails (or whose guard
/// is false) leaves no bindings visible to later cases.
and evalMatch (st: InterpState) (env: Env) (sv: Value) (cases: IRMatchCase list) : Value =
    match cases with
    // BL8002 to match codegen and the LLVM lane byte-for-byte: all three
    // evaluators panic the SAME code and message on a non-exhaustive match,
    // so the differential gates can pin the event once. (This site used to
    // say BL8006 -- the out-of-bounds family -- and the interp-diff harness
    // caught the drift the day a corpus test pinned the abort.)
    | [] -> raise (InterpPanic ("BL8002", "Blade: non-exhaustive match", None, 0))
    | c :: rest ->
        let caseEnv = envChild env
        if tryMatch caseEnv sv c.Pattern then
            match c.Guard with
            | Some g ->
                if toBoolV (evalExpr st caseEnv g) then evalExpr st caseEnv c.Body
                else evalMatch st env sv rest
            | None -> evalExpr st caseEnv c.Body
        else evalMatch st env sv rest

/// Try to match `scrut` against `pat`, binding variables into `env` as a side
/// effect. Returns whether the pattern matched (bindings are only consumed on a
/// full match, so partial bindings on failure are inert -- the caller discards
/// this scope).
and tryMatch (env: Env) (scrut: Value) (pat: IRPattern) : bool =
    match pat with
    | IRPatWild -> true
    | IRPatVar id ->
        envBind env id scrut |> ignore
        true
    | IRPatLit lit -> litMatches lit scrut
    | IRPatTuple pats ->
        match scrut with
        | VTuple els when els.Length = List.length pats ->
            List.forall2 (fun p v -> tryMatch env v p) pats (List.ofArray els)
        // A struct pattern keeps its field names (IRPatStruct) and is
        // handled below; this arm is what a genuinely POSITIONAL pattern over
        // a struct scrutinee means, and it stays because the compiled lane
        // decodes the same shape the same way (by declaration order).
        | VStruct (_, fields) when fields.Length = List.length pats ->
            List.forall2 (fun p (_, v) -> tryMatch env v p) pats (List.ofArray fields)
        | _ -> false
    | IRPatStruct (_, fieldPats) ->
        // BY NAME, not by position: `Point { y, x }` binds y to the y field
        // however the struct declared its order. The type name is not
        // re-checked -- typecheck already fixed the scrutinee's type, and a
        // struct value carries no sum-type tag to discriminate on.
        match scrut with
        | VStruct (_, fields) ->
            fieldPats |> List.forall (fun (fname, fpat) ->
                match fields |> Array.tryFind (fun (n, _) -> n = fname) with
                | Some (_, v) -> tryMatch env v fpat
                | None -> false)
        | _ -> false
    | IRPatCons (hp, tp) ->
        match scrut with
        | VTuple els when els.Length >= 2 ->
            // Blade has no 1-tuple -- `(x)` IS `x` -- so a pair's remainder is
            // the BARE element, not a one-element tuple. That is the rule
            // Lowering's `subBindingValue` applies to `let h :: t` and the one
            // TypeCheck types the leaf by; handing back `VTuple [|x|]` here
            // made `h :: t` on a pair a type-lie no compiled lane could
            // reproduce. A 1-element scrutinee has no remainder at all, so
            // cons does not match it.
            let tail = if els.Length = 2 then els[1] else VTuple (els[1..])
            tryMatch env (els[0]) hp && tryMatch env tail tp
        | _ -> false
    | IRPatVariant (_, tag, innerOpt, _) ->
        // Dispatch by tag (= hash constructorName), matching construction above.
        match scrut with
        | VVariant (_, vtag, payload) when vtag = tag ->
            match innerOpt, payload with
            | None, _ -> true
            | Some ip, Some pv -> tryMatch env pv ip
            | Some ip, None -> tryMatch env VUnit ip
        | _ -> false

/// G209 (round 4 wave 10 lane d; the lead ruling): A RANGE IS A VALUE whose
/// bounds are evaluated ONCE where the range expression is evaluated -- at the
/// operand stage of the map or fold that reads it, before any cell (and, for a
/// fold, before its seed). `lo..hi` lowers to `IRRange([hi - lo], Some lo)`:
/// lo is evaluated ONCE, then hi (source order), the extent their wrapping
/// difference, a negative one an EMPTY range; any other shape evaluates the
/// start first, then each extent. The twin of CodeGenExprSupport.rangeBoundLines.
and evalRangeBounds (st: InterpState) (env: Env) (ixs: IRIndexType list) (offset: IRExpr option) : int64 list * int64 option =
    let ev (e: IRExpr) = toI64 (evalExpr st env e)
    let clamp (n: int64) = if n < 0L then 0L else n
    match ixs, offset with
    | [ ix ], Some lo when (match ix.Extent with
                            | IRLit _ -> false
                            | IRBinOp (_, IRSub, _, lo2, _) -> lo2 = lo
                            | _ -> false) ->
        let hi = match ix.Extent with IRBinOp (_, IRSub, h, _, _) -> h | e -> e
        let lov = ev lo
        let hiv = ev hi
        ([ clamp (hiv - lov) ], Some lov)
    | _ ->
        let offv = offset |> Option.map (fun o -> match o with IRLit (IRLitInt n) -> n | _ -> ev o)
        let exts = ixs |> List.map (fun ix -> match ix.Extent with IRLit (IRLitInt n) -> n | e -> clamp (ev e))
        (exts, offv)

/// Evaluate a full tabulated key as ONE value. Literal tuples, tuple-valued
/// blocks, calls and variables all have the same contract. Partial sentinels
/// remain the read dispatcher's responsibility; they cannot become zero keys.
and evalFullTabulatedKey (st: InterpState) (env: Env) (rank: int) (key: IRExpr) : int64[] =
    let values =
        match evalExpr st env key with
        | VTuple vs when vs.Length = rank -> vs
        | (VInt _ | VInt32 _ | VNat32 _ | VNat64 _) as v when rank = 1 -> [| v |]
        | _ -> raise (InterpUnsupported "a tabulated access requires a full key")
    values |> Array.map (function
        | VInt n -> n
        | VInt32 n -> int64 n
        | VNat32 n -> int64 n
        | VNat64 n -> int64 n
        | _ -> raise (InterpUnsupported "a tabulated key requires integer coordinates"))

/// Read an already evaluated tabulated base. Core and the loop backend share
/// this dispatcher, so routing a sparse/compound value never evaluates its
/// base a second time (nor any key expressions inside that base).
// WALKER: evaluator -- evaluates one keyed read; a key it cannot classify as partial is evaluated whole by evalFullTabulatedKey, and any other base raises InterpUnsupported, safe because the differential reports it
and evalTabulatedIndex (st: InterpState) (env: Env) (value: Value) (indices: IRExpr list) : Value =
    let full rank (indexTypes: IRIndexType list) (read: int64[] -> int64 list -> Value) =
        match indices with
        | key :: trailing ->
            let coords = evalFullTabulatedKey st env rank key
            let concrete = trailing |> List.filter (function IRLit IRLitUnit -> false | _ -> true)
            if concrete.Length > indexTypes.Length - 1 then
                raise (InterpUnsupported "a tabulated read with more subscripts than the array has axes")
            read coords (concrete |> List.map (fun t -> toI64 (evalExpr st env t)))
        | [] -> raise (InterpUnsupported "a tabulated read requires a key")
    match value with
    | VCompound cv ->
        full cv.LeadRank cv.IndexTypes (ArrayOps.compoundRead cv)
    | VSparse sv ->
        let packed =
            match sv.LeadRank, indices with
            | 1, first :: rest when (match typeOf first with IRTTuple _ -> false | _ -> true) ->
                IRTuple [first] :: rest
            | _ -> indices
        let partial =
            match packed with
            | IRTuple coords :: trailing ->
                match classifyCompoundIndexTuple sv.LeadRank coords with
                | CompoundPartial (pinned, freePos) -> Some (pinned, freePos, trailing)
                | CompoundFull -> None
            | _ -> None
        match partial with
        | Some (pinned, freePos, trailing) ->
            if not trailing.IsEmpty then
                raise (InterpUnsupported "partial sparse indexing with supplied trailing indices")
            let pinnedVals = pinned |> List.map (fun (pos, c) -> (pos, toI64 (evalExpr st env c)))
            ArrayOps.sparsePartial sv pinnedVals freePos
        | None -> full sv.LeadRank sv.IndexTypes (ArrayOps.sparseRead sv)
    | _ -> raise (InterpUnsupported "a tabulated read requires a sparse or compound value")

/// Store order is RHS (already evaluated), base, key, then the trailing subscripts.
and private evalTabulatedStoreKey (st: InterpState) (env: Env) rank (extents: int64[]) indices =
    match indices with
    | key :: trailing ->
        let coords = evalFullTabulatedKey st env rank key
        if trailing.Length <> extents.Length then
            raise (InterpUnsupported "a tabulated store requires all trailing subscripts")
        let subscripts =
            trailing |> List.mapi (fun d t ->
                let i = toI64 (evalExpr st env t)
                if i < 0L || i >= extents[d] then
                    raise (InterpPanic ("BL8006", "index out of bounds", None, 0))
                i)
        coords, subscripts
    | [] -> raise (InterpUnsupported "a tabulated store requires a full key")

/// Replace the value a PLACE holds: a variable's cell, a field of a place, a
/// member of a tuple place, or one array element. A struct is a value (its C++
/// twin is copied by every binding, store and return), so a field write builds
/// a new struct and stores it where the old one stood; writing the shared
/// field array changed every other name of the struct (gap G766). An element's
/// array and subscripts are evaluated once, then read and written.
// WALKER: spine -- the places an assignment target is made of (a name, fields, tuple members, one subscript); default raises InterpUnsupported = "not a place", safe because the type checker admits no other target (TypeCheckSupport.assignRootName)
and private updatePlace (st: InterpState) (env: Env) (place: IRExpr) (update: Value -> Value) : unit =
    match place with
    | LVVar id ->
        match envTryFind env id with
        | Some cell -> cell.V <- update (forceValue st env cell.V)
        | None -> raise (InterpUnsupported "assignment to a field of an unbound variable")
    | LVField (obj, field) ->
        updatePlace st env obj (fun v ->
            match v with
            | VStruct (name, fields) ->
                match fields |> Array.tryFindIndex (fun (n, _) -> n = field) with
                | Some i -> VStruct (name, fields |> Array.mapi (fun k (n, x) -> if k = i then (n, update x) else (n, x)))
                | None -> raise (InterpPanic ("BL8003", $"no field '{field}' on struct", None, 0))
            | _ -> raise (InterpUnsupported "assignment to non-struct field target"))
    | IRTupleProj (obj, i, isFlat) ->
        updatePlace st env obj (fun v -> replaceProjected isFlat update v i)
    | IRIndex (arrExpr, indices, ty) ->
        let scope = envChild env
        let bindOnce (e: IRExpr) (v: Value) =
            let id = st.Builder.FreshId()
            envBind scope id v |> ignore
            IRVar (id, typeOf e)
        let arr = bindOnce arrExpr (forceValue st env (evalExpr st env arrExpr))
        let subscripts = indices |> List.map (fun e -> bindOnce e (evalExpr st env e))
        let element = IRIndex (arr, subscripts, ty)
        evalAssign st scope element (update (forceValue st env (evalExpr st scope element)))
    | _ -> raise (InterpUnsupported "assignment to non-struct field target")

/// Write `v` through an assignment target's cell. Locals write their existing
/// cell (aliasing/closure-visible); a struct field replaces the struct its
/// place holds (updatePlace).
and evalAssign (st: InterpState) (env: Env) (target: IRExpr) (v: Value) : unit =
    match target with
    | LVVar id ->
        match envTryFind env id with
        | Some cell -> cell.V <- v
        | None -> envBind env id v |> ignore
    | LVField (obj, field) ->
        updatePlace st env (IRFieldAccess (obj, field)) (fun _ -> v)
    | LVIndex (arrExpr, indices) ->
        // An array-valued RHS is a value at the store, including a deferred map.
        let v = forceValue st env v
        // Array element assignment: force the target array to concrete form, then
        // write through the coordinate path (ArrayOps.writeIndexed mutates in
        // place -- the C++ `arr[i][j]... = v` store for a dense target, the
        // canonical fold-then-store of CodeGen.renderIndexStore for a compact one).
        (match forceValue st env (evalExpr st env arrExpr) with
         | VArray ba ->
             let coords = indices |> List.map (fun e -> toI64 (evalExpr st env e))
             ArrayOps.writeIndexed ba coords v
         | VCompound cv ->
             let key, trailing = evalTabulatedStoreKey st env cv.LeadRank cv.TrailingExtents indices
             let r = ArrayOps.compoundLinearize cv key
             ArrayOps.writeTabulated cv.ElemType cv.Data r trailing v
         | VSparse sv ->
             let key, trailing = evalTabulatedStoreKey st env sv.LeadRank sv.TrailingExtents indices
             let r = ArrayOps.sparseLinearize sv key
             ArrayOps.writeTabulated sv.ElemType sv.Data r trailing v
         | _ -> raise (InterpUnsupported "IRAssign to non-array index target"))
    // a tuple's member, `w[0] = 5` (gap G863)
    | LVOther (IRTupleProj _) -> updatePlace st env target (fun _ -> v)
    | LVOther _ -> raise (InterpUnsupported "IRAssign to non-lvalue target")

/// Build the CSR VGroupKeys for `group_keys(keys...)`. `ty` picks the bucketing
/// regime -- Case 1 positional (Idx<N>: bucket = key value), Case 2 EnumIdx
/// (bucket = enum-list position), Case 3 dynamic (first-appearance); multi-key:
/// dynamic tuple-hash. Mirrors genGroupKeysBinding's dispatch.
///
/// Only a top-level BINDING carries that type in a record, so evalBinding reads
/// it off `b.Type`; a function-body let has no record and its caller (evalExpr's
/// IRLet arm) recovers the type from the scope instead -- groupKeysTypeInScope,
/// the twin of what genFuncBodyScoped's group_keys arm does. Either way an
/// IRTUnit (nothing found) lands on dynamic discovery, which is also what every
/// un-annotated key array gets.
/// The structural grouping's value: offsets are the run boundaries, the
/// member permutation is the identity over the source extent.
and private segmentsValue (offsets: int64 list) : Value =
    let offs = Array.ofList offsets
    let n = int (Array.last offs)
    VGroupKeys { Offsets = offs; Members = Array.init n int64; Coords = None }

/// The grid grouping's value: tile-major member order, each position carrying
/// its (i, j) coordinate (genSegmentsGridBinding's twin).
and private segmentsGridValue (bounds: int64 list list) : Value =
    let b0, b1 = Array.ofList (bounds[0]), Array.ofList (bounds[1])
    let coords = ResizeArray<int64 list>()
    let offs = ResizeArray<int64>()
    offs.Add 0L
    for t0 in 0 .. b0.Length - 2 do
        for t1 in 0 .. b1.Length - 2 do
            for i in b0[t0] .. b0[t0 + 1] - 1L do
                for j in b1[t1] .. b1[t1 + 1] - 1L do
                    coords.Add [ i; j ]
            offs.Add (int64 coords.Count)
    let n1 = b1[b1.Length - 1]
    let members = coords |> Seq.map (fun c -> c[0] * n1 + c[1]) |> Array.ofSeq
    VGroupKeys { Offsets = offs.ToArray(); Members = members; Coords = Some (coords.ToArray()) }

and private buildGroupKeysValue (st: InterpState) (env: Env) (keys: IRExpr list) (ty: IRType) : Value =
    let keyArrs =
        keys |> List.map (fun k ->
            match forceValue st env (evalExpr st env k) with
            | VArray a -> a
            // A compound (compact-view) key array scans its present cells in
            // compact order -- genGroupKeys reads `keys.data[__ki]` for
            // `__ki < keys.idx->cardinality` (sql-group-by/027).
            | VCompound cv -> ArrayOps.compoundToDense cv
            | _ -> raise (InterpUnsupported "group_keys: key operand is not an array"))
    // G283: every key component as long as the first (BL8011), the compiled
    // lanes' check before the key passes
    (match keyArrs with
     | k0 :: rest ->
         let n0 = if k0.Extents.Length = 0 then 0L else k0.Extents[0]
         for k in rest do
             if k.Extents.Length = 0 || k.Extents[0] <> n0 then
                 raise (InterpPanic ("BL8011", "co-iteration extent mismatch", None, 0))
     | [] -> ())
    let gkCase =
        if List.length keys > 1 then ArrayOps.GKDynamic
        else
            match ty with
            | IRTGroupKeys (outerIdx, _, enumValuesOpt) ->
                let ngroupsOpt =
                    match outerIdx.Extent with IRLit (IRLitInt n) -> Some (ArrayOps.cellCount n) | _ -> None
                match ngroupsOpt, enumValuesOpt with
                | None, _ -> ArrayOps.GKDynamic
                | Some ng, None -> ArrayOps.GKPositional ng
                | Some _, Some values -> ArrayOps.GKEnum (values |> List.map enumValueToValue |> Array.ofList)
            | _ -> ArrayOps.GKDynamic
    VGroupKeys (ArrayOps.buildGroupKeys keyArrs gkCase)

// Defer-aware top-level binding driver (formalism 4).

/// Evaluate one top-level binding into a runtime value, reproducing
/// CodeGen.genBinding's defer-vs-materialize-vs-loop-object decision so the
/// interpreter's cell contents stay in lock-step with the C++ twin and Print:
///   * `method_for` / `object_for`        -> VLoopObj (pure provenance, no force);
///   * a combinator/compose/parallel/...  -> VDeferred(binding.Value, env), NOT
///     evaluated, exactly the DeferredComputations entry genBinding records;
///   * everything else -> eager `evalExpr` (scalars, structs, tuples, array
///     literals, IRCompute forces, reductions, ...), as in M0.
/// Run.execProgram calls this once per binding, in module order, so
/// shouldDeferBinding sees every earlier binding's cell already populated,
/// coinciding with computeDeferredIds' fold.
let rec evalBinding (st: InterpState) (env: Env) (b: IRBinding) : Value =
    match b.Value with
    | IRMethodFor _ | IRObjectFor _ ->
        VLoopObj { Provenance = b.Value; Captured = env }
    // group_keys is intercepted HERE (not in the generic eager path) because the
    // Case-1/2/3 bucketing needs the binding's declared IRTGroupKeys type, which
    // the bare IRGroupKeys node does not carry.
    | IRGroupKeys keys ->
        buildGroupKeysValue st env keys b.Type
    // segments(A): the structural grouping -- static offsets, identity
    // members (docs/plans/structural/07 §3.2; genSegmentsBinding's twin).
    | IRSegments (offsets, _) -> segmentsValue offsets
    | IRSegmentsGrid bounds -> segmentsGridValue bounds
    // reading A (BLADE_INTERP_READING=binding): evaluated here, at the binding
    | v when st.Reading = ReadingAtBinding && shouldDeferBinding env b.Type v ->
        forceAtBinding st (VDeferred (b.Value, env))
    | v when shouldDeferBinding env b.Type v ->
        VDeferred (b.Value, env)
    // A let chain whose final value defers (CodeGen.genLetChainBinding emits
    // the inner lets, then defers the final value under the binding's name):
    // bind the inner lets, then classify the final value as the binding.
    // A grouping whose key array was written in place is such a chain too: its
    // regime is on the binding (IRLift binds the key array first).
    | v when letChainDefers env b.Type v || (snd (peelLetChain v)).IsIRGroupKeys ->
        let (lets, finalExpr) = peelLetChain v
        evalExpr st env (wrapLets lets (IRLit IRLitUnit)) |> ignore
        evalBinding st env { b with Value = finalExpr }
    | _ ->
        // Force after eager evaluation: evalExpr's unconditional-defer arms
        // (e.g. a scalar `<|>` choice) can hand back VDeferred even when the
        // BINDING is classified eager -- the compiled binary materializes such a
        // binding inline, so the interpreter must too, or a scalar cell ends up
        // holding a suspension that Print (which never forces) chokes on.
        // (a literal's row messages give the BLADE name, as the C++ lane's do)
        let value =
            forceValue st env (match b.Value with
                               | IRArrayLit (elements, arrType) -> evalArrayLitNamed st env b.Name elements arrType
                               | v -> evalExpr st env v)
        // Copy semantics for assignable top-level array bindings whose
        // initializer references an existing array (`let U = Z`) -- the
        // differential twin of genVarAliasBinding's mut-copy path (every
        // non-static let is assignable, IRBinding.IsMutable). Every storage
        // class copies, ragged and dependent-index stores included.
        match b.Value, value with
        | IRVar _, VCompound cv when b.IsMutable || Set.contains b.Id st.MutableArrayLets ->
            VCompound { cv with Data = copyStore cv.Data }
        | IRVar _, VSparse sv when b.IsMutable || Set.contains b.Id st.MutableArrayLets ->
            VSparse { sv with Data = copyStore sv.Data }
        | IRVar _, VArray ba when b.IsMutable || Set.contains b.Id st.MutableArrayLets ->
            VArray (copyBladeArray ba)
        // A scalar binding holds its DECLARED width (`int32_t mx =
        // 2147483647L`, `float a = ...`).
        | _ -> coerceScalarTo b.Type value

// Public call entry.

/// Invoke a callable with no closure captures -- the entry point Run.fs uses for
/// top-level functions (source-level functions never capture). Lifted lambdas
/// that DO capture are applied through evalExpr's IRApp path, which threads the
/// VClosure's captured cells into evalCall.
let callCallable (st: InterpState) (callable: IRCallable) (args: Value list) : Value =
    evalCall st callable Map.empty args
