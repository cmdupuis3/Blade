// The optimizer's plan TYPES (deep review 2, K8): every record and union a plan table holds, moved
// here byte for byte from the plan-family files (Optimize<Family>.fs) so that the one per-compilation
// object of plan tables can name them. The families' planners and table accessors stay in their files.
module Blade.OptimizePlans

open Blade.Types
open Blade.IR

// ---- moved from OptimizeHoist.fs -----------------------------------------------

/// Where a callable the hoist MINTS is located (gap G151). A runtime guard
/// with no span of its own (an empty fold's BL8003, a key check) is located at
/// the declaration being emitted (CodeGenState.declPanicArgs); a minted
/// callable has no recorded span, so its guards printed no `-->` where the
/// per-cell evaluation printed one. The REWRITTEN kernel, and a helper whose
/// kernel the compiled lanes call per cell, are located as the kernel; a helper
/// whose kernel is inlined, as the declaration the nest stands in.
type HoistDeclSource =
    | LocatedAsCallable of IRId
    | LocatedAsBinding of IRId

// ---- moved from OptimizeHotRow.fs ----------------------------------------------

// --- Round-2 cell epilogues: the planner types (LANE-NEUTRAL) ---------------
//
// These records hold IR-level facts only: no emitter type (OrbitFold,
// CodeGenExprSupport, EmitLlvm) appears here, because this file compiles
// before every emitter. Each lane resolves its own form at emission (which
// licence the fold carries in THIS build, whether the producer is threaded)
// and records the applied / declined outcome under `cell-epilogue` v1.

/// The per-cell term of a cell chain: the fold of `c * c` (a self-dot:
/// `prodsum(row, row)`, `lambda(w) -> w * w`) or of `c` itself. Seed +0 in
/// both (the IIFE's `T __ps = 0`, blade_fold's zero lanes).
type CellTerm =
    | Square
    | Plain

/// The compact (orbit-class) producer kinds a row-class epilogue serves.
type CompactKind =
    | CompactSym       // SymIdx: inclusive simplex, weight-1 diagonal class
    | CompactAntisym   // AntisymIdx: strict simplex, no stored diagonal

/// B3's candidate (compact rank-2 producer whose logical walk the orbit-class
/// fold would take): recorded by the planner, RESOLVED at emission -- each
/// lane calls its own orbit recognizer on `ConsumerValue` (the C++ lane:
/// Blade.OrbitFold.recognise) and declines when it does not answer `Orbit`.
/// Facts only; no OrbitPlan (OrbitFold compiles after this file).
type CompactRowsCandidate = {
    /// The compact producer's let id.
    ProducerId: IRId
    Kind: CompactKind
    /// The compact group's rank (2 in v1).
    Rank: int
    /// The consumer folds' let ids (outermost first).
    ConsumerIds: IRId list
    /// The consumer's whole value (the nested logical walk), for the
    /// emission-time recognizer.
    ConsumerValue: IRExpr
    /// The fold levels' seeds (outermost first), as IR.
    Seeds: IRExpr list
}

/// Which schedule a hot-row plan is.
type HotRowForm =
    /// A rank >= 2 producer whose ROW map a later fold consumes (M13): the
    /// row's fold behind each produced row, into a rank-1 row-sum array.
    | RowFold
    /// A rank-1 flat producer whose CELL map a later fold consumes (B1): the
    /// fold's lane state (licensed, P1) or ordered chain (repro, P2) fed
    /// behind the producer's own stores -- per Path B chunk when both the
    /// producer and the fold are threaded. `RowMap` is then the cell map
    /// `method_for(P) <@> g`, `CellChain` g's term.
    | ChunkFold
    /// A compact rank-2 producer's per-row orbit-class partials (B3; the
    /// recognition is W1-C's, at emission).
    | CompactClassRows of CompactRowsCandidate

/// One scheduled producer / row-fold pair.
type HotRowPlan = {
    /// The schedule (RowFold for every pre-round-2 plan).
    Form: HotRowForm
    /// The row kernel's / cell kernel's term when it is a +0-seeded
    /// dot-class fold of the row's own cells (`prodsum(row, row)`, `w * w`,
    /// `w`) AND BLADE_CELL_EPILOGUE is on: the emitters may then advance the
    /// fold per cell inside the producer (B2r chain interleave, B1). None =
    /// the row's fold stays one call on the finished row.
    CellChain: CellTerm option
    ProducerId: IRId
    ConsumerId: IRId
    /// The row-sum array: a FRESH id both emitters bind to a rank-1 pool of
    /// the fold kernel's accumulator type over the producer's leading axis.
    /// Never appears in the IR tree; the table is its only home.
    RowSumId: IRId
    RowSumType: IRType
    /// The consumer's row map (`method_for(P) <@> rowKernel`), its one leaf.
    RowMap: ApplyInfo
    FoldKernel: IRExpr
    Seed: IRExpr
    ProducerName: string
    ConsumerName: string
    /// The C++ lane's handshake: the row-sum array's emitted name, written by
    /// the nest emitter when it actually placed the epilogue (a dispatched,
    /// flat, sliced or collapse-pragma nest never does), read by the
    /// consumer's emission to choose between the row-sum fold and the
    /// two-pass form. Cleared at each producer emission and after consumption,
    /// so reused let ids in shape specializations cannot reuse a stale buffer.
    EmittedCpp: string option ref
}

/// B2r for a recursion (round-2 cell epilogues): a row-fold-fusion step whose
/// per-row fold is `prodsum(row, row)` and whose row is written by ONE
/// slice-write-fused cell loop. The IR is unchanged (the interpreter keeps
/// the spec); an emitter that recognizes the loop advances the row's chain
/// per cell inside it -- the same `+=` of the same products in the same
/// ascending order from the same +0 -- and binds the fold let to the chain.
type CellFoldEntry = {
    /// The cell loop's IRForRange variable (the table key).
    CellLoopVar: IRId
    /// The trajectory buffer; the loop's final statement stores
    /// `Buffer[StepVar][CellLoopVar] = StoredVar`.
    BufferId: IRId
    StepVar: IRId
    /// The let the loop body stores (the cell's value, one scalar local).
    StoredVar: IRId
    /// The fold let `FoldLetId = prodsum(row, row)` the chain replaces, and
    /// the row-view let before it.
    FoldLetId: IRId
    RowLetId: IRId
    Term: CellTerm
    Subject: string
    /// Emission handshake (C++): the chain accumulator's name, set by the
    /// cell loop when it emitted the chain, read and CLEARED by the fold let.
    /// A loop that did not emit the chain leaves it None, and the fold let
    /// renders its prodsum unchanged (the fallback is atomic).
    EmittedCpp: string option ref
    /// The LLVM lane's twin of the handshake (the chain's SSA accumulator).
    EmittedLlvm: string option ref
}

/// The row fold a threaded step carries (attached by row-fold fusion when it
/// fuses the recursion's row consumer): the row-view let, the fold let
/// `FoldLetId = K(row)`, the accumulator the time chain updates, the let
/// holding that update `acc <- F(acc, p)`, and K's cell term when K is the
/// self-dot (`prodsum(row, row)` -- the only row kernel whose licensed form
/// a per-worker chunk partial reproduces; any other K folds complete rows).
type RecStepFold = {
    RowLetId: IRId
    FoldLetId: IRId
    AccId: IRId
    AssignLetId: IRId
    Term: CellTerm option
    /// The OUTER fold kernel F carries its own `where omp`: the request that
    /// licenses evaluating K on complete rows in PARALLEL after the team
    /// (G35's row-slot gate); without it the post-pass folds rows serially.
    OuterRequest: bool
    /// K or F demands reproducible evaluation (`where repro`): the licensed
    /// partial form is never taken for this fold.
    StrictOnly: bool
}

/// Wave 3 (E-G5, bench gap G5): a slice-write-fused CELL loop whose root map
/// carried a `where omp` request over the row, with the facts a persistent
/// team over the recursion's steps needs -- the time loop's variable and
/// start, the buffer, the row extent -- proved by `fuseSliceWritesModule`
/// (every trajectory read is the cell being written, of a strictly earlier
/// row). The IR is the ordinary sequential loop (the interpreter and the
/// LLVM lane run it as is); the C++ lane's `genForRangeBinding` emits the
/// time loop as ONE team with fixed contiguous x ownership and no per-step
/// synchronization when it finds the entry under the time loop's variable.
type RecStepEntry = {
    /// The cell loop's IRForRange variable (one table key).
    CellLoopVar: IRId
    /// The enclosing time loop's variable (the other key) and its start.
    StepVar: IRId
    StepLo: int64
    BufferId: IRId
    /// The row extent (the cell loop runs 0..Cells).
    Cells: int64
    Subject: string
    /// The requesting kernel, by the name the program wrote (for the census).
    KernelName: string
    /// Set by row-fold fusion when the recursion's row consumer is fused
    /// into the loop; None = the trajectory is only stored.
    Fold: RecStepFold option ref
    /// Emission handshake (C++): the chunk bounds the time loop's region
    /// hands the cell loop (`__rlo`, `__rhi`), set around the body's
    /// rendering and cleared after; None = the plain 0..Cells loop.
    ChunkBounds: (string * string) option ref
    /// Set by the C++ time-loop emitter when it DECIDED the loop (threaded or
    /// declined with its census line); an entry still unset when the program
    /// is assembled names a request the emitters never saw (the loop reached
    /// an emitter without the hook), and the assembly prints its census.
    Decided: bool ref
}

// ---- moved from OptimizeEpilogueLegs.fs ----------------------------------------

/// One input leg riding a producer's loop.
type EpilogueLeg = {
    /// The leg's position among the join's leaves (its tuple slot).
    Slot: int
    /// The producer operand the leg folds: its position in the producer's
    /// `Arrays` (its pool in the flat sweep) and its id.
    OperandPos: int
    OperandId: IRId
    /// The leg's fold kernel and seed, as the join carries them.
    Kernel: IRExpr
    Seed: IRExpr
    /// The leg's accumulator (result) type and the operand's element type.
    ElemType: IRType
    OperandElem: IRType
    /// The leg's OWN reorder licence in this build (planning view; each
    /// emitter re-derives it from its own predicate).
    Licensed: bool
    Name: string
    /// The LLVM lane's handshake: a fresh id the producer binds in its slot
    /// table and the join reads (never in the IR tree).
    SlotId: IRId
}

type EpilogueLegPlan = {
    ProducerId: IRId
    JoinId: IRId
    Legs: EpilogueLeg list
    ProducerName: string
    Subject: string
    /// The call the sibling pass inlined one level FOR this plan (`kernel(x,
    /// y)`), None when the producer was already in the region.
    InlinedCall: string option

    /// C++ handshake: per leg (slot order) the published name and whether it
    /// is a lane partial (true: the join applies seed + combine) or the
    /// finished chain (false). Set by the producer's flat sweep when it
    /// carried the legs, read and CLEARED by the join.
    EmittedCpp: (string * bool) list option ref
    /// An emitter recorded this plan's per-lane outcome already.
    DecidedCpp: bool ref
    DecidedLlvm: bool ref
}

// ---- moved from OptimizeMemberHoist.fs -----------------------------------------

/// One planned membership hoist (`planMembershipHoist`, below): the structure
/// over set `SetId` built before host `HostId`, read by the probes of `SetId`
/// in the host's kernels `Kernels` (and in the host's own emission, where a
/// lane inlines those kernels). Defined here, ahead of compaction fusion,
/// which reads it: the plan is the PROOF INPUT of T4c's membership-probe
/// certificate (`Admission` is the planner's own five-party record).
type MemberHoistPlan = {
    HostId: IRId
    HostName: string
    SetId: IRId
    SetName: string
    Kernels: Set<IRId>
    /// 0 = the chooser, 1 / 2 / 3 = BLADE_MEMBER_HOIST=linear / bitmap / hash.
    Forced: int
    /// The admission record (`membershipAdmits`' matrix) that let it through.
    Admission: string
    /// G185 (b): admitted, but NOTHING is built -- a literal set of at most
    /// 16 keys keeps the as-written scan. Only the admission readers
    /// (`admittedOf`: compaction fusion's probe certificate) see it; every
    /// build / probe / ownership reader (`plansOf`, `tryProbe`, `all`) skips it.
    ScanOnly: bool
}

// ---- moved from OptimizeCompaction.fs ------------------------------------------

/// T4a's C++ handshake: what the mask pass gathered into, published by the
/// mask's emission and read by the compound's.
type CompactionGatherCpp = {
    /// The value buffer (`new T[n + 1]`; nullptr until the guard holds).
    Compact: string
    /// The kept-position buffer, when the table is built.
    Pos: string option
    /// `None`: the single pass ALWAYS ran (static n within the cap). `Some
    /// g`: a run-time test -- the compound runs B4's pass itself when `g`
    /// is false.
    Guard: string option
    /// The in-pass chains (accumulator, kernel wrapper), so the compound's
    /// fallback pass feeds the same accumulators.
    Feeds: (string * string) list
}

/// The LLVM lane's twin: pool slots (alloca'd `ptr`), the count slot, the
/// run-time guard (an i1 register computed before any branch), and the
/// in-pass chain accumulators with their fold callables' plan ids.
type CompactionGatherLlvm = {
    DstSlot: string
    PosSlot: string option
    CountSlot: string
    Guard: string option
    Feeds: (IRId * string) list
}

/// T4c's C++ handshake: what the shared selection's ONE pass filled (at the
/// mask under `gather`, else at the first companion), published by that site
/// and adopted by every companion.
type SharedSelectionCpp = {
    /// The shared `compound_index_t<1>*` once the first companion built it.
    Index: string option
    /// Each companion's compact value buffer (compound id -> C++ variable).
    Compacts: Map<IRId, string>
    /// The kept-position buffer, when any companion demands the table.
    Pos: string option
    /// T4a's run-time cap guard (the first companion runs the joint B4 pass
    /// itself when it is false).
    Guard: string option
    /// The in-pass chains (accumulator, kernel wrapper, the companion buffer
    /// it reads), so a fallback pass feeds the same accumulators.
    Feeds: (string * string * string) list
    /// The single pass ran in the mask pass (T4a), not at the first companion.
    AtMask: bool
}

/// The LLVM lane's twin: pool slots (alloca'd `ptr`) per companion, the
/// position slot, the count slot, the run-time guard, the in-pass chains
/// (fold plan id, accumulator, the companion's pool slot).
type SharedSelectionLlvm = {
    DstSlots: Map<IRId, string>
    PosSlot: string option
    CountSlot: string
    Guard: string option
    Feeds: (IRId * string * IRId) list
    AtMask: bool
    /// The first companion completed the selection (the pools are filled).
    Ready: bool
}

/// T4c: ONE selection for every `y_j = compound(c_j, keep)` over the same
/// let-bound rank-1 mask (each c_j over the mask source's index space). The
/// plan OWNS the index: built once (counted in the mask pass; its kept
/// positions, when demanded, filled by the one joint pass), shared by every
/// companion's Compound wrapper, freed once -- every companion owns only its
/// own compact data store (`deallocate_compound_shared_index`), the index's
/// single index-only free is registered with the LAST companion.
type SharedSelection = {
    MaskId: IRId
    MaskName: string
    /// The companions in declaration order: (compound id, compound name,
    /// dense source id).
    Members: (IRId * string * IRId) list
    /// Each companion's element type (compound id -> element).
    ElemTypes: Map<IRId, IRType>
    /// The union of the companions' position demands (T4b census per
    /// companion: one keyed read anywhere keeps the shared table).
    PositionsNeeded: bool
    /// The joint gather runs in the mask pass (T4a, `gather`, J <= 4, every
    /// source bound before the mask, within sel_cap).
    GatherAtMask: bool
    StaticN: int64 option
    /// sel_cap as a cell count over EVERY companion buffer and the positions.
    SelCapCells: int64
    BuiltCpp: SharedSelectionCpp option ref
    BuiltLlvm: SharedSelectionLlvm option ref
}

/// The fused compaction of one `let y = compound(x, keep)` over a let-bound
/// rank-1 `keep = mask(x, pred)`.
type CompactionPlan = {
    MaskId: IRId
    MaskName: string
    CompoundId: IRId
    CompoundName: string
    SourceId: IRId
    /// T4b: build the kept-position table (a consumer demands it, the census
    /// could not prove otherwise, or the `b4` mirror).
    PositionsNeeded: bool
    /// T4a: the gather runs in the mask pass (subject to `SelCapCells`).
    GatherAtMask: bool
    /// T4a's static extent, when the source's is a literal (the cap was then
    /// decided at plan time and the emitters take the single pass outright).
    StaticN: int64 option
    /// The selectivity cap as a cell count: the single pass is taken iff
    /// n < SelCapCells, i.e. (n + 1) x (bytes per cell over every buffer)
    /// <= sel_cap -- the product checked by division, never overflowing.
    SelCapCells: int64
    /// The C++ lane's handshake: the mask emitter's count variable, written
    /// when it actually counted (its rank-1 callable arm), read by the
    /// compound's emission to choose the fused pass. Reset by the mask's
    /// emission, so a second emission of the same program starts clean.
    CountCpp: string option ref
    /// The LLVM lane's twin: the alloca slot holding the count.
    CountLlvm: string option ref
    /// T4a: what the mask pass gathered (reset with the count).
    GatherCpp: CompactionGatherCpp option ref
    GatherLlvm: CompactionGatherLlvm option ref
    /// T4c: the shared selection this compound is a companion of (every
    /// companion's plan carries the SAME record and the same count refs).
    Shared: SharedSelection option
}

/// The fused fold `reduce(y * y, (+))` of one compound `y`: the lifted map
/// let (`MapId`, the anonymous `y * y` the fold forces today) is never
/// materialized; the fold reads `y`'s buffer.
type CompactionFoldPlan = {
    MapId: IRId
    CompoundId: IRId
    CompoundName: string
    /// The binding hosting the fold (`checksum`).
    HostName: string
    FoldKernel: IRExpr
    /// The compaction of `y` is fused and `y` is never assigned, so the
    /// compaction pass MAY feed the serial chain (B4c); whether it does is
    /// the emitter's call (the serial form only), published below.
    InPass: bool
    /// Each lane's handshake: the accumulator the compaction pass fed the
    /// chain into (B4c), when it did. Reset by the compound's emission.
    EmittedCpp: string option ref
    EmittedLlvm: string option ref
}

// ---- moved from OptimizeEquiJoin.fs --------------------------------------------

/// How the right keys are bucketed (the plan's statement; the run-time
/// chooser in blade_member.h decides the actual form from (M, lo, hi)).
type EquiJoinKeyRegime =
    /// The right key's element type is a positional index type `Idx<K>`
    /// (static K <= 2^20): the counting sort over the keys' [lo, hi] is
    /// forced (span <= K for every well-typed cell; a cell outside [0, K)
    /// still buckets correctly -- the span is measured, never assumed).
    | JoinPositional of k: int64
    /// Plain Int64 keys: the counting sort when the span is within
    /// max(4 M, 4096) cells (and 2^26), else the open-addressing hash.
    | JoinDynamic

type EquiJoinPlan = {
    CompoundId: IRId
    CompoundName: string
    /// The four stored sources as IR references: keys (a0, b0) and payloads
    /// (a1, b1); "left" is the mask's FIRST outer-product operand (the major
    /// axis of J's lex order), "right" its second.
    LeftKey: IRExpr
    RightKey: IRExpr
    LeftPay: IRExpr
    RightPay: IRExpr
    LeftKeyName: string
    RightKeyName: string
    /// pk, the payload kernel (a callable reference), applied as pk(a1[i], b1[j]).
    PayloadKernel: IRExpr
    KeyRegime: EquiJoinKeyRegime
    /// A CONJUNCTIVE key kernel (round 4 wave 4 D3, ST15: `l == r && q(l, r)`,
    /// any conjunct order, every residual conjunct a pure total scalar of the
    /// two key cells): the key kernel itself, re-evaluated on each MATCHED pair
    /// (where its equality conjunct holds) in the counting pass and the probe;
    /// None = the plain `l == r`.
    Residual: IRExpr option
    /// The C++ emission placed it (set by genEquiJoinBinding).
    EmittedCpp: bool ref
}

// ---- moved from OptimizeCompactRows.fs -----------------------------------------

/// One scheduled compact producer / orbit-fold consumer pair.
type CompactRowPlan = {
    ProducerId: IRId
    ProducerName: string
    ConsumerId: IRId
    ConsumerName: string
    /// The consumer's `IRReduceCompute (comp, kernel, seed)` -- the input the
    /// emitters hand OrbitFold.recognise at the producer.
    ConsumerComp: IRExpr
    ConsumerKernel: IRExpr
    ConsumerSeed: IRExpr
    /// The bindings that DOMINATE the producer (bound before it in its own
    /// chain, the enclosing function's parameters, the module bindings ahead
    /// of the enclosing top-level binding). The epilogue evaluates the cell
    /// body at the producer, so every free variable of that body must be one
    /// of these (`CompactRowTable.bodyDominated`, checked at emission).
    DominatingIds: Set<IRId>
    /// The C++ lane's handshake: the per-row class arrays' names (accumulator
    /// order), written when the nest placed the epilogue; read by the consumer.
    EmittedCpp: string list option ref
    /// The LLVM lane's twin: the class pools' pointer registers.
    EmittedLlvm: string list option ref
    /// Set by the C++ producer side when it recorded its own decline, so the
    /// consumer does not add a second, vaguer one.
    DeclinedCpp: bool ref
}

// ---- moved from OptimizeOrbit.fs -----------------------------------------------

module OrbitActionTypes =
    /// What the planner proved about one earlier top-level binding the
    /// action reads: its producer (`Ok` how it is stored, or the first
    /// failure) and the bindings between it and the action (`Ok` their count,
    /// or the first writer).
    type ReadAudit =
        { Name: string
          Producer: Result<string, string>
          Between: Result<int, string> }
    type Audit =
        { /// The consumer / fold-kernel / seed verdicts (None = no write), in
          /// that order of report.
          Consumer: string option
          Reads: Map<IRId, ReadAudit> }

// ---- moved from OptimizeGroupAgg.fs --------------------------------------------

/// The grouping's bucketing regime (the three kept apart).
type GroupAggRegime =
    | GaPositional of groups: int64
    | GaEnum of values: int64 list
    | GaDynamic

/// One state machine.
type GroupAggKind =
    | GaSeeded of kernel: IRExpr * seed: IRExpr
    | GaUnseeded of kernel: IRExpr
    | GaProdSum
    | GaCount

/// One peel's state.
type GroupAggState = {
    PeelId: IRId
    PeelLabel: string
    Kind: GroupAggKind
    /// The stored value sources read at each row (one for a reduce, two for
    /// a prodsum -- the product's operand order -- none for a count).
    Sources: IRExpr list
    /// The state's (the peel output's) element type: Float64 or Int64.
    Elem: ElemType
    /// The peel kernel's frame name (the backtrace line its empty check keeps).
    KernelFrame: string
}

type GroupAggPlan = {
    GkId: IRId
    Subject: string
    FuncId: IRId
    Regime: GroupAggRegime
    Key: IRExpr
    States: GroupAggState list
    GroupBys: Set<IRId>
    Admission: string
    /// Placement handshakes: set by each lane's group_keys emission (true =
    /// it emitted the one pass), read by that lane's group_by and peel
    /// emissions, which take the planned forms only after it.
    EmittedCpp: bool ref
    EmittedLlvm: bool ref
}

// ---- moved from OptimizeStreaming.fs -------------------------------------------

module StreamGroupFoldTypes =
    /// `Extra`: the LATER peels (D2 / G143 item 1), folded in the first
    /// peel's run loop; `ExtraDone`: their C++ names, published by the first
    /// peel's emission (each later peel then emits a comment only).
    type Plan = { GroupId: IRId; SourceId: IRId; PeelId: IRId; MaxRun: int64; Evidence: string list; Emitted: bool ref
                  Extra: (IRBinding * ApplyInfo) list; ExtraDone: Set<string> ref }

module MaskReplayTypes =
    type Plan = { MaskId: IRId; CompoundId: IRId; SourceId: IRId; Predicate: IRExpr; Evidence: string list; Replayed: (string * string) option ref }

module KeyedProjectionTypes =
    type Plan = { ReadId: IRId; Cells: int64 list; Evidence: string list; Emitted: Map<int64, string> ref }

type SinkStreamPlan =
    { ProducerId: IRId
      ProducerName: string
      WriteId: IRId
      Apply: ApplyInfo
      Kernel: IRCallable
      Extent: int64
      /// Cells per block of the bounded buffer.
      Block: int64
      /// A Float element: the BL8015 validation pass runs first.
      Validate: bool
      Evidence: string list
      /// Set by the C++ emitter at the producer's site when it omitted y
      /// (it re-checks renderability there); the write site streams only then.
      Taken: bool ref }

// ---- moved from OptimizeAssemblyDest.fs ----------------------------------------

type AssemblyDestPlan =
    { ProducerId: IRId
      ProducerName: string
      AssemblyId: IRId
      AssemblyName: string
      /// The producer's operands (named stored arrays of the producer's shape)
      /// and its resolved cellwise kernel.
      Operands: IRExpr list
      Kernel: IRCallable
      Evidence: string list
      /// Set by the C++ emitter at the producer's site when it omitted the
      /// temporary (it re-checks renderability there); the assembly fuses only then.
      Taken: bool ref }

// ---- OptimizeRowDest.fs ---------------------------------------------------------

/// A recursion step whose final map writes the trajectory's row itself.
type RowDestPlan =
    { /// The step function: it takes the row as one more argument.
      Callee: IRId
      /// The step function is named elsewhere too: it keeps its signature, and this
      /// call goes to its second body `__into_<f>` (CodeGenSmallStorage).
      Second: bool
      /// The result is a computed map of the loop's own body, no call: its declaration
      /// takes the row's storage (Callee names nothing then).
      Inline: bool
      /// `let s = step(..)` and the copy loop's let right behind it.
      SliceLet: IRId
      CopyLet: IRId
      /// The row written, a view of the trajectory (`BUF(n)` or its ring slot).
      Row: IRExpr
      Subject: string
      CalleeName: string
      Cells: int64 list
      /// Set by the C++ time loop's emitter before it renders the call: only
      /// then does the call pass the row, and the copy and the free are dropped.
      Taken: bool ref }

// ---- moved from OptimizeSiblingMaps.fs -----------------------------------------

type SiblingMapKind =
    /// plain dense co-iterations over one cell space of `cells` cells: one
    /// flat sweep
    | SibFlat of cells: int64
    /// rank-1 single-slot dense halo walks over ONE inner axis of `baseExtent`
    /// cells: one walk over the union of the members' centres, peeled into
    /// segments by member domain
    | SibHalo of inner: string * baseExtent: int64
    /// rank-1 single-slot dense halo walks of IDENTICAL geometry whose window
    /// reads all go to ONE streamed Zarr variable (`source`, a provider read
    /// binding) over a chunked axis (round 4 wave 4, E1 / gap G106): the C++
    /// segment route runs ONE run loop -- one window, one chunk cache, one
    /// read and BL8015 scan per run -- and every member's kernel per run
    | SibHaloStream of inner: string * baseExtent: int64 * source: IRId

type SiblingMapGroup = {
    GroupId: int
    Region: string
    /// the members' let / binding ids, in spine order
    Members: IRId list
    Names: string list
    Kind: SiblingMapKind
    /// per member: the first centre of its walk (halo; 0 for flat) and its
    /// output extent (cells)
    Starts: int64 list
    Extents: int64 list
    /// every member requests the same thread licence (all or none)
    Omp: bool
    Evidence: string list
    /// the members' applies as planned (the emitters' preflight rebuilds each
    /// member's nest record from them before suppressing any loop)
    Applies: ApplyInfo list
}

/// OptimizeBlockedSweep.fs: the stored maps whose loops run inside a reduction
/// join's, a block at a time.
type BlockedSweepPlan =
    { /// The join's let / binding id.
      Consumer: IRId
      /// The maps' ids, in spine order.
      Producers: IRId list
      Names: string list
      Subject: string
      Cells: int64
      Evidence: string list }

// ---- moved from OptimizeSort.fs ------------------------------------------------

type SortFormPlan = {
    /// The key callable's id (the side-table key).
    KeyId: IRId
    /// The operand is a single-slot plain rank-1 range and the identity form
    /// is admitted.
    Identity: bool
    /// The key cache is admitted.
    KeyCache: bool
}

type SortTerminalPlan = {
    SortId: IRId
    FoldId: IRId
    FoldName: string
    Kernel: IRExpr
    Seed: IRExpr option
    Evidence: string list
    /// The sort site's handshake: the accumulator's C++ name, published only
    /// when the terminal form was emitted (reset at every sort emission).
    Fed: string option ref
}

// ---- moved from OptimizeJoinAgg.fs ---------------------------------------------

type JoinAggPlan = {
    JoinId: IRId
    JoinName: string
    /// The fold bindings, in program order (the last one frees the CSR).
    Folds: IRId list
    /// ST15 (lane H, G128): a fold over `compound(J, mask(J, p))` -- fold id
    /// -> the payload predicate p, applied to each pair's payload on the
    /// probe (the selected cells in J's lex order).
    Filtered: Map<IRId, IRExpr>
    /// The masks over J and the compounds over them that the filtered folds
    /// replace: never emitted (nothing else reads them; not printed).
    Elided: IRId list
    /// The folds the counting pass at J's site feeds: (id, kernel, seed, type). Their
    /// kernels are closed, pure and total (the hash join's census) and their
    /// seeds literals, so running them there is unobservable; each keeps its
    /// own site for the empty test. The other folds walk the probe again.
    Shared: (IRId * IRExpr * IRExpr option * IRType) list
}

// ---- moved from OptimizeStreamGroup.fs -----------------------------------------

type StreamFold = {
    Id: IRId
    Name: string
    Kernel: IRExpr
    Seed: IRExpr option
}

type StreamGroupAggPlan = {
    GroupById: IRId
    GroupByName: string
    Folds: StreamFold list
}

// ---- OptimizePrivateMemo.fs (private-memo v1, decision-6 round, lead ruling L13) ----

/// How one PRIVATE use of a memoized map (a use inside a callable body the
/// callable's call evaluates privately) reads the map: the emitters' split
/// between reading the slot IN PLACE and handing out a COPY of it.
type PrivateMemoUseKind =
    /// A subscript `g(i, ..)`, `contains(g, x)`, or `g` as a call head: one
    /// cell read; the slot is read in place.
    | MemoPositionalRead
    /// An extent read of a run-time extent (it forces the map, G234); in place.
    | MemoRunTimeExtent
    /// An operand of a traversal (`method_for(.., g, ..) <@> k`) or of a
    /// `prodsum` in the body: read cell by cell, never written; in place.
    | MemoOperand
    /// A whole-array argument of a RESOLVED callee that writes no parameter
    /// (the shared write summary) and returns no storage; in place.
    | MemoArgument
    /// A fold over the map: fused into the fold today (no storage), so v1
    /// does not cover it (the slot is not read there; a lane that does not
    /// fuse may read it in place).
    | MemoFusedFold
    /// The map's VALUE leaves the callable or becomes writable there (returned
    /// whole, bound by a let, copied, assigned, stored in a tuple / struct, a
    /// row view, an argument of a callee that writes it, returns storage or
    /// does not resolve, any other value position): the emitter hands out a
    /// COPY of the slot there, never the slot.
    | MemoEscapes of reason: string

/// One private use: the callable whose body holds it (its emitted id and the
/// name the program wrote), how it reads the map, and the traversals in which
/// that callable sits in a KERNEL slot (map / fold kernel, join leg,
/// composition or functor stage, sort / group_by key: lead ruling L18, a kernel
/// reads privately), each by the callable holding the traversal (None = main's
/// top level). Empty: the callable is only called.
type PrivateMemoUse =
    { Callable: IRId
      CallableName: string
      Kind: PrivateMemoUseKind
      KernelOf: IRId option list }

/// How the slot is filled (the strongest mode any use needs wins).
type PrivateMemoFillMode =
    /// Every private use runs serially: a flag test at each use, the first
    /// executed use fills.
    | MemoFillLazy
    /// The WHOLE fill is proved total (the map and every deferred value its
    /// producer reads cannot fail, IRTotality) -- lead ruling L30: the slot is
    /// filled at the map's BINDING, in its module's top-level code, where the
    /// borrow judgment's read-only span starts. The fill cannot fail, writes
    /// nothing and reads storage nothing writes until the map's last use, so
    /// filling it early is not observable; every use then reads the slot with no
    /// flag test (a stored array, as before the round), in or out of a team.
    | MemoFillEager
    /// A private use is reachable from an omp team and the fill is not proved
    /// total (or no traversal site is known): every use fills lazily under a
    /// critical section at the first executing read; a failing fill aborts
    /// there (lead ruling L18).
    | MemoFillLocked

/// One admitted map of private-memo v1: ONE slot per alias class, filled at
/// the first executed private forcing use (`FillMode` says how), held to the
/// end of main (lead ruling L16), never printed because of the memo.
type PrivateMemoPlan =
    { /// The map's binder (the alias class's root, the non-alias binding).
      MapId: IRId
      MapName: string
      /// The map binding's declaration span (declSpanOf MapName): with MapId and
      /// MapName, what a reader checks the plan against the program by.
      MapSpan: Blade.Ast.Span
      /// Every member of the alias class, root first (a singleton without
      /// aliases); the table answers for each of them.
      AliasClass: IRId list
      /// The private uses found, in callable order (for the record and for
      /// the in-place / copy split).
      Uses: PrivateMemoUse list
      FillMode: PrivateMemoFillMode
      /// The slot's static cells and element bytes (None: a run-time extent
      /// or an element of no plain width).
      SlotCells: int64 option
      ElemBytes: int64 option
      /// The top-level binding whose statement forces the map at module level
      /// (it then prints, as today, and fills the same slot), if any.
      ModuleForceAt: IRId option }

/// THE BORROW JUDGMENT'S FACTS (lead ruling L19: the private memo's proof that
/// a map's inputs are unchanged IS the borrow judgment). Published by the
/// judgment itself (Lowering.judgeBorrows, the one BL4005's refusal reads) for
/// the compilation it judged, read by the memo's condition 5: the same tables,
/// never a second approximation of them.
type BorrowJudgmentFacts =
    { /// false: nothing in the program is written or rebound, so the judgment
      /// had nothing to judge (no storage ever changes).
      Judged: bool
      /// The borrowers: the uncomputed array values the judgment protects.
      Borrowers: Set<IRId>
      /// The callables the judgment walked (by the ids it saw).
      Callables: Set<IRId>
      /// MENTIONS: a name (binding, let, callable) -> the borrowers a USE of it
      /// may read; a call of a callable, its use in a kernel slot and a read
      /// through an alias are uses of exactly these.
      Mentions: Map<IRId, Set<IRId>>
      /// UNPROVED-DETACHED SITES (review F1): every `<operand> |> compute`
      /// the judgment's storage walk answers "fresh storage" for BY DEFAULT --
      /// an operand that is not a name, not a view it follows and not proved to
      /// allocate its result (OptimizePrivateMemo.isProvedFreshOperand). At run
      /// time such a compute may hand out the operand's existing storage (an
      /// `if` / `match` / block value under compute aliases its result: the
      /// G364 family), so a write the judgment accepted may reach a map's
      /// inputs through it. Named with its declaration's span. Filled whether
      /// or not the judgment ran (the same census), never a reason to refuse:
      /// the memo's storage gate declines on it.
      UnprovedDetached: (string * Blade.Ast.Span) list
      /// STALE AT THE END: the module-level borrowers whose storage a statement
      /// writes after their binding. No use may follow such a write, so a
      /// program never sees the difference; a library's exports run after the
      /// last statement, and one that reads such a map is refused
      /// (CodeGenLibrary.moduleValueRefusal).
      StaleAtEnd: Set<IRId> }

// ---- THE PLAN TABLES ---------------------------------------------------------
//
// ONE OBJECT PER COMPILATION (deep review 2, K8). Every per-compilation plan
// table of the optimizer is a field of `OptimizerPlans` below, grouped by plan
// family (the Optimize<Family>.fs files), and `newOptimizerPlans` is its only
// constructor: what one program can inherit from the last one compiled in the
// same flow is answered by reading that one function. `beginOptimization`
// installs a fresh object at the head of `Lowering.lowerTypedProgram` -- the one
// point every driver passes (the CLI verbs, the IDE server, the REPL, the
// harness) -- and the object stays readable after lowering: both generators read
// the plans while they emit (the plan verb emits C++ and then LLVM from one
// lowering), until the next lowering in the flow replaces it.
//
// Reached ambiently, through ONE AsyncLocal (`plans ()`). The object is
// IMMUTABLE: a table write installs a new object in the CURRENT flow
// (`updatePlans`), so a child flow (Task.Run, a large-stack thread) that writes a
// table never changes what its parent or a sibling reads -- exactly the per-table
// AsyncLocal semantics this object replaces. A flow that never began a
// compilation reads the empty object (a test that calls a planner directly).
//
// Not here, and why: the decision log (`Blade.Effects.Decisions`) is the DRIVER's
// recording session -- `start` / `drain`, opened before type checking -- and holds
// records made before lowering (the symmetry-claim verdicts, the AD rules); the
// type checker's tables (Types.StoredAliasIdentity, MutParamTable, SegmentTable);
// IR's analysis context, struct-fields cache, typeOf memo and declaration spans;
// LinAlgPatterns' repro scope (emission position state); Grad's synthesis cells.

/// HotRowTable's two keys (Optimize.planHotRowFolds).
type HotRowTableState = { ByProducer: Map<IRId, HotRowPlan>; ByConsumer: Map<IRId, HotRowPlan> }
/// CellFoldTable's two keys.
type CellFoldTableState = { ByLoop: Map<IRId, CellFoldEntry>; ByFoldLet: Map<IRId, CellFoldEntry> }
/// RecStepTable's two keys.
type RecStepTableState = { ByLoop: Map<IRId, RecStepEntry>; ByStep: Map<IRId, RecStepEntry> }
/// EpilogueLegTable's two keys.
type EpilogueLegTableState = { ByProducer: Map<IRId, EpilogueLegPlan>; ByJoin: Map<IRId, EpilogueLegPlan> }
/// CompactionTable's keys.
type CompactionTableState =
    { ByMask: Map<IRId, CompactionPlan>
      ByCompound: Map<IRId, CompactionPlan>
      FoldByMap: Map<IRId, CompactionFoldPlan>
      FoldsByCompound: Map<IRId, CompactionFoldPlan list> }
/// CompactRowTable's two keys.
type CompactRowTableState = { ByProducer: Map<IRId, CompactRowPlan>; ByConsumer: Map<IRId, CompactRowPlan> }
/// GroupAggTable's keys.
type GroupAggTableState =
    { ByGk: Map<IRId, GroupAggPlan>
      ByGroupBy: Map<IRId, IRId>
      ByPeel: Map<IRId, IRId * int> }
/// LuCompanionTable: the admitted factors, each solve's factor, the last solves.
type LuCompanionTableState = { Factors: Set<IRId>; Solves: Map<IRId, IRId>; Lasts: Set<IRId> }
/// GroupViewTable's verdicts (the emitter's marks are EmitterMarks.GroupViewEmitted).
type GroupViewTableState =
    { Groups: Map<IRId, Result<string list, string>>
      Ungroups: Map<IRId, IRId * Result<string list, string>> }
/// GroupRowMapTable's verdicts (the emitter's marks are EmitterMarks.GroupRowMapEmitted).
type GroupRowMapTableState =
    { Ungroups: Map<IRId, IRId * Result<string list, string>>
      Maps: Set<IRId> }
/// MaskReplayTable's two keys.
type MaskReplayTableState = { ByMask: Map<IRId, MaskReplayTypes.Plan>; ByCompound: Map<IRId, MaskReplayTypes.Plan> }
/// SinkStreamTable's keys.
type SinkStreamTableState = { Producers: Map<IRId, SinkStreamPlan>; Writes: Map<IRId, IRId>; Inputs: Set<IRId> }
/// AssemblyDestTable's keys.
type AssemblyDestTableState = { Producers: Map<IRId, AssemblyDestPlan>; Inputs: Set<IRId> }
/// SiblingMapTable's keys and its group counter.
type SiblingMapTableState = { ByMember: Map<IRId, SiblingMapGroup * int>; Protected: Set<IRId>; Next: int }
/// BlockedSweepTable's keys: the plans by join, each map's join, and the ids the
/// moved loops still need.
type BlockedSweepTableState = { ByConsumer: Map<IRId, BlockedSweepPlan>; ByProducer: Map<IRId, IRId>; Protected: Set<IRId> }
/// SortTerminalTable's two keys.
type SortTerminalTableState = { BySort: Map<IRId, SortTerminalPlan>; ByFold: Map<IRId, SortTerminalPlan> }
/// PoolReuseTable's plan (the body being emitted is EmitterMarks.CurrentReturnDonor).
type PoolReuseTableState = { Donors: Map<IRId, IRId>; ReturnDonors: Map<IRId, IRId> }

/// OptimizeHotRow.fs: hot-row folds, cell-fold chains, threaded recursion steps.
type HotRowFamily =
    { HotRow: HotRowTableState
      CellFold: CellFoldTableState
      RecStep: RecStepTableState }

/// OptimizeEpilogueLegs.fs: producer-input legs and the two span tables the
/// sibling-fold pass reads (CallSpanTable: Lowering records each user call's
/// span; InlineEventSpans: the kept inline regions).
type EpilogueLegsFamily =
    { EpilogueLeg: EpilogueLegTableState
      CallSpans: Map<IRId * string list, Blade.Ast.Span list>
      InlineEventSpans: Map<IRId, Blade.Ast.Span option> }

/// OptimizeOrbit.fs: the pull scatter's audits, by (consumer, source), and the
/// row orbit action's, by action binding.
type OrbitFamily =
    { PullAudits: Map<IRId * IRId, Result<string list, string>>
      ActionAudits: Map<IRId, OrbitActionTypes.Audit> }

/// OptimizeInPlace.fs: the LU companion, the structural group view, the group
/// row map share.
type InPlaceFamily =
    { LuCompanion: LuCompanionTableState
      GroupView: GroupViewTableState
      GroupRowMap: GroupRowMapTableState }

/// OptimizeStreaming.fs: the stream group fold, the mask replay, the keyed-cell
/// projection, the provider sink stream.
type StreamingFamily =
    { StreamGroupFold: Map<IRId, StreamGroupFoldTypes.Plan>
      MaskReplay: MaskReplayTableState
      KeyedProjection: Map<IRId, KeyedProjectionTypes.Plan>
      SinkStream: SinkStreamTableState }

/// OptimizeSort.fs: the sort form and the sort terminal.
type SortFamily =
    { SortForm: Map<IRId, SortFormPlan>
      SortTerminal: SortTerminalTableState }

/// The two gates of later files the optimizer consults (`LinAlgPatterns`
/// compiles after it): FUNCTIONS, read per call; the empty object answers "off".
type PlanProbes =
    { /// LinAlgPatterns.blasAvailable (the epilogue-legs planner's L1 check).
      BlasGate: unit -> bool
      /// LinAlgPatterns.lapackAvailable (the LU companion plan's LAPACK route).
      LapackGate: unit -> bool }

/// MARKS THE EMITTER WRITES. Unlike the tables above, these four are written by
/// the C++ GENERATOR while it emits, and read by it later in the same emission.
/// They live for the COMPILATION (begun at lowering), not for one emission: a
/// second emission of the same lowering in the same flow starts with the marks
/// the first one left (today's lifetime, kept).
type EmitterMarks =
    { /// GroupViewTable.noteEmitted: group binding id -> the C++ name of the
      /// storage its emitted view reads.
      GroupViewEmitted: Map<IRId, string>
      /// GroupRowMapTable.noteEmitted: row map id -> its emitted C++ name.
      GroupRowMapEmitted: Map<IRId, string>
      /// StreamGroupAggTable.markEmitted: the group_by bindings whose C++
      /// emission took the state form (their folds adopt the states).
      StreamGroupAggEmitted: Set<IRId>
      /// PoolReuseTable.setCurrentReturnDonor: the return donor of the function
      /// body being emitted (set and restored around each body).
      CurrentReturnDonor: IRId option }

/// The whole per-compilation state of the optimizer's plans, by plan family.
type OptimizerPlans =
    { /// OptimizeHoist.fs, HoistDeclTable: (minted callable id, where it is
      /// located), NEWEST first (`all` reverses it to mint order).
      HoistDecls: (IRId * HoistDeclSource) list
      /// Induction proves tile independence. Map the tile iterator to the
      /// nominal work per tile for the team's length cutoff.
      FrontTiles: Map<IRId, int64>
      /// Banded front rings: block iterator -> cells in a full band/block tile.
      FrontBands: Map<IRId, int64>
      /// Scalar point-ring interiors, independent writes to distinct cells: the loop variable and the mean number of
      /// cells of a front, for the vector width.
      FrontInteriors: Map<IRId, int64>
      /// The cell loops slice-write fusion made, and their cells. Cell k reads cell k of its arrays only and stores
      /// cell k of the row, so the iterations are independent.
      SliceCells: Map<IRId, int64>
      HotRow: HotRowFamily
      EpilogueLegs: EpilogueLegsFamily
      /// OptimizeMemberHoist.fs, MemberHoistTable: host id -> its plans, in plan order.
      MemberHoist: Map<IRId, MemberHoistPlan list>
      /// OptimizeCompaction.fs, CompactionTable.
      Compaction: CompactionTableState
      /// OptimizeEquiJoin.fs, EquiJoinTable: by compound id.
      EquiJoin: Map<IRId, EquiJoinPlan>
      /// OptimizeCompactRows.fs, CompactRowTable.
      CompactRows: CompactRowTableState
      Orbit: OrbitFamily
      /// OptimizeGroupAgg.fs, GroupAggTable.
      GroupAgg: GroupAggTableState
      /// OptimizeComputeElision.fs, CallElideProgram: the program-wide value
      /// reference census Lowering installs before the per-module optimizer
      /// runs; None until then (a foreign callee then declines, fail closed).
      CallElideRefs: Set<IRId> option
      /// OptimizeTranspose.fs, CallableLetProgram: every module's `let` that is
      /// a second name of a callable and is never assigned, by binding id.
      CallableLets: Map<IRId, IRId>
      /// OptimizeTranspose.fs, AliasElideTable: the elided `let X = Y` copies.
      AliasElide: Set<IRId>
      /// Newest first, including decisions outside the replay fragment.
      IdentityInputs: StructuralReplay.Pending list
      IdentitySites: ProofObligations.Site list
      ProofSites: ProofObligations.Site list
      InPlace: InPlaceFamily
      Streaming: StreamingFamily
      /// OptimizeAssemblyDest.fs, AssemblyDestTable.
      AssemblyDest: AssemblyDestTableState
      /// OptimizeRowDest.fs, RowDestTable: by the let of the step's result.
      RowDest: Map<IRId, RowDestPlan>
      /// OptimizeSiblingMaps.fs, SiblingMapTable.
      SiblingMaps: SiblingMapTableState
      /// OptimizeBlockedSweep.fs, BlockedSweepTable.
      BlockedSweeps: BlockedSweepTableState
      Sort: SortFamily
      /// OptimizeJoinAgg.fs, JoinAggTable: by join id.
      JoinAgg: Map<IRId, JoinAggPlan>
      /// OptimizeStreamGroup.fs, StreamGroupAggTable: by group_by id.
      StreamGroupAgg: Map<IRId, StreamGroupAggPlan>
      /// OptimizePoolReuse.fs's plan, PoolReuseTable (below).
      PoolReuse: PoolReuseTableState
      /// OptimizePrivateMemo.fs, the private memo v1: every member of an
      /// admitted map's alias class -> its plan.
      PrivateMemo: Map<IRId, PrivateMemoPlan>
      /// The borrow judgment's facts (L19), published by Lowering's judgment;
      /// None until it publishes (the memo's condition 5 then fails closed).
      BorrowFacts: BorrowJudgmentFacts option
      Probes: PlanProbes
      /// OptimizeWrapSplit.fs: the program's `let static` integers, by binding id.
      IntConstants: Map<IRId, int64>
      EmitterMarks: EmitterMarks }

/// THE ONE CONSTRUCTOR: every per-compilation table, empty, with the given probes.
let newOptimizerPlans (probes: PlanProbes) : OptimizerPlans =
    { HoistDecls = []
      FrontTiles = Map.empty
      FrontBands = Map.empty
      FrontInteriors = Map.empty
      SliceCells = Map.empty
      HotRow =
          { HotRow = { ByProducer = Map.empty; ByConsumer = Map.empty }
            CellFold = { ByLoop = Map.empty; ByFoldLet = Map.empty }
            RecStep = { ByLoop = Map.empty; ByStep = Map.empty } }
      EpilogueLegs =
          { EpilogueLeg = { ByProducer = Map.empty; ByJoin = Map.empty }
            CallSpans = Map.empty
            InlineEventSpans = Map.empty }
      MemberHoist = Map.empty
      Compaction = { ByMask = Map.empty; ByCompound = Map.empty; FoldByMap = Map.empty; FoldsByCompound = Map.empty }
      EquiJoin = Map.empty
      CompactRows = { ByProducer = Map.empty; ByConsumer = Map.empty }
      Orbit = { PullAudits = Map.empty; ActionAudits = Map.empty }
      GroupAgg = { ByGk = Map.empty; ByGroupBy = Map.empty; ByPeel = Map.empty }
      CallElideRefs = None
      CallableLets = Map.empty
      AliasElide = Set.empty
      IdentityInputs = []
      IdentitySites = []
      ProofSites = []
      InPlace =
          { LuCompanion = { Factors = Set.empty; Solves = Map.empty; Lasts = Set.empty }
            GroupView = { Groups = Map.empty; Ungroups = Map.empty }
            GroupRowMap = { Ungroups = Map.empty; Maps = Set.empty } }
      Streaming =
          { StreamGroupFold = Map.empty
            MaskReplay = { ByMask = Map.empty; ByCompound = Map.empty }
            KeyedProjection = Map.empty
            SinkStream = { Producers = Map.empty; Writes = Map.empty; Inputs = Set.empty } }
      AssemblyDest = { Producers = Map.empty; Inputs = Set.empty }
      RowDest = Map.empty
      SiblingMaps = { ByMember = Map.empty; Protected = Set.empty; Next = 0 }
      BlockedSweeps = { ByConsumer = Map.empty; ByProducer = Map.empty; Protected = Set.empty }
      Sort =
          { SortForm = Map.empty
            SortTerminal = { BySort = Map.empty; ByFold = Map.empty } }
      JoinAgg = Map.empty
      StreamGroupAgg = Map.empty
      PoolReuse = { Donors = Map.empty; ReturnDonors = Map.empty }
      PrivateMemo = Map.empty
      BorrowFacts = None
      Probes = probes
      IntConstants = Map.empty
      EmitterMarks =
          { GroupViewEmitted = Map.empty
            GroupRowMapEmitted = Map.empty
            StreamGroupAggEmitted = Set.empty
            CurrentReturnDonor = None } }

/// What a flow that never began a compilation reads: every table empty, both
/// probes off. Immutable, so one value serves every such flow.
let private noPlans : OptimizerPlans =
    newOptimizerPlans { BlasGate = (fun () -> false); LapackGate = (fun () -> false) }

let private plansStorage = System.Threading.AsyncLocal<OptimizerPlans | null>()

/// The current flow's plans.
let plans () : OptimizerPlans =
    match plansStorage.Value with
    | null -> noPlans
    | v -> v

/// Write a table: install the updated object in the CURRENT flow.
let updatePlans (f: OptimizerPlans -> OptimizerPlans) : unit =
    plansStorage.Value <- f (plans ())

/// The borrow judgment publishes its facts for this compilation (L19).
let publishBorrowFacts (facts: BorrowJudgmentFacts) : unit =
    updatePlans (fun p -> { p with BorrowFacts = Some facts })

/// Begin a compilation in this flow (Lowering.lowerTypedProgram's head): a
/// FRESH object, every table empty, with the generators' gates as probes.
let beginOptimization (blasGate: unit -> bool) (lapackGate: unit -> bool) : unit =
    plansStorage.Value <- newOptimizerPlans { BlasGate = blasGate; LapackGate = lapackGate }

/// SCRATCH REUSE ACROSS BARRIERS (plan-fortran-killer-2 section 4, gate 2):
/// the plan `Blade.Optimize.planPoolReuse` computes per function body and
/// codegen consumes. A let whose fresh dense pool has the same element type
/// and literal extents as an earlier, DEAD, unaliased pool in the same body
/// takes that pool instead of allocating -- `Donors` maps the reuser's let id
/// to the ROOT let whose `allocate<>` it inherits; `ReturnDonors` does the
/// same for a body's return position, keyed by the callable's id;
/// `CurrentReturnDonor` is the one for the body codegen is emitting.
/// Codegen applies the plan by rewriting the reuser's emitted declaration
/// (`CodeGenLoopNest.rewritePoolAlias`) and sparing the right scope free.
/// A table of `OptimizerPlans` (moved here from Types.fs, K8).
module PoolReuseTable =
    let private get () = (plans ()).PoolReuse
    let private put (s: PoolReuseTableState) = updatePlans (fun p -> { p with PoolReuse = s })
    let record (reuser: IRId) (donor: IRId) = put { get () with Donors = Map.add reuser donor (get ()).Donors }
    let tryDonor (reuser: IRId) : IRId option = Map.tryFind reuser (get ()).Donors
    let donors () : Map<IRId, IRId> = (get ()).Donors
    let recordReturn (func: IRId) (donor: IRId) = put { get () with ReturnDonors = Map.add func donor (get ()).ReturnDonors }
    let tryReturnDonor (func: IRId) : IRId option = Map.tryFind func (get ()).ReturnDonors
    let returnDonors () : Map<IRId, IRId> = (get ()).ReturnDonors
    let setCurrentReturnDonor (d: IRId option) =
        updatePlans (fun p -> { p with EmitterMarks = { p.EmitterMarks with CurrentReturnDonor = d } })
    let currentReturnDonor () : IRId option = (plans ()).EmitterMarks.CurrentReturnDonor
