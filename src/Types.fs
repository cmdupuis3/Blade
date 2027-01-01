// Blade type-system core: the expression-independent layer (element types,
// symmetry/kind classifiers, unit signatures), usable without IR.fs's
// 6k-line type/expression knot. IRType/IRIndexType stay in IR.fs since
// IRIndexType.Extent is an IRExpr; the boundary a decoupling rewrite would extend.
module Blade.Types

type IRId = int

/// A LITERAL length a type states on a plain axis (`Array<Float64 like Idx<3>>`
/// states 3 on axis 0), at a tuple path inside the type ([] = the array itself).
/// It is a claim (formalism 8.2): every lane reads it as ground truth, so a value
/// whose length only the run knows is compared with it where the two meet.
type StatedLength = { Path: int list; Axis: int; Length: int64 }

/// Symmetry class for index types
type SymmetryClass =
    | SymNone          // No symmetry (dense)
    | SymSymmetric     // Symmetric (i <= j)
    | SymAntisymmetric // Antisymmetric (i < j, negate on swap)
    | SymHermitian     // Hermitian (conjugate on swap)
    /// ITERATED WREATH (`OrbIdx<[(r1,s1),...,(rd,sd)], n>`, d >= 2 after
    /// normalization -- docs/plan-orbit-index-types.md section 2): S_r1 wr
    /// ... wr S_rd on prod(ri) axes, character = product of per-level signs;
    /// placed via an iterated-binomial fold, not a single combinadic.
    /// Nullary DELIBERATELY: level list rides Extent as `IROrbitClass`,
    /// forcing every exhaustive match to decide this case. Depth 1 never
    /// reaches here -- `OrbIdx<[(r,+/-)],n>` normalizes to Sym/Antisym,
    /// empty to plain `Idx<n>`.
    | SymWreath

/// Per-parameter SIGN parity of a kernel, recorded on the callable for the
/// wreath-tie soundness gate (`IRLoopStructure.deduceWreathTie`); mirrors
/// `Deduce.SignParity` (IRCallable sits below Deduce.fs in compile order).
/// TypeCheck is the sole producer; empty means "never computed" (all-KspUnknown).
type KernelSignParity =
    | KspOdd      // provably f(.., -x, ..) = -f(.., x, ..) in that parameter
    | KspEven     // provably f(.., -x, ..) =  f(.., x, ..) in that parameter
    | KspUnknown  // neither provable

/// Is a two-parameter kernel ASSOCIATIVE, as a fold's reorder licence needs
/// (ledger G444): f(f(a, b), c) = f(a, f(b, c)) over the integers / reals,
/// rounding not a counterexample (the licensed-fold policy). Judged by
/// Deduce.proveFoldAssociative where a callable is lowered with a `comm`
/// licence and a body that is not a builtin operator; read by
/// CodeGenExprSupport.foldReorderLicensed, the one fold admission.
type FoldAssociativity =
    /// Not judged: no clause licence to stand on, or a builtin operator body.
    | FoldAssocUnjudged
    | FoldAssocProved of how: string
    | FoldAssocNotProved of why: string

/// Placement (membership + ranking) class for index types -- the Level-1
/// axis, orthogonal to the symmetry-transform axis (SymmetryClass): which
/// tuples are stored and how a tuple ranks to a flat offset.
/// PlaceDense for SymNone; PlaceCombinatorial (carrying SymmetryClass, so
/// ranking distinguishes inclusive sym/herm from strict antisym) for the
/// rest. Tabulated types (CompoundIdx/SparseIdx) diverge: validity is
/// mask-/list-derived, not symmetry-derived. Exhaustiveness (FS0025) here
/// is deliberate -- adding a case forces every dispatch site to update.
type PlacementClass =
    | PlaceDense                          // row-major dense (Idx, EnumIdx)
    | PlaceCombinatorial of SymmetryClass // CNS-ranked compact (sym/antisym/herm)
    | PlaceTabulated                      // mask/list-derived, runtime table (CompoundIdx)

/// Core Level-1 classifier on the symmetry axis; the shared entry point
/// for placement-proxy sites (cardinality, compact grouping, allocator
/// choice) that read SymmetryClass today.
let placementClassOf (sym: SymmetryClass) : PlacementClass =
    match sym with
    | SymNone -> PlaceDense
    // Wreath is closed-form placed (iterated binomial, one C(.,.) per level)
    // so it's Combinatorial not Tabulated -- but not a single combinadic
    // over `Rank`: consumers must read the level list off the Extent
    // marker, not assume C(n+r-1,r). `bufferGroupCardinality` does this.
    | SymWreath -> PlaceCombinatorial SymWreath
    | SymSymmetric | SymAntisymmetric | SymHermitian -> PlaceCombinatorial sym

/// ORBIT PLACEMENT (design skeleton, NOT WIRED IN): generalizes the two
/// cases above as a TRIPLE -- R positions, POSITION GROUP G <= S_R of
/// interchangeable slot permutations, CHARACTER chi: G -> {+1,-1,conj}
/// (`SymmetryClass` above IS chi; `PositionGroup` the missing half).
/// Closed-form rank only for PgFullSym (C(N+R-1,R) inclusive / C(N,R)
/// strict -- today's comm/antisymm) and PgProduct (prod_j C(N_j+R_j-1,R_j),
/// tied-perm layout; proof link mixed-radix-placement); PgOpaque varies in
/// stabilizer size, a Burnside sum with no closed form (not in the proof
/// tower), PlaceTabulated. ZERO-SET: G-stabilizer
/// chi = -1 forces zero (v = chi(h)*v = -v) -- why PlaceCombinatorial
/// carries SymmetryClass, generalizing the antisymmetric zero-diagonal.
type PositionGroup =
    | PgTrivial                       // G = 1                -> dense
    | PgFullSym of rank: int          // G = S_R              -> closed form
    | PgProduct of ranks: int list    // G = prod_j S_{R_j}   -> mixed radix
    | PgOpaque of tag: string         // any other finite G   -> runtime table

/// Placement from the (G, chi) pair. Agrees with `placementClassOf` on
/// every shipped index type (`SymIdx<R,N>` is `PgFullSym R`, dense
/// `Idx<N>` is `PgTrivial`) -- a strict generalization, not a rewrite.
let placementOfOrbit (g: PositionGroup) (chi: SymmetryClass) : PlacementClass =
    match g with
    | PgTrivial -> PlaceDense
    | PgFullSym _ -> PlaceCombinatorial chi
    | PgProduct _ -> PlaceCombinatorial chi
    | PgOpaque _ -> PlaceTabulated

/// Commutativity/Symmetry state at each loop level (Section 13.1):
/// determines whether triangular iteration is valid at this position.
type SymcomState =
    | SCNeither       // Independent iteration - no optimization
    | SCSymmetric     // Same array, symmetric dimension - triangular valid
    | SCCommutative   // Different arrays but in comm group - triangular valid
    | SCBoth          // Same array + comm group - triangular valid, best case

// Array Identity Tracking (critical for symmetry exploitation)

/// Tracks the identity of arrays for commutativity detection.
///
/// (docs/plans/plan-identity-transpose-compute.md 2.7.) The former
/// `AIDDerived of base * op` constructor is RETIRED: nothing ever constructed
/// it and `sameIdentity` never answered it equal, so it named no identity
/// (a derived operand -- a transpose, a view -- needs the plan's versioned
/// operand key with its structural map, section 2 / P2, not a string tag).
/// `AIDParameter` is KEPT with the definition it has always had (one
/// parameter slot of one callable, equal by name and position): it is the
/// constructor reserved for section 2.2's parameter keys and is still never
/// minted on this branch.
type ArrayIdentity =
    | AIDLiteral of IRId                    // Literal array with unique ID
    | AIDVariable of name: string           // Named variable
    | AIDParameter of name: string * idx: int  // Function parameter slot (reserved for plan 2.2; not minted yet)
    /// An IDENTITY-TRANSPARENT alias spelled `name` of the array `root`: a
    /// member of a top-level pure deferred alias class (formalism 10.2, 8.3;
    /// docs/plans/plan-identity-transpose-compute.md 2.1), or a top-level
    /// `let B = A` over a STORED array that nothing in the program can write
    /// (plan 2.1's second step; TypeCheckSupport.recordStoredAliasMember). It
    /// IS `root` for every identity question (`sameIdentity` sees through
    /// it); `name` is kept only so decision records name the operand as
    /// written. Minted by TypeCheckSupport.loopOperandIdentity alone, which
    /// fails closed to the operand's own `AIDVariable` whenever the class is
    /// not proved.
    | AIDAlias of root: ArrayIdentity * name: string
    /// A STRUCTURAL VIEW of the array `root` (plan-identity-transpose-compute,
    /// "What to implement in Blade" step 1; formalism 8.3): the value a chain
    /// of transposes, whole-array negations and conjugations reads from ONE
    /// stable version of `root`, as the chain's SUMMARY -- base component k
    /// reads the view's axis `perm[k]`, and each cell is negated / conjugated
    /// iff the chain does so an odd number of times
    /// (StructuralTransform.summarize; proof link structural-key). Two
    /// views are one array exactly when root, permutation and action agree. A
    /// NEUTRAL chain (identity permutation, no action) is never spelled with
    /// this case: it IS `root`. Minted by TypeCheckSupport.operandIdentity
    /// alone, which proves the root stable first and fails closed to a fresh
    /// identity otherwise; always under an `AIDAlias` carrying the operand as
    /// written, so no consumer mistakes the operand for the bare root.
    | AIDMapped of root: ArrayIdentity * perm: int list * negated: bool * conjugated: bool
    /// A RELATED operand (plan-identity-transpose-compute, "What to implement
    /// in Blade" step 2; formalism 8.3 "Relative views"; rule `relative-action
    /// v1`): the operand IS `self` -- a different array from `anchor`, read
    /// by position like any other -- and a proved law of the consuming kernel
    /// makes the pair space over (`anchor`, `self`) symmetric, so the two
    /// positions form ONE GROUP for output storage and iteration. Only
    /// `sameGroupIdentity` (IRLoopStructure's grouping) reads the anchor;
    /// `sameIdentity` reads `self`, so every "same cells" question -- `gram`'s
    /// same-array form, a sharing partition, the wreath tie -- still sees two
    /// arrays. Minted by TypeCheckInferApply.relativeActionIdentities alone.
    | AIDRelated of anchor: ArrayIdentity * self: ArrayIdentity
    /// A MIRROR CERTIFICATE on an operand of a COMPUTED application whose
    /// declared layout is dense (plan-identity-transpose-compute, "What to
    /// implement in Blade" steps 3 to 5; formalism 8.3 "Private mirrors"; rule
    /// `private-mirror v1`): the operand IS `self`, its own array AND its own
    /// group -- the application is the dense elaboration, every pair
    /// evaluated, and the interpreter evaluates it so -- and the pair space
    /// over (`anchor`, `self`) is PROVED exactly symmetric with a kernel that
    /// cannot fail, so the compiled lanes may compute the inclusive triangle
    /// and reconstruct the dense layout (OptimizePrivateMirror.selectModule,
    /// the one reader of the anchor; the twin it makes keeps the certificate
    /// inside its `AIDRelated`, which is how the interpreter's entry turns it
    /// back). `sameIdentity` and `groupIdentity` read `self`.
    /// Minted by TypeCheckInferApply.privateMirrorCertificate alone.
    | AIDMirror of anchor: ArrayIdentity * self: ArrayIdentity

/// Check if two array identities are the same
let rec sameIdentity a b =
    match a, b with
    | AIDRelated (_, s), _ | AIDMirror (_, s), _ -> sameIdentity s b
    | _, AIDRelated (_, s) | _, AIDMirror (_, s) -> sameIdentity a s
    | AIDAlias (r, _), _ -> sameIdentity r b
    | _, AIDAlias (r, _) -> sameIdentity a r
    | AIDMapped (r1, p1, n1, c1), AIDMapped (r2, p2, n2, c2) ->
        p1 = p2 && n1 = n2 && c1 = c2 && sameIdentity r1 r2
    | AIDVariable n1, AIDVariable n2 -> n1 = n2
    | AIDParameter (n1, i1), AIDParameter (n2, i2) -> n1 = n2 && i1 = i2
    | AIDLiteral id1, AIDLiteral id2 -> id1 = id2
    | _ -> false

/// The identity an operand GROUPS under for output storage and iteration: a
/// related operand's anchor, anything else itself.
let rec groupIdentity (a: ArrayIdentity) : ArrayIdentity =
    match a with
    | AIDRelated (anchor, _) -> groupIdentity anchor
    | AIDMirror (_, self) -> groupIdentity self
    | _ -> a

/// Do two operands form one storage / iteration group? The same array, or a
/// pair a proved kernel law relates (AIDRelated). NOT a statement that they
/// hold the same cells: only the grouping rule may ask this.
let sameGroupIdentity (a: ArrayIdentity) (b: ArrayIdentity) : bool =
    sameIdentity (groupIdentity a) (groupIdentity b)

/// An identity spelled for a decision record or a diagnostic: the operand as
/// written (a variable, an alias, a parameter), or the structural view's
/// summary over its root.
let rec identityText (a: ArrayIdentity) : string =
    match a with
    | AIDVariable n | AIDAlias (_, n) | AIDParameter (n, _) -> n
    | AIDLiteral id -> $"<literal #{id}>"
    | AIDRelated (_, s) | AIDMirror (_, s) -> identityText s
    | AIDMapped (r, perm, neg, conj) ->
        let axes = perm |> List.map string |> String.concat ", "
        let acts = (if neg then ", negated" else "") + (if conj then ", conjugated" else "")
        $"{identityText r} under axes [{axes}]{acts}"

/// A PROVIDER VARIABLE's array identity (plan-identity-transpose-compute 2.7):
/// the STORE it belongs to and its name in that store. `storeKey` is minted
/// ONCE PER LOAD by the provider (`<binding>#<fresh id>`), so two stores that
/// both hold a variable `A` -- every CSV store's `data` -- can never answer the
/// same identity, while every read of one store's `A` shares one. Before,
/// the identity was the bare file variable name.
let providerVarIdentity (storeKey: string) (varName: string) : ArrayIdentity =
    AIDVariable $"{storeKey}.{varName}"

/// THE STORED-ALIAS IDENTITY DECISIONS (docs/plans/plan-identity-transpose-
/// compute.md 2.1, second step): one entry per top-level `let B = A` the
/// checker judged for identity transparency over a STORED array
/// (TypeCheckSupport.recordStoredAliasMember), with its verdict -- Ok
/// evidence (B takes A's identity) or Error first-failed-condition (B keeps
/// its own). Written at typecheck, read by Lowering, which records each as
/// `[alias-identity v1]` and cross-checks every applied one against the
/// read-only alias plan's own admission (Optimize.recordAliasIdentity).
/// Identity is a LANGUAGE fact: nothing here depends on a knob. Reset by
/// TypeCheck.checkProgram; without a reset `record` is a no-op.
module StoredAliasIdentity =
    type Entry =
        { AliasId: IRId
          Alias: string
          Root: string
          RootId: IRId
          Verdict: Result<string list, string> }
    let private cell = new System.Threading.AsyncLocal<System.Collections.Generic.List<Entry> | null>()
    let reset () = cell.Value <- System.Collections.Generic.List<Entry>()
    let record (e: Entry) =
        match cell.Value with
        | null -> ()
        | l -> if not (l |> Seq.exists (fun x -> x.AliasId = e.AliasId)) then l.Add e
    let all () : Entry list =
        match cell.Value with
        | null -> []
        | l -> List.ofSeq l

// Index Types with Dependency Tracking

/// Dimension kind: S-dimensions (spatial, participate in symmetry
/// optimization) vs T-dimensions (temporal/time, do not).
type DimensionKind =
    | SDimension   // Spatial dimension - participates in symmetry
    | TDimension   // Temporal dimension - does not participate in symmetry

/// Reserved KIND of an index type (audit section 3.3): the discriminator
/// alongside `Tag` ("__..." sentinel strings sharing a namespace with user
/// index-type names) -- Tag is for NAMES, IxKind for KINDS. Constructors
/// mirror the sentinel into Tag too; the IR validator enforces the two AGREE.
/// All kind DISPATCH reads IxKind, directly or via IxSymmetryLike/
/// IxCompound/... active patterns.
type IxKind =
    | IxKPlain              // ordinary index type (user-named or anonymous)
    | IxKCompound           // "__compoundidx": masked product space
    | IxKCompoundDynamic    // "__compoundidx_dynamic": mask known only at runtime
    | IxKSparse             // "__sparseidx": explicit key enumeration, hash lookup
    | IxKOrbit              // "__orbidx": iterated-wreath (OrbIdx), depth >= 2.
                            // (rank,sign) level list rides Extent as IROrbitClass;
                            // Rank = product of level ranks. Always paired with
                            // Symmetry = SymWreath (depth <=1 normalizes away).
    | IxKDep                // "__depidx": dependent-extent head marker
    | IxKDepInner           // "__depidx_inner": the dependent inner dimension
    | IxKDepOuter           // "__depidx_outer": the outer dim a DepIdx depends on
    | IxKRagged             // "__raggedidx": ragged (per-row extent) dimension
    | IxKRaggedInline       // "__raggedidx_inline": ragged with inline lengths
    | IxKRaggedOpaque       // "__raggedidx_opaque": context-supplied extent
    | IxKGroupOuter         // "__group_outer": group_by outer (per-group) slot
    | IxKGroupMember        // "__group_member": group_by member slot
    | IxKSeq                // "__seq": sequence-combinator-produced dimension
    | IxKIrreps             // "__irreps:<name>:<payload>": block-structured dense
                            // index over an equivariant irreps spec; the tag is
                            // PARAMETERIZED (spec payload + optional alias name),
                            // so the kind maps from the prefix, not one sentinel
    | IxKPgIrreps           // "__pgirreps:<group>:<name>:<payload>": the SECOND
                            // block-spec member (point groups); same
                            // parameterized-tag discipline as IxKIrreps, over a
                            // DIFFERENT frozen prefix (O(3) format is byte-frozen).
    | IxKTree               // "__tree:<name>:<payload>": one slot whose DOMAIN is
                            // complete root-to-leaf paths of a static tree. Same
                            // PARAMETERIZED-tag discipline as IxKIrreps (the
                            // preorder degree sequence rides IN the tag, so it is
                            // index-space identity), over its own frozen prefix.
                            // Extent = the LEAF count (= cardinality); the degree
                            // sequence lives ONLY in the Tag -- putting it in
                            // Extent would make two distinct shape bindings with
                            // equal values start unifying (plan trap T10).
    | IxKErrorTreeBadShape  // "__error_tree_bad_shape": typecheck error marker
    | IxKErrorRaggedNoPrior // "__error_ragged_no_prior": typecheck error marker
    | IxKErrorIrrepsBadSpec // "__error_irreps_bad_spec": typecheck error marker
    | IxKErrorPgIrrepsBadSpec // "__error_pgirreps_bad_spec": typecheck error marker

/// The Tag sentinel for a kind (None for IxKPlain). The single source of
/// the kind<->sentinel correspondence, used by constructors that mirror
/// the kind into Tag and by the validator's agreement check.
let ixKindSentinel (k: IxKind) : string option =
    match k with
    | IxKPlain -> None
    | IxKCompound -> Some "__compoundidx"
    | IxKCompoundDynamic -> Some "__compoundidx_dynamic"
    | IxKSparse -> Some "__sparseidx"
    | IxKOrbit -> Some "__orbidx"
    | IxKDep -> Some "__depidx"
    | IxKDepInner -> Some "__depidx_inner"
    | IxKDepOuter -> Some "__depidx_outer"
    | IxKRagged -> Some "__raggedidx"
    | IxKRaggedInline -> Some "__raggedidx_inline"
    | IxKRaggedOpaque -> Some "__raggedidx_opaque"
    | IxKGroupOuter -> Some "__group_outer"
    | IxKGroupMember -> Some "__group_member"
    | IxKSeq -> Some "__seq"
    | IxKIrreps -> None     // parameterized tag (mkIrrepsTag), no single sentinel;
                            // Tag missing the prefix FAILS validator agreement (intended)
    | IxKPgIrreps -> None   // ditto (mkPgIrrepsTag)
    | IxKTree -> None       // ditto (mkTreeTag)
    | IxKErrorRaggedNoPrior -> Some "__error_ragged_no_prior"
    | IxKErrorIrrepsBadSpec -> Some "__error_irreps_bad_spec"
    | IxKErrorPgIrrepsBadSpec -> Some "__error_pgirreps_bad_spec"
    | IxKErrorTreeBadShape -> Some "__error_tree_bad_shape"

/// A kind whose slot is ONE DENSE COORDINATE, 0 .. extent - 1, whatever the
/// kind says about the axis: an ordinary index type, the irreps spaces (dense by
/// design, one flat axis of the spec's total dimension) and a `sequence` /
/// `replicate` axis (one dense pool). A subscript into such a slot is judged by
/// formalism 3.10 like any other: a literal at compile time, a computed one
/// proven or checked. Their `__` tags are parameters of the kind, not the name
/// of a compiler buffer.
let isDenseAxisKind (k: IxKind) : bool =
    match k with
    | IxKPlain | IxKIrreps | IxKPgIrreps | IxKSeq -> true
    | _ -> false

// IrrepsIdx tag encoding: the spec payload rides IN the Tag string. Tag
// equality is already index-space identity everywhere, so no side registry
// or new IRIndexTypeG field is needed. Format: "__irreps:<name>:<payload>",
// <name> = alias ("" if anonymous), <payload> = "l,p,m|l,p,m|..." in spec
// order. Pure string ops; core stays ML-free, Blade.ML owns decoding.

let irrepsTagPrefix = "__irreps:"

/// Serialize an irreps spec (+ optional alias name) into its canonical Tag.
let mkIrrepsTag (aliasName: string option) (spec: (int * int * int) list) : string =
    let payload =
        spec |> List.map (fun (l, p, m) -> $"{l},{p},{m}") |> String.concat "|"
    $"""{irrepsTagPrefix}{(defaultArg aliasName "")}:{payload}"""

/// Parse an irreps Tag back into (alias name option, (l, parity, mult) list).
/// Total: any string not produced by mkIrrepsTag yields None.
[<return: Struct>]
let (|IrrepsTag|_|) (tag: string) : (string option * (int * int * int) list) voption =
    if not (tag.StartsWith irrepsTagPrefix) then ValueNone
    else
        let rest = tag.Substring irrepsTagPrefix.Length
        match rest.IndexOf ':' with
        | -1 -> ValueNone
        | sep ->
            let name = rest.Substring(0, sep)
            let entryOf (s: string) =
                match s.Split ',' with
                | [| l; p; m |] ->
                    match System.Int32.TryParse l, System.Int32.TryParse p, System.Int32.TryParse m with
                    | (true, lv), (true, pv), (true, mv) -> Some (lv, pv, mv)
                    | _ -> None
                | _ -> None
            let entries = rest.Substring(sep + 1).Split '|' |> Array.toList |> List.map entryOf
            if List.forall Option.isSome entries then
                ValueSome ((if name = "" then None else Some name), List.map Option.get entries)
            else ValueNone

// PgIrrepsIdx tag encoding -- the SECOND block-spec member, same discipline
// as the irreps tag but a DELIBERATELY SEPARATE format (O(3) `__irreps:` is
// BYTE-FROZEN): "__pgirreps:<group>:<name>:<payload>". <group> = point
// group's frozen registry name ("C4", "D4"); <name> = alias ("" if
// anonymous); <payload> = "LABEL,mult|..." in spec order. LABEL NAMES ride
// in the tag on purpose (frozen table data; the tag IS the diagnostic
// identity). Pure string ops; Blade.ML owns decoding incl. the
// unknown-label diagnostic. The two prefixes are disjoint, so tag equality
// decides CROSS-MEMBER identity for free: `IrrepsIdx<s>` and
// `PgIrrepsIdx<G, s'>` of the same extent are always distinct types.

let pgIrrepsTagPrefix = "__pgirreps:"

/// Serialize a point-group spec (group name + optional alias name +
/// (LABEL, mult) entries) into its canonical Tag.
let mkPgIrrepsTag (group: string) (aliasName: string option) (spec: (string * int) list) : string =
    let payload =
        spec |> List.map (fun (label, m) -> $"{label},{m}") |> String.concat "|"
    $"""{pgIrrepsTagPrefix}{group}:{(defaultArg aliasName "")}:{payload}"""

/// Parse a pg-irreps Tag back into (group, alias name option, (LABEL, mult) list).
/// Total: any string not produced by mkPgIrrepsTag yields None.
[<return: Struct>]
let (|PgIrrepsTag|_|) (tag: string) : (string * string option * (string * int) list) voption =
    if not (tag.StartsWith pgIrrepsTagPrefix) then ValueNone
    else
        let rest = tag.Substring pgIrrepsTagPrefix.Length
        match rest.IndexOf ':' with
        | -1 -> ValueNone
        | sepG ->
            let group = rest.Substring(0, sepG)
            let rest2 = rest.Substring(sepG + 1)
            match rest2.IndexOf ':' with
            | -1 -> ValueNone
            | sepN ->
                let name = rest2.Substring(0, sepN)
                let entryOf (s: string) =
                    match s.Split ',' with
                    | [| label; m |] when label <> "" ->
                        match System.Int32.TryParse m with
                        | true, mv -> Some (label, mv)
                        | _ -> None
                    | _ -> None
                let entries = rest2.Substring(sepN + 1).Split '|' |> Array.toList |> List.map entryOf
                if group <> "" && List.forall Option.isSome entries then
                    ValueSome (group, (if name = "" then None else Some name), List.map Option.get entries)
                else ValueNone

// TreeIdx tag encoding -- the THIRD parameterized-tag member, and the same
// discipline as the two above for the same reason: tag equality is already
// index-space identity everywhere, so the shape rides IN the Tag and needs no
// side registry and no new IRIndexTypeG field. Format:
// "__tree:<name>:<payload>", <name> = alias ("" if anonymous), <payload> =
// "d0,d1,d2,..." -- the PREORDER DEGREE SEQUENCE, which the feature doc 2.3
// establishes as the canonical internal form (size, off, cardinality, depth,
// the leaf set and every subtree shape are derivable from it in one pass).
// Pure string ops; core stays TreeRank-free, `Blade.TreeRank` owns the math.
//
// The payload is NEVER empty: `TreeRank.validateDegrees` requires at least one
// node, and the single-leaf shape is "0".

let treeTagPrefix = "__tree:"

/// Serialize a preorder degree sequence (+ optional alias name) into its
/// canonical Tag.
let mkTreeTag (aliasName: string option) (degrees: int list) : string =
    let payload = degrees |> List.map string |> String.concat ","
    $"""{treeTagPrefix}{(defaultArg aliasName "")}:{payload}"""

/// Parse a tree Tag back into (alias name option, preorder degree sequence).
/// Total: any string not produced by mkTreeTag yields None.
[<return: Struct>]
let (|TreeTag|_|) (tag: string) : (string option * int list) voption =
    if not (tag.StartsWith treeTagPrefix) then ValueNone
    else
        let rest = tag.Substring treeTagPrefix.Length
        match rest.IndexOf ':' with
        | -1 -> ValueNone
        | sep ->
            let name = rest.Substring(0, sep)
            let body = rest.Substring(sep + 1)
            if body = "" then ValueNone
            else
                let entries =
                    body.Split ',' |> Array.toList
                    |> List.map (fun s ->
                        match System.Int32.TryParse s with
                        | true, v when v >= 0 -> Some v
                        | _ -> None)
                if List.forall Option.isSome entries then
                    ValueSome ((if name = "" then None else Some name), List.map Option.get entries)
                else ValueNone

// Product-frame tag encoding. A COMPACT record deduced over one identity
// group of a MULTI-DIMENSIONAL array (`object_for(comoment) <@> (G, G, G)`
// with `G: Array<Float64 like XIdx, YIdx, DayIdx>`) is `SymIdx<3, <XIdx,
// YIdx>>`: the three interchangeable positions are whole (x, y) TUPLES,
// stored at their row-major compound position (docs/formalism.md 3.2, 8.4,
// 12.4). The record's Extent is the product of the factor extents --
// allocation, iteration and the flat read need only that -- and the FACTORS
// ride in the Tag, so that
//   * the type displays and parses as the program spells it
//     (`SymIdx<3, <XIdx, YIdx>>`, not an anonymous `SymIdx<3, 4>`);
//   * unification is nominative in the factors: an ascription to an
//     unrelated `SymIdx<3, P>` with `P = Idx<4>` is refused, while two
//     products over the same named factors are one space;
//   * a per-dimension subscript `G3(x1, y1, x2, y2, x3, y3)` can be folded
//     to the flat positions (TypeCheckSupport's product-read arm), each
//     coordinate judged against ITS factor.
// Format: "__prod|<f1>|<f2>|...", each factor "<name>=<extent>" -- <name> the
// factor's user tag ("" when anonymous), <extent> its static extent ("" when
// not a literal). `|`, `=` and `%` inside a name are percent-escaped (a
// provider axis name may contain any of them). `__`-prefixed so the seams
// that read a Tag as a user-written NAME leave it alone; `ixKindOfTag` maps
// it to IxKPlain (the record is a plain simplex pool, like every SymIdx).

let productTagPrefix = "__prod|"

let private escapeProductName (s: string) =
    s.Replace("%", "%25").Replace("|", "%7C").Replace("=", "%3D")

let private unescapeProductName (s: string) =
    s.Replace("%7C", "|").Replace("%3D", "=").Replace("%25", "%")

/// Serialize a product frame's factors (user name, static extent) into its
/// canonical Tag.
let mkProductTag (factors: (string option * int64 option) list) : string =
    let one (name: string option, ext: int64 option) =
        let n = match name with Some n -> escapeProductName n | None -> ""
        let e = match ext with Some v -> string v | None -> ""
        $"{n}={e}"
    productTagPrefix + (factors |> List.map one |> String.concat "|")

/// Parse a product Tag back into its factors. Total: any string not produced
/// by mkProductTag yields None.
[<return: Struct>]
let (|ProductTag|_|) (tag: string) : (string option * int64 option) list voption =
    if not (tag.StartsWith productTagPrefix) then ValueNone
    else
        let body = tag.Substring productTagPrefix.Length
        if body = "" then ValueNone
        else
            let entries =
                body.Split '|' |> Array.toList
                |> List.map (fun entry ->
                    match entry.IndexOf '=' with
                    | -1 -> None
                    | sep ->
                        let name = entry.Substring(0, sep)
                        let ext = entry.Substring(sep + 1)
                        let nameOpt = if name = "" then None else Some (unescapeProductName name)
                        if ext = "" then Some (nameOpt, None)
                        else
                            match System.Int64.TryParse ext with
                            | true, v -> Some (nameOpt, Some v)
                            | _ -> None)
            if List.forall Option.isSome entries then ValueSome (List.map Option.get entries) else ValueNone

/// Does this Tag carry a product frame?
let isProductTag (tag: string) : bool = tag.StartsWith productTagPrefix


/// A `__` Tag that is a compiler KIND SENTINEL or placeholder (`__anon`,
/// `__raggedidx`, `__halowin|...`, a provider's provenance key) -- as opposed
/// to a product frame, which is a real index space with a static extent and
/// user-visible factors. The subscript judgment's extent rules read this: a
/// product-framed group's coordinates are range-checked like a named slot's,
/// where a sentinel's placeholder extent is not trusted.
let isKindSentinelTag (tag: string) : bool = tag.StartsWith "__" && not (isProductTag tag)

/// A Tag the COMPILER writes, as opposed to the name of an index type the
/// author declared under the `__` prefix (`type __L = Idx<3>`, G409). A closed
/// list: the kind sentinels below, and every tag with a payload (`__halowin|..`,
/// `__irreps:..`, `__prod|..`, a store's `__icaxis|..`), which no identifier
/// can spell.
let isCompilerTag (tag: string) : bool =
    tag.StartsWith "__"
    && (tag |> Seq.exists (fun c -> not (System.Char.IsLetterOrDigit c || c = '_'))
        || tag.StartsWith "__error_"
        || (match tag with
            | "__anon" | "__seq" | "__orbidx" | "__group_outer" | "__group_member"
            | "__compoundidx" | "__compoundidx_dynamic" | "__sparseidx"
            | "__raggedidx" | "__raggedidx_inline" | "__raggedidx_opaque"
            | "__depidx" | "__depidx_outer" | "__depidx_inner" -> true
            | _ -> false))

// Halo window tag encoding. Like IrrepsIdx, the payload rides IN the Tag:
// "__halowin|<k>:<innerName>|<o1,o2,..>", <k> = 'd' (dense inner) or 'c'
// (compound inner: ordinals walk PRESENT cells), <innerName> = wrapped
// index's alias, csv = static signed offset set (center = 0). Loop building
// re-derives the center's start offset per-slot (shared IRRange offset
// can't express multi-slot ranges); window reads re-derive offset set/kind.

let haloWinTagPrefix = "__halowin|"

/// The parameters of the kernel `zip(A, B)` is a map with, as a value
/// (TypeCheckInfer.inferZip): `__zipcell<member>_<coordinate>`.
let zipMemberPrefix = "__zipcell"

/// The position of a stretch written as a subscript, `m(ix, 0..2)`, in the map
/// that reads it (TypeCheckInfer.liftedSubscript): `__stretch<argument>`.
let stretchPositionPrefix = "__stretch"

/// The binding an index cast `(e : I)` emits for its CHECKED CONVERSION
/// (TypeCheckSupport.checkedIndexConversion): `{ let __idxcastN = e;
/// check(0 <= __idxcastN < n, BL8006); __idxcastN : Nat<I> }`. Zonk and the
/// post-zonk subscript sweep recognize the cast by this name (formalism 3.10).
let indexCastBindingPrefix = "__idxcast"

/// The names the INTERIOR of a product recurrence's front mints (TypeCheckDomainInduction, rule `rec-front-interior`): its
/// cell loop's variable and its coordinates, which the front's interval proof places inside the domain. No user can spell
/// the `$`, so an index cast of such a name needs no run-time check.
let frontInteriorPrefix = "__front_interior$"

/// Parse a halo window Tag into (isCompound, inner alias name, offset list).
/// Total: any string not shaped like a halo tag yields None.
[<return: Struct>]
let (|HaloWinTag|_|) (tag: string) : (bool * string * int list) voption =
    if not (tag.StartsWith haloWinTagPrefix) then ValueNone
    else
        match tag.Split '|' with
        | [| _; marked; csv |] when marked.Length >= 2 && (marked[0] = 'd' || marked[0] = 'c') && marked[1] = ':' ->
            let offs =
                csv.Split ',' |> Array.toList
                |> List.map (fun s -> match System.Int32.TryParse s with true, v -> Some v | _ -> None)
            if List.forall Option.isSome offs && not offs.IsEmpty then
                ValueSome (marked[0] = 'c', marked.Substring 2, List.map Option.get offs)
            else ValueNone
        | _ -> ValueNone

/// The halo ACCESS DESCRIPTION (docs/plans/structural/02, section 2.1): which
/// input ordinals one output ordinal's window may read. Parsed ONCE from the
/// slot tag (or built from the surface literals by the AD lane), and read by
/// every consumer -- the checker's offset and extent guards, the codegen and
/// interpreter BL8009 guards, the halo carousel, the reverse-mode gather --
/// rather than re-derived from the tag at each. The tag stays the CARRIER:
/// it already survives every index-record rewrite.
///
/// Reach = Offsets union {0}: the centre is always readable. `Start` is the
/// centre's first valid ordinal in the inner space (the shrunk loop begins at
/// 0), `Shrink` the interior lost to the reach on both sides; the output
/// extent M of a slot over an inner extent N is N - Shrink.
type HaloAccess = {
    /// The wrapped index alias ("" when anonymous or surface-built).
    Inner: string
    /// The DECLARED offset set, as written.
    Offsets: int list
    /// max 0 (-(min 0 (min Offsets)))
    Start: int64
    /// (-(min 0 (min Offsets))) + max 0 (max Offsets)
    Shrink: int64
    /// A "c:" tag: ordinals walk the PRESENT cells of a compound inner.
    IsCompound: bool
}

let haloAccessOf (inner: string) (offsets: int list) (isCompound: bool) : HaloAccess =
    let lo = min 0 (List.min offsets)
    let hi = max 0 (List.max offsets)
    { Inner = inner; Offsets = offsets
      Start = int64 (-lo); Shrink = int64 (hi - lo); IsCompound = isCompound }

/// Parse a slot tag into its access record. Total: None for a non-halo tag.
let haloAccessOfTag (tag: string) : HaloAccess option =
    match tag with
    | HaloWinTag (isC, inner, offs) -> Some (haloAccessOf inner offs isC)
    | _ -> None

/// The reach, sorted: the declared offsets and 0.
let haloReach (h: HaloAccess) : int list = (0 :: h.Offsets) |> List.distinct |> List.sort

/// Is a literal offset inside the reach the interior was shrunk for?
let haloOffsetInReach (h: HaloAccess) (o: int) : bool =
    let r = haloReach h
    o >= List.min r && o <= List.max r

/// FORWARD DEMAND: the input window [lo', hi') an output tile [lo, hi) reads.
/// Over the whole output [0, M) this is [0, M + Shrink) = [0, N): the extent
/// guards' "declared inner extent" is `snd (haloDemand h (0, M))`.
let haloDemand (h: HaloAccess) (lo: int64, hi: int64) : int64 * int64 =
    let r = haloReach h
    (lo + h.Start + int64 (List.min r), hi - 1L + h.Start + int64 (List.max r) + 1L)

/// TRANSPOSE: the (offset, output ordinal) pairs that read input ordinal `j`
/// -- the boundary is ZeroOutside (an output ordinal outside [0, M) does not
/// exist, so it contributes nothing). Every j in [0, N) has at least one
/// contributor because 0 is in the reach.
let haloContributors (h: HaloAccess) (outExtent: int64) (j: int64) : (int * int64) list =
    haloReach h
    |> List.map (fun o -> (o, j - h.Start - int64 o))
    |> List.filter (fun (_, i) -> 0L <= i && i < outExtent)

/// The run geometry of every `Chunked` alias registered in the current
/// compilation, by alias (docs/plans/structural/07): what the stencil
/// emitter reads to drive a halo map over a streamed segmented source one
/// run at a time (§2.3). The checker records it beside its own
/// Segmentations table; AsyncLocal, like the provider registries, so
/// parallel test compilations do not see each other. Uniform aliases retain
/// only extent/edge; explicit consumers request expansion when needed.
module SegmentTable =
    open System.Threading
    type Runs =
        | UniformRuns of extent: int64 * edge: int64
        | ExplicitRuns of offsets: int64 list
    let private table = new AsyncLocal<Map<string, Runs> | null>()
    let private entries () = match table.Value with null -> Map.empty | v -> v
    let record (alias: string) (offsets: int64 list) = table.Value <- Map.add alias (ExplicitRuns offsets) (entries ())
    let recordUniform (alias: string) (extent: int64) (edge: int64) =
        table.Value <- Map.add alias (UniformRuns (extent, edge)) (entries ())
    let tryFindRuns (alias: string) : Runs option = Map.tryFind alias (entries ())
    /// Compatibility expansion for consumers that require an explicit table.
    /// The certified uniform halo path never calls this O(number of runs) API.
    let toExplicitOffsets (runs: Runs) : int64 list =
        match runs with
        | ExplicitRuns offsets -> offsets
        | UniformRuns (n, k) ->
            if n < 0L || k <= 0L || (n > 0L && k > n) then
                Blade.Failure.internalError "segmentation" $"invalid uniform segmentation extent/edge (extent {n}, edge {k})"
            if n = 0L then [0L; 0L]
            else
                let rec loop at acc =
                    if at = n then List.rev (n :: acc)
                    else loop (at + min k (n - at)) (at :: acc)
                loop 0L []
    let tryFind (alias: string) : int64 list option = tryFindRuns alias |> Option.map toExplicitOffsets
    let reset () = table.Value <- Map.empty

/// WHERE A DECLARED TYPE CAME FROM (D11: module-qualified type identity).
/// A type, index type or variant constructor declared by a NON-main module
/// `A` has the IDENTITY `A.P` (A's own `P`, never confused with B's `P` or
/// main's): what IRTNamed / an index `Tag` / IRefNamed / VariantTags /
/// IRTypeDef carry from the declaration on. The main module's declarations
/// keep their bare names (a single-module program is unchanged). This table
/// maps a qualified identity to its declaring module and SOURCE name, for
/// every consumer that shows a type to the user (diagnostics, printed struct
/// and enum values) -- never string surgery on the identity (dotted module
/// names, provider axes `store.index.y` and synthesized tags all contain
/// dots). The mapping is a pure function of the declaration (module and
/// name), so one process-wide table serves every compilation.
module TypeOrigins =
    let private table = System.Collections.Concurrent.ConcurrentDictionary<string, string * string>()
    /// The identity of `source` declared in `moduleName` (None = main).
    let identityOf (moduleQualifier: string option) (source: string) : string =
        match moduleQualifier with
        // A `__`-prefixed (synthetic) name keeps its spelling: the prefix is
        // what every gate reads to treat it as compiler-made (plot.blade's
        // `__B16` index aliases), so a qualifier must never hide it.
        | Some m when m <> "" && not (source.StartsWith "__") -> m + "." + source
        | _ -> source
    let record (identity: string) (moduleName: string) (source: string) =
        if identity <> source then table[identity] <- (moduleName, source)
    let tryFind (identity: string) : (string * string) option =
        match table.TryGetValue identity with
        | true, v -> Some v
        | _ -> None
    /// The name the program wrote: a qualified identity's source name, any
    /// other string as-is.
    let sourceName (identity: string) : string =
        match table.TryGetValue identity with
        | true, (_, s) -> s
        | _ -> identity
    let isQualified (identity: string) : bool = table.ContainsKey identity
    /// THE MAIN MODULE of a program of `count` modules: the entry, which
    /// every program-assembling path (ModuleResolve's dependency order, the
    /// multi-file corpus harness, `ide check`'s dependency prepend) puts LAST.
    /// Its declarations keep bare names -- the checker's identity rule and
    /// Lowering.qualifyModuleNames' value rule read this one predicate.
    let isMainModule (index: int) (count: int) : bool = index = count - 1
    /// The C++ spelling of a type / constructor identity: the module dots
    /// become `__` (the binding scheme, `A.x` -> `A__x`); a main-module name
    /// is unchanged.
    let cppName (identity: string) : string =
        if table.ContainsKey identity then identity.Replace(".", "__") else identity

/// Optional private intermediate capability. These are tracked workspace and
/// serialized disk allowances, NOT a whole-program memory or physical disk cap.
/// A caller deliberately binding this policy to an artifact authorizes its
/// persistent scratch behavior. None at existing entry points stays resident.
/// BlockCells 0 = the certified source's chunk edge (resolved after the
/// certificate); ResidentBytes = the RETAIN allowance: a certified region
/// whose resident intermediate (8 N bytes, the logical pool) fits it keeps
/// the resident two-pass emission (0 = never retain: always spool).
type PrivateSpoolPolicy = {
    Root: string
    TrackedWorkspaceBytes: uint64
    LogicalDiskBytes: uint64
    BlockCells: uint64
    ResidentBytes: uint64
}

/// The center's first valid ordinal for a halo slot (a projection of the
/// record; kept for its call sites).
let haloStartOffsetOfTag (tag: string) : int64 option =
    haloAccessOfTag tag |> Option.map _.Start

/// Interior loss of a halo slot (a projection of the record; kept for its
/// call sites). Dense slots fold this into the extent at typecheck; compound
/// slots (whose extent is the runtime mask cardinality) subtract it at the
/// loop bound.
let haloShrinkOfTag (tag: string) : int64 option =
    haloAccessOfTag tag |> Option.map _.Shrink

// Provider PACKED-POOL provenance tags (icechunk plan section 5.3).
//
// A dense provider axis carries its provenance in a "__icaxis|" Tag, which is
// what makes cross-repo/diverged-axis arithmetic refuse: co-iteration decides
// axis agreement from the Tag alone. A PACKED variable's pool axis is not a
// dimension -- its extent is a derived cardinality, so it never joins the
// module's shared dim universe and never reached that tag -- and an untagged
// axis is "some axis of this cardinality", which two different repos' pools
// silently share. These prefixes give a pool axis the same provenance the
// dense axes have.
//
// TWO prefixes because the Tag doubles as the KIND sentinel and a pool comes
// in two kinds: a depth-1 simplex pool (SymIdx/AntisymIdx storage) is IxKPlain,
// an iterated-wreath pool (OrbIdx) is IxKOrbit and would otherwise carry the
// "__orbidx" sentinel. `ixKindOfTag` below maps each spelling back, which is
// what IRValidate's Tag/IxKind agreement check requires. Both start with
// `providerPoolTagStem`, so one predicate recognises the family, and both start
// with `__` so the seams that read a Tag as a user-written NAME
// (`checkArrayIndexTags`, `elemTypeForIterationIndex`, `Ide.indexNamesOf`)
// leave them alone -- exactly as for "__icaxis|". `unify` is the one seam that
// USED to be on that list and is not: see `isProviderAxisTag` below.
let providerPoolTagStem = "__icpool"
/// Depth-1 simplex pool (SymIdx/AntisymIdx/Hermitian storage): IxKPlain.
let providerPoolTagPrefix = "__icpool|"
/// Iterated-wreath pool (OrbIdx, depth >= 2): IxKOrbit.
let providerOrbPoolTagPrefix = "__icpoolorb|"

/// Does this Tag carry packed-pool provenance (either kind)?
let isProviderPoolTag (tag: string) : bool = tag.StartsWith providerPoolTagStem

/// A DENSE provider dimension's provenance prefix. The tag's SHAPE and the
/// reasoning behind it live at `IcechunkProvider.axisTag`, which re-exports
/// this binding as `axisTagPrefix`; the literal sits here because the two
/// predicates that read it (`Unify.indexPairIncompatible`,
/// `TypeLower.indexNamesCoIterable`) compile before the provider does.
let providerAxisTagPrefix = "__icaxis|"

/// Does this Tag carry PROVIDER provenance of any flavour -- a dense axis, a
/// simplex pool, or a wreath pool?
///
/// The family exists because these three tags are `__`-prefixed for one
/// narrow reason (the four seams above must not read them as user-written
/// names) and are otherwise NOT synthetic at all: a synthetic tag is a KIND
/// sentinel, structural and shared by every record of that kind, while a
/// provider tag is an IDENTITY -- which repo, which version of the dim -- and
/// two different ones are two different axes. Every seam that decides axis
/// AGREEMENT therefore has to treat them nominatively, which is what this
/// predicate marks. `__orbidx`, `__sparseidx`, `__anon` and friends stay
/// exempt; they are sentinels, and comparing them would refuse sound code.
let isProviderAxisTag (tag: string) : bool =
    tag.StartsWith providerAxisTagPrefix || isProviderPoolTag tag

/// The name a factor record contributes to a product frame (`mkProductTag`):
/// its user-written tag, or a provider axis identity (a name the STORE
/// wrote); a kind sentinel (`__anon`, ...) contributes none -- the factor is
/// anonymous. Sits here, after `isProviderAxisTag`, which it reads.
let productFactorNameOf (tag: string option) : string option =
    match tag with
    | Some t when t <> "" && (not (t.StartsWith "__") || isProviderAxisTag t) -> Some t
    | _ -> None

// ---------------------------------------------------------------------------
// Provider seams that the DIAGNOSTIC layer needs (icechunk review pass)
// ---------------------------------------------------------------------------

/// Raised by a provider whose STORE RESOLUTION failed: the repo does not
/// exist, the ref does not resolve (typo'd, ambiguous, a deleted-tag
/// tombstone), the header is not spec 2, the status is Offline, the snapshot
/// carries a virtual chunk ref or a nested group -- every refusal that makes
/// the store's dims and variables untypeable.
///
/// WHY A TYPE AND NOT `failwith`. `TypeCheck.checkDecl`'s catch-all used to
/// swallow every icechunk store-resolution refusal and fall back to opaque
/// types, so `blade check` and the editor reported NOTHING and the error only
/// surfaced under `emit`/`run` once lowering re-opened the store. A named
/// type lets that arm re-raise as a spanned diagnostic while leaving every
/// other provider's silent fallback untouched: zarr/netcdf/csv do not raise
/// this.
///
/// WHY A CLASS AND NOT `exception ProviderResolutionError of string`. The
/// message has to survive as `.Message` -- `Lowering.lower` and
/// `lowerCheckedProgram` surface an escaping provider failure through exactly
/// that property, and an F# exception DECLARATION leaves `Message` at the
/// default "Exception of type ... was thrown", blanking every lowering-phase
/// refusal text in one stroke.
type ProviderResolutionError(message: string) =
    inherit System.Exception(message)

/// Extension point: the provider layer registers the decoder that turns one of
/// its axis Tags into the DISPLAY NAME a user would recognise
/// (`__icaxis|lat@wx:9f3a1c...` -> `lat`, and a split identity -> `lat#2`);
/// see `ProviderStatics.install`.
///
/// Behind a hook because the refusal sites that print tags -- `TypeLower`'s two
/// co-iteration messages and `TypeEnv.formatTypeError` -- must not depend on a
/// provider module, and because leaving it UNREGISTERED has to reproduce
/// today's behaviour exactly (the raw tag, verbatim). That is what keeps a
/// standalone `#load` of the front-end files honest, and what makes the
/// decoder's absence a display regression rather than a crash.
let mutable private providerAxisTagDecoder : (string -> string option) option = None

let registerProviderAxisTagDecoder (f: string -> string option) : unit =
    providerAxisTagDecoder <- Some f

/// The decoded display name of a Tag: `None` when no decoder is installed, or
/// when the tag is not one the installed decoder recognises. Never throws --
/// a diagnostic must not die while rendering itself.
let tryDecodeAxisTag (tag: string) : string option =
    match providerAxisTagDecoder with
    | Some f -> (try f tag with _ -> None)
    | None -> None

/// A Tag as it should APPEAR in a diagnostic: the decoded provider name when
/// there is one, the raw tag otherwise. The raw case covers every user-written
/// name (which is already its own display form), every kind sentinel, and every
/// tag at all before `ProviderStatics.install` has run.
let displayTagName (tag: string) : string =
    match tryDecodeAxisTag tag, TypeOrigins.tryFind tag with
    | Some n, _ -> n
    // (a type the compiler made, whose text is no name: the values a static mask keeps, G1008)
    | None, Some ("", written) -> written
    // (a range's own mark for an axis nobody named)
    | None, _ -> if tag = "__anon" then "<unnamed>" else tag

/// Extension point: WHY a provider axis identity differs from the one it split
/// from ("coordinate content differs", "extent 5 -> 10", ...), keyed on the
/// tag that identity carries. The provider records this at mint time and,
/// until now, nothing ever printed it -- so a diverged-checkout refusal told
/// the user THAT two axes disagree and never WHICH FACT about the store made
/// them disagree, which is the one thing they cannot recover by reading the
/// program.
let mutable private providerAxisSplitReason : (string -> string option) option = None

let registerProviderAxisSplitReason (f: string -> string option) : unit =
    providerAxisSplitReason <- Some f

let tryAxisSplitReason (tag: string) : string option =
    match providerAxisSplitReason with
    | Some f -> (try f tag with _ -> None)
    | None -> None

/// The ONE clause a refusal between two DIFFERENT provider identities of the
/// SAME axis earns, or `None` when the pair is not that.
///
/// The case exists because the display name deliberately drops everything that
/// discriminates two identities except the split ordinal: two checkouts of one
/// repo print as 'lat' and 'lat#2' (informative but unexplained), and two
/// REPOS' `lat` print identically (uninformative). Both read as "these are the
/// same axis, why the refusal?" -- so the clause says which of the two it is,
/// and, when the mint table remembers, the store fact behind it.
///
/// One line, appended: every existing pin on the sentence in front of it keeps
/// matching.
let providerSplitClause (tagA: string) (tagB: string) : string option =
    if tagA = tagB || not (isProviderAxisTag tagA) || not (isProviderAxisTag tagB) then None
    else
        match tryDecodeAxisTag tagA, tryDecodeAxisTag tagB with
        | Some a, Some b when a = b ->
            // Same DISPLAY name and different tags: nothing on the line above
            // distinguishes them, so this clause is the whole diagnosis.
            match tryAxisSplitReason tagB |> Option.orElse (tryAxisSplitReason tagA) with
            | Some reason -> Some $"(these are two identities of axis '{a}': {reason})"
            | None ->
                Some $"(two different axes both print as '{a}' here: they carry different store provenance -- a diverged checkout, or a different repo)"
        | Some a, Some b ->
            // Different display names. When they share a base dim name the
            // ordinal already says "two identities"; the reason says why.
            let baseOf (n: string) = match n.IndexOf '#' with | i when i > 0 -> n.Substring(0, i) | _ -> n
            if baseOf a = baseOf b then
                match tryAxisSplitReason tagB |> Option.orElse (tryAxisSplitReason tagA) with
                | Some reason -> Some $"(these are two identities of axis '{(baseOf a)}': {reason})"
                | None -> None
            else None
        | _ -> None

/// Derive the kind from a (possibly user-supplied) Tag value: sentinel strings
/// map to their kind, anything else (user names, "__anon", None) is IxKPlain.
/// For dynamic-tag sites; a literal sentinel should state IxKind directly.
let ixKindOfTag (tag: string option) : IxKind =
    match tag with
    | Some "__compoundidx" -> IxKCompound
    | Some "__compoundidx_dynamic" -> IxKCompoundDynamic
    | Some "__sparseidx" -> IxKSparse
    | Some "__orbidx" -> IxKOrbit
    | Some "__depidx" -> IxKDep
    | Some "__depidx_inner" -> IxKDepInner
    | Some "__depidx_outer" -> IxKDepOuter
    | Some "__raggedidx" -> IxKRagged
    | Some "__raggedidx_inline" -> IxKRaggedInline
    | Some "__raggedidx_opaque" -> IxKRaggedOpaque
    | Some "__group_outer" -> IxKGroupOuter
    | Some "__group_member" -> IxKGroupMember
    | Some "__seq" -> IxKSeq
    | Some "__error_ragged_no_prior" -> IxKErrorRaggedNoPrior
    | Some "__error_irreps_bad_spec" -> IxKErrorIrrepsBadSpec
    | Some "__error_pgirreps_bad_spec" -> IxKErrorPgIrrepsBadSpec
    | Some "__error_tree_bad_shape" -> IxKErrorTreeBadShape
    | Some t when t.StartsWith irrepsTagPrefix -> IxKIrreps
    | Some t when t.StartsWith pgIrrepsTagPrefix -> IxKPgIrreps
    | Some t when t.StartsWith treeTagPrefix -> IxKTree
    // A provider pool tag REPLACES the record's kind sentinel, so it has to
    // decode back to the kind the record actually carries. The wreath spelling
    // stands in for "__orbidx"; the depth-1 spelling falls through to IxKPlain
    // below, which is what a simplex pool record carries (its symmetry, not its
    // IxKind, is what makes it compact).
    | Some t when t.StartsWith providerOrbPoolTagPrefix -> IxKOrbit
    // A compound-inner halo slot keeps IxKCompound: the compound machinery
    // (cidx materialization, cardinality bound) must still engage. Dense
    // halo slots fall through to IxKPlain like any other "__" placeholder.
    | Some t when t.StartsWith (haloWinTagPrefix + "c:") -> IxKCompound
    | _ -> IxKPlain

/// Ragged FAMILY: dimensions whose extent varies per outer row.
let isRaggedFamilyKind (k: IxKind) : bool =
    match k with
    | IxKRagged | IxKRaggedInline | IxKRaggedOpaque -> true
    | _ -> false

/// Ragged-ROW family: inner dims whose rank-1 rows carry their length inline
/// (`.len` on a RaggedRow<T>) rather than via `.extents` -- peeled ragged
/// rows, DepIdx-allocated inners, and group_by members all share this shape.
let isRaggedRowKind (k: IxKind) : bool =
    match k with
    | IxKRagged | IxKRaggedInline | IxKRaggedOpaque
    | IxKDepInner | IxKGroupMember -> true
    | _ -> false

/// The MAGNITUDE of a unit relative to the base-unit product named by its
/// `Dims` -- what makes `day` differ from `second` when both are {second: 1}.
/// Kept EXACT and SYMBOLIC: a rational Num/Den times a product of named
/// irrational constants with integer exponents. `86400 * second` is
/// {86400/1, {}}; `2 * pi * radian` is {2/1, {pi: 1}}.
///
/// Nothing rounds during unit ALGEBRA -- mul/div/pow compose the rationals
/// exactly and ADD the constant exponents -- so `turn / turn` cancels to
/// exactly 1 rather than to 6.28.../6.28.... A float appears only when a
/// conversion factor is materialized at a seam (scaleToCppFactor), and `pi`
/// materializes as the BACKEND's constant rather than a decimal we wrote
/// down, so the C++ value is correctly rounded.
type UnitScale = {
    Num: bigint
    /// Strictly positive; the sign of the rational lives on Num.
    Den: bigint
    /// Irrational factors by integer exponent, e.g. pi^1. Zero exponents are
    /// normalized away, so `Map.isEmpty` means "purely rational".
    Consts: Map<string, int>
}

/// Reduce to lowest terms, force Den > 0, and drop zero constant exponents.
/// Every UnitScale in circulation is normalized, so structural equality is
/// exact scale equality -- which is what the seam checks compare.
let private normScale (num: bigint) (den: bigint) (consts: Map<string, int>) : UnitScale =
    if den.IsZero then
        // Only reachable from `x / 0` in a unit RHS; the parser rejects a
        // zero literal before this, so this is a belt-and-braces invariant.
        Blade.Failure.internalError "units" "unit scale: zero denominator"
    let signFix = if den.Sign < 0 then bigint -1 else bigint 1
    let num = num * signFix
    let den = abs den
    let g =
        let g0 = System.Numerics.BigInteger.GreatestCommonDivisor (abs num, den)
        if g0.IsZero then bigint 1 else g0
    { Num = num / g
      Den = den / g
      Consts = consts |> Map.filter (fun _ e -> e <> 0) }

/// The unity scale: every unit declared without an explicit factor has it.
let scaleOne : UnitScale = { Num = bigint 1; Den = bigint 1; Consts = Map.empty }

let scaleOfRational (num: bigint) (den: bigint) : UnitScale = normScale num den Map.empty

/// A named irrational factor (`pi`), carried symbolically to emission.
let scaleOfConst (name: string) : UnitScale = normScale (bigint 1) (bigint 1) (Map.ofList [(name, 1)])

let scaleIsOne (s: UnitScale) : bool =
    s.Num.IsOne && s.Den.IsOne && Map.isEmpty s.Consts

let private mergeConsts f (a: Map<string, int>) (b: Map<string, int>) =
    Map.fold (fun acc k v ->
        let existing = Map.tryFind k acc |> Option.defaultValue 0
        Map.add k (f existing v) acc) a b

let scaleMul (a: UnitScale) (b: UnitScale) : UnitScale =
    normScale (a.Num * b.Num) (a.Den * b.Den) (mergeConsts (+) a.Consts b.Consts)

let scaleDiv (a: UnitScale) (b: UnitScale) : UnitScale =
    // b.Num moves to the denominator, so a zero numerator on the divisor is
    // the one way normScale's zero-denominator guard can fire.
    normScale (a.Num * b.Den) (a.Den * b.Num) (mergeConsts (-) a.Consts b.Consts)

let scalePow (s: UnitScale) (n: int) : UnitScale =
    if n = 0 then scaleOne
    elif n > 0 then
        normScale (System.Numerics.BigInteger.Pow (s.Num, n))
                  (System.Numerics.BigInteger.Pow (s.Den, n))
                  (s.Consts |> Map.map (fun _ e -> e * n))
    else
        let k = -n
        normScale (System.Numerics.BigInteger.Pow (s.Den, k))
                  (System.Numerics.BigInteger.Pow (s.Num, k))
                  (s.Consts |> Map.map (fun _ e -> e * n))

/// Floor of the integer square root, but ONLY when it is exact -- None when
/// `n` is not a perfect square (and for a negative `n`, which no declared
/// magnitude produces but the type allows).
///
/// bigint has no Sqrt, and going through `float` would round: a magnitude is
/// arbitrary-precision (`(10^9)^2` is a legal unit RHS) and a double cannot
/// even represent every 64-bit square, so the answer has to be computed in
/// integers. Newton's iteration on x <- (x + n/x)/2 DECREASES monotonically
/// to floor(sqrt n) from any start above the true root, so the first
/// non-decrease is the fixed point; seeding at 2^ceil(bits/2) (safely above
/// the root, since n < 2^bits) keeps the step count logarithmic. The final
/// `x * x = n` is what makes the result exact rather than floored.
let private bigintSqrtExact (n: bigint) : bigint option =
    if n.Sign < 0 then None
    elif n.IsZero || n.IsOne then Some n
    else
        let mutable x = System.Numerics.BigInteger.Pow (bigint 2, int ((n.GetBitLength () + 1L) / 2L))
        let mutable next = (x + n / x) / bigint 2
        while next < x do
            x <- next
            next <- (x + n / x) / bigint 2
        if x * x = n then Some x else None

/// Exact square root of a MAGNITUDE, or None when there is not one. Both
/// Num and Den must be perfect squares and every named-constant exponent
/// must be even (`pi^2` halves to `pi`; a lone `pi` has no representable
/// root, since the grammar carries integer exponents only).
///
/// Refusing is the point: this module's invariant is that nothing rounds
/// during unit algebra, so `sqrt` of `4047 * meters^2` has no answer here --
/// approximating it would put a wrong conversion factor in a TYPE, where no
/// later check can catch it.
let scaleSqrt (s: UnitScale) : UnitScale option =
    if s.Consts |> Map.exists (fun _ e -> e % 2 <> 0) then None
    else
        match bigintSqrtExact s.Num, bigintSqrtExact s.Den with
        | Some num, Some den -> Some (normScale num den (s.Consts |> Map.map (fun _ e -> e / 2)))
        | _ -> None

/// Render a scale for diagnostics: `86400`, `1 / 60`, `2 * pi`, `pi^2 / 4`, `1 / (2 * pi)`.
/// The rational numerator is elided when it is 1 and a constant carries the
/// numerator instead, so `2 * pi` does not print as `2 * pi` with a stray 1.
let ppUnitScale (s: UnitScale) : string =
    let ppConst (n, e) = if abs e = 1 then n else $"{n}^{abs e}"
    let numConsts = s.Consts |> Map.toList |> List.filter (fun (_, e) -> e > 0) |> List.map ppConst
    let denConsts = s.Consts |> Map.toList |> List.filter (fun (_, e) -> e < 0) |> List.map ppConst
    let numParts =
        (if s.Num.IsOne && not (List.isEmpty numConsts) then [] else [string s.Num]) @ numConsts
    let denParts = (if s.Den.IsOne then [] else [string s.Den]) @ denConsts
    let numStr = if List.isEmpty numParts then "1" else String.concat " * " numParts
    if List.isEmpty denParts then numStr
    else
        // `1 / (2 * pi)`: without the parentheses the text reads back as `pi / 2`.
        let den = String.concat " * " denParts
        if denParts.Length > 1 then $"{numStr} / ({den})" else $"{numStr} / {den}"

/// Irrational constants usable as unit scale factors, by double value.
/// `System.Math.PI` is the correctly-rounded double for pi, bit-identical to
/// C++'s `M_PI` on every platform Blade targets -- and codegen renders a
/// double through `floatToCppLiteral`, which is shortest-ROUND-TRIP, so the
/// constant reaches the compiler as the exact same bits rather than as a
/// decimal either side truncated. That is what lets a conversion factor be
/// an ordinary float literal without a symbolic-constant IR node.
///
/// `pi` resolves only AFTER `env.Units`, so a user's own `Unit pi` still wins
/// and no existing program changes meaning.
let unitScaleConstants : Map<string, float> =
    Map.ofList [ ("pi", System.Math.PI) ]

/// The double a conversion by this scale multiplies by: the numerator
/// product, then each denominator factor divided out in turn. Integers go in
/// as exact doubles and the division happens once, in IEEE, so `1/60` is the
/// correctly-rounded quotient rather than a decimal truncated on the way out.
///
/// An unknown constant yields nan; resolveUnitExpr rejects those names before
/// a signature carrying one can be built, so it is unreachable in practice.
let scaleToFloat (s: UnitScale) : float =
    let constTerms sign =
        s.Consts
        |> Map.toList
        |> List.filter (fun (_, e) -> sign * e > 0)
        |> List.collect (fun (n, e) ->
            List.replicate (abs e) (Map.tryFind n unitScaleConstants |> Option.defaultValue nan))
    let num = (float s.Num) :: constTerms 1 |> List.fold (*) 1.0
    (float s.Den) :: constTerms -1 |> List.fold (/) num

/// Unit of measure signature. `Dims` is the STRUCTURAL layer: a product of
/// base units with integer exponents (e.g. velocity = {meters: 1, seconds:
/// -1}); dimensionless = empty map. `Nominal` is the QUANTITY layer: a
/// nominal identity declared via `Unit speed: mps`, entailing exactly the
/// dims it was declared with. Structural units and plain aliases carry
/// Nominal = None; the nominal layer is exactly one level deep (quantity
/// names are TERMINAL in unit algebra). `Scale` is the MAGNITUDE layer: how
/// many of the Dims product one of this unit is (`day` = 86400 `second`).
///
/// Dims and Scale are deliberately independent: two signatures with equal
/// Dims and different Scale are the SAME physical quantity in different
/// magnitudes, so they are CONVERTIBLE (unitCompatible) but not
/// interchangeable (unitSameScale). Values are never canonicalized into base
/// units -- a `Float64<day>` holds a day-magnitude number -- so a conversion
/// factor is materialized only where two magnitudes actually meet.
///
/// `Open` marks a unit that is NOT KNOWN YET (G838, G839): the value was
/// computed from a parameter whose unit only a later application decides, so
/// `x * h` over an open `x` is no `meter`. It is unitOpen and nothing else:
/// every rule answers unitOpen for it, and it agrees with every signature, so
/// nothing is claimed and nothing refused until the unit walk
/// (TypeCheckInferUnits.kernelBodyUnits) recomputes the body with the
/// parameters' units. A type without a unit is different: a bare number.
type UnitSig = { Nominal: string option; Dims: Map<string, int>; Scale: UnitScale; Open: bool }

/// Unit arithmetic: dimensionless (no nominal, empty dims, unity scale)
let unitDimensionless : UnitSig = { Nominal = None; Dims = Map.empty; Scale = scaleOne; Open = false }

/// The unit of a value whose unit is decided later (see UnitSig.Open).
let unitOpen : UnitSig = { unitDimensionless with Open = true }

/// A structural (non-nominal) signature over the given dims, unity scale.
let unitOfDims (dims: Map<string, int>) : UnitSig = { unitDimensionless with Dims = dims }

/// A structural signature over the given dims at an explicit magnitude.
let unitOfDimsScaled (dims: Map<string, int>) (scale: UnitScale) : UnitSig =
    { unitDimensionless with Dims = dims; Scale = scale }

/// Normalize: remove zero-exponent entries (nominal and scale untouched)
let unitNormalize (u: UnitSig) : UnitSig =
    { u with Dims = u.Dims |> Map.filter (fun _ exp -> exp <> 0) }

/// Unit multiplication: add exponents, MULTIPLY scales. Multiplicative
/// composition DROPS the nominal layer: a quantity is an identity, not a
/// factor, so `speed * s` yields the structural product of the dims.
///
/// The scale riding along is what makes `*` and `/` conversion-FREE:
/// `Float64<day> * Float64<meter/second>` needs no runtime work, because the
/// 86400 lands in the result TYPE rather than in the emitted expression.
let unitMul (a: UnitSig) (b: UnitSig) : UnitSig =
    if a.Open || b.Open then unitOpen else
    let merged =
        Map.fold (fun acc k v ->
            let existing = Map.tryFind k acc |> Option.defaultValue 0
            Map.add k (existing + v) acc) a.Dims b.Dims
    unitNormalize (unitOfDimsScaled merged (scaleMul a.Scale b.Scale))

/// Unit division: subtract exponents, DIVIDE scales (drops nominal, like unitMul)
let unitDiv (a: UnitSig) (b: UnitSig) : UnitSig =
    if a.Open || b.Open then unitOpen else
    let merged =
        Map.fold (fun acc k v ->
            let existing = Map.tryFind k acc |> Option.defaultValue 0
            Map.add k (existing - v) acc) a.Dims b.Dims
    unitNormalize (unitOfDimsScaled merged (scaleDiv a.Scale b.Scale))

/// Unit power: scale all exponents and raise the magnitude (drops nominal).
/// `(1000 * meter)^2` is 1e6 meter^2 -- the scale must be raised to the same
/// power as the dims or `km^2` would silently read as `1000 m^2`.
let unitPow (u: UnitSig) (n: int) : UnitSig =
    if n = 0 then unitDimensionless
    elif u.Open then u
    else unitNormalize (unitOfDimsScaled (u.Dims |> Map.map (fun _ exp -> exp * n)) (scalePow u.Scale n))

/// Unit square root: halve the dimension exponents AND the magnitude, or
/// refuse. The inverse of unitPow at n = 2, so it has to halve the same two
/// layers unitPow raises -- halving dims alone turned `km^2` into
/// meters-magnitude `meters`, and the resulting conversion factor was wrong
/// by 1000 wherever the value later met another length.
///
/// Total-or-nothing, and None is a REFUSAL rather than "no constraint": an
/// odd exponent needs a half-integer dimension the grammar cannot carry, and
/// a non-square magnitude (`4047 * meters^2`) needs a rounded scale this
/// module never produces. Drops the nominal layer like unitMul/unitDiv/
/// unitPow -- the square root of a quantity is not that quantity.
let unitSqrt (u: UnitSig) : UnitSig option =
    let n = unitNormalize u
    if u.Open then Some u
    elif n.Dims |> Map.forall (fun _ exp -> exp % 2 = 0) then
        scaleSqrt n.Scale
        |> Option.map (fun sc -> unitOfDimsScaled (n.Dims |> Map.map (fun _ exp -> exp / 2)) sc)
    else None

/// Check if two unit signatures are CONVERTIBLE: dims must be equal, and the
/// nominal layers must AGREE -- both the same quantity, or at least one side
/// structural (None). Two DIFFERENT quantities are incompatible even over
/// identical dims (that is what the nominal layer is for).
///
/// Deliberately scale-BLIND: `day` and `second` are compatible, since a
/// factor relates them. Whether a seam may bridge that factor silently is a
/// separate question each seam answers with unitSameScale.
let unitCompatible (a: UnitSig) (b: UnitSig) : bool =
    a.Open || b.Open
    || ((unitNormalize a).Dims = (unitNormalize b).Dims
        && (match a.Nominal, b.Nominal with
            | Some na, Some nb -> na = nb
            | _ -> true))

/// Do two signatures share a MAGNITUDE, so that values of one can stand in
/// for the other with no conversion factor? Every UnitScale is normalized,
/// so this is exact rational-and-symbolic equality, never a float compare.
let unitSameScale (a: UnitSig) (b: UnitSig) : bool = a.Open || b.Open || a.Scale = b.Scale

/// The factor that converts a value FROM signature `src` INTO signature
/// `dst` (multiply by it). Meaningful only for unitCompatible signatures.
/// Computed as one exact ratio -- `day -> second` is 86400/1, not a
/// round-trip through a canonical base -- so a value crosses at most one
/// multiply and never visits an intermediate magnitude that could overflow.
let unitConversionFactor (src: UnitSig) (dst: UnitSig) : UnitScale =
    scaleDiv src.Scale dst.Scale

/// Merge two CONVERTIBLE signatures (post-unitCompatible), keeping whichever
/// nominal is present: additive ops over `speed + m/s` stay `speed`. The
/// LEFT operand's magnitude wins, matching the nominal preference: `day +
/// second` is a number of days.
let unitJoin (a: UnitSig) (b: UnitSig) : UnitSig =
    match a.Nominal with
    | _ when a.Open || b.Open -> unitOpen
    | Some _ -> a
    | None -> { a with Nominal = b.Nominal }

/// Pretty-print a unit signature (error-message form). A quantity prints as
/// its nominal name; a structural signature prints its dims product; the
/// empty structural signature prints "dimensionless".
let ppUnitSig (u: UnitSig) : string =
    match u.Nominal with
    | _ when u.Open -> "a unit not known yet"
    | Some n -> n
    | None ->
        let dims = u.Dims
        let dimsStr =
            let pos = dims |> Map.filter (fun _ e -> e > 0) |> Map.toList
            let neg = dims |> Map.filter (fun _ e -> e < 0) |> Map.toList
            let ppTerm (name, exp) =
                if exp = 1 then name
                elif exp = -1 then name
                else $"{name}^{exp}"
            let posStr = pos |> List.map ppTerm |> String.concat " * "
            let negStr = neg |> List.map (fun (n, e) -> ppTerm (n, -e)) |> String.concat " * "
            match pos, neg with
            | [], [] -> None
            | _, [] -> Some posStr
            | [], _ -> Some $"1 / ({negStr})"
            | _, _ -> Some ($"""{posStr} / {(if neg.Length > 1 then sprintf "(%s)" negStr else negStr)}""")
        // A magnitude is part of the identity, so it prints: without it a
        // `day` vs `second` mismatch would render "second vs second".
        match dimsStr, scaleIsOne u.Scale with
        | None, true -> "dimensionless"
        | None, false -> ppUnitScale u.Scale
        | Some d, true -> d
        | Some d, false -> $"{ppUnitScale u.Scale} * {d}"

/// Pretty-print a unit signature in TYPE-ARGUMENT position (`Float64<...>`).
/// A quantity renders as its nominal name; a structural signature as its dims;
/// an empty structural signature -- dims cancelled via division, e.g.
/// `speed/speed` or `m/m` -- renders as `Unitless`, distinct from a bare type
/// that never had units. Display provenance only: Unitless does not affect
/// unification (a dims-empty sig unifies freely either way).
let ppUnitSigType (u: UnitSig) : string =
    match u.Nominal with
    | _ when u.Open -> ppUnitSig u
    | Some n -> n
    | None ->
        // A SCALED dimensionless (`2 * pi`, from `Unit turn = 2 * pi`) is not
        // Unitless: the magnitude survives cancellation of the dims and still
        // drives conversions, so it has to render.
        if Map.isEmpty ((unitNormalize u).Dims) && scaleIsOne u.Scale then "Unitless"
        else ppUnitSig u

/// Why a UnitExpr failed to resolve. Both cases are hard declaration-site
/// errors at a `Unit` RHS -- an unknown name is BL3015, a terminal-quantity
/// misuse BL3011. The split survives because the ANNOTATION consumers
/// (compound unit annotations) still degrade rather than reject, and they
/// distinguish the two: see unitAnnoError.
type UnitResolveErr =
    | UResolveUnknown of name: string
    /// A quantity (nominal) name referenced inside unit algebra. Quantities
    /// are terminal: the nominal layer is exactly one level deep.
    | UResolveTerminal of quantity: string

/// Render a UnitResolveErr for the channels that still degrade rather than
/// reject (the defensive lowering fallback; annotation resolution).
let ppUnitResolveErr (e: UnitResolveErr) : string =
    match e with
    | UResolveUnknown name -> $"Unknown unit '{name}'"
    | UResolveTerminal q -> $"Quantity '{q}' cannot appear in a unit expression (quantities are terminal)"

/// Resolve a UnitExpr AST node to a canonical UnitSig. Quantity names
/// (Nominal = Some) are REJECTED in every position — a quantity is an
/// identity, not a factor, so it can neither be composed (`speed * m`) nor
/// re-derived from (`Unit q: speed`).
let rec resolveUnitExpr (units: Map<string, UnitSig>) (expr: Blade.Ast.UnitExpr) : Result<UnitSig, UnitResolveErr> =
    match expr with
    | Blade.Ast.UnitNamed name ->
        match Map.tryFind name units with
        | Some sig' when sig'.Nominal.IsSome -> Error (UResolveTerminal name)
        | Some sig' -> Ok sig'
        // Irrational scale constants (`pi`) resolve only AFTER the unit
        // table, so a user's own `Unit pi` still shadows the built-in and no
        // existing program changes meaning. Dimensionless: a constant
        // contributes a magnitude, never a dim.
        | None when unitScaleConstants.ContainsKey name ->
            Ok (unitOfDimsScaled Map.empty (scaleOfConst name))
        | None -> Error (UResolveUnknown name)
    | Blade.Ast.UnitOne -> Ok unitDimensionless
    | Blade.Ast.UnitScaleLit (num, den) -> Ok (unitOfDimsScaled Map.empty (scaleOfRational num den))
    | Blade.Ast.UnitMul (a, b) ->
        resolveUnitExpr units a |> Result.bind (fun sa ->
        resolveUnitExpr units b |> Result.map (fun sb ->
            unitMul sa sb))
    | Blade.Ast.UnitDiv (a, b) ->
        resolveUnitExpr units a |> Result.bind (fun sa ->
        resolveUnitExpr units b |> Result.map (fun sb ->
            unitDiv sa sb))
    | Blade.Ast.UnitPow (a, n) ->
        resolveUnitExpr units a |> Result.map (fun sa ->
            unitPow sa n)

/// The signature a `Unit` declaration gives its name, over the units already in
/// scope: a base unit is {name: 1}; a quantity is its right-hand side's
/// signature under the declared name.
let unitSigOfDecl (units: Map<string, UnitSig>) (decl: Blade.Ast.UnitDecl) : Result<UnitSig, UnitResolveErr> =
    match decl.Definition with
    | None | Some Blade.Ast.UnitBase -> Ok (unitOfDims (Map.ofList [ (decl.Name, 1) ]))
    | Some (Blade.Ast.UnitDerived expr) -> resolveUnitExpr units expr
    | Some (Blade.Ast.UnitQuantity expr) ->
        // The right-hand side is resolved through the same terminal-checking
        // path, so a quantity on the RHS of another quantity rejects here too.
        resolveUnitExpr units expr |> Result.map (fun resolved -> { resolved with Nominal = Some decl.Name })

/// Value carried by an EnumIdx alias declaration: all-int or all-string
/// (mixed rejected at typecheck). All-int lowers to int64_t, all-string to
/// std::string; both share the same SQL-like ops, differing only in the
/// Case-2 comparison. Predeclared: IRTGroupKeys below needs the type.
type EnumValue =
    | EVInt of int64
    | EVString of string

/// Element types for arrays
type ElemType =
    | ETInt32
    | ETInt64
    /// The unsigned integers `Nat32` and `Nat64` (formalism 2.4); `Nat` is the
    /// short spelling of `Nat64`. An index value, `Nat<I>`, is NEITHER: it is an
    /// Int64 carrying its index type (3.10).
    | ETNat32
    | ETNat64
    | ETFloat32
    | ETFloat64
    | ETComplex64
    | ETComplex128
    | ETBool
    | ETUnit
    | ETString
    // Named index references (value and element position) are represented
    // at the IRType level as `IRTIdxTagged (inner, IRefNamed name)` below.

/// `Nat32` or `Nat64`.
let isUnsigned (et: ElemType) : bool = (et = ETNat32 || et = ETNat64)

/// Explicit numeric cast heads: the surface scalar type names accepted in
/// CALL position (`Float32(x)`, `Int64(floor(x))`), mapped to the target
/// element type. Only BIT-SIZED names (round 6): the width-less `Int`,
/// `Float` and `Double` are refused by the parser with a steer (BL1004), in
/// type and cast position alike.
/// Narrower than TypeLower.builtinScalarNames on purpose: Bool/String/
/// Char/Void/Poly/Array are not value conversions. Keep the three tables'
/// name sets consistent when adding a scalar.
let numericCastTargets : Map<string, ElemType> =
    Map.ofList [
        "Int32", ETInt32; "Int64", ETInt64; "Nat32", ETNat32; "Nat64", ETNat64
        "Nat", ETNat64
        "Float64", ETFloat64
        "Float32", ETFloat32
        "Complex64", ETComplex64; "Complex128", ETComplex128 ]

/// Target element type of a numeric cast head, None for any other name.
let castTargetOf (name: string) : ElemType option =
    Map.tryFind name numericCastTargets

/// The canonical cast-head spelling for an element type -- used by messages
/// that suggest an explicit cast ("make it explicit with Float64(...)").
let castNameOf (et: ElemType) : string =
    match et with
    | ETInt32 -> "Int32"
    | ETInt64 -> "Int64"
    | ETNat32 -> "Nat32"
    | ETNat64 -> "Nat64"
    | ETFloat32 -> "Float32"
    | ETFloat64 -> "Float64"
    | ETComplex64 -> "Complex64"
    | ETComplex128 -> "Complex128"
    | ETBool -> "Bool"
    | ETUnit -> "Void"
    | ETString -> "String"


// The IRType family, generic over the extent representation 'Ext. In IR.fs,
// IRIndexType.Extent is an IRExpr -- the coupling that fused types to
// expressions (index types depend on runtime values: ragged lengths,
// compound masks, formalism 4.5). Generic here lets this file own the full
// type structure with no expression dependency; IR.fs instantiates
// `type IRType = IRTypeG<IRExpr>` (et al.) unchanged.

/// Kind of loop object (leaf; referenced by LoopTypeG).
type LoopKind =
    | LKMethod   // MethodLoop - arrays bound, awaiting kernel
    | LKObject   // ObjectLoop - kernel bound, awaiting arrays

/// Per-cell size of the fibre of the storage map. This is a rule over
/// coordinates, never a buffer attached to an array. A strict collision
/// has no stored cell. Hermitian reads still need their conjugation law.
[<RequireQualifiedAccess>]
type OrbitCardinality =
    | Singleton
    | Multinomial of rank: int
    | Strict of rank: int

module OrbitCardinality =
    let factorial (k: int) =
        List.fold (fun a (i: int) -> a * bigint i) 1I [1 .. k]

    let weight (runs: int list) =
        factorial (List.sum runs) / List.fold (fun a r -> a * factorial r) 1I runs

    let maximum = function
        | OrbitCardinality.Singleton -> 1I
        | OrbitCardinality.Multinomial r | OrbitCardinality.Strict r -> factorial r

    /// Zero for a collision, otherwise the number of words with this key.
    let count law (key: int64 list) =
        let runs = key |> List.countBy id |> List.map snd
        match law with
        | OrbitCardinality.Singleton -> 1I
        | OrbitCardinality.Strict r -> if runs.Length = r then factorial r else 0I
        | OrbitCardinality.Multinomial _ -> weight runs

    /// Fix any one slot. Divide in the naturals before entering the value ring.
    let at law a (key: int64 list) =
        count law key * bigint (key |> List.filter ((=) a) |> List.length) / bigint key.Length

    /// Independent signed orbits compose by multiplying their signs.
    let signed law w =
        match law with
        | OrbitCardinality.Strict r when r >= 2 -> w / 2I, w / 2I
        | _ -> w, 0I

    let product (p: bigint, q: bigint) (r: bigint, s: bigint) =
        p*r + q*s, p*s + q*r

type IRIndexTypeG<'Ext> = {
    Id: IRId
    Rank: int               // Number of index components (1 for Idx, 2 for SymIdx<2>, etc.)
    Extent: 'Ext           // Size expression (may depend on outer indices)
    Symmetry: SymmetryClass
    Tag: string option       // Name (index space matching); mirrors IxKind's
                             // sentinel -- validator enforces agreement (3.3)
    Kind: DimensionKind      // S-dimension or T-dimension
    IxKind: IxKind           // Reserved kind discriminator (never a user name)
    Dependencies: IRId list  // Dependencies on outer loop indices (for triangular iteration)
} with
    /// Derived afresh when a consumer asks. Record copies that change the
    /// rank or symmetry cannot carry a stale count column with them.
    member ix.OrbitCardinality =
        if ix.IxKind <> IxKPlain || not ix.Dependencies.IsEmpty then None
        else
            match ix.Symmetry with
            | SymNone when ix.Rank = 1 -> Some OrbitCardinality.Singleton
            | SymSymmetric | SymHermitian -> Some (OrbitCardinality.Multinomial ix.Rank)
            | SymAntisymmetric -> Some (OrbitCardinality.Strict ix.Rank)
            | SymNone | SymWreath -> None

/// Array type in IR with identity tracking. ElemType is a full IRTypeG<'Ext>
/// (IRTScalar/IRTNamed/IRTInfer for primitives/structs-sums/inference vars);
/// active patterns (PrimElem, AnyPrimElem, NamedElem, etc.) project it into
/// role-specific shapes for consumers.
and IRArrayTypeG<'Ext> = {
    ElemType: IRTypeG<'Ext>
    IndexTypes: IRIndexTypeG<'Ext> list
    IsVirtual: bool          // Virtual array (range, reverse, etc.)
    Identity: ArrayIdentity option  // For tracking array identity
}

/// Reference to an index type from the value side; the nominal tag used by
/// IRTIdxTagged (parallel to UnitSig for IRTUnitAnnotated). Carries identity
/// only, not structure (arity, symmetry, bijection), which lives on
/// IRIndexTypeG<'Ext> array records. Two tags are compatible iff IdxRefs
/// are structurally equal (name for named, nominalId for anonymous).
and IdxRefG<'Ext> =
    /// User-defined named index type: Nat<LatIdx>. Identity is the name.
    | IRefNamed of string
    /// Anonymous Idx<n> occurrence: Nat<Idx<n>>. Identity is the nominalId
    /// -- fresh per source TyIdx node, matching the IRIndexTypeG<'Ext>.Id.
    /// Extent is kept for diagnostics only, NOT part of unification identity.
    | IRefAnon of nominalId: int * extent: 'Ext
    /// The tag WILDCARD `Nat<_>` / `Int64<_>` / `Float64<_>`: matches any
    /// nominal index tag, unit signature, or none. Carries NO identity (a
    /// declining PARAMETER, not a value's tag); only originates from a
    /// declared parameter type. Soundness:
    ///   - Legal in parameter position only -- return types, let/field/
    ///     index slots reject it as a silent hole (irTypeHasTagWildcard,
    ///     BL4003).
    ///   - Unification is permissive both ways but does NOT absorb the
    ///     matched tag (checkArrayIndexTags: warn, allow) -- that would be
    ///     the tag-VARIABLE feature, which this is not.
    ///   - Arithmetic-transparent (`1.0 * m` works on a wildcard param,
    ///     refused for concrete `Nat<Y>`); erases to inner type at codegen.
    | IRefAny

/// IR Types
and IRTypeG<'Ext> =
    | IRTScalar of ElemType
    | IRTTuple of IRTypeG<'Ext> list
    | IRTLoop of LoopTypeG<'Ext>
    | IRTComputation of IRTypeG<'Ext>   // Suspended computation producing this type
    | IRTUnit
    | IRTPoly of baseType: IRTypeG<'Ext> * arityVar: string  // Arity-polymorphic type
    | IRTNat of int option  // Type-level natural number (None = variable)
    // IRTIdxTagged: a base type wrapped with a nominal index-type tag,
    // shaped like IRTUnitAnnotated (base * UnitSig) but with an
    // IdxRefG<'Ext> tag and NO multiplicative algebra -- tags are nominal
    // labels, not exponent vectors (formalism 4.18.5: Nat<LatIdx> alongside
    // Float<meters> matches shape only). Typical inner is IRTScalar
    // ETInt64 ("Nat<I>"), any IRTypeG<'Ext> accepted. Identity: structural
    // equality on (inner, idxRef) -- unify iff inner types unify AND
    // IdxRefs match (name=name for IRefNamed, nominalId=nominalId for
    // IRefAnon). Renders as inner type at codegen (tag is typecheck-only);
    // IRefNamed uses the C++ typedef as a doc hook. Distinct from
    // `IRTNat of int option`: this is a runtime value's type, IRTNat a
    // type-parameter for ranks.
    | IRTIdxTagged of inner: IRTypeG<'Ext> * tag: IdxRefG<'Ext>
    // IRTDist: a distribution at stochastic order `order` -- typed form of
    // the PPL dist tower (ppl/NOTES.md). `order` is a STATIC plain int (not
    // IRTNat; unification ignores its value); `elem` is the cumulant type
    // (typically ETFloat64); `axes` types the random vector so component
    // projection can be typed: cumulant k over axes D is Array<elem like
    // SymIdx<k, D>>. Strict-unification typecheck-time invariant (only the
    // dist-construction intrinsic and dist-typed ops produce one), ERASED
    // before codegen to the tuple of packed cumulants (kappa_1..kappa_order).
    | IRTDist of order: int * elem: IRTypeG<'Ext> * axes: IRIndexTypeG<'Ext> list
    | IRTNamed of string    // Named type (struct, sum type, etc.)
    | IRTInfer of int       // Unresolved type variable (id for unification)
    | IRTUnitAnnotated of IRTypeG<'Ext> * UnitSig  // Type with unit-of-measure annotation
    | IRTGroupKeys of outerIdx: IRIndexTypeG<'Ext> * sourceIdx: IRIndexTypeG<'Ext> * enumValues: EnumValue list option
      // GroupKeys: CSR mapping sourceIdx -> groups by outerIdx; enumValues carries key values for reverse lookup when keys are EnumIdx.
    // IRTArrow: the sole arrow-shaped type, subsuming function types (all-SVal
    // slots) and stored/virtual arrays (distinguished only by slot kind);
    // slots consumed left-to-right, result emerges once all are consumed.
    // SIdx = storage-backed index slot (Tag/Symmetry/Extent on the
    // IRIndexTypeG<'Ext>); SIdxVirt = virtual index slot, computed on-the-fly,
    // no storage (`range<I>`, `reverse<I>`); SVal = value/closure slot.
    // `identity`: None for pure functions/virtual arrays, Some when the
    // outermost dimension is stored.
    // Shape constraints (`mkVirtualArrayArrow`/`validateArrowShape`): (1) once
    // a slot is SIdxVirt every slot after it must be too -- no stored
    // sub-arrays/closures after virtual; (2) if any slot is SIdxVirt the
    // result must not be IRTArrow -- virtual elements must be simple values.
    // `IRTArrow ([], ret, None)` is reserved for nullary functions;
    // `ArrayElem` rejects it so a nullary call isn't misread as rank-0
    // indexing (rank-0 arrays collapse to element type at `mkArrayLike`).
    // Examples:
    //   [SVal; SVal] -> ret           : pure binary function
    //   [SIdx; SIdx] -> elem          : stored 2D array
    //   [SIdxVirt; SIdxVirt] -> elem  : virtual 2D generator
    //   [SIdx; SIdxVirt] -> elem      : stored array of virtual sub-arrays
    //   [SVal; SIdx] -> elem          : function returning a stored array
    //   [SIdxVirt; SIdx] -> elem      : INVALID -- stored after virtual
    | IRTArrow of slots: IRArrowSlotG<'Ext> list * result: IRTypeG<'Ext> * identity: ArrayIdentity option

and IRArrowSlotG<'Ext> =
    | SIdx of IRIndexTypeG<'Ext>       // Storage-backed slot, consumed by an index value
    | SIdxVirt of IRIndexTypeG<'Ext>   // Virtual slot -- values computed on-the-fly, no storage
    | SVal of IRTypeG<'Ext>            // Value/closure slot, consumed by any value of that type

/// Kind of loop object with arity tracking
and LoopTypeG<'Ext> = {
    Kind: LoopKind
    Arity: int option        // None = arity-polymorphic
    ArrayTypes: IRTypeG<'Ext> list  // Types of bound arrays (for MethodLoop)
    KernelType: IRTypeG<'Ext> option  // Type of bound kernel (for ObjectLoop)
}

/// ONE unit annotation or index tag around a type: the wrapped type (cleanup
/// K11). Does NOT strip a second wrapper (`Tagged (Tagged t)` does) and does
/// not match an unwrapped type.
[<return: Struct>]
let (|Tagged|_|) (ty: IRTypeG<'Ext>) : IRTypeG<'Ext> voption =
    match ty with
    | IRTUnitAnnotated (inner, _) | IRTIdxTagged (inner, _) -> ValueSome inner
    | _ -> ValueNone

/// An integer scalar tagged with a NAMED index type, `Nat<I>` over Int64 or
/// Int32: the index type's name (cleanup K11). Does NOT match an anonymous
/// index tag, a tagged non-integer scalar, or a unit-annotated integer.
[<return: Struct>]
let (|IntTaggedIndex|_|) (ty: IRTypeG<'Ext>) : string voption =
    match ty with
    | IRTIdxTagged (IRTScalar (ETInt64 | ETInt32), IRefNamed name) -> ValueSome name
    | _ -> ValueNone

/// Render an IxKIrreps record's identity for diagnostics: the round-trippable
/// `IrrepsIdx<[(l, p, m), ...]>`, prefixed with the alias if present. None
/// for non-irreps records (a pre-match arm ahead of Symmetry dispatch).
[<return: Struct>]
let (|IrrepsIdxLike|_|) (ix: IRIndexTypeG<'Ext>) : string voption =
    if ix.IxKind <> IxKIrreps then ValueNone
    else
        match ix.Tag with
        | Some (IrrepsTag (nameOpt, triples)) ->
            let payload =
                triples
                |> List.map (fun (l, p, m) -> $"({l}, {p}, {m})")
                |> String.concat ", "
            let core = $"IrrepsIdx<[{payload}]>"
            ValueSome (match nameOpt with
                       | Some n -> $"{n} (= {core})"
                       | None -> core)
        | _ ->
            // Kind says irreps but the tag is missing/unparseable -- a state
            // validateIR rejects; render a placeholder rather than crash.
            ValueSome "IrrepsIdx<?>"

/// The pg sibling of `IrrepsIdxLike`: renders `PgIrrepsIdx<C4, [("A", 1),
/// ("E", 2)]>`, prefixed with the alias if present. NOT merged with
/// IrrepsIdxLike -- they render differently (group is part of pg identity;
/// labels are names, not (l, parity) integers) and diagnostics show both.
[<return: Struct>]
let (|PgIrrepsIdxLike|_|) (ix: IRIndexTypeG<'Ext>) : string voption =
    if ix.IxKind <> IxKPgIrreps then ValueNone
    else
        match ix.Tag with
        | Some (PgIrrepsTag (group, nameOpt, entries)) ->
            let payload =
                entries
                |> List.map (fun (label, m) -> $"(\"{label}\", {m})")
                |> String.concat ", "
            let core = $"PgIrrepsIdx<{group}, [{payload}]>"
            ValueSome (match nameOpt with
                       | Some n -> $"{n} (= {core})"
                       | None -> core)
        | _ -> ValueSome "PgIrrepsIdx<?>"

/// Render an IxKTree record's identity for diagnostics and type echo: the
/// round-trippable `TreeIdx<[2, 2, 0, 0, 3, 0, 0, 0]>`, prefixed with the alias
/// if present. None for non-tree records (a pre-match arm ahead of Symmetry
/// dispatch, exactly like the two block-spec projections above).
[<return: Struct>]
let (|TreeIdxLike|_|) (ix: IRIndexTypeG<'Ext>) : string voption =
    if ix.IxKind <> IxKTree then ValueNone
    else
        match ix.Tag with
        | Some (TreeTag (nameOpt, degrees)) ->
            let payload = degrees |> List.map string |> String.concat ", "
            let core = $"TreeIdx<[{payload}]>"
            ValueSome (match nameOpt with
                       | Some n -> $"{n} (= {core})"
                       | None -> core)
        | _ ->
            // Kind says tree but the tag is missing/unparseable -- a state
            // validateIR rejects; render a placeholder rather than crash.
            ValueSome "TreeIdx<?>"

// ---------------------------------------------------------------------------
// Enumerable constrained domains (docs/plans/structural/06)
//
// A `static struct R { ... } where ...` whose conjuncts are linear
// inequalities on the fields enumerates in CLOSED FORM: level k (declaration
// order, first field outermost) runs over an interval whose ends are affine
// in the earlier levels. Difference constraints (`x_a - x_b <= c`, bounds)
// are Fourier-Motzkin-projected at planning time so no prefix is dead; a
// general affine bound on a level (`l3 <= l1 + l2`, `m_out == m1 + m2`) is
// admitted unprojected -- a prefix may then meet an empty interval, which
// costs the empty loop and nothing else. Every consumer (the compiler's
// certificate, the C++ key builder, the interpreter) reads THIS record;
// there is one enumeration order, lex ascending, and the position in it is
// the storage offset.
// ---------------------------------------------------------------------------

/// `Const + Σ coef * x_level` over EARLIER levels.
/// Positive divisor rounds down, negative rounds up by its magnitude.
/// This avoids the overflowing (n + d - 1) spelling at signed boundaries.
type DomainAffine = { Const: int64; Coefs: (int * int64) list; Divisor: int64 }

let domainQuotient (d: int64) (n: int64) =
    if d = 1L then n else
    let m = abs d
    let r = n % m
    n / m + (if d > 0L && r < 0L then -1L elif d < 0L && r > 0L then 1L else 0L)


/// One end of a level's interval: a lower bound is the MAX of its forms, an
/// upper the MIN (a level always has at least its box bound).
type DomainBound = DomainAffine list

type DomainLevel = { Field: string; Axis: string option; Lo: DomainBound; Hi: DomainBound }

type DomainPlan = {
    Name: string
    /// Declaration order = nesting order.
    Levels: DomainLevel list
    /// The solution count, walked at planning time.
    Card: int64
}

/// Does the box of the OUTER levels hold no more prefixes than the plan has
/// cells? Then the run table of a stored array over this domain
/// (index_types.h, sparse_index_t) has one slot per prefix, and a row's position
/// is one load. The box is bounded by interval arithmetic, so `false` may only
/// mean "not shown".
let domainRowsTabulated (plan: DomainPlan) : bool =
    let card = bigint plan.Card
    let spanOf (ends: (bigint * bigint) list) (f: DomainAffine) =
        let (lo, hi) =
            f.Coefs |> List.fold (fun (lo, hi) (j, a) ->
                let (xl, xh) = ends[j]
                let p, q = bigint a * xl, bigint a * xh
                (lo + min p q, hi + max p q)) (bigint f.Const, bigint f.Const)
        let quotient (n: bigint) =
            if f.Divisor = 1L then n
            else
                let m = bigint (abs f.Divisor)
                let q, r = n / m, n % m
                q + (if f.Divisor > 0L && r.Sign < 0 then bigint.MinusOne elif f.Divisor < 0L && r.Sign > 0 then bigint.One else bigint.Zero)
        (quotient lo, quotient hi)
    let rec go (ends: (bigint * bigint) list) (boxes: bigint) (levels: DomainLevel list) =
        match levels with
        | [] | [ _ ] -> true
        | l :: rest ->
            let lo = l.Lo |> List.map (spanOf ends >> fst) |> List.max
            let hi = l.Hi |> List.map (spanOf ends >> snd) |> List.min
            let boxes = boxes * (hi - lo + bigint.One)
            hi >= lo && boxes <= card && go (ends @ [ (lo, hi) ]) boxes rest
    plan.Card > 0L && go [] bigint.One plan.Levels

let domainAffineValue (f: DomainAffine) (prefix: int64[]) : int64 =
    f.Coefs |> List.fold (fun acc (j, a) -> acc + a * prefix[j]) f.Const |> domainQuotient f.Divisor

let domainLower (b: DomainBound) (prefix: int64[]) : int64 =
    b |> List.map (fun f -> domainAffineValue f prefix) |> List.fold max System.Int64.MinValue

let domainUpper (b: DomainBound) (prefix: int64[]) : int64 =
    b |> List.map (fun f -> domainAffineValue f prefix) |> List.fold min System.Int64.MaxValue

/// Every solution of the plan, lex ascending in declaration order.
let enumerateDomain (plan: DomainPlan) : int64[] list =
    let levels = Array.ofList plan.Levels
    let r = levels.Length
    let out = ResizeArray<int64[]>()
    let prefix = Array.zeroCreate<int64> r
    let rec go (k: int) =
        if k = r then out.Add (Array.copy prefix)
        else
            let lo = domainLower (levels[k].Lo) prefix
            let hi = domainUpper (levels[k].Hi) prefix
            let mutable v = lo
            while v <= hi do
                prefix[k] <- v
                go (k + 1)
                v <- v + 1L
    if r > 0 then go 0
    List.ofSeq out

/// The solution count without materializing the solutions: the innermost
/// level contributes its interval's length per prefix.
let domainCardOf (levels: DomainLevel list) : int64 =
    let levels = Array.ofList levels
    let r = levels.Length
    if r = 0 then 0L
    else
    let prefix = Array.zeroCreate<int64> r
    let rec go (k: int) : int64 =
        let lo = domainLower (levels[k].Lo) prefix
        let hi = domainUpper (levels[k].Hi) prefix
        if k = r - 1 then (if hi < lo then 0L else hi - lo + 1L)
        else
            let mutable total = 0L
            let mutable v = lo
            while v <= hi do
                prefix[k] <- v
                total <- total + go (k + 1)
                v <- v + 1L
            total
    go 0

/// The DIAGONAL schedule of a two-field band: the same cells as the plan, in
/// (k = i - j, i) order -- k over [KLo, KHi], and for each k the field i over
/// [max(ILo, JLo + k), min(IHi, JHi + k)] with j = i - k.
type DomainDiagonal = { KLo: int64; KHi: int64; ILo: int64; IHi: int64; JLo: int64; JHi: int64 }

/// A plan is a BAND when it has two fields, the outer one box-bounded and the
/// inner one bounded by its box AND by the outer field from both sides with
/// unit slope (`j >= i + cl`, `j <= i + ch`) -- what `abs(i - j) <= w` (or any
/// pair of difference conjuncts) projects to. Its cells are then the union of
/// the diagonals k = i - j in [-ch, -cl], each a contiguous run of i.
///
/// A LICENSED fold over a band may walk it diagonal by diagonal: the cells and
/// each cell's arithmetic are unchanged, only the summation order moves, which
/// is what the licence permits. It is the order the expert writes for a banded
/// operator (`do k = -w, w; do i`), and it is faster on its own: the inner run
/// is ~n long instead of 2w + 1, and a kernel term that depends on the cell
/// only through i - j (a band's coefficient) is invariant in the inner loop,
/// so the back end hoists it -- one evaluation per diagonal where the row walk
/// paid one per cell (bench gap G33, band). The cell count is re-derived from
/// the diagonals and must equal the plan's, or no diagonal is offered.
let domainDiagonal (plan: DomainPlan) : DomainDiagonal option =
    match plan.Levels with
    | [ l0; l1 ] when [l0; l1] |> List.forall (fun l -> l.Lo @ l.Hi |> List.forall (fun f -> f.Divisor = 1L)) ->
        let isConst (f: DomainAffine) = f.Coefs.IsEmpty
        let unitOnOuter (f: DomainAffine) = f.Coefs = [ (0, 1L) ]
        let loC, loA = l1.Lo |> List.partition isConst
        let hiC, hiA = l1.Hi |> List.partition isConst
        if l0.Lo.IsEmpty || l0.Hi.IsEmpty
           || not (List.forall isConst l0.Lo && List.forall isConst l0.Hi)
           || loC.IsEmpty || hiC.IsEmpty || loA.IsEmpty || hiA.IsEmpty
           || not (List.forall unitOnOuter loA && List.forall unitOnOuter hiA) then None
        else
            let iLo = l0.Lo |> List.map _.Const |> List.max
            let iHi = l0.Hi |> List.map _.Const |> List.min
            let jLo = loC |> List.map _.Const |> List.max
            let jHi = hiC |> List.map _.Const |> List.min
            let cl = loA |> List.map _.Const |> List.max
            let ch = hiA |> List.map _.Const |> List.min
            // k = i - j lies in [-ch, -cl]; trimmed to the k whose i run is
            // non-empty (max(iLo, jLo + k) <= min(iHi, jHi + k)).
            let kLo = max (-ch) (iLo - jHi)
            let kHi = min (-cl) (iHi - jLo)
            if iLo > iHi || kLo > kHi then None
            else
                let card =
                    seq { kLo .. kHi }
                    |> Seq.sumBy (fun k -> max 0L (min iHi (jHi + k) - max iLo (jLo + k) + 1L))
                if card <> plan.Card then None
                else Some { KLo = kLo; KHi = kHi; ILo = iLo; IHi = iHi; JLo = jLo; JHi = jHi }
    | _ -> None

/// ROUND 6 NUMERIC DEFAULTS (formalism 2.4). The width a numeric literal
/// takes when NOTHING fixes it -- no operator partner, annotation, parameter,
/// cast, shared generic variable, branch or array-literal partner, index
/// position (those adapt it, TypeCheckSupport's literal-only retype):
/// an integer literal is an Int32 when its value fits Int32, else an Int64;
/// a float literal is a Float32 unless its magnitude is past Float32's finite
/// range (then a Float64). The one table every site reads (the checker's
/// synthesis and literal-variable seeds, StaticEval).
module LiteralDefaults =
    /// The value of a real math intrinsic of a literal, for the width tests on a
    /// literal-only expression (the checker's and the static fold's); None for
    /// one neither evaluates.
    let realIntrinsic (name: string) (x: float) : float option =
        match name with
        | "exp" -> Some (exp x) | "log" -> Some (log x) | "sqrt" -> Some (sqrt x)
        | "sin" -> Some (sin x) | "cos" -> Some (cos x) | "tan" -> Some (tan x)
        | "sinh" -> Some (sinh x) | "cosh" -> Some (cosh x) | "tanh" -> Some (tanh x)
        | "asin" -> Some (asin x) | "acos" -> Some (acos x) | "atan" -> Some (atan x)
        | "floor" -> Some (floor x) | "ceil" -> Some (ceil x) | "log10" -> Some (log10 x)
        | _ -> Map.tryFind name Blade.RealFns.unary |> Option.map (fun f -> f x)

    /// The integer literal's default under the round-6 rule.
    let intDefault (n: int64) : ElemType =
        if n >= int64 System.Int32.MinValue && n <= int64 System.Int32.MaxValue then ETInt32 else ETInt64

    /// The float literal's default under the round-6 rule.
    /// Past Float32's finite range at EITHER end (lead ruling R1): a
    /// magnitude above FLT_MAX, or a NONZERO value whose Float32 rounding is
    /// zero or subnormal, is a Float64.
    let floatDefault (f: float) : ElemType =
        if not (System.Double.IsFinite f) || f = 0.0 then ETFloat32
        elif abs f > float System.Single.MaxValue then ETFloat64
        else
            let r = float32 f
            if r = 0.0f || abs r < 1.17549435e-38f then ETFloat64 else ETFloat32

    /// The largest value of an unsigned type.
    let unsignedMax (et: ElemType) : uint64 =
        if et = ETNat32 then uint64 System.UInt32.MaxValue else System.UInt64.MaxValue

    /// A literal VALUE a width can hold: an integer within the width's range,
    /// a float within Float32's finite range (Float64 holds every literal).
    let intFits (et: ElemType) (n: int64) : bool =
        match et with
        | ETInt32 -> n >= int64 System.Int32.MinValue && n <= int64 System.Int32.MaxValue
        | ETInt64 -> true
        | ETNat32 -> n >= 0L && n <= int64 System.UInt32.MaxValue
        | ETNat64 -> n >= 0L   // the VALUE; a literal's own bits are the checker's to read
        | _ -> false
    let floatFits (et: ElemType) (f: float) : bool =
        match et with
        // The ROUNDED value decides at BOTH ends (lead ruling; R19 review): a
        // literal fits iff its round-to-nearest Float32 is finite and normal.
        // 3.4028235e38 (FLT_MAX's shortest spelling, a hair above it as a
        // double) rounds to FLT_MAX and fits; from the halfway point
        // 3.4028235677973366e38 up it rounds to an infinity; a nonzero value
        // whose rounding is zero or subnormal does not fit.
        | ETFloat32 ->
            if not (System.Double.IsFinite f) || f = 0.0 then true
            else
                let r = float32 f
                not (System.Single.IsInfinity r) && abs r >= 1.17549435e-38f
        | ETFloat64 -> true
        | _ -> false

    /// R19, THE LITERAL-FIT REFUSAL: the one sentence every site that gives a
    /// numeric literal a NARROWER width than its value needs reports (the
    /// checker's literal arms -- an annotation, a parameter, a struct field, a
    /// return, an array-literal cell, a default --, the per-instance narrowing
    /// after monomorphization, static folding). `text` is the literal as
    /// written (a negated literal is judged as a whole: `-2147483648` fits
    /// Int32). A literal adapts to the width its context gives it only when
    /// its value fits (intFits / floatFits); it is never wrapped, nor rounded
    /// to an infinity, a subnormal or zero.
    let misfitMessage (et: ElemType) (text: string) : string =
        match et with
        | ETInt32 ->
            $"the integer literal `{text}` does not fit Int32, the width its context gives it (Int32 holds -2147483648 .. 2147483647): "
            + "a literal takes its context's width only when its value fits, and Blade never wraps it into a narrower integer (formalism 2.4) -- "
            + $"give it a wider type (an Int64 annotation or parameter); for a wrap on purpose, name the value and convert the name (`let wide: Int64 = {text}`, then `Int32(wide)`)"
        | ETInt64 ->
            $"the integer literal `{text}` does not fit Int64, the width its context gives it (Int64 holds -9223372036854775808 .. 9223372036854775807): "
            + "a literal takes its context's width only when its value fits, and Blade never wraps it (formalism 2.4) -- "
            + (if text.StartsWith "-" then "no integer type holds it; a Float64 (`" + text + ".0`) comes nearest"
               else $"give it the type Nat64; for a wrap on purpose, name the value and convert the name (`let wide: Nat64 = {text}`, then `Int64(wide)`)")
        | ETNat32 | ETNat64 ->
            let name = castNameOf et
            $"the integer literal `{text}` does not fit {name}, the type its context gives it ({name} is unsigned: it holds 0 .. {unsignedMax et}): "
            + "a literal takes its context's type only when its value fits, and Blade never wraps it (formalism 2.4) -- "
            + $"give it a type that holds it (an Int64 annotation or parameter); for a wrap on purpose, name the value and convert the name (`let wide: Int64 = {text}`, then `{name}(wide)`)"
        | ETFloat32 | ETComplex64 ->
            let w = if et = ETFloat32 then "Float32" else "Complex64 (Float32 components)"
            $"the float literal `{text}` does not round to a finite, normal Float32, and its context gives it {w} (a literal fits when it rounds to a finite, normal Float32: a magnitude from about 1.1754944e-38 to about 3.4028235e38): "
            + "a literal takes its context's width only when its value fits, and Blade never rounds it to an infinity, a subnormal or zero (formalism 2.4) -- "
            + "declare it Float64 (a Float64 annotation or parameter), or write a literal that fits; to round it on purpose, name the value and convert the name (`let wide: Float64 = ..`, then `Float32(wide)`)"
        | _ -> $"the literal `{text}` does not fit {et}, the width its context gives it"

    /// The spelling of an integer / float literal in a misfit message.
    let intText (n: int64) : string = string n
    /// The same for `-n`, the literal n under a minus sign (the smallest Int64 is
    /// its own negation: Ast.negated).
    let negIntText (n: int64) : string = if n < 0L then "-" + string (uint64 n) else "-" + string n
    /// The text of the literal at `span`: unsigned for one past Int64's range.
    let intTextAt (n: int64) (span: Blade.Ast.Span) : string =
        if Blade.Ast.WideIntLiterals.isWide span then string (uint64 n) else string n
    let floatText (f: float) : string =
        let s = f.ToString("R", System.Globalization.CultureInfo.InvariantCulture)
        let s = s.Replace("E+", "e").Replace("E-", "e-").Replace("E", "e")
        if s.Contains "." || s.Contains "e" || s.Contains "Infinity" || s.Contains "NaN" then s else s + ".0"

    /// R19 (lane a2), THE SPELLING-AWARE FORMS every literal site reads: a
    /// float literal at `span` whose SPELLING the lexer's double could not hold
    /// (Blade.Ast.DegenerateFloatLiterals: `1e400` parsed to an infinity, a
    /// nonzero `1e-400` to 0.0) denotes a value outside Float32's finite range,
    /// so it does not fit Float32 and DEFAULTS to Float64 (formalism 2.4, read
    /// by spelling). Since the floor round's F5 such a literal fits no width
    /// at all and is refused before inference (TypeCheck.degenerateFloatLiteralErrors),
    /// the operand of a cast too (decision D15).
    let floatLiteralFits (et: ElemType) (f: float) (span: Blade.Ast.Span) : bool =
        floatFits et f && not (et <> ETFloat64 && Blade.Ast.DegenerateFloatLiterals.isDegenerate span)
    let floatDefaultAt (f: float) (span: Blade.Ast.Span) : ElemType =
        if Blade.Ast.DegenerateFloatLiterals.isDegenerate span then ETFloat64 else floatDefault f
    /// The literal's text in a misfit message: its spelling when its double
    /// cannot show it, else the double's shortest form.
    let floatTextAt (f: float) (span: Blade.Ast.Span) : string =
        match Blade.Ast.DegenerateFloatLiterals.spellingOf span with
        | Some s -> s
        | None -> floatText f


/// G190 (c), round 4 wave 8: the DECLARED `mut` parameter positions of every
/// callable the type checker saw (TypeEnv.MutParamPositions, keyed by the
/// function's binder id -- the IRCallable id lowering gives it), published by
/// checkProgram for the lowering pass that refuses a `mut` argument sharing
/// storage with anything the callee reads (Lowering.refuseAliasedMutArguments).
/// Per flow (AsyncLocal, the house pattern): a host checking two programs at
/// once keeps two tables. An unpublished flow answers no positions.
module MutParamTable =
    let private slot = System.Threading.AsyncLocal<System.Collections.Generic.Dictionary<IRId, int list> | null>()
    let publish (d: System.Collections.Generic.Dictionary<IRId, int list>) : unit =
        slot.Value <- System.Collections.Generic.Dictionary<IRId, int list>(d)
    let positions (id: IRId) : int list =
        match slot.Value with
        | null -> []
        | d -> match d.TryGetValue id with | true, l -> l | _ -> []