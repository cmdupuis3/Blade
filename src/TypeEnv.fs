// Type-checking environment: schemes, instantiate/generalize, TypeEnv's
// variable/type-def registries (audit sec 4: Check/TypeEnv.fs).
module Blade.TypeEnv

open Blade.Ast
open Blade.IR
open Blade.IRLoopStructure
open Blade.IRStorage
open Blade.IRLift
open Blade.IRMono
open Blade.IRPrint
open Blade.IRValidate
open Blade.Types
open Blade.TypedAst
open Blade.Unify

/// Instantiate a type scheme: replace each quantified variable with a fresh
/// inference variable, so each use site gets independent type constraints.
let instantiate (subst: Subst) (scheme: TypeScheme) : IRType =
    if scheme.QuantifiedVars.IsEmpty then
        scheme.Body
    else
        let mapping =
            scheme.QuantifiedVars
            |> List.map (fun v ->
                let fresh = subst.Fresh()
                // Copy arity constraints and rank lower bounds too: without the
                // rank copy, a generalized (static) value's deduced bound
                // resets to unbounded/scalar at each use site. Only the
                // ReadOnly/generalized case reaches here (plain `let` shares one var, never instantiates).
                match fresh with
                | IRTInfer freshId ->
                    subst.CopyArityConstraint(v, freshId)
                    subst.CopyRankLowerBound(v, freshId)
                | _ -> ()
                (v, fresh))
            |> Map.ofList
        let rec replace ty =
            match ty with
            | IRTInfer id ->
                Map.tryFind id mapping |> Option.defaultValue ty
            | IRTTuple ts -> IRTTuple (ts |> List.map replace)
            | IRTArrow (slots, ret, identity) ->
                let replaceSlot = function
                    | SIdx idx -> SIdx idx
                    | SIdxVirt idx -> SIdxVirt idx
                    | SVal t -> SVal (replace t)
                IRTArrow (slots |> List.map replaceSlot, replace ret, identity)
            | IRTComputation t -> IRTComputation (replace t)
            | IRTPoly (t, v) -> IRTPoly (replace t, v)
            | IRTDist (order, elem, axes) -> IRTDist (order, replace elem, axes)
            | IRTLoop lt ->
                IRTLoop { lt with
                            ArrayTypes = lt.ArrayTypes |> List.map replace
                            KernelType = lt.KernelType |> Option.map replace }
            // Unit- and tag-wrapped types carry a variable INSIDE the wrapper
            // (`T<m>` is IRTUnitAnnotated(IRTInfer, m)): without these arms a
            // generalized value's `T<m>` stayed SHARED across every use.
            | IRTUnitAnnotated (inner, u) -> IRTUnitAnnotated (replace inner, u)
            | IRTIdxTagged (inner, r) -> IRTIdxTagged (replace inner, r)
            | _ -> ty  // IRTScalar, IRTUnit, IRTNamed, IRTNat (no inference vars to replace)
        replace scheme.Body

// 2. Type Environment

/// Variable assignability levels tracked during type checking.
/// Maps to binding forms: static -> ReadOnly, let -> Assignable, let mut -> MutPassable
type Assignability =
    | ReadOnly      // static: not assignable, generalizable
    | Assignable    // let: assignable in scope, not passable to mut params
    | MutPassable   // let mut: assignable + passable to mut params

/// Variable binding information tracked during type checking.
type VarInfo = {
    VarId: IRId
    Type: IRType
    Identity: ArrayIdentity option
    Assign: Assignability
    /// The TypedExpr this variable was bound to, for <@> resolution.
    TypedValue: TypedExpr option
    /// If Some, this binding is polymorphic (let-generalized).
    /// Variable lookup instantiates fresh type variables from the scheme.
    Scheme: TypeScheme option
}

/// Registered type definition
type TypeDefInfo =
    | TDIAlias of IRType
    | TDIStruct of name: string * typeParams: string list * fields: (string * IRType) list * constraints: Expr list
    | TDIVariant of name: string * typeParams: string list * variants: (string * IRType option) list
    | TDIIndexType of name: string * idx: IRIndexType * body: TypeExpr
    | TDIEnumIdx of name: string * idx: IRIndexType * values: EnumValue list * body: TypeExpr

/// What a mutual-group member aliases: a registered struct (constraints
/// reference its fields as `P.f`) or a scalar type (referenced bare).
type MutualMemberKind =
    | MMStruct of structName: string
    | MMScalar of IRType

/// A `type P1 = T1 and P2 = T2 where ...` group. Members stay transparent
/// aliases; this record carries the joint constraint for binding-site checks.
type MutualGroupInfo = {
    /// First member's name -- doubles as the group's display id.
    GroupId: string
    /// Members in declaration order.
    Members: (string * MutualMemberKind) list
    /// Untyped where-conjuncts, validated at declaration time.
    Constraints: Expr list
}

/// Exported bindings from a type-checked module, for cross-module imports
/// One level of a segmentation of one axis (docs/plans/structural/07 §2.1):
/// a regular chunk grid, or stores tiling the axis in declaration order.
type SegLevel =
    | SegRegular of edge: int64
    /// Stores tiling the axis in declaration order: (label, extent, that
    /// file's own chunk edge if it is chunked). The per-file edge is what
    /// makes the chunk level DEPENDENT on the file level (§2.7): two files
    /// may be chunked differently.
    | SegFiles of (string * int64 * int64 option) list

/// The segmentation registered beside a `type A = Chunked<I, spec>`: the
/// axis it partitions (I's own record -- the alias IS I), I's static extent,
/// and the levels, outermost first. Read by `segments(A)`; nothing else in
/// the type system sees it, which is what keeps `Chunked<I, K>` unifying as
/// `I` (storage is unchanged in this arc).
type Segmentation = {
    Alias: string
    Source: IRIndexType
    Extent: int64
    Levels: SegLevel list
}

/// The run boundaries of the INNERMOST level, flattened over the whole axis:
/// `[b_0 = 0; ...; b_G = N]`. A regular grid over a file level is applied
/// within each file's run, so a file's last chunk may be short.
let segmentationOffsets (s: Segmentation) : int64 list =
    let regular (lo: int64) (hi: int64) (edge: int64) : int64 list =
        // interior boundaries of [lo, hi) at multiples of edge from lo
        [ for b in lo + edge .. edge .. hi - 1L -> b ]
    let rec go (runs: (int64 * int64) list) (levels: SegLevel list) : (int64 * int64) list =
        match levels with
        | [] -> runs
        | SegFiles files :: rest ->
            let runs' =
                runs |> List.collect (fun (lo, hi) ->
                    let mutable at = lo
                    [ for (_, ext, edge) in files do
                        let flo, fhi = at, min hi (at + ext)
                        at <- at + ext
                        match edge with
                        | Some k -> yield! List.pairwise (flo :: regular flo fhi k @ [ fhi ])
                        | None -> yield (flo, fhi) ])
            go runs' rest
        | SegRegular edge :: rest ->
            let runs' =
                runs |> List.collect (fun (lo, hi) ->
                    let cuts = lo :: regular lo hi edge @ [ hi ]
                    List.pairwise cuts)
            go runs' rest
    let runs = go [ (0L, s.Extent) ] s.Levels
    match runs with
    | [] -> [ 0L; s.Extent ]
    | _ -> (runs |> List.map fst) @ [ s.Extent ]

/// The labels of the OUTERMOST level when it is a file level: the
/// `EnumIdx` states of a file-segmented axis (decision D3).
let segmentationLabels (s: Segmentation) : string list option =
    match s.Levels with
    | SegFiles files :: _ -> Some (files |> List.map (fun (l, _, _) -> l))
    | _ -> None

/// The FILE-level run boundaries `[0; ..; N]` of a file-segmented axis (the
/// outer grouping of §2.7), or None when the axis has no file level.
let segmentationFileOffsets (s: Segmentation) : int64 list option =
    match s.Levels with
    | SegFiles files :: _ ->
        let cuts = files |> List.scan (fun at (_, ext, _) -> at + ext) 0L
        Some cuts
    | _ -> None

type TypeModuleExport = {
    Variables: Map<string, VarInfo>
    /// Every QUALIFIED identity the module's tables hold (its own
    /// declarations and, transitively, every type its signatures mention --
    /// D11), plus the non-type entries (provider structs) as before. A user
    /// type's bare / alias SCOPE keys are not here: see TypeNames.
    TypeDefs: Map<string, TypeDefInfo>
    VariantTags: Map<string, string * IRType option>
    /// The module's OWN type declarations: source name -> identity. An
    /// importer binds `alias.name` and, by the scope rule, the bare name.
    TypeNames: Map<string, string>
    /// The bodies of the module's own plain type aliases, as written: a bound
    /// (`type Prob = Float64<min=0.0, max=1.0>`) is nowhere else (TypeEnv.
    /// SurfaceAliases). An alias naming another one names it resolved, and an
    /// endpoint that names a static of the module holds its value.
    Aliases: Map<string, Blade.Ast.TypeExpr>
    /// The module's own variant constructors: source name -> identity.
    CtorNames: Map<string, string>
    Units: Map<string, UnitSig>
    /// The aliases that carry a `min=` / `max=` bound, by identity, and the
    /// module's `static struct`s, by identity. What a bound, or a struct's
    /// constraint (in TypeDefs), reads of the module is spelled so that it
    /// means the same in an importer: through HomeReads, or folded.
    SurfaceAliases: Map<string, TypeExpr>
    StructStatics: Map<string, StaticEval.StructStaticInfo>
    /// The module's variables those texts read, under the synthetic qualified
    /// name (`Lib'.lo`, TypeCheck.hiddenAliasOf). Every import binds them.
    HomeReads: Map<string, VarInfo>
    /// The segmentations of the `Chunked` aliases it declares or imports, by identity.
    Segmentations: Map<string, Segmentation>
    /// Static function ASTs from this module, imported alongside Variables so
    /// an importing module's eta-reduced DepIdx can inline a static function
    /// defined here (needs the body; TypeEnv-side StaticFunctions is the consumer).
    StaticFunctions: Map<string, FunctionDecl>
    /// Folded `let static` values, bare names only (see checkProgram's export
    /// builder). Mirrors StaticFunctions: importedStaticSeed /
    /// rewriteImportedStaticRefs seed these under "alias.name" (qualified) or
    /// "name" (selective) ahead of StaticEval.resolveStatics.
    StaticValues: Map<string, StaticEval.StaticValue>
    /// Those of them that were read off a type (TypeEnv.TypeStatics).
    TypeStatics: Map<string, bool>
    // (No callee-fact snapshots: every table the call judgment reads --
    // defaults, where-conjuncts, `mut` positions, co-iteration, units -- is
    // keyed by the declaration's BINDER ID, program-unique, and an imported
    // name binds the declaration's own id, so the entries simply stay valid.)
}

/// A demand a GENERIC function body places on the instance of one of its own
/// signature variables -- judged per call (TypeCheckSupport.genericObligationClash,
/// against the call judgment's instantiation, and again by the post-zonk sweep
/// for calls whose arguments were open at the seam), because at the
/// declaration the variable's element class is not known.
type GenericObligation =
    /// `Float64(x)` / `Int64(floor(x))` over a value of the variable's type:
    /// the cast's legality (formalism 2.4) depends on the source class.
    | GOCast of var: int * head: string * target: ElemType * rounded: bool
    /// `sqrt(x)` (or another complex-preserving math intrinsic) over a value
    /// of the variable's type, typed AS that type: exact for Float32 /
    /// Float64 / complex instances, but an integer instance would hand an
    /// integer-typed result a Float64 value (a silent truncation).
    | GOFractionalMath of var: int * name: string
    /// `x + 1.0` (any arithmetic op) between a value of a bare parameter
    /// variable's type (`x: T`, which an array can instantiate) and a REAL
    /// scalar (`partner`, Float64 or Float32; `literal` when it is a float
    /// literal, which adapts to a Float32 / Complex64 partner), typed AS
    /// the variable's type -- so an array instance broadcasts and keeps its
    /// shape. Exact wherever promoting the instance's element with the partner
    /// gives that element back (Float64 / complex, and Float32 beside a
    /// literal); an integer instance would hand a T-typed result a Float64
    /// value (a silent truncation), so it is refused at the call.
    | GOPromotion of var: int * op: string * partner: ElemType * literal: bool
    /// A literal-only partner must fit the width selected by each instance.
    | GOLiteralFit of var: int * op: string * literal: TypedExpr
    /// A FLOAT literal beside a value of the variable's type where both must be
    /// one type (an arm of an `if` or a `match`, a cell of an array literal, the
    /// seed of a fold): the literal is typed as the variable, so the instance
    /// must be a Float32 or Float64 the literal fits (formalism 2.4).
    | GOLiteralJoin of var: int * literal: TypedExpr
    /// `a * k` (any arithmetic op) between a generic ARRAY parameter whose
    /// element is a signature variable (`a: T^1`) and a concrete scalar
    /// `partner`: the broadcast's kernel is typed while the element is open,
    /// so its cells are typed `result` (the partner's class). Exact wherever
    /// promoting the instance's element with the partner gives `result` back
    /// (an Int64 or Float64 row times a Float64 is Float64 -- stats.variance's
    /// `row - m` over an Int64 row); a complex row times 0.5, or a Float64 row
    /// times a Float32, would put the wider value in `result` cells (g++
    /// refused it, BL9002), so that instance is refused at the call.
    | GOBroadcastElem of var: int * op: string * partner: ElemType * result: ElemType
    /// THE NUMBERS-ONLY RULE (formalism 2.4): an arithmetic operator (or a
    /// comparison beside a number, or a negation) over a value of the
    /// variable's type -- `x + 1`, `x + y`, `-x` over `x: T` -- needs a NUMBER
    /// at every instance: a Bool or String instance (`inc(true)`) is refused
    /// at the call. `stringOk`: the operator is `+` with no numeric partner,
    /// so a String instance is concatenation and stays legal. A struct, tuple
    /// or function instance has no element class for this judgment; the
    /// post-monomorphization backstop (IRValidate check 1d) refuses those.
    | GONumericOperand of var: int * op: string * stringOk: bool
    /// The mirror: a logical operator (!x, x && y) over a value of the
    /// variable's type needs a BOOL at every instance (`notf(1)` is refused).
    | GOBoolOperand of var: int * op: string
    /// R3 (the D2 ruling): a value of the variable's type is OBSERVED in a way
    /// no numeric obligation records -- an ORDERING comparison between two
    /// generic values (`a < b`), or a sort key that is such a value. Judged
    /// against nothing (any instance may order its values); read by the call
    /// judgment, which hands an INTEGER EnumIdx argument to such a callee as
    /// its KEYS (an instance at the EnumIdx would order the positions that
    /// represent them).
    | GOKeyObserve of var: int * op: string
    /// A value of the variable's type SUBSCRIPTS an array (`x(i)` with `i: S`):
    /// each call must make it an integer, an index value or a label of the axis
    /// (formalism 3.10 rule 1). `axis`: the slot's index type where the body names
    /// one. It observes the value as GOKeyObserve does: a subscript names a cell by
    /// its written value.
    | GOSubscript of var: int * axis: string option
    /// `a + b` (any arithmetic op) between values of TWO generic parameter
    /// variables that cannot be made one variable at the declaration -- a
    /// caret `T^k` (the whole array is the variable, `a: T^1, b: U^1`) or a
    /// variable some use already knows to be an array -- typed as the LEFT
    /// one. Their ELEMENTS meet, so each call must give them the same element
    /// exactly (formalism 2.4: no argument converts implicitly); an Int64 and a
    /// Float64 array would type the Float64 sum Int64 (g++ refused the
    /// narrowing, BL9002; an Int32/Int64 mix wrapped silently).
    | GOElemAgree of var: int * other: int * op: string
    /// The same between a variable and a type `other` already known: what a call hands a
    /// nested function whose body reads a value of the declaration around it (`z + q` over
    /// `n(z)`), or the target of a cast beside one.
    | GOElemMeets of var: int * other: IRType * op: string
    /// The result of a generic call over the variable, which the body itself fixes to one element (`function rms(row:
    /// T^1) -> Float64 = sqrt(total(row))`, G454): the callee computes in the instance's element, so the instance's
    /// element must be that one.
    | GOElemIs of var: int * element: ElemType
    /// The body fixed what `real` or `imag` gives of a value of the variable's type at `element` (`-> Float64 =
    /// real(z)`): the instance's own component must be it.
    | GOComplexPart of var: int * element: ElemType
    /// `x ^ n` between values of two generic parameter variables -- the BASE
    /// `var` and the EXPONENT `exponent` -- which are NOT one variable: the
    /// exponent of `^` is polymorphic (formalism 2.4), and the power is typed
    /// as the base. Exact wherever the exponent's element keeps the base's
    /// (any integer exponent -- repeated squaring in the base's type -- or a
    /// floating/complex one the base already promotes into); a floating
    /// exponent of an integer base (or a Float64 one of a Float32 base, a
    /// complex one of a real base) would hand the base-typed result a wider
    /// value, so the call is refused at the base.
    | GOPowExponent of var: int * exponent: int
    /// `b ^ n` with a CONCRETE base element `baseElem` and a generic exponent
    /// variable `var`: typed as the base, so the same judgment, refused at the
    /// exponent (the only generic operand).
    | GOPowBase of var: int * baseElem: ElemType
    /// `T(n)`: a TYPE VARIABLE in cast position converts to the instance's
    /// element type (the owner's D4 ruling, 2026-12-15). It is defined for
    /// floating-point instances only -- Float32, Float64, Complex64,
    /// Complex128 -- so an integer, Bool or String instance of `var` is
    /// refused at the call. `head` is the variable's spelling.
    | GOFloatInstanceCast of var: int * head: string
    /// `T(0)`, an integer LITERAL under the type-variable cast (decision G1087, 2026-12-27): defined at the integer
    /// instances as well, where it takes the element's width and must fit it, as a literal under an annotation does.
    | GOLiteralInstanceCast of var: int * head: string * literal: TypedExpr

/// AN ARROW APPLICATION (formalism 4.3): `c(0)` whose head `c` was a still-open
/// variable when the application was typed -- an unannotated parameter of a
/// lambda or of the declaration being checked. Only arrays and functions take
/// arguments, and an array IS a function of its indices (dimensional
/// currying), so the application says `c` is an ARROW without saying which
/// kind: a stored array (index slots) or a function (value slots). That is
/// decided by what actually reaches `c` -- the argument at a call, a kernel's
/// row, a body demand like `reduce(c, ..)` -- and the application is then
/// typed against it (TypeCheckSupport.dischargeArrowApp). `Result` is the type
/// the application was given while the head was open; discharging unifies it
/// with the real one. Nothing ever reaching the head reads it as a function.
/// `Written` says the application is a node of the program (false for one
/// re-recorded on a caller's variable at a call): once its head is known to
/// be an ARRAY, the node is replaced by the subscript dischargeArrowApp typed
/// (SharedTables.ArrowSubscripts), so it is guarded and lowered as the subscript
/// it is.
type ArrowApplication = {
    Head: TypedExpr
    Args: TypedExpr list
    Result: IRType
    Span: Span
    Written: bool
}

/// An ARRAY INSTANCE of a declaration's arrow parameters (ArrowObligation): the
/// declaration re-checked with those parameters typed as the arrays a call
/// passes (TypeCheckInfer.checkArrowVariant), so its applications of them are
/// ordinary subscripts -- typed, checked, guarded and lowered as subscripts --
/// and a call passing such an array is a call of this declaration instead.
/// `DeclName` is the emitted declaration's (unique) name; a call names it by
/// the ORIGIN's name (`Origin`, the original declaration's binder), so
/// diagnostics read as the source does.
type ArrowVariant = {
    DeclName: string
    VarId: IRId
    FuncType: IRType
    Origin: IRId
}

/// ONE VALUE USE of a generic declaration (formalism 4.3; TypeCheckSupport.
/// instantiateGenericValueUse): its name standing where a value stands -- an
/// argument, a tuple member, a block's value, a kernel slot. `Node` is the
/// reference, typed at its own copy of the signature; `Decl` the same name at
/// the declaration's type, whose variables `CopyOf` maps to the copy's.
/// `Settled`: its parameters are known and its instance is chosen. `Within`: the
/// signatures of the declarations it stands in, whose type variables it may take.
type GenericValueUse = {
    Node: TypedExpr
    Decl: TypedExpr
    CopyOf: Map<int, int>
    Within: IRType list list
    mutable Settled: bool
}

/// A declaration's ARROW PARAMETER: an unannotated parameter its body applies
/// to index-like arguments (`function first(c) = c(0) + 1.0`) and nothing in
/// the body shaped. The parameter stays a generic variable; each CALL decides
/// the arrow kind from its argument (TypeCheckSupport.arrowObligationClash) --
/// an array of rank = the argument count, read element-wise, or a function of
/// those arguments. A function (or a still-open argument) keeps this generic
/// declaration, whose application is a call; an array is handed to an ARRAY
/// INSTANCE of it (ArrowVariant), checked with the parameter typed as that
/// array, so the application is a subscript from the start. `Head`, `Args`
/// and `Result` are in the declaration's variables, instantiated per call like
/// its signature.
type ArrowObligation = {
    Head: int
    Args: IRType list
    /// Literal-only arguments retain their value trees so a concrete function
    /// slot may fix their width; a variable argument must never adapt this way.
    LiteralArgs: TypedExpr option list
    Result: IRType
}

/// The units of a value: a number's (None is no claim), or those of the members of a
/// tuple. An array has its cells'.
type UnitTree =
    | UnitLeaf of UnitSig option
    | UnitNode of UnitTree list
    /// The unit of a number; None for a tuple.
    member this.Unit : UnitSig option = match this with UnitLeaf u -> u | UnitNode _ -> None
    /// Has any number in it a unit for which `test` holds?
    member this.Any (test: UnitSig -> bool) : bool = match this with UnitLeaf u -> Option.exists test u | UnitNode parts -> parts |> List.exists (fun p -> p.Any test)
    /// What stands at `path`, one member per step; no claim where there is none.
    member this.At (path: int list) : UnitTree =
        match this, path with
        | _, [] -> this
        | UnitNode parts, k :: rest when k >= 0 && k < parts.Length -> parts[k].At rest
        | _ -> UnitLeaf None

/// What a generic body does with the units of its arguments. The signatures are
/// written over synthetic bases (TypeCheckSupport.unitProbeBase): base `i` is the
/// unit of argument `i`, base `Params + j` that of the member `Taken[j]` of a tuple argument, and the bases after
/// them the square roots of `Roots`.
type UnitScheme = {
    Params: int
    /// The members of tuple arguments whose units are the call's to give: the argument, and the path to the member.
    Taken: (int * int list) list
    /// The result's unit; None is no claim.
    Result: UnitSig option
    /// The units of the members of a tuple result.
    Members: UnitTree option
    /// Pairs that must be one unit in one scale: `x + y`, `x > y`, branches that
    /// must agree, `exp(x / y)` (dimensionless).
    Demands: (UnitSig * UnitSig) list
    /// The arguments of `sqrt`: each must have a square root in the unit algebra.
    Roots: UnitSig list
    /// The walk of the body met a value of a parameter's unit and could claim none for what was made of it: the record is not
    /// the whole of the body, and a call with units is checked at them (TypeCheckSupport.unitInstanceOf).
    Lost: bool
}

/// One co-iteration a function body performs over its own PARAMETERS
/// (`SharedTables.FuncCoIterObligations`): every operand it walks as one index
/// space must agree, and the call site -- or the kernel application, for a
/// body used as a `<@>` kernel -- is the first place the parameters' side of
/// that is known.
type CoIterObligation = {
    /// The parameters' axes walked together: (declared position, axis), both 0-based.
    Axes: (int * int) list
    /// Literal extents of its OTHER operands there (arrays the body fixes).
    BodyExtents: int64 list
    /// Index records of those other operands, for the NOMINAL half
    /// (`TypeLower.indexNamesCoIterable`): a parameter zipped with a
    /// `DayIdx` array the body fixes refuses an `HourIdx` argument.
    BodyHeads: IRIndexType list
}

/// Type checking environment. Every field of this record is a VALUE: a `{ env with ... }` copy changes it
/// for a sub-term (scoped) or for the declarations after it (threaded), and no other copy sees the change.
/// Everything a copy must not fork lives in `Shared` (SharedTables, one per program, built by `emptyEnv`).
type TypeEnv = {
    Variables: Map<string, VarInfo>
    /// Set only by the unit walk of a body (TypeCheckInferUnits.enterCallee): the
    /// functions its parameters stand for in the call being judged, by the
    /// parameter's binder id.
    ParamFunctions: Map<IRId, FunctionValue list>
    /// Set by that walk too: the functions it is inside of, innermost first.
    UnitWalks: UnitWalk list
    /// And the assigned names it is reading the functions of, between two bodies.
    FollowedNames: IRId list
    /// The units of the members of each tuple a `let` the walk has passed names
    /// (None: its type says them), found once, when it is passed.
    TupleUnits: Map<IRId, UnitTree option>
    /// The unit walk reads the body of a callable for a call that hands it a FUNCTION: one body for every such call, whose
    /// calls of that function have the units of this one. Nothing converts in it, as in a differentiated body, so two scales
    /// that meet there are refused (TypeCheckInferUnits.enterCallee; decision G849).
    ConvertsNothing: bool
    /// Is a call typed at the top of a module (TypeCheckInferUnits.stampValueCall)? A lambda's parameter written as a plain
    /// number (`w: Float64`) drops the unit there, as a `let` does. Inside a function or a kernel the unit comes through.
    DropsPlain: bool
    TypeDefs: Map<string, TypeDefInfo>
    /// Variant tag -> (parentTypeName, payloadType option)
    VariantTags: Map<string, string * IRType option>
    OuterScope: Map<string, VarInfo>
    /// True while a LAMBDA body is being type-inferred. Unit checks that fire
    /// at scalar position read it to DEFER premature rejections: an unresolved
    /// kernel param contributes "no units" to the first-pass walk, so an
    /// annotation computed against it is provisional until buildApplyInfo
    /// unifies the params and reruns kernelBodyUnits (the authoritative pass).
    /// NOT set for named-function declaration bodies: their unannotated params
    /// are dimensionless by contract, so decl-time strictness is correct there.
    InLambdaBody: bool
    /// The type variables of the unannotated parameters of each enclosing
    /// lambda, innermost first: two parameters of ONE lambda that meet in
    /// arithmetic share a rank (SharedTables.LambdaRankLinks); a captured
    /// value or a local scalar beside a row does not.
    LambdaParamVars: int list list
    /// True while ANY callable body is being type-inferred -- a lambda body, a
    /// named-function declaration body, or an impl-method body. Those three are
    /// exactly the `enterCallableBody` sites, and exactly the bodies Lowering
    /// runs `forceCallableBody` (S2 + S4) over, so this flag is the
    /// checker-side name for "a `let` bound here WILL be materialized".
    /// Distinct from `InLambdaBody`, which is deliberately unset for
    /// named-function bodies (their unannotated params are dimensionless by
    /// contract).
    ///
    /// Read together with `OuterScope`: since `enterCallableBody` snapshots
    /// everything visible at the body boundary, a name in `Variables` but NOT
    /// in `OuterScope` is bound INSIDE the innermost body -- which is what
    /// `bodyLocalBinding` tests.
    InCallableBody: bool
    /// True while the body of a PARALLEL-licensed kernel is typed (a lambda
    /// or function whose where clause carries `omp(...)` / `cuda`), and in
    /// everything nested inside it: its cells run concurrently, so a store
    /// into a binding captured from outside the body is a data race
    /// (assignTargetError refuses it).
    InParallelBody: bool
    /// A lambda's body read a second time because it asks for a row where it casts an open parameter
    /// (`lambda(r) -> reduce(Float64(r), (+))`, G1151): such a cast, and a comparison (`r > 1.0`), has the parameter's
    /// shape, which is not known yet, and not that of one value (TypeCheckInfer.inferLambdaFullHinted).
    CastsKeepShape: bool
    /// Binder ids of the `mut` parameters of the function whose body is being
    /// checked (all array-typed -- MutParamNotArray rejects any other kind
    /// first). Rebinding one WHOLE (`a = <array expr>`) cannot reach the
    /// caller, because the C++ ABI passes the `Array<>` wrapper by value; only
    /// element writes travel, through the shared data pointer. A `let mut`
    /// BINDING, by contrast, may be rebound whole -- that is real rebind
    /// semantics with its own corpus (memfree/015, 016) -- and both bind
    /// `MutPassable`, so assignability alone cannot tell them apart. This set
    /// is how `assignTargetError` does. Keyed by binder id, not name (#51): a
    /// block-local `let mut a` shadowing a `mut` parameter `a` is its own
    /// binding and keeps its rebind semantics.
    MutArrayParams: Set<IRId>
    /// Interface name -> InterfaceDecl
    Interfaces: Map<string, InterfaceDecl>
    /// (typeName, methodName) -> (mangledFuncVarId, funcType)
    ImplMethods: Map<string * string, IRId * IRType>
    /// Unit name -> canonical UnitSig
    Units: Map<string, UnitSig>
    /// The MAGNITUDE an enclosing annotation says the value being checked is
    /// supposed to have, threaded down from the annotated-let seam. Read by
    /// the scalar +/- conversion seam so each operand converts straight into
    /// the unit that was asked for -- ONE factor per operand -- instead of
    /// joining at the left operand and correcting the sum afterwards, which
    /// rounds twice and computes in a magnitude nobody chose. Applied only
    /// when it agrees dimensionally with what the operands actually produce,
    /// so it can never turn a real unit error into a conversion.
    UnitTarget: UnitSig option
    /// Context stack for error reporting, e.g. ["in function 'foo'"]
    Context: string list
    /// Exports from modules type-checked earlier in this compilation
    ModuleExports: Map<string, TypeModuleExport>
    /// D11: the qualifier of the module being checked -- Some "A" for a
    /// non-main module (its declarations' identities are `A.P`), None for
    /// the main module (bare identities).
    ModuleQualifier: string option
    /// This module's own type / constructor declarations (source -> identity).
    LocalTypeNames: Map<string, string>
    LocalCtorNames: Map<string, string>
    /// Bare names bound by an IMPORT (source -> identity), for the scope
    /// rule: a second import of the same name with another identity makes the
    /// bare name ambiguous; a local declaration shadows both.
    ImportedTypeNames: Map<string, string>
    ImportedCtorNames: Map<string, string>
    /// Bare names two imports declare (source -> qualified spellings): a use
    /// is refused (BL2010) naming them.
    AmbiguousTypes: Map<string, string list>
    AmbiguousCtors: Map<string, string list>
    /// Static function ASTs, populated in checkModule's pre-pass. Lets
    /// lowerIndexTypeList inline eta-reduced DepIdx bodies (`DepIdx<O, f>`
    /// desugars to `lambda(i) -> Idx<f(i)>`; substitution needs f's body).
    StaticFunctions: Map<string, FunctionDecl>
    /// The `let static` names whose value carries a unit, with it
    /// (StaticEval.SVQuantity): `StaticValues` holds the bare numbers, and a
    /// static expression read later needs the magnitude to convert (G770).
    StaticQuantities: Map<string, StaticEval.StaticValue>
    /// The binder id checkModule's pre-pass gave each `static function` and
    /// `let static` of the module being checked. The declaration adopts it, and
    /// an import never rebinds such a name: a static is in scope in its whole
    /// module, so the module's own is the one its name means everywhere (G737).
    ForwardStatics: Map<string, IRId>
    /// `let static x = ...` bindings, resolved once via StaticEval in
    /// checkModule's pre-pass, so compile-time-known scalars (e.g. a
    /// `replicate` count) resolve ahead of lowering's own resolveStatics.
    /// Best-effort: non-evaluable entries are simply absent.
    StaticValues: Map<string, StaticEval.StaticValue>
    /// The statics whose value is read off a type (`let static m = rank(xs)`,
    /// formalism 5.4), which the pre-pass cannot fold: checkModule settles each at
    /// its declaration. True once settled (its value is in `StaticValues`), false
    /// ahead of that, where an extent that names it is refused.
    TypeStatics: Map<string, bool>
    /// Type aliases' SURFACE bodies, by IDENTITY (and, for an imported alias, by
    /// its qualified spelling `Lib.Pos`). `TypeDefs` stores an alias as a
    /// LOWERED `TDIAlias`, which loses `min=`/`max=`; the element-bound guard
    /// synthesis needs the bound EXPRESSIONS, so it resolves alias chains
    /// through this map instead. Populated by registerTypeDecl per `type X = ...`.
    SurfaceAliases: Map<string, TypeExpr>
    /// Segmentations registered by `type A = Chunked<I, spec>`, by the alias's
    /// IDENTITY (docs/plans/structural/07), an importer's with its exports.
    /// Read by `segments(A)`, through segmentationOf.
    Segmentations: Map<string, Segmentation>
    /// Names declared `static struct` (the static-eligibility fence).
    /// Registration validates fields against StaticValue shapes and records
    /// the name on success, so later static structs can nest earlier ones.
    /// A name set, not a TDIStruct flag: only decl-time checks and the
    /// constrained-index layers consult it.
    StaticStructs: Set<string>
    /// Every declared struct's static-evaluator record (fields, raw field
    /// decls with their bounds, declared and full conjunct lists, the static
    /// marker), registered beside TDIStruct so the index fence and the
    /// enumeration route (StructIdxFence / StructIdxSpec) can be asked from
    /// the checker and the lowerer through `staticEnvOf`.
    StructStatics: Map<string, StaticEval.StructStaticInfo>
    /// Mutually constrained alias groups: groupId -> group info.
    MutualGroups: Map<string, MutualGroupInfo>
    /// Member alias name -> owning groupId, for annotation scanning.
    MutualMembers: Map<string, string>
    /// The program's modules, for the never-written proof's "no other module
    /// names it" condition and for judging the code an import names (set by
    /// TypeCheck.checkProgram; empty = unknown, which refuses).
    ProgramModules: ModuleDecl list
    /// The accumulator the function declaration being checked collects its
    /// generic casts into (None outside a declaration body). A scoped field
    /// holding a mutable collector: a declaration (and a nested function, its
    /// own list) installs a FRESH one by a copy, on purpose.
    CurrentGenericObligations: ResizeArray<GenericObligation> option
    /// True while the VALUE of a `let` whose explicit DENSE array ascription
    /// the ordinary elaboration did not meet is re-checked (plan 2.3, the
    /// declared-signature rule): every operand identity minted at the value's
    /// own level is fresh, so no identity group forms, and no call there is
    /// sharing-specialized -- the value is elaborated dense, as declared.
    /// Cleared on entering a callable body (enterCallableBody): a kernel's own
    /// applications are not that boundary.
    DenseAscription: bool
    /// The width a CONTEXT gives a rand draw (D4, formalism 2.4: a draw takes its context's width as a literal does --
    /// a binding's annotation, a return type; a cast is none, it converts -- G469): set by checkExpr over a `__rand_` call whose expected element
    /// is Float32 or Float64 and by a cast of one, read once by the rand arm (inferRandFamilyCall). None elsewhere.
    RandContextWidth: ElemType option
    /// The declaration being checked: its (declared or fresh) parameter and
    /// return types; [] outside a declaration body. The call judgment links a
    /// callee's instantiated copy only to variables REACHABLE from these (the
    /// declaration's own signature, as far as it has been resolved) -- not to
    /// a lambda annotation's `T^k` minted in the body, nor to another
    /// declaration's variable leaked through an unlinked call.
    /// The declaration is the INNERMOST one: a NESTED function's (a block's
    /// `function f(z) = ..`, or a block lambda read as one) while its body is
    /// checked, the kernels in that body included.
    CurrentSignature: IRType list
    /// The signatures of the declarations around that one, innermost first: a
    /// nested function's body may name their parameters.
    EnclosingSignatures: IRType list list
    /// True in a NESTED function's own body, false again in a kernel written
    /// there. Such a body is a lambda's in what it captures (`InLambdaBody`), and
    /// a declaration's in how it is typed (`typesDeclarationBody`).
    InNestedDeclaration: bool
    /// The program's shared tables: ONE object per program (SharedTables), never replaced by a copy.
    Shared: SharedTables
}
/// A function value as the unit walk sees it (TypeCheckInferUnits.functionValues):
/// a lambda, a composition or a declaration's name, with the scope and the units
/// of the names around the place it is written in.
and FunctionValue = { Scope: TypeEnv; Known: Map<IRId, UnitSig option>; Function: TypedExpr }
/// One function the unit walk is inside of: the units and the functions it was
/// entered at, and the unit assumed for a recursive call at the same ones.
and UnitWalk = {
    Callee: TypedExpr
    EnteredAt: UnitTree list
    EnteredWith: FunctionValue list option list
    Assumed: UnitSig option
    mutable Consulted: bool
}
/// THE PROGRAM'S SHARED TABLES (`TypeEnv.Shared`): one object per program, built by `emptyEnv`, so
/// a write through `env.Shared.X` is seen by every copy of the environment. Every member is created
/// here, once; no copy can replace one. The members come in six groups:
///   A. Inference state: the substitution and the id builder every judgment writes.
///   B. Per-function facts, keyed by the declaration's BINDER ID, written when a declaration is checked.
///   C. Array instances and sharing instances of declarations.
///   D. Open-variable obligations, settled when their variables are decided and before zonk.
///   E. Binding and array-identity facts.
///   F. Program outputs.
and SharedTables() =
    // ---- A. Inference state: the substitution and the id builder every judgment writes. ----
    member val Subst : Subst = Subst() with get
    member val Builder : IRBuilder = IRBuilder() with get
    // ---- B. Per-function facts, keyed by the declaration's BINDER ID, written when a declaration is checked. ----
    /// Custom where-clause conjuncts per function: the declaration's BINDER ID
    /// -> (paramNames, conjuncts). Populated by checkFunctionDecl; consulted at
    /// call sites for discharge, through the name the call site resolves
    /// (`lookupVar`), so a shadowing local of the same name is not judged by it.
    member val FuncConstraints : System.Collections.Generic.Dictionary<IRId, string list * (string * string list) list> = System.Collections.Generic.Dictionary<IRId, string list * (string * string list) list>() with get
    /// Parameter metadata for callables with DEFAULT parameter values:
    /// callee BINDER ID -> (paramName, surface type annotation, surface default)
    /// per param, in declaration order. Populated by checkFunctionDecl and by
    /// let bindings whose value is a defaults-carrying lambda; consulted by
    /// the surface call-site desugar (omitted trailing args re-type the
    /// default at the call site). Keyed by the binder id the call head
    /// resolves to (a nested or block-local `f` shadowing a defaults-carrying
    /// global `f` is not filled from it). Shared by reference.
    member val FuncDefaults : System.Collections.Generic.Dictionary<IRId, (string * TypeExpr option * Expr option) list> = System.Collections.Generic.Dictionary<IRId, (string * TypeExpr option * Expr option) list>() with get
    /// The BINDING IDENTITY of every free name a default expression reads
    /// from its declaration scope: callee binder id -> (free name -> VarId at the
    /// declaration). A default is spliced into the CALL SITE as surface
    /// syntax and re-inferred there, so a name it reads resolves in the
    /// caller's scope -- `function f(x = k)` called from `function g(k) =
    /// f()` used to read g's parameter. The splice compares each free name's
    /// call-site binding against the identity recorded here and refuses on
    /// disagreement (BL3012). Keyed exactly like FuncDefaults. Shared by reference.
    member val FuncDefaultCaptures : System.Collections.Generic.Dictionary<IRId, Map<string, IRId>> = System.Collections.Generic.Dictionary<IRId, Map<string, IRId>>() with get
    /// Functions whose return type introduces a mutual group (`-> (P1, P2)`):
    /// function BINDER ID -> groupId (keyed by declaration, not name: two modules'
    /// same-named functions, or a local value shadowing the function, must not
    /// share an entry). Joint check emitted at return; callers don't re-check. Shared by reference.
    member val MutualReturnFuncs : System.Collections.Generic.Dictionary<IRId, string> = System.Collections.Generic.Dictionary<IRId, string>() with get
    /// Callee BINDER ID -> the 0-based positions of its `mut` parameters. A `mut`
    /// parameter grants the callee WRITE access to the caller's array, so the
    /// caller has to have write access to grant: formalism 2.7 lists only
    /// `let mut x = e` as passable to a `mut` param. The check needs the
    /// callee's DECLARATION at the call site, and the function type carries
    /// only param types, so the positions ride here. Keyed by the declaration's
    /// BINDER ID (TypeCheckSupport.calleeDeclId resolves a call head, through
    /// `let` aliases and across modules), not its name: a name-keyed table let a
    /// nested non-`mut` `function f` borrow a global `mut f`'s positions (a
    /// false BL4005), and two modules' same-named functions judge each other.
    /// Shared by reference.
    member val MutParamPositions : System.Collections.Generic.Dictionary<IRId, int list> = System.Collections.Generic.Dictionary<IRId, int list>() with get
    /// Function BINDER ID -> the bindings declared OUTSIDE it that its body
    /// reads or writes BY NAME, directly or through a callee (name, binder id).
    /// Read by the call-site no-alias check (N16): passing such a binding to a
    /// `mut` parameter gives the callee two names for one array -- its writes
    /// through the parameter show through the direct reads mid-call.
    /// Populated beside FuncOuterWrites (TypeCheckSupport.outerReadsOfBody).
    /// Shared by reference.
    member val FuncOuterReads : System.Collections.Generic.Dictionary<IRId, (string * IRId) list> = System.Collections.Generic.Dictionary<IRId, (string * IRId) list>() with get
    /// Callee BINDER ID -> the co-iterations its body performs over its own
    /// PARAMETERS: each entry names the parameter positions walked plus the
    /// literal leading extents and leading index records of that
    /// co-iteration's other operands, all of which must agree -- in extent
    /// (BL3016) and in index NAME (BL3027, the top-level zip's nominal rule).
    ///
    /// The agreement obligation a zip carries is discharged AT the zip
    /// (`TypeLower.zipHeadClash`, BL3016) only when both extents are literals
    /// there. Through abstract `T^1` parameters they are not -- the body sees
    /// two rank-1 arrays with nothing to compare -- so the obligation has to
    /// travel to the call, which is where the extents become concrete. This
    /// records it; `CoIterArgExtentMismatch` on the call-site ladder discharges
    /// it. Without it, a body that zips its two parameters accepted a 6-cell
    /// and a 3-cell argument and read three doubles past the shorter one, in
    /// both lanes, with no diagnostic.
    ///
    /// Two populating sources, both in checkFunctionDecl: a zip DIRECTLY over
    /// parameters, and a call to an already-obligated callee passing this
    /// body's own parameters into its obligated positions (so the obligation
    /// travels up a forwarding chain). Declaration order makes one forward pass
    /// enough -- a body sees only names bound before it, and mutual recursion
    /// is rejected (BL2001).
    ///
    /// Keyed by binder id like MutParamPositions. Shared by reference.
    member val FuncCoIterObligations : System.Collections.Generic.Dictionary<IRId, CoIterObligation list> = System.Collections.Generic.Dictionary<IRId, CoIterObligation list>() with get
    /// The functions whose body coIterReading could read whole: FuncCoIterObligations says all that they walk together.
    member val FuncCoIterRead : System.Collections.Generic.HashSet<IRId> = System.Collections.Generic.HashSet<IRId>() with get
    /// Callee -> how a generic body treats its arguments' UNITS (UnitScheme):
    /// the unit of its result, and what must agree. A generic signature's return
    /// is DEDUCED, and a `T^1 -> T^0` pair shares ONE inference variable between
    /// the parameter's element and the return -- but direct application never
    /// unifies parameters against arguments (that variable has to stay open for
    /// per-call-site monomorphization), so the substitution never learns the
    /// caller's unit. Propagating the ARGUMENT's unit unchanged is not the fix:
    /// `mean` preserves it, `variance` SQUARES it. What transfers is what the body
    /// does, computed once by walking it with one synthetic base dimension per open
    /// parameter (TypeCheckInferUnits.recordUnitScheme) and instantiated at each
    /// call (TypeCheckSupport.unitSchemeAt).
    ///
    /// Keyed by the binder id of a declared function, and by the id of its first
    /// parameter for a LAMBDA, whichever name it has or none (unitSchemeOf).
    /// Absent = no claim. Shared by reference.
    member val FuncUnitSchemes : System.Collections.Generic.Dictionary<IRId, UnitScheme> = System.Collections.Generic.Dictionary<IRId, UnitScheme>() with get
    /// The written type of a binder (a `let`, a parameter) that states a bound
    /// (`Prob = Float64<min=0.0, max=1.0>`, an array of them, a tuple of them), by
    /// binder id: a later assignment to it, or to a cell of it, is checked against
    /// it (TypeCheckInfer.boundChecksForAssign). Bounds erase in lowering a type,
    /// so the binder's own type cannot say. Shared by reference.
    member val BoundedBinders : System.Collections.Generic.Dictionary<IRId, Blade.Ast.TypeExpr> = System.Collections.Generic.Dictionary<IRId, Blade.Ast.TypeExpr>() with get
    /// The parameters and the typed body of each declaration of a program that
    /// names a unit, with the environment it was checked in, for the calls whose
    /// unit the UnitScheme does not hold: one that passes a function, or a bare
    /// number beside a quantity (TypeCheckInferUnits.calledUnits). By binder id.
    member val FuncUnitBodies : System.Collections.Generic.Dictionary<IRId, TypeEnv * TypedParam list * TypedExpr> = System.Collections.Generic.Dictionary<IRId, TypeEnv * TypedParam list * TypedExpr>() with get
    /// The parameters the program wrote without a unit (no type, or a type variable), by binder id: their scale is each call's or
    /// each map's (decision G769; TypeCheckInferUnits.scaleChoice). An instance's fixed parameter is one too.
    member val UnwrittenUnitParams : System.Collections.Generic.HashSet<IRId> = System.Collections.Generic.HashSet<IRId>() with get
    /// The names whose declaration spells a unit, by binder id: a parameter, an annotated binding, a member of an annotated
    /// tuple. Their scale is WRITTEN (TypeCheckInferUnits.scaleIsWritten).
    member val WrittenNames : System.Collections.Generic.HashSet<IRId> = System.Collections.Generic.HashSet<IRId>() with get
    /// The parameters of a lambda written in place that stand for cells whose scale is written, as the judgment of open scales
    /// enters it (TypeCheckInferUnits.scaleChoice).
    member val WrittenCells : System.Collections.Generic.HashSet<IRId> = System.Collections.Generic.HashSet<IRId>() with get
    /// The parameters that were handed a zero, as that judgment enters their callee: zero is the same number in every scale.
    member val ZeroParams : System.Collections.Generic.HashSet<IRId> = System.Collections.Generic.HashSet<IRId>() with get
    /// The members of a tuple parameter that were handed a bare number, noted in the same way: the parameter, and which one.
    member val BareMembers : System.Collections.Generic.HashSet<struct (IRId * int)> = System.Collections.Generic.HashSet<struct (IRId * int)>() with get
    /// ...and where in a tuple parameter a zero was handed over, by the parameter: the paths to it.
    member val ZeroMembers : System.Collections.Generic.Dictionary<IRId, int list list> = System.Collections.Generic.Dictionary<IRId, int list list>() with get
    /// The names a module binds, by binder id. No parameter's scale reaches one: a value of an open scale is refused there
    /// (BL3041).
    member val ModuleNames : System.Collections.Generic.HashSet<IRId> = System.Collections.Generic.HashSet<IRId>() with get
    /// The names whose annotation is a plain number, by binder id: they take a value without a dimension.
    member val PlainNames : System.Collections.Generic.HashSet<IRId> = System.Collections.Generic.HashSet<IRId>() with get
    /// The names whose annotation is a tuple with a plain number in it, by binder id (TypeCheckInferUnits.plainParamsMeet).
    member val PlainMembers : System.Collections.Generic.HashSet<IRId> = System.Collections.Generic.HashSet<IRId>() with get
    /// The functions whose return type is a plain number, and those whose return type has a type letter, with that type as
    /// SpelledTypes has it. By the key of WrittenResultUnits.
    member val PlainResults : System.Collections.Generic.HashSet<IRId> = System.Collections.Generic.HashSet<IRId>() with get
    member val SpelledResults : System.Collections.Generic.Dictionary<IRId, IRType> = System.Collections.Generic.Dictionary<IRId, IRType>() with get
    /// The written type of each name whose annotation has a type LETTER, by binder id, with a plain number for every letter
    /// that spells no unit: what the program wrote of the unit, whatever the letter is bound to.
    member val SpelledTypes : System.Collections.Generic.Dictionary<IRId, IRType> = System.Collections.Generic.Dictionary<IRId, IRType>() with get
    /// The value each name of a `let (p, q) = ..` in a body was taken from, by the name's binder id: noted as the unit walk
    /// passes the statement (TypeCheckInferUnits.nameStatement), for scaleOfParam.
    member val TakenApart : System.Collections.Generic.Dictionary<IRId, TypedExpr> = System.Collections.Generic.Dictionary<IRId, TypedExpr>() with get
    /// The functions whose return type is written with a unit, by binder id; a lambda or a nested function by its first
    /// parameter's.
    member val WrittenResultUnits : System.Collections.Generic.HashSet<IRId> = System.Collections.Generic.HashSet<IRId>() with get
    /// The sources of the declarations whose unit instances (TypeCheckSupport.unitInstanceOf) no other table keeps: every
    /// parameter's number is known (`function f(x) -> Float64<meter> = x + h`), and the unit of one is not written. As
    /// ArrowDeclSources, which has the rest and is asked first.
    member val UnitDeclSources : System.Collections.Generic.Dictionary<IRId, FunctionDecl * TypeEnv * Map<int, IRType> * IRId> = System.Collections.Generic.Dictionary<IRId, FunctionDecl * TypeEnv * Map<int, IRType> * IRId>() with get
    /// The units of the arguments of a call that has to become the call of a unit instance (TypeCheckSupport.
    /// unitInstanceOf), found by the walk of the kernel it stands in, by the call's HEAD node: the arguments' own types
    /// were written before the kernel met its cells. None: two walks found different ones. By reference.
    member val UnitCallUnits : System.Collections.Generic.Dictionary<TypedExpr, UnitTree list option> = System.Collections.Generic.Dictionary<TypedExpr, UnitTree list option>(HashIdentity.Reference) with get
    /// While a call that passes functions is read for the scales they are applied at (TypeCheckInfer.atPassedScales): each
    /// function that meets two scales of one unit there, and the units of its arguments. None: such a meeting is refused.
    member val PassedScales : ResizeArray<struct (TypedExpr * UnitTree list)> option = None with get, set
    /// While a module is judged for scales nobody wrote (TypeCheckUnitSettle): where a value of such a scale meets a bare
    /// number, or goes into a place that writes no unit (named), each with the two units. The walk reads every part of an expression then, conditions too. None: a walk
    /// that asks for the scale of one value only.
    member val BareMeetings : ResizeArray<struct (Span * UnitSig * UnitSig * string option)> option = None with get, set
    /// The functions that judgment has read already, by binder id and the units of the arguments.
    member val JudgedScales : System.Collections.Generic.Dictionary<struct (IRId * UnitTree list), (struct (Span * UnitSig * UnitSig)) option> = System.Collections.Generic.Dictionary<struct (IRId * UnitTree list), (struct (Span * UnitSig * UnitSig)) option>() with get
    /// Set when the calls at another scale have become calls of their unit instances (TypeCheckSupport.unitInstanceOf, the
    /// module-end pass): from then on a call that still demands one scale of two is refused.
    member val UnitCallsSettled : bool = false with get, set
    /// The dimensionless-only intrinsics of the generic body being checked whose
    /// argument mixes a parameter with a written unit (`log(x / scale)`, G540):
    /// the unit seen so far and the refusal it would be. The parameter's unit
    /// belongs to each call, so the body's scheme states a demand instead
    /// (UnitScheme.Demands); one the scheme did not state is refused at the
    /// declaration (TypeCheckInferDecl). Trimmed with each declaration.
    member val DeferredUnitErrors : ResizeArray<UnitSig * TypeError> = ResizeArray<UnitSig * TypeError>() with get
    /// Named functions' `where comm(...)` groups (by param index): funcName ->
    /// int list list. Populated by checkFunctionDecl; must survive
    /// eta-expansion (etaExpandFunctionKernel) onto the loop-kernel wrapper, or
    /// `object_for(f)` on a `where comm` function silently produces DENSE output. Shared by reference.
    member val FuncCommGroups : System.Collections.Generic.Dictionary<IRId, int list list> = System.Collections.Generic.Dictionary<IRId, int list list>() with get
    /// Named functions' `where anticomm(...)` groups (by param index):
    /// funcName -> int list list. Signed twin of FuncCommGroups, same seam: if
    /// not re-attached to the synthesized kernel, `object_for(f) <@> (A, A)`
    /// silently falls back to dense. Shared by reference.
    member val FuncAntisymGroups : System.Collections.Generic.Dictionary<IRId, int list list> = System.Collections.Generic.Dictionary<IRId, int list list>() with get
    /// Stage-3 deduction, early tier: per-function parameter NAMES plus
    /// ADJACENT-pair swap parities (n params -> n-1 entries), from
    /// checkFunctionDecl for fixed-arity functions. buildApplyInfo consults it
    /// so an eta-expanded `object_for(f)` gets f's deduced symmetry and real
    /// param names, without reanalyzing. Shared by reference.
    member val FuncDeducedPairs : System.Collections.Generic.Dictionary<IRId, string list * Blade.Deduce.Parity list> = System.Collections.Generic.Dictionary<IRId, string list * Blade.Deduce.Parity list>() with get
    /// Stage-3 interprocedural sign-linearity: per-function, per-param sign
    /// parities in decl order (checkFunctionDecl, fixed-arity only). SOdd
    /// means `f(.., -x, ..) = -f(..)`; the call rule uses it to propagate
    /// PNeg on e.g. `mymean(x - y)`, where callee-and-args-invariant alone
    /// gives only PBottom. Keyed by BINDER ID (`FuncId`), not name (a
    /// shadowing local can't borrow the law); DECL ORDER resolution (self/forward -> SUnknown) needs no fixpoint. Shared by reference.
    member val FuncSignParities : System.Collections.Generic.Dictionary<IRId, Blade.Deduce.SignParity list> = System.Collections.Generic.Dictionary<IRId, Blade.Deduce.SignParity list>() with get
    /// Binder IDs of every NAMED function declaration (`function f`, static or
    /// not, including the static pre-pass registration and any imported
    /// module's functions -- the set is shared by reference across the whole
    /// program, like Warnings).
    ///
    /// The one consumer is `buildCaptures`: a named function lowers to an
    /// IRCallable emitted at C++ GLOBAL scope, so a lambda body that calls one
    /// never needs it on the capture list -- the body already emits the
    /// callable's own (possibly monomorphized) name. Left on the list it
    /// becomes a dead parameter that the call site still forwards by SOURCE
    /// name, which is not a C++ declaration whenever the callee was
    /// monomorphized: `'scale' was not declared in this scope`.
    ///
    /// Keyed by BINDER ID, not name, so a local that SHADOWS a function name
    /// still captures (its VarId is a different binder).
    member val DeclaredFuncIds : System.Collections.Generic.HashSet<IRId> = System.Collections.Generic.HashSet<IRId>() with get
    /// Function BINDER ID -> the half-open range [lo, hi) of inference-variable
    /// ids its declaration minted (signature and body), bracketed with
    /// `Subst.NextId` by checkFunctionDecl; `hi` is Int32.MaxValue while the
    /// body is still being checked. The call judgment INSTANTIATES exactly the
    /// open variables of the callee's type that fall in this range -- the
    /// declaration's own, the ones HM would quantify -- and never a variable
    /// the function shares with its environment. Keyed by id like
    /// DeclaredFuncIds. Shared by reference.
    member val FuncSigVarRange : System.Collections.Generic.Dictionary<IRId, int * int> = System.Collections.Generic.Dictionary<IRId, int * int>() with get
    /// Function BINDER ID -> the conservative effect summary of its typed
    /// body (Blade.Effects.EffectSummary; TypeCheckSupport.effectsOfBody).
    /// Populated by checkFunctionDecl after the body is checked, so a body
    /// sees summaries for every function declared before it (declaration
    /// order; mutual recursion is rejected, BL2001) and its own recursive
    /// calls are assumed pure while its summary is being computed. Read by
    /// inferRecArray's freeze-recognition callee test. Keyed by id like
    /// DeclaredFuncIds: a shadowing local never borrows a summary. Shared
    /// by reference.
    member val FuncEffects : System.Collections.Generic.Dictionary<IRId, Blade.Effects.EffectSummary> = System.Collections.Generic.Dictionary<IRId, Blade.Effects.EffectSummary>() with get
    /// Function BINDER ID -> the bindings declared OUTSIDE the function that
    /// its body writes, directly or through a callee (name, binder id):
    /// a module-level or captured `let mut` assigned whole or through an
    /// element/field. Populated beside FuncEffects (declaration order), by
    /// TypeCheckSupport.outerWritesOfBody. Read by the parallel-body check
    /// (parallelCalleeWriteError): a serial function may keep that write
    /// channel, but a call to it from an `omp`/`cuda` body runs it in every
    /// cell at once (#17). Writes to the function's own locals and through its
    /// `mut` parameters are not listed (a call's arguments are checked at the
    /// call). Shared by reference.
    member val FuncOuterWrites : System.Collections.Generic.Dictionary<IRId, (string * IRId) list> = System.Collections.Generic.Dictionary<IRId, (string * IRId) list>() with get
    /// Function BINDER ID -> (parameter ids, typed body) of a PURE (Effects
    /// repeatable), NON-RECURSIVE, fixed-arity user function or module-level
    /// let-bound lambda: the bodies the comm/anticomm witness may evaluate
    /// through when a kernel calls one (D12, Deduce.checkSwapLaw).
    /// Shared by reference.
    member val FuncWitnessBodies : System.Collections.Generic.Dictionary<IRId, IRId list * TypedExpr> = System.Collections.Generic.Dictionary<IRId, IRId list * TypedExpr>() with get
    /// The same, whatever the body's effects are: read for the ROW a function
    /// returns (TypeCheckSupport.rowInlineFn). Shared by reference.
    member val FuncRowBodies : System.Collections.Generic.Dictionary<IRId, IRId list * TypedExpr> = System.Collections.Generic.Dictionary<IRId, IRId list * TypedExpr>() with get
    /// Every name the program assigns anywhere (Unfold.assignedNamesOf, filled
    /// by checkProgram): a binding of such a name holds no body in
    /// FuncWitnessBodies / FuncPackBodies -- a prover would read the body it
    /// had first, not the one a call reaches (G448). Shared by reference.
    member val AssignedNames : System.Collections.Generic.HashSet<string> = System.Collections.Generic.HashSet<string>() with get
    /// The functions (or tuples and arrays of functions) each such name was assigned
    /// so far, after the one it was bound to: the units of a call through it
    /// (TypeCheckInferUnits.functionValues). By binder id. Shared by reference.
    member val AssignedFunctions : System.Collections.Generic.Dictionary<IRId, ResizeArray<FunctionValue>> = System.Collections.Generic.Dictionary<IRId, ResizeArray<FunctionValue>>() with get
    /// The reynolds ADVICE held back for an ANTISYMMETRIC clause-free
    /// `reynolds(g, Antisymmetric)` over a repeated array (design-finding
    /// note 9): wrapped kernel body span -> (message, warning span) list.
    /// Emitted by checkProgram after every module is checked, unless a stage,
    /// another map or a choice reads a map of that kernel
    /// (ReynoldsStagedKernels): with the clause every map of the kernel is
    /// packed and such a reader must be sign-odd (BL4015) or packed alike, so
    /// the pin could make the program invalid.
    /// Shared by reference.
    member val ReynoldsAntiAdvice : System.Collections.Generic.Dictionary<Span, (string * Span) list> = System.Collections.Generic.Dictionary<Span, (string * Span) list>() with get
    /// Body spans of the reynolds-wrapped kernels with such a reader (TypeCheckInferApply.noteStagedReynolds).
    member val ReynoldsStagedKernels : System.Collections.Generic.HashSet<Span> = System.Collections.Generic.HashSet<Span>() with get
    /// A declaration's error that must not cost the program the declaration
    /// itself: the declaration registers (so its uses resolve and do not
    /// cascade into "unknown name" errors), and its error is held here and
    /// reported by the driver against that declaration (TypeCheck's decl loop
    /// drains it after every checkDecl). G537: an empty static struct, BL3040.
    /// Shared by reference.
    member val HeldDeclErrors : ResizeArray<TypeError> = ResizeArray<TypeError>() with get
    /// The names of declarations that failed, by the binder id a use carries (TypeCheck's recovery binds each to an open
    /// type). What a use of one IS nobody knows, so a judgment that counts what it delivers -- a zip delivers one cell a
    /// member -- has nothing to say. Shared by reference.
    member val FailedNames : System.Collections.Generic.HashSet<IRId> = System.Collections.Generic.HashSet<IRId>() with get
    /// The static functions with no one run-time type (gap G1055), whose result's
    /// type grows with each call of themselves, by the binder id a use of one
    /// carries: its name and its declaration's place. A run-time use of one is
    /// refused (TypeCheck.settleUnfoldingOnly).
    member val UnfoldingOnly : System.Collections.Generic.Dictionary<IRId, string * Span> = System.Collections.Generic.Dictionary<IRId, string * Span>() with get
    /// `static function` DECLARATION -> the folded statics of the module that
    /// declares it (its `Functions` holds this one), filled when that module is
    /// checked. An importer's `StaticFunctions` holds the same declaration
    /// object, so TypeLower.staticEnvOf finds the module a call must read (G617).
    /// By reference: two modules may declare equal texts. Shared by reference.
    member val StaticHomes : System.Collections.Generic.Dictionary<FunctionDecl, StaticEval.StaticEnv> = System.Collections.Generic.Dictionary<FunctionDecl, StaticEval.StaticEnv>(HashIdentity.Reference) with get
    /// INDEX ALIAS identity -> the environment its body was written in. A
    /// dependent or product alias (and an alias of an alias) is lowered from its
    /// BODY at each use, so the names the body reads -- its module's statics,
    /// static functions and index types -- are looked up there, never among
    /// what the use's scope calls by them (TypeLower.aliasHome). Shared by
    /// reference.
    member val IndexAliasHomes : System.Collections.Generic.Dictionary<string, TypeEnv> = System.Collections.Generic.Dictionary<string, TypeEnv>() with get
    /// The lengths array a `RaggedIdx<lens>` of a non-main module names, by its
    /// qualified name -> its row lengths, None when only the run knows them
    /// (TypeLower.raggedLensExtent). Shared by reference.
    member val ModuleLenses : System.Collections.Generic.Dictionary<string, int64 list option> = System.Collections.Generic.Dictionary<string, int64 list option>() with get
    /// Function BINDER ID -> (name, pack parameter id, pack parameter name,
    /// every parameter id, typed body) of a PURE function with ONE `Poly`
    /// pack parameter: the pack bodies the claim witness unrolls when a pack
    /// function calls another with its pack (`comoment(a) = mean(comoment_prod(a))`).
    member val FuncPackBodies : System.Collections.Generic.Dictionary<IRId, string * IRId * string * IRId list * TypedExpr> = System.Collections.Generic.Dictionary<IRId, string * IRId * string * IRId list * TypedExpr>() with get
    /// Function BINDER ID -> the GENERIC CASTS its body performs: casts whose
    /// operand is one of the declaration's own signature variables
    /// (`Float64(reduce(row, (+)))` over `row: T^1`), as (operand var id, cast
    /// head, target, operand spelled floor/ceil). Their legality depends on the
    /// instance, so it is judged per call against the call judgment's
    /// instantiation (TypeCheckSupport.genericObligationClash) and again after IR
    /// monomorphization (IRValidate). Keyed by id like FuncSigVarRange.
    /// Shared by reference.
    member val FuncGenericObligations : System.Collections.Generic.Dictionary<IRId, GenericObligation list> = System.Collections.Generic.Dictionary<IRId, GenericObligation list>() with get
    /// Function BINDER ID -> its ARROW PARAMETERS' applications
    /// (ArrowObligation), judged and typed per call. Keyed by id like
    /// FuncSigVarRange. Shared by reference.
    member val FuncArrowObligations : System.Collections.Generic.Dictionary<IRId, ArrowObligation list> = System.Collections.Generic.Dictionary<IRId, ArrowObligation list>() with get
    /// Function BINDER ID -> the positions of its ARRAY parameters whose
    /// UNNAMED axes (a `T^k` or `Float64^k` caret's, an anonymous `Idx<n>`)
    /// the body subscripts at a computed position -- directly, or by handing
    /// the parameter to such a position of another declaration. Inside the
    /// generic body that read is into an anonymous axis, which no guard
    /// covers (formalism 3.10); a call passing an array with a NAMED axis
    /// there is the call of an ARRAY INSTANCE (ArrowVariant) instead,
    /// checked with the parameter typed as that array, so the read is a
    /// subscript into the named axis: proven, or guarded (BL8006). Keyed by
    /// id like FuncSigVarRange. Shared by reference.
    member val FuncAxisSubscriptParams : System.Collections.Generic.Dictionary<IRId, Set<int>> = System.Collections.Generic.Dictionary<IRId, Set<int>>() with get
    /// Function BINDER ID -> the positions of its array parameters on whose
    /// UNNAMED axes the body reads a cell by any subscript, a literal or a
    /// computed one, directly or through what the body makes of the parameter (a
    /// row, a view, a map over it). Where a call gives such an axis the labels of an
    /// integer EnumIdx the subscript is a label (formalism 3.10), so the call is
    /// that of the array instance, whose body reads it as one.
    member val FuncAxisLabelParams : System.Collections.Generic.Dictionary<IRId, Set<int>> = System.Collections.Generic.Dictionary<IRId, Set<int>>() with get
    /// The parameters of a declaration whose value its
    /// body hands, whole or inside a tuple, to a width-only `Tuple<N>` parameter
    /// -- `function g(a) = f(a)`, `g(a, b) = f((a, b))` over `f(r: Tuple<2>)`,
    /// or to such a parameter of another -- G545. The tuple's components decide
    /// the inner call's instance, so a call of this one with a settled argument
    /// there is the call of its instance at that argument in turn. The body's
    /// own `Tuple<N>` parameters are read off the declaration.
    /// Keyed by id like FuncSigVarRange. Shared by reference.
    member val FuncTupleInstanceParams : System.Collections.Generic.Dictionary<IRId, Set<int>> = System.Collections.Generic.Dictionary<IRId, Set<int>>() with get
    /// Function BINDER ID -> the parameters declared at a SYMBOLIC rank
    /// (`x: T^k`) whose rank the body's routing decided (a `reduce` over an
    /// unshaped operand synthesizes rank 1). A call handing such a parameter
    /// an array of ANOTHER rank is the call of an ARRAY INSTANCE (ArrowVariant)
    /// checked with the parameter typed as that array, so the body routes by
    /// the argument's concrete rank. Shared by reference.
    member val FuncRankGenericParams : System.Collections.Generic.Dictionary<IRId, Map<int, int>> = System.Collections.Generic.Dictionary<IRId, Map<int, int>>() with get
    /// Function BINDER ID -> its parameters whose RANK the finished generic
    /// body does not follow (G1119), each with the rank at which it does (0: a
    /// scalar only). A map's kernel types `a * y` as its cell `a`, where a
    /// captured `y: U` -- or `y: T^1` -- that is an array makes the cell an
    /// array. A call handing such a parameter an array of another rank is the
    /// call of an ARRAY INSTANCE (ArrowVariant) at its arrays. Written by
    /// TypeCheckSupport.noteMixedRankParams. Shared by reference.
    member val FuncMixedRankParams : System.Collections.Generic.Dictionary<IRId, Map<int, int>> = System.Collections.Generic.Dictionary<IRId, Map<int, int>>() with get
    /// Function BINDER ID -> the pairs of its bare parameters an operator or a generic
    /// call of the body joins outside a lambda (`a * y`, `m(a, y)`), whose result is
    /// typed as one of them: a call handing the two values of different ranks is the
    /// call of the instance at the values whole, as with FuncMixedRankParams (G1144).
    member val FuncMixedRankPairs : System.Collections.Generic.Dictionary<IRId, (int * int) list> = System.Collections.Generic.Dictionary<IRId, (int * int) list>() with get
    /// CERTIFIED half of the typed equivariance lattice (FuncRepSpec below is
    /// the speculative half): per-function rep signatures for functions
    /// carrying an `__ml_equiv` conjunct (a source `where ml.equiv(G)` pin, or
    /// an elaborator stamp -- read uniformly). Recorded at checkFunctionDecl
    /// from ZONKED types; keyed by BINDER ID (shadowing reason, as
    /// FuncSignParities). DeduceRep trusts this as an AXIOM -- pins aren't validated at typecheck. Shared by reference.
    member val FuncRepSigs : System.Collections.Generic.Dictionary<IRId, Blade.DeduceRep.RepSigT> = System.Collections.Generic.Dictionary<IRId, Blade.DeduceRep.RepSigT>() with get
    /// SPECULATIVE half: summaries DEDUCED this pass, their dependency
    /// closures, and decl order, per candidate group. Analysis only -- never
    /// exported; only source-written pins license checking. Single-pass,
    /// no fixpoint: a forward/self call resolves to nothing (declines silently, correctly). Shared by reference.
    member val FuncRepSpec : Blade.DeduceRep.RepSpecTable = Blade.DeduceRep.RepSpecTable() with get
    /// Stage-3 late tier: PACK symmetry for arity-polymorphic (Poly) kernels
    /// -- funcName -> (packParamName, parity). PInv means invariant under
    /// every permutation at every arity, established by the AC-fold template
    /// (Deduce.deducePackFold) or compositionally (Deduce.packParityOf,
    /// resolving callees via this table in decl order). Packs never claim
    /// PNeg (no signed exchange law) -- fuels suggestions only, never errors. Shared by reference.
    member val PackDeducedComm : System.Collections.Generic.Dictionary<IRId, string * Blade.Deduce.Parity> = System.Collections.Generic.Dictionary<IRId, string * Blade.Deduce.Parity>() with get
    /// Named functions' `where` parallel strategies (`omp`/`cuda`/`mpi`) with
    /// param NAMES: funcName -> (paramNames, strategies). Consulted so the
    /// clause survives onto a synthesized loop-kernel wrapper -- without it,
    /// `object_for(f)` on a `where omp(...)` function silently emitted a
    /// SERIAL nest (`Parallel = []` reached lowering). Names matter because
    /// `extractParallelism` resolves `omp(a: n)` by NAME, but wrapper params are renamed (`__k<uid>_<i>`); surfacing remaps by position. Shared by reference.
    member val FuncParallel : System.Collections.Generic.Dictionary<IRId, string list * ParallelStrategy list> = System.Collections.Generic.Dictionary<IRId, string list * ParallelStrategy list>() with get
    /// A function declaration's parameter NAMES, by binder id: read only by a
    /// diagnostic that names a member of a tuple parameter (`p[1]`,
    /// TypeCheckSupport.calleeParamNames). Shared by reference.
    member val FuncParamNames : System.Collections.Generic.Dictionary<IRId, string list> = System.Collections.Generic.Dictionary<IRId, string list>() with get
    /// Named 2-param functions whose BODY is a bare builtin commutative +
    /// associative op over the two params (`a + b`, `a * b`, `a && b`,
    /// `a || b`, either order): funcName -> true. Populated by
    /// checkFunctionDecl; consulted only by the fold-kernel omp licence check
    /// (`reduce(xs, f)` where `f` carries `where omp`) -- a side channel since
    /// BODY lives nowhere else in TypeEnv. Codegen re-derives the same predicate from IRCallable (CodeGen.foldKernelBuiltinOp); the two must agree.
    member val FuncFoldBuiltin : System.Collections.Generic.Dictionary<IRId, bool> = System.Collections.Generic.Dictionary<IRId, bool>() with get
    /// WIDTH SCHEMA side channel (docs/plan-tuples-vs-arg-packs.md 6c, Design
    /// C): parameters DECLARED `Tuple<N>`, keyed by the parameter's binder
    /// VarId -> N. A parameter list is a width schema over the pack's flat leaf
    /// sequence -- unannotated = 1, `Tuple<k>` = k -- and the matcher must read
    /// the WRITTEN annotation, never the inferred type (ruling 1: tuple-ness is
    /// always written). The lowered type `IRTTuple [v1..vk]` cannot be trusted
    /// for this: an unannotated param unifies INTO a tuple as soon as the pack
    /// binds it, so reading widths off the resolved type would make pack widths
    /// inference-dependent -- the exact cliff 5.1 rules out. Populated at
    /// inferLambda / checkFunctionDecl from `TyTupleWidth`; read by
    /// buildApplyInfo's schema matcher and by the direct-call arg pairing.
    /// Shared by reference.
    member val DeclaredTupleWidths : System.Collections.Generic.Dictionary<IRId, int> = System.Collections.Generic.Dictionary<IRId, int>() with get
    /// The component variables of a DECLARATION's width-only `Tuple<N>`
    /// parameter (design-finding note 7: `Tuple<N>` is a partial type, N
    /// components of whatever type the value has, decided per use). They are
    /// generic, and every call that hands the parameter a tuple is the call
    /// of the declaration's INSTANCE at that tuple's type (arrowArrayArgs,
    /// checkArrowVariant), so a component read of one -- `r[0][1]` -- is
    /// typed in the instance, where the component is known; the generic
    /// declaration's read of it is not refused (collectGenericProjectionErrors).
    /// Written by checkFunctionDeclWith. Shared by reference.
    member val TupleWidthSlotVars : System.Collections.Generic.HashSet<int> = System.Collections.Generic.HashSet<int>() with get
    /// What the names of a struct's `where` clause and field bounds mean at its
    /// declaration, by the struct's identity: a check made in another scope reads
    /// these (TypeCheckInfer.structConstraintChecks). Shared by reference.
    /// With a `let static`'s value, which types it beside other operands.
    member val StructClauseNames : System.Collections.Generic.Dictionary<string, Map<string, VarInfo * StaticEval.StaticValue option * StaticEval.StaticValue option>> = System.Collections.Generic.Dictionary<string, Map<string, VarInfo * StaticEval.StaticValue option * StaticEval.StaticValue option>>() with get
    // ---- C. Array instances and sharing instances of declarations. ----
    /// Function BINDER ID (of a declaration with ArrowObligations, or with
    /// FuncAxisSubscriptParams) -> what its
    /// array instances are checked from: the SOURCE declaration, the
    /// environment it was checked in (its own name bound), the parameter types
    /// already fixed (an array instance's own instances keep its arrays), and
    /// the ORIGIN binder (the original declaration). Shared by reference.
    member val ArrowDeclSources : System.Collections.Generic.Dictionary<IRId, FunctionDecl * TypeEnv * Map<int, IRType> * IRId> = System.Collections.Generic.Dictionary<IRId, FunctionDecl * TypeEnv * Map<int, IRType> * IRId>() with get
    /// ...and of a declaration that is in none of those cases but has a parameter of open length
    /// (`Float64^1`), or is a `static function` with such a one: its only instances are at
    /// filtered arrays (TypeCheckSupport.wholeArrayInstanceOf; decision G1053). Shared by reference.
    member val OpenLengthSources : System.Collections.Generic.Dictionary<IRId, FunctionDecl * TypeEnv * Map<int, IRType> * IRId> = System.Collections.Generic.Dictionary<IRId, FunctionDecl * TypeEnv * Map<int, IRType> * IRId>() with get
    /// The EnumIdx types a static mask makes (TypeLower.keptEnumOf), by identity -> the EnumIdx
    /// whose values the mask chose among (decision G1008). Shared by reference.
    member val KeptEnums : System.Collections.Generic.Dictionary<string, string> = System.Collections.Generic.Dictionary<string, string>() with get
    /// The binders in ArrowDeclSources that are NESTED functions (a block's
    /// `function`, a named block lambda): the source is the lambda, and an
    /// instance is the lambda checked again at the use (TypeCheckInferDecl.
    /// checkNestedVariant). One that calls itself has no source: it is in
    /// RecursiveNestedFunctions. Shared by reference.
    member val NestedInstanceSources : System.Collections.Generic.HashSet<IRId> = System.Collections.Generic.HashSet<IRId>() with get
    member val RecursiveNestedFunctions : System.Collections.Generic.HashSet<IRId> = System.Collections.Generic.HashSet<IRId>() with get
    /// The array instances made so far (ArrowVariant), keyed by origin and the
    /// parameter types fixed. Registered before the instance's body is checked,
    /// so its recursive calls reach it. Shared by reference.
    member val ArrowVariants : System.Collections.Generic.Dictionary<string, ArrowVariant> = System.Collections.Generic.Dictionary<string, ArrowVariant>() with get
    /// The checked array-instance declarations not yet placed in a module, with
    /// their origin binder (TypeCheck.checkModule places each after its
    /// origin). Shared by reference.
    member val ArrowVariantDecls : ResizeArray<IRId * TypedDecl> = ResizeArray<IRId * TypedDecl>() with get
    /// IDENTITY-SENSITIVE declarations (docs/plans/plan-identity-transpose-compute.md
    /// 2.2; formalism 8.3 "Sharing-partition instances"), by binder id: one
    /// whose body holds a comm / anticomm application, a `gram`, or a
    /// `reynolds` kernel application over two or more of its array
    /// parameters -- directly, or by handing them to such positions of a
    /// resolved identity-sensitive callee. Value: the SOURCE declaration, the
    /// environment it was checked in (its own name bound), the RELEVANT
    /// parameter positions (ascending), and -- when the declaration may not be
    /// specialized -- the first fail-closed condition (a declared array return
    /// type, recursion, `static` / `mpi` / `cuda`, a synthesized declaration,
    /// array instances, a `mut` or reassigned relevant parameter). A call
    /// whose arguments SHARE an identity at two relevant positions is the call
    /// of a SHARING INSTANCE (TypeCheckInfer.checkSharingVariant) unless that
    /// condition is set. Recorded by TypeCheckSupport.noteSharingRelevance
    /// for generic declarations only (never for an instance). Shared by
    /// reference.
    member val SharingDeclSources : System.Collections.Generic.Dictionary<IRId, FunctionDecl * TypeEnv * int list * string option> = System.Collections.Generic.Dictionary<IRId, FunctionDecl * TypeEnv * int list * string option>() with get
    /// The sharing instances made so far, keyed by origin binder and the
    /// normalized partition of the relevant positions. Registered before the
    /// instance's body is checked. The checked declarations go to
    /// ArrowVariantDecls, placed after their origin like array instances.
    /// Shared by reference.
    member val SharingVariants : System.Collections.Generic.Dictionary<string, ArrowVariant> = System.Collections.Generic.Dictionary<string, ArrowVariant>() with get
    /// PROGRAM-WIDE, keyed by binder id (each sharing instance's parameters
    /// are binders of their own): for a SHARING INSTANCE, the binder id of
    /// each relevant parameter -> its identity, `AIDAlias (AIDParameter (instance, class), name)` -- the
    /// parameters of one partition class share it, so the identity groups of
    /// formalism 8.3 see the one array the call passed. Read by
    /// TypeCheckSupport.loopOperandIdentity. Shared by reference.
    member val SharingParamIdentities : System.Collections.Generic.Dictionary<IRId, ArrayIdentity> = System.Collections.Generic.Dictionary<IRId, ArrayIdentity>() with get
    // ---- D. Open-variable obligations, settled when their variables are decided and before zonk. ----
    /// THE NUMBERS-ONLY RULE's DEFERRED DEMANDS (R10): an arithmetic operand (or a
    /// negation's, a math intrinsic's) whose type was a plain open variable when the
    /// operator was typed -- a lambda's unannotated parameter -- by variable id:
    /// the operator (and whether a String instance would be concatenation). A call
    /// that hands that parameter an enclosing generic declaration's own variable
    /// moves the demand onto it (GONumericOperand), judged at each of its calls.
    member val OpenNumericDemands : System.Collections.Generic.Dictionary<int, string * bool> = System.Collections.Generic.Dictionary<int, string * bool>() with get
    /// Unannotated kernel parameters whose type says another unit than the cells the
    /// map hands them, with the cells' unit, which the unit walks read in its place:
    /// one the body pinned to a bare number while it was open (`lambda(x) -> fma(x,
    /// 1.0, h)`, G769), and one that shares its variable with a parameter over cells
    /// with a unit (`lambda(x, y) -> f(x, y)` over meters and bare numbers, G945).
    member val PinnedParamUnits : System.Collections.Generic.Dictionary<IRId, UnitSig option> = System.Collections.Generic.Dictionary<IRId, UnitSig option>() with get
    /// Cells still open when a kernel's parameter met them whose variable a cell WITH a unit fixed (`td(x, y)`, one type
    /// for both, over meters and over the rows of an outer kernel): the open cell keeps its own type, whose unit is the
    /// outer map's to give, and its number must become the recorded one (judged when no parameter is open, G949).
    member val OpenCellElems : ResizeArray<int * ElemType * Blade.Ast.Span * (unit -> TypeError option)> = ResizeArray<int * ElemType * Blade.Ast.Span * (unit -> TypeError option)>() with get
    /// Open parameters of a one-value callee (an alias, a section, a lambda
    /// applied where written) a NUMERIC argument met without binding them
    /// (R10): a later Bool / String / struct argument is refused there instead
    /// of binding the parameter and changing what the earlier call computed.
    member val NumericMetOpenParams : System.Collections.Generic.Dictionary<int, Blade.Ast.Span> = System.Collections.Generic.Dictionary<int, Blade.Ast.Span>() with get
    /// An OPEN argument that met a one-value callee's OPEN parameter (R10): the
    /// (parameter, argument, argument span) link, settled once the argument is
    /// decided (TypeCheckSupport.settleOpenArgLinks). A NON-number binds the
    /// parameter (or is refused there); a number leaves the parameter exactly
    /// as it was -- the link is dropped, so no numeric value changes.
    member val OpenArgLinks : ResizeArray<int * int * Blade.Ast.Span> = ResizeArray<int * int * Blade.Ast.Span>() with get
    /// G275 (2): the parameter variables of LET-BOUND lambda values (a lambda
    /// that is the whole value of a `let`), whose open parameters a later
    /// call or kernel use decides. A literal operand beside one of them takes
    /// its width as the operator's RESULT (TypeCheckInfer.inferBinOpCore).
    /// `PendingLetLambda` is set by the let seam just before its value is
    /// inferred and consumed by the lambda judgment that types it.
    member val LetLambdaParamVars : System.Collections.Generic.HashSet<int> = System.Collections.Generic.HashSet<int>() with get
    member val PendingLetLambda : bool ref = ref false with get
    /// The open parameters of a lambda that is ONE VALUE and stands in a declaration
    /// (`function f(x) = { let mut g = lambda(y) -> y + y; g(x) }`), each with the
    /// signatures around it: a call may decide one as such a declaration's own type
    /// variable, which every instance of the declaration then knows (judgeOpenParams).
    member val OneValueParamScopes : System.Collections.Generic.Dictionary<int, IRType list list> = System.Collections.Generic.Dictionary<int, IRType list list>() with get
    /// The letters of such a lambda (one value, in a declaration or not) that it writes bare beside another spelling
    /// (`lambda(a: T^1, k: T)`): the bare variable and the letter's cell, which are of one element type.
    member val OneValueLetters : ResizeArray<struct (int * int)> = ResizeArray<struct (int * int)>() with get
    /// Two open parameters of one lambda that met in elementwise arithmetic: they
    /// have one RANK (never one element type or unit). Settled when a lambda's
    /// body is typed (TypeCheckSupport.settleLambdaRankLinks): once a fold makes
    /// one of them an array, the other is an array over the same axes.
    member val LambdaRankLinks : ResizeArray<struct (int * int)> = ResizeArray<struct (int * int)>() with get
    /// G275: the fresh variables of a generic declaration's VALUE use
    /// (TypeCheckSupport.instantiateGenericValueUse): they belong to that one
    /// use, so a FIXED numeric argument of a call through it decides them
    /// (`(lambda(f, x) -> f(x))(idg, Int64(7))` is idg at Int64), instead of
    /// a Float64 default the argument would be converted into.
    member val GenericUseCopyVars : System.Collections.Generic.HashSet<int> = System.Collections.Generic.HashSet<int>() with get
    /// The value uses of generic declarations, in the order they were typed
    /// (GenericValueUse): settled as the types they meet become known
    /// (TypeCheckSupport.settleGenericValueUses), judged at the end of the
    /// declaration they stand in and of the program. Shared by reference.
    member val GenericValueUses : ResizeArray<GenericValueUse> = ResizeArray<GenericValueUse>() with get
    /// ARROW APPLICATIONS (ArrowApplication) whose head is still open, in the
    /// order they were typed. Discharged when the head meets what is passed
    /// to it (a call's argument), at the end of the declaration whose body
    /// typed them, and -- whatever is left -- before zonk. Shared by reference.
    member val PendingArrowApps : ResizeArray<ArrowApplication> = ResizeArray<ArrowApplication>() with get
    /// Typed CALLS to be REPLACED before zonk (keyed by the node, by
    /// reference): a call that handed an arrow parameter a value open when it
    /// was judged, and an array since, by the call of the declaration's array
    /// instance (TypeCheckSupport.retargetArrowCalls). Consumed by Zonk
    /// (SubscriptGuardCtx.Retargets), so the replacement is what the guards
    /// see. Shared by reference.
    member val ArrowRetargets : System.Collections.Generic.Dictionary<TypedExpr, TypedExpr> = System.Collections.Generic.Dictionary<TypedExpr, TypedExpr>(HashIdentity.Reference) with get
    /// ARGUMENTS still OPEN when their call was judged against a CONCRETE
    /// parameter (by reference): a lambda's parameter passed on
    /// (`lambda(x) -> g(x)` with `g(i: Int64)`), which the judgment cannot
    /// bind -- the kernel's row decides it, and may bring `Nat<I>` or a
    /// Float64. Their calls are judged again once the arguments are known
    /// (TypeCheckSupport.retargetArrowCalls). Shared by reference.
    member val OpenCallArgs : System.Collections.Generic.HashSet<TypedExpr> = System.Collections.Generic.HashSet<TypedExpr>(HashIdentity.Reference) with get
    /// ARGUMENTS of still open RANK handed to a bare parameter beside an array (`lambda(z) -> mul(ys, z)`), in the order
    /// their calls were judged: the name of the variable handed (empty for any other argument), its type variable, and
    /// the array's rank and the type of its cells. The call was typed at a cell; a body that asks for a row of the same
    /// parameter is read again with that rank known (TypeCheckInfer.inferLambdaFullHinted, checkFunctionDecl; G1147). One
    /// that nothing decides, in a lambda no use reaches, is a cell (TypeCheckSupport.settleOpenRanks). Shared by reference.
    member val OpenRankArgs : ResizeArray<struct (string * int * int * IRType)> = ResizeArray<struct (string * int * int * IRType)>() with get
    /// ARROW APPLICATIONS whose head turned out an ARRAY, keyed by their HEAD
    /// node (by reference -- each written application has its own; the
    /// application node itself may be rebuilt around it after typing): the
    /// subscript dischargeArrowApp typed, which Zonk puts in the
    /// application's place (SubscriptGuardCtx.Subscripts). Shared by reference.
    member val ArrowSubscripts : System.Collections.Generic.Dictionary<TypedExpr, TypedExpr> = System.Collections.Generic.Dictionary<TypedExpr, TypedExpr>(HashIdentity.Reference) with get
    // ---- E. Binding and array-identity facts. ----
    /// PROGRAM-WIDE, keyed by binder id (a block's binders are unique in the
    /// program, so entries of different blocks never meet): a block `let`'s
    /// bound value BY BINDER ID (R10): an alias chain is followed
    /// by the ids its TExprVar nodes record, so a later binding that shadows a
    /// name does not hide (or replace) what an alias denotes.
    member val BinderValues : System.Collections.Generic.Dictionary<IRId, TypedExpr> = System.Collections.Generic.Dictionary<IRId, TypedExpr>() with get
    /// An unannotated, non-static `let NAME = <integer literal-only>` that took
    /// the DEFAULT width Int32, by binder id: (the binding's keyword, the value's
    /// spelling). Read only by the mixing rule's message (note 6): a named
    /// Int32 that meets an Int64 is told which `let` fixed its width.
    member val IntDefaultLets : System.Collections.Generic.Dictionary<IRId, string * string> = System.Collections.Generic.Dictionary<IRId, string * string>() with get
    /// DECLARED SCALARS (design-finding note 5, the owner's ruling of
    /// 2026-12-19): a callable whose signature WRITES `T^0` on a type variable
    /// declares that variable rank 0. Keyed by the declaration's binder id (a
    /// `function`) or by its first parameter's id (a lambda, defaultsKeyOfVar):
    /// (parameter annotations, return annotation, the names written `^0` at any
    /// structural depth: a tuple component, a pack element, an arrow's parts). A
    /// signature fact, judged at each call and at the declaration's return --
    /// never a pin in the substitution, where the body's arithmetic merges
    /// variables of different rank.
    member val FuncDeclaredScalars : System.Collections.Generic.Dictionary<IRId, TypeExpr option list * TypeExpr option * Set<string>> = System.Collections.Generic.Dictionary<IRId, TypeExpr option list * TypeExpr option * Set<string>>() with get
    /// Dist value provenance: varId -> source set (underlying array names for
    /// module-level dists, `func.param` tokens for Dist params). Consumed by
    /// Dist +/- dispatch and where-clause discharge. Shared by reference, like Warnings.
    member val Provenance : System.Collections.Generic.Dictionary<IRId, Set<string>> = System.Collections.Generic.Dictionary<IRId, Set<string>>() with get
    /// G265 (d): a `compound(dense, mask)` index record's Id -> its MASK
    /// PROVENANCE token (the mask binding's VarId when the mask is a named
    /// value, a fresh token for an inline mask). A compound's index is its
    /// mask's present cells, so two compounds co-iterate only over ONE mask
    /// binding (index provenance, as `Nat<LatIdx>` vs `Nat<LonIdx>`: the lead
    /// ruling of round 4 wave 10). The record is copied verbatim by aliases and
    /// by maps that keep the index, so its Id names the compound everywhere.
    /// Shared by reference.
    member val CompoundMaskTokens : System.Collections.Generic.Dictionary<IRId, IRId> = System.Collections.Generic.Dictionary<IRId, IRId>() with get
    /// The binder ids of the MODULE-LEVEL variable lets (checkDecl), the only
    /// binders the stored-alias never-written proof judges: a mask alias is
    /// resolved to its root for CompoundMaskTokens only between two of these
    /// (a block-local alias may be reassigned unseen -- wave-end review F3).
    /// Shared by reference.
    member val ModuleLetBinders : System.Collections.Generic.HashSet<IRId> = System.Collections.Generic.HashSet<IRId>() with get
    /// TOP-LEVEL PURE DEFERRED ALIAS CLASSES (formalism 10.2, 8.3;
    /// docs/plans/plan-identity-transpose-compute.md 2.1): binder id of every
    /// MEMBER -- the root, a module-level `let g = <map>` whose evaluation is
    /// repeatable (Effects: no write, output, external read or unknown
    /// callee), and each module-level `let g2 = g` (chains included) -- to
    /// (root name, root binder id, module qualifier). Read by
    /// TypeCheckInfer.loopOperandIdentity, which gives a member operand its
    /// root's identity so identity groups see ONE array. Populated by
    /// checkDecl only (never in a block or a callable body: those aliases are
    /// forcing copies). Shared by reference.
    member val DeferredAliasRoots : System.Collections.Generic.Dictionary<IRId, string * IRId * string option> = System.Collections.Generic.Dictionary<IRId, string * IRId * string option>() with get
    /// TOP-LEVEL STORED ALIAS CLASSES (plan-identity-transpose-compute 2.1,
    /// the second step): binder id of every member -- a ROOT, a module-level
    /// `let A = <stored>` (an array literal, a `|> compute`, a call of a
    /// function this module declares) of a plain or compact array type, and
    /// each module-level `let B = A` (chains included) whose names nothing in
    /// the program can write (StoredAliasNeverWritten) -- to (root name, root
    /// binder id, module qualifier). Read with DeferredAliasRoots by
    /// TypeCheckSupport.loopOperandIdentity / aliasRootOf. Populated by
    /// checkDecl only. Shared by reference.
    member val StoredAliasRoots : System.Collections.Generic.Dictionary<IRId, string * IRId * string option> = System.Collections.Generic.Dictionary<IRId, string * IRId * string option>() with get
    /// THE MODULE'S NEVER-WRITTEN PROOF for stored aliases, installed per
    /// module by TypeCheck.checkModule BEFORE its first declaration is checked
    /// (identity is decided at typecheck, the writes may come later in the
    /// source): (root name, the root's value is a call, member names) ->
    /// Ok evidence | Error first failed condition. The default refuses
    /// (fail closed). Shared by reference (one cell for the program).
    member val StoredAliasNeverWritten : (string -> bool -> string list -> Result<string, string>) ref = ref (fun _ _ _ -> Error "the module's never-written proof was not installed (fail closed)") with get
    /// THE STABILITY VERDICT of a stored class member as the ROOT of a
    /// structural view (TypeCheckSupport.structuralRootStability), by binder
    /// id: the module's never-written proof is a closure over every
    /// declaration, so each root is judged once. Shared by reference.
    member val StructuralRootStability : System.Collections.Generic.Dictionary<IRId, Result<string, string>> = System.Collections.Generic.Dictionary<IRId, Result<string, string>>() with get
    /// NAMED STRUCTURAL VIEWS (TypeCheckSupport.recordStructuralViewMember):
    /// binder id of a module-level plain `let C = <chain over a stable root>`
    /// that nothing in the program writes -> (root name, root binder id,
    /// module qualifier, the chain's operations over the ROOT, innermost
    /// first). A plain alias of a certified view inherits the same entry
    /// after its own write check. Chains compose over the root. Populated by
    /// checkDecl only. Shared by reference.
    member val StructuralViewBinders : System.Collections.Generic.Dictionary<IRId, string * IRId * string option * Blade.StructuralTransform.TnfOp list> = System.Collections.Generic.Dictionary<IRId, string * IRId * string option * Blade.StructuralTransform.TnfOp list>() with get
    member val StructuralIdentities = ResizeArray<Blade.StructuralReplay.Pending>() with get
    member this.RestoreIdentities() =
        let n = this.StructuralIdentities.Count
        fun () -> this.StructuralIdentities.RemoveRange(n, this.StructuralIdentities.Count - n)
    /// THE NAME OF A VIEW: (root binder id, summary) -> the FIRST named view
    /// with that summary (name, binder id). A chain operand whose summary has
    /// a name takes that binder's identity, so `C` keeps the identity it
    /// always had and every equal view joins it. Shared by reference.
    member val StructuralViewNames : System.Collections.Generic.Dictionary<struct (IRId * string), string * IRId> = System.Collections.Generic.Dictionary<struct (IRId * string), string * IRId>() with get
    /// The OUTER slot ids of `group_by(_, segments(A))` results, by the
    /// alias they came from: how `ungroup(G)` finds the axis to restore
    /// when G's outer slot carries one of these ids (inferGroupBy mints the
    /// slot fresh, so the id is the only handle that survives).
    member val SegmentedOuters : System.Collections.Generic.Dictionary<IRId, string> = System.Collections.Generic.Dictionary<IRId, string>() with get
    /// The grouping a `group_by` result's OUTER slot came from (its bare
    /// group_keys name), by that slot's id: what Zonk's group-read guard
    /// (G1) reads the group count, each group's length and the key type off.
    member val GroupOuters : System.Collections.Generic.Dictionary<IRId, TypedExpr> = System.Collections.Generic.Dictionary<IRId, TypedExpr>() with get
    /// G90 (group-rowmap v1): the OUTER slot of a length-preserving per-group
    /// row map over a group_by result, by its id -> the operand's outer slot id
    /// (deduceOutputType refreshes ids, so this is the handle `ungroup` and the
    /// read guards follow; SegmentedOuters / GroupOuters are copied alongside).
    member val GroupRowMapOuters : System.Collections.Generic.Dictionary<IRId, IRId> = System.Collections.Generic.Dictionary<IRId, IRId>() with get
    /// The `Chunked` aliases named by a value binding's ANNOTATION, per slot
    /// (None for a slot that is not a Chunked alias), by binding name: what
    /// `segments(a)` over a VALUE reads. An array whose slots are all
    /// `Chunked` already says its tiling; the aliases need not be repeated.
    member val SlotAliases : System.Collections.Generic.Dictionary<string, string option list> = System.Collections.Generic.Dictionary<string, string option list>() with get
    /// REDUCTION-JOIN leg lists (docs/plan-reduction-joins.md, Form 2): the
    /// SURFACE elements of an array literal bound to a name,
    /// `let ps = [prodsum(a, b), reduce(c, (+))]`. `reduce(ps, (<&!>))` reads
    /// them back and joins the legs into one traversal; the elements never
    /// escape as values, so the surface list is what the join needs and the
    /// TYPED literal (four independent scalars) is not.
    ///
    /// Name-keyed (FuncDefaults used to share this weakness; it is id-keyed now), with the
    /// justification: it is a SURFACE side channel, and the join re-validates
    /// what it finds against the resolved binding (an array literal of the
    /// same width) before using it. Shared by reference.
    member val JoinLegLists : System.Collections.Generic.Dictionary<string, Expr list> = System.Collections.Generic.Dictionary<string, Expr list>() with get
    /// The BODIES (by reference) of lambdas that a nested `function` declaration
    /// desugared to (parseNestedFunction), registered by inferBlock just before
    /// the binding is inferred. inferLambdaFull reads it to give their
    /// UNANNOTATED parameters the meaning a top-level declaration's have: an
    /// anonymous generic `x: T` (formalism 4.3), not an inference variable the
    /// first call pins. A plain block `let f = lambda` is not registered (D5).
    member val NestedFunctionBodies : System.Collections.Generic.HashSet<Expr> = System.Collections.Generic.HashSet<Expr>(HashIdentity.Reference) with get
    /// The checker's answers to the type-level reads of a static expression, over an
    /// environment (TypeCheckInfer.staticTypeReader; set by checkModule before any
    /// declaration is checked, read by TypeLower.staticEnvOf).
    member val StaticTypeReads : (TypeEnv -> StaticEval.StaticTypeReader) option = None with get, set
    /// The ARRAY VARIANT of a block's generic function (gap G800). Its body is
    /// typed as a lambda's, whose `!z`, `z > 1.0` and `z + 1.0` over an open
    /// parameter are ONE value; a call that hands it an array is a call of the
    /// variant, whose body is typed as a top-level declaration's (each instance's
    /// shape). `NestedVariantMakers`: by the function's binder, what types the
    /// variant (None: it does not check). `NestedArrayVariants`: the ones made,
    /// bound by inferBlockCore right after the function. `DeclarationBodies`: the
    /// body (by reference) about to be typed so.
    member val NestedVariantMakers : System.Collections.Generic.Dictionary<IRId, unit -> TypedBinding option> = System.Collections.Generic.Dictionary<IRId, unit -> TypedBinding option>() with get
    member val NestedArrayVariants : System.Collections.Generic.Dictionary<IRId, TypedBinding> = System.Collections.Generic.Dictionary<IRId, TypedBinding>() with get
    member val DeclarationBodies : System.Collections.Generic.HashSet<Expr> = System.Collections.Generic.HashSet<Expr>(HashIdentity.Reference) with get
    /// A `let rec`'s STEP ORDINAL (`n` in `| prefix :: n -> ..`) runs over the
    /// recursion's leading axis, so it is that axis's index value `Nat<I>` when
    /// the axis is a NAMED index type -- exactly the iteration index a
    /// `method_for(range<I>)` kernel receives (formalism 7.5). The desugar (and
    /// the AD pipeline's own, GradExpand) ascribes the loop's lower bound with
    /// the axis -- `(0 : Step)..5` -- and inferForIn binds the loop variable at
    /// that index type and records its id in `RecStepVars`, whose arithmetic
    /// (`n - 1`, `(n + 1) % 5`) is a POSITION that keeps the tag, as a kernel
    /// parameter's does (inferBinOp). Untagged, `f(n)` into the axis warned
    /// BL4003 on correct code.
    member val RecStepVars : System.Collections.Generic.Dictionary<IRId, string> = System.Collections.Generic.Dictionary<IRId, string>() with get
    // ---- F. Program outputs. ----
    /// Non-fatal diagnostics accumulated during type-checking. A mutable
    /// ResizeArray so `{ env with ... }` updates share one collector across
    /// scopes. Surfaced only via `typeCheck`'s Ok return; skipped on the error path.
    member val Warnings : ResizeArray<string> = ResizeArray<string>() with get
    /// The C++ GLOBAL type names every provider load of the program synthesizes
    /// (its dims/vars structs, CSV column enum, store-axis aliases): (name,
    /// kind, binding, module, load span). They are not module-qualified, so the
    /// program check refuses two origins of one name (TypeCheck
    /// providerTypeClashErrors). Shared by reference across modules.
    member val ProviderEmittedTypes : ResizeArray<string * string * string * string * Span> = ResizeArray<string * string * string * string * Span>() with get

let emptyEnv () = {
    Variables = Map.empty
    ParamFunctions = Map.empty
    UnitWalks = []
    FollowedNames = []
    TupleUnits = Map.empty
    ConvertsNothing = false
    DropsPlain = false
    TypeDefs = Map.empty
    Segmentations = Map.empty
    VariantTags = Map.empty
    OuterScope = Map.empty
    InLambdaBody = false
    LambdaParamVars = []
    InCallableBody = false
    InParallelBody = false
    CastsKeepShape = false
    MutArrayParams = Set.empty
    Interfaces = Map.empty
    ImplMethods = Map.empty
    Units = Map.empty
    UnitTarget = None
    Context = []
    ModuleExports = Map.empty
    ModuleQualifier = None
    LocalTypeNames = Map.empty
    LocalCtorNames = Map.empty
    ImportedTypeNames = Map.empty
    ImportedCtorNames = Map.empty
    AmbiguousTypes = Map.empty
    AmbiguousCtors = Map.empty
    StaticFunctions = Map.empty
    ForwardStatics = Map.empty
    StaticValues = Map.empty
    TypeStatics = Map.empty
    StaticQuantities = Map.empty
    SurfaceAliases = Map.empty
    StaticStructs = Set.empty
    StructStatics = Map.empty
    MutualGroups = Map.empty
    MutualMembers = Map.empty
    ProgramModules = []
    CurrentGenericObligations = None
    DenseAscription = false
    RandContextWidth = None
    CurrentSignature = []
    EnclosingSignatures = []
    InNestedDeclaration = false
    Shared = SharedTables()
}

/// Structured twin of `SharedTables.Warnings`: every warning as a coded, spanned
/// `Diagnostic`. One of an AsyncLocal side-channel family (also
/// TypeCheck.PinSuggestions / IdePartial / ML.Equiv.CertSuggestions) that
/// surfaces a fact without widening `typeCheck`'s Ok-only `string list`
/// return (Repl.fs and three test files consume it by shape); this channel
/// drains on both the Ok and error arms, unlike that return type. Lives here
/// (not TypeCheck) because its writer `emitWarning` is TypeEnv-owned and
/// TypeEnv (compile index 156) cannot reference TypeCheck (158); re-exported as `TypeCheck.WarningLog`.
module WarningLog =
    let private slot = new System.Threading.AsyncLocal<Blade.Diagnostics.Diagnostic list | null>()
    let reset () = slot.Value <- []
    let add (d: Blade.Diagnostics.Diagnostic) = slot.Value <- d :: (match slot.Value with null -> [] | v -> v)
    let get () : Blade.Diagnostics.Diagnostic list =
        match slot.Value with
        | null -> []
        | v -> List.rev v

/// What the checker DEDUCED vs. what the source ANNOTATED -- an editor
/// otherwise can't tell a rank the user WROTE from one the checker PROVED
/// (both render as the same type). Recording only, at deduction sites;
/// drained by `ide check --json` on both arms into a top-level `deduced[]`
/// array. Hosted in TypeEnv because Zonk (compile index 157) also closes
/// deduced ranks and cannot reference TypeCheck (158). IDE-only:
/// ppType/abstractRenderer has no provenance hook into the REPL renderer.
type DeducedFact =
    /// A parameter whose array RANK came from the body-only rank lower bound
    /// rather than an annotation. `index` is the parameter position.
    | DeducedRank of owner: string * param: string * index: int * rank: int
    /// An ADJACENT-PAIR swap parity the deduction proved, with nothing declared
    /// for that pair. `isAnti` distinguishes antisymm from comm.
    | DeducedPairSym of owner: string * left: string * right: string * index: int * isAnti: bool
    /// The late tier: an arity-polymorphic pack proved invariant under every
    /// permutation at every arity.
    | DeducedPackComm of owner: string * pack: string

module DeducedFacts =
    let private slot = new System.Threading.AsyncLocal<(DeducedFact * Span) list | null>()
    let reset () = slot.Value <- []
    let add (f: DeducedFact) (span: Span) = slot.Value <- (f, span) :: (match slot.Value with null -> [] | v -> v)
    let get () : (DeducedFact * Span) list =
        match slot.Value with
        | null -> []
        | v -> List.rev v |> List.distinct

    /// THE ZONK STITCH: hook for the zonk rank auto-close in
    /// `Zonk.zonkType`'s `IRTInfer n` arm (where it builds a rank-k array
    /// from a lower bound instead of defaulting to Float64):
    ///
    ///     Blade.TypeEnv.DeducedFacts.recordZonkClosedRank n k
    ///
    /// Own function because `zonkType` has no owner/param name, index, or
    /// span -- only a type variable. Sentinel placeholders live here once:
    /// owner `"<zonk>"`, param renders as the variable itself, index -1.
    /// Safe because `deduced[]` consumers key on `kind`, not owner/name.
    let recordZonkClosedRank (varId: IRId) (rank: int) =
        add (DeducedRank ("<zonk>", $"?{varId}", -1, rank)) noSpan

/// The `<@>` applies that are the DIRECT operand of a `reduce` -- the fused
/// fold's leaves, seen through `<&!>` fusion trees and an anonymous
/// `|> compute` -- keyed by the source spans of their loop and kernel
/// operands. Their output is folded, never stored, so the BL4010
/// confirm-and-pin STORAGE suggestion ("output storage is DENSE today; pin
/// `where comm`") has nothing to say about them, and following it is a loss:
/// a partial fold over a compact symmetric computation stores it first and folds
/// its logical cells (decision L11). `inferReduce` scopes the
/// set around the whole reduce inference (`within`) -- the operand is inferred
/// more than once there -- and the BL4010 sites skip a span found here. Spans are unique source positions, so an apply OUTSIDE the
/// operand (a materialized `let D = ... |> compute` elsewhere, or a kernel body
/// nested inside the operand) is never matched; `noSpan` is never recorded.
module FoldOperandApplies =
    let private slot = new System.Threading.AsyncLocal<Set<Span> | null>()
    let private current () : Set<Span> =
        match slot.Value with
        | null -> Set.empty
        | v -> v
    let contains (s: Span) : bool = s <> noSpan && (current ()).Contains s
    /// Run `f` with `spans` added to the set, restoring the previous set after.
    let within (spans: Span list) (f: unit -> 'a) : 'a =
        let saved = current ()
        slot.Value <- Set.union saved (spans |> List.filter (fun s -> s <> noSpan) |> Set.ofList)
        try f () finally slot.Value <- saved

/// Append a non-fatal diagnostic to BOTH warning channels: the plain
/// string list (`typeCheck`'s Ok payload, kept exact for Repl.fs and the
/// provider tests) and the structured WarningLog (BLxxxx code + span,
/// survives the ERROR path). The collector is shared by reference across all
/// functional env updates, so call sites thread nothing through. Pass the
/// tightest span in scope; `noSpan` renders header-only.
let emitWarning (env: TypeEnv) (code: string) (span: Span) (msg: string) : unit =
    env.Shared.Warnings.Add(msg)
    WarningLog.add
        (Blade.Diagnostics.mkWarning code (Blade.Diagnostics.Codes.phaseOfCode code) span msg)

/// Push a context frame onto the environment
let pushContext (ctx: string) (env: TypeEnv) : TypeEnv =
    { env with Context = ctx :: env.Context }

/// Span of the statement currently being type-checked, per async flow (audit
/// sec 3.4; expression granularity is rewrite work). inferBlock stamps it per
/// StmtSpanned; locateError prefers it over the caller's declaration span, so
/// an error points at the failing STATEMENT (inferBlock stops at the first
/// error, so the last stamp is always the failing one). Reset at every
/// checkDecl/typeCheck/checkModule entry: AsyncLocal storage outlives one
/// compilation in a long-lived process (`blade ide check`), so a stale span would leak.
///
/// THE SPAN RIDES WITH THE ERROR (deep review #48, 2026-11-14). `locateError`
/// used to read the two cells below as "the LAST stamp": every expression
/// stamps its span on entry, so when an error is raised the last stamp lies on
/// the path to the failing expression -- as long as NOTHING STAMPS AFTER THE
/// RAISE. Anything checked between the raise and `locateError` moved the
/// report: a sibling inferred after the failing one (a tuple's later members,
/// the apply form's left operand, inferred second), a second attempt made
/// before the first refusal is returned, declaration-level checks that run on.
/// Each such place needed its own point fix. Now the innermost expression frame
/// an error leaves (inferExpr / checkExpr, `noteErrorSpan`) FREEZES the span
/// current there against the error OBJECT -- a weak table keyed by reference,
/// so no `TypeError` case carries a span and no match changes -- and
/// `locateError` reads that record first. What the record holds is exactly what
/// `locateError` would have read had it run at the raise, so the location of an
/// error whose report nothing disturbed is unchanged. Nothing replaces a record
/// but `relocateErrorSpan`, for the few checks that deliberately move an error
/// they received.
///
/// Two conditions keep a record honest. (1) Every raise is its own object:
/// `TypeError` has no case without fields (a field-less case is one shared
/// object; the five that existed carry `unit` now, and the harness's Error
/// Locations block fails if one is ever added -- a reflective guard here cost
/// 0.4 s of start-up on every compile). (2) A record is read only in the DECLARATION
/// CHECK that made it: `resetCurrentStmtSpan` opens a new epoch, so an error
/// object that outlives its check (a cached result, a long-lived editor
/// process) is located afresh.
/// (A scoped cell -- restore on exit, so a parent's error is the parent's --
/// was tried first and measured on the corpus: 327 of 1113 refusals moved, most
/// to a coarser place. The last child IS usually the offender.)
let private currentStmtSpanStorage = System.Threading.AsyncLocal<Span | null>()

/// Expression-level span, stamped by inferExpr on entry to every node.
/// Finer than the statement span; since inference short-circuits on first
/// error, the last stamp lies on the path to the failing expression. Cleared
/// on each new statement so a previous leaf can't win.
let private currentExprSpanStorage = System.Threading.AsyncLocal<Span | null>()

/// The declaration check in progress (see condition (2) above).
type private SpanEpoch() =
    [<DefaultValue>] val mutable n: int64
let private spanEpochCounter = SpanEpoch()
let private currentSpanEpoch = System.Threading.AsyncLocal<int64>()

let setCurrentExprSpan (s: Span) = currentExprSpanStorage.Value <- s

let currentExprSpan () : Span =
    match currentExprSpanStorage.Value with
    | null -> noSpan
    | v -> v

let setCurrentStmtSpan (s: Span) =
    currentStmtSpanStorage.Value <- s
    currentExprSpanStorage.Value <- noSpan
let resetCurrentStmtSpan () =
    currentStmtSpanStorage.Value <- noSpan
    currentExprSpanStorage.Value <- noSpan
    currentSpanEpoch.Value <- System.Threading.Interlocked.Increment(&spanEpochCounter.n)

let currentStmtSpan () : Span =
    match currentStmtSpanStorage.Value with
    | null -> noSpan
    | v -> v

/// The two cells as they stand, for a trial check that puts them back
/// (`restoreSpanCells`).
let saveSpanCells () : struct (Span * Span) =
    struct (currentStmtSpan (), currentExprSpan ())
let restoreSpanCells (struct (stmt, expr): struct (Span * Span)) =
    currentStmtSpanStorage.Value <- stmt
    currentExprSpanStorage.Value <- expr

/// Where an error was raised, and in which declaration check.
[<AllowNullLiteral>]
type private ErrorLoc(span: Span, epoch: int64) =
    member _.Span = span
    member _.Epoch = epoch

let private errorSpans = System.Runtime.CompilerServices.ConditionalWeakTable<TypeError, ErrorLoc>()

let private liveRecord (err: TypeError) : ErrorLoc =
    match errorSpans.TryGetValue err with
    | true, loc when loc.Epoch = currentSpanEpoch.Value -> loc
    | _ -> null

/// The span frozen for `err` when it was raised, if an expression frame of
/// this declaration check saw it.
let errorOwnSpan (err: TypeError) : Span option =
    match liveRecord err with
    | null -> None
    | loc -> Some loc.Span

/// An error is leaving an expression frame: freeze the span current here (the
/// expression stamp, else the statement's) against it, unless it has one.
let noteErrorSpan (err: TypeError) : unit =
    if isNull (liveRecord err) then
        let here =
            let e = currentExprSpan ()
            if e.StartLine > 0 then e else currentStmtSpan ()
        if here.StartLine > 0 then
            errorSpans.AddOrUpdate(err, ErrorLoc(here, currentSpanEpoch.Value))

/// Deliberately MOVE an error to `s` -- a check that received it and knows a
/// better place (the call an instance was made for, the argument a settled
/// obligation belongs to). Also stamps the cell, for an error with no record.
let relocateErrorSpan (err: TypeError) (s: Span) : unit =
    if s.StartLine > 0 then
        currentExprSpanStorage.Value <- s
        errorSpans.AddOrUpdate(err, ErrorLoc(s, currentSpanEpoch.Value))

/// Wrap a TypeError with span and context into a CompileError. Precision
/// order: the span frozen for the error when it was raised > the active
/// expression span > the active statement span > the caller's span.
let locateError (span: Span) (env: TypeEnv) (err: TypeError) : CompileError =
    let span =
        match liveRecord err with
        | null ->
            let exprSpan = currentExprSpan ()
            let stmtSpan = currentStmtSpan ()
            if exprSpan.StartLine > 0 then exprSpan
            elif stmtSpan.StartLine > 0 then stmtSpan
            else span
        | loc -> loc.Span
    { Error = err; Span = span; Context = env.Context; Code = None }

/// Stands in for a declaration name when a unit-expression error comes from a
/// TYPE ANNOTATION rather than a `Unit` declaration. The annotation consumers
/// in TypeCheck.fs pass this; formatTypeError words the message around it.
let unitAnnoContext = "<type annotation>"

/// The extra line a TYPE MISMATCH earns when its two sides RENDER IDENTICALLY.
///
/// `ppIndexType` spells a user-named record by its name but prints a PROVIDER
/// axis (a `__`-prefixed identity tag no program can write) from its extent,
/// so `expected Array<Float64 like Idx<5>>, got Array<Float64 like Idx<5>>` is
/// exactly what a user sees when two DIFFERENT provider axis identities meet --
/// two checkouts whose `lat` diverged, or two repos' `lat`. The message is then
/// not merely unhelpful, it reads as a compiler bug. This appends one line, so
/// every ERROR-CONTAINS pin on the sentence above it keeps matching.
///
/// Scoped to PROVIDER tags (`isProviderAxisTag`) for the same containment
/// reason: `__`-prefixed KIND sentinels also vanish from the render, and a note
/// reading "'__raggedidx' vs '__group_outer'" would be noise in categories that
/// have nothing to do with providers.
let private indexIdentityNote (exp: IRType) (act: IRType) : string =
    let recsOf (t: IRType) =
        match t with
        | ArrayElem at -> at.IndexTypes
        | _ -> []
    let a, b = recsOf exp, recsOf act
    if a.Length <> b.Length || a.IsEmpty then ""
    else
        List.zip a b
        |> List.tryPick (fun (x, y) ->
            match x.Tag, y.Tag with
            | Some tx, Some ty when tx <> ty && (isProviderAxisTag tx || isProviderAxisTag ty) ->
                let clause =
                    match providerSplitClause tx ty with
                    | Some c -> " " + c
                    | None -> ""
                Some $"\nnote: the index types differ by identity: '{(displayTagName tx)}' vs '{(displayTagName ty)}'{clause}"
            | _ -> None)
        |> Option.defaultValue ""

/// Format a TypeError as a human-readable string (raw: before
/// `humanizeTypeText`; see formatTypeError).
let private formatTypeErrorRaw (err: TypeError) : string =
    match err with
    | UnboundVariable name ->
        // The steer for imperative-loop refugees. `while`/`do` are not
        // keywords (deliberately: programs may bind them), so a Fortran/C
        // programmer's first `while cond { ... }` dies HERE as a bare
        // unbound-variable error -- the language's whole thesis, with no
        // pointer to it. Same rationale as the removed-`for` BL1003 steer,
        // fired at the one place we know the name is genuinely unbound, so
        // a real variable named `while` never trips it.
        match name with
        | "while" | "do" ->
            $"Unbound variable: {name}. Blade has no imperative loops -- iteration is declarative. A converge/accumulate loop is a recursive array (`let rec q: Array<T like Step> = match q with | zero -> zero | prefix :: n -> prefix :: <step>`), and iterate-until-converged is that array's inductive arm carrying a `while` guard over a BUDGET extent (`| prefix :: n while <cond> -> prefix :: <step>` -- frozen once the guard goes false, BL8010 if it never does). A fold is `reduce(...)`, and a parallel map is `method_for(range<...>) <@> lambda(...)` or plain array arithmetic. See formalism 7.5."
        | _ -> $"Unbound variable: {name}"
    | DuplicateDecl (kind, name, firstSite, None) ->
        let what, advice =
            match kind with
            | "value" ->
                "top-level value", "A top-level name is bound once per module: rename one of them (inside a block, `let` may shadow; at top level a second `let` would be two globals of one name, and assignment `x = ...` is the way to update a `let`)."
            | "type" -> "type", "A type name is declared once per module: rename one of them. (Two MODULES may each declare one -- a type's identity is its module's.)"
            | "unit" -> "unit", "A unit is declared once per module: rename one, or derive it (`Unit b = a`)."
            | "constructor" ->
                "variant constructor", "A constructor name belongs to one sum type per module: rename one of them. (Two MODULES may each declare one; an unqualified use both imports answer is refused, and `A.Red` names A's.)"
            | other -> other, "Rename one of the declarations."
        $"duplicate declaration of {what} '{name}': this module already declares it at {firstSite}. {advice}"
    | DuplicateDecl (kind, name, firstSite, Some firstModule) ->
        let what = if kind = "constructor" then "variant constructor" else kind
        $"duplicate declaration of {what} '{name}': module '{firstModule}' already declares a {what} of that name (at {firstSite}), and this name is not module-qualified (a `__`-prefixed synthetic name keeps its spelling in every module), so the two would be one. Rename one of them."
    | AmbiguousImport (kind, name, candidates) ->
        let what = if kind = "constructor" then "variant constructor" else kind
        let spelled = candidates |> List.map (fun c -> $"`{c}`") |> String.concat ", "
        let extra =
            if kind = "constructor" then
                " (a pattern over a value whose type names the constructor needs no qualifier)"
            else ""
        $"ambiguous {what} '{name}': the imported modules declare more than one -- {spelled}. Name the one you mean with its module{extra}, or declare '{name}' in this module, which shadows the imports."
    | DuplicateFunctionDecl (name, firstSite) ->
        $"duplicate declaration of function '{name}': this scope already declares it at {firstSite}. A function name may be declared only once per scope -- without this refusal the later declaration silently shadows the earlier one, and calls matching the first signature fail blaming the call site. Rename one of the declarations. (Dispatching one name across several signatures -- function clauses -- is a planned feature, not yet supported.)"
    | TypeMismatch (exp, act) ->
        // `ppIRType` spells a user-NAMED index slot by its name (IRPrint's
        // userIndexName), so two axes that differ only by name already read
        // apart; sides that still render alike differ by a provider identity,
        // which indexIdentityNote explains.
        let e, a = ppIRType exp, ppIRType act
        // Two modules' types of one source name (D11: `A.P` vs `B.P`) print
        // alike by source name: spell them qualified.
        let e, a =
            if e = a then
                let qe, qa = withQualifiedTypeNames (fun () -> ppIRType exp, ppIRType act)
                if qe <> qa then qe, qa else e, a
            else e, a
        let rendered = $"Type mismatch: expected {e}, got {a}"
        if e = a then rendered + indexIdentityNote exp act else rendered
    | ArityMismatch (exp, act) -> $"Arity mismatch: expected {exp} args, got {act}"
    | KernelPackArity msg -> msg
    | HaloWindowEscapes _ ->
        "a halo window is passed to a function whose body applies it, but a window is read (`w(o)`) only in the body of the halo kernel that binds it: it is neither an array nor a function, the only values an applied parameter takes. Read the neighbours in the kernel and pass the values (`lambda(w) -> f(A(w(-1)), A(w(1)))`), or write the kernel as a lambda over the window (`<@> lambda(w) -> A(w(1)) - A(w(-1))`)."
    | IndexOverApplied (arrTy, coords, supplied) ->
        let plural n = if n = 1 then "" else "s"
        $"too many subscripts: {arrTy} takes {coords} subscript{plural coords} (one per coordinate) but {supplied} were supplied, and its element is a single value that takes no arguments. Read an element with exactly {coords} subscript{plural coords}, or fewer for a lower-rank view."
    | ArgRankMismatch (pos, expRank, actRank, expTy, actTy) ->
        let describe rank ty =
            if rank = 0 then $"a scalar ({ty})"
            else $"a rank-{rank} array ({ty})"
        $"argument {pos}: rank mismatch: the parameter expects {(describe expRank expTy)} but the argument is {(describe actRank actTy)}. A call site neither broadcasts nor reduces rank -- pass a value of the declared rank, or change the parameter's declared type."
    | ArgTypeMismatch (pos, func, expTy, actTy) ->
        $"argument {pos} of {func}: type mismatch: the parameter is declared {expTy} but the argument is {actTy}. A call site performs no conversion between these -- pass a value of the declared type, or change the parameter's declared type."
    | CaretHeadSpelling msg -> msg
    | DenseCaretCompactArg (pos, func, expTy, actTy) ->
        $"argument {pos} of {func}: type mismatch: the parameter is declared {expTy} -- a caret is a DENSE array (plain axes) -- but the argument is {actTy}, whose storage is compact (symmetric, antisymmetric, Hermitian, orbit or masked). A call never densifies: declare the parameter with the argument's own type, `{actTy}`, or pass a dense array (`decompact`)."
    | InvalidArrayCapture name -> $"Lambda cannot capture array '{name}'"
    | InvalidApplication funcTy ->
        $"a value of type {ppIRType funcTy} is applied to arguments, but only functions and arrays take arguments. (A co-iteration kernel receives each operand's cell, already indexed, and then the loop indices: `for (A, B) in range<I, J> <@> lambda(a, b, i, j) -> a * b`.)"
    | PatternTypeMismatch (pat, ty) -> $"Pattern '{pat}' incompatible with type {ppIRType ty}"
    | UnknownConstructorPattern (_, message) -> message
    | ProviderNativeLoadFailure (provider, path, detail) ->
        $"provider '{provider}' cannot load its native library, so the store '{path}' cannot be read at compile time: {detail}. Every type this store binds is unresolvable until the library loads -- install the provider's runtime, or point its install-root variable at it (NETCDF_DIR for netcdf: the compiler and generated programs then use that install's own libraries)."
    | ProviderStoreUnresolvable (provider, path, detail) ->
        $"provider '{provider}' cannot resolve the store '{path}' at compile time: {detail}"
    // Promoted variants (Stage 5): text reproduced verbatim.
    | IndexTagMismatchNamed (expected, actual) ->
        // Source names (D11), qualified when two modules' tags coincide.
        let e, a = Blade.Types.TypeOrigins.sourceName expected, Blade.Types.TypeOrigins.sourceName actual
        let e, a = if e = a && expected <> actual then expected, actual else e, a
        $"Array index tag mismatch: slot expects '{e}' but argument has type '{a}'."
    | IndexTagMismatchAnon expected -> $"Array index tag mismatch: slot expects named tag '{expected}' but argument is an anonymous index value."
    | IndexCastForeignTag (target, source) ->
        $"cannot cast a '{source}' index value to the index type '{target}': index types are nominal, and `(e : {target})` converts INTEGERS into '{target}', not the values of another index type. If this '{source}' position really is meant as a '{target}' position, convert it to an integer first -- `(Int64(e) : {target})` is a checked conversion (BL8006 outside '{target}'); if the two spaces are the same space, give them one index type."
    | SubscriptNotIntegral actual -> $"an array subscript must be an integer or an index value, but this one is {actual}. Subscripts are positions: convert explicitly (`Int64(floor(x))`) if a computed number is meant as a position, or index with a value produced by iteration (`range<I>`)."
    | SubscriptOutOfRange (v, Some n, slot) -> $"the literal position {v} is out of range for {slot}, whose extent is {n} (valid positions are 0 .. {n - 1L}). A literal position is checked at compile time."
    | SubscriptOutOfRange (v, None, slot) -> $"the literal position {v} is out of range for {slot}: a position is never negative."
    | SubscriptTupleForm slot -> $"a tuple subscript into {slot}, which indexes FLAT: one integer position per subscript. A symmetric group over a compound S-space (`cov <@> (B, B)` over `Array<T like X, Y, Time>`) is `SymIdx<g, |X|*|Y|>`, read `calc(p, q)` with p = x * |Y| + y (row-major over the compound). Tuple subscripts are SparseIdx keys (formalism 3.2)."
    | CompoundTupleForm rank -> $"Compound arrays take FLAT positional subscripts like SymIdx: write B(c0, ..., c{rank - 1}), not the tuple form B((c0, ..., c{rank - 1})) -- and wildcards (`_`) are not accepted on a compound axis. Partial/wildcard reads (pinning some coordinates, gathering the matches) are a SparseIdx feature: build the valid tuples as a SparseIdx<keys> and index S((c0, _, ...)) there (formalism 3.5)."
    | CompoundUnderSupplied (rank, got) -> $"Compound index under-supplied: this array's compound axis has rank {rank} (mask is {rank}-dimensional), so it needs {rank} flat subscripts B(c0, ..., c{rank - 1}); got {got}. Partial reads are a SparseIdx feature (formalism 3.5)."
    | CompoundOverSupplied (rank, got) -> $"Compound index over-supplied: this array's compound axis has rank {rank} (mask is {rank}-dimensional) and consumes {rank} flat subscripts (plus one per trailing dim); got {got} total."
    | SparseBareWildcard rank -> $"A bare wildcard `_` cannot index a sparse axis: it pins no coordinate (the result would just be the array itself). Index with a full {rank}-tuple, pinning at least one coordinate."
    | SparseWildcardArity (rank, tupleLen) -> $"Wildcard sparse indexing must use a FULL-arity tuple: this sparse axis has rank {rank}, so write all {rank} coordinates with `_` marking each free axis (got a {tupleLen}-tuple). Short tuples (without wildcards) pin a leading prefix instead: S((c0, ..., cj))."
    | SparseAllFree rank -> $"Sparse index with all {rank} coordinates free (`_`) pins nothing -- the result is the array itself. Drop the index, or pin at least one coordinate."
    | SparseOverSupplied (rank, got) -> $"Sparse index over-supplied: this array's sparse axis has rank {rank} (keys are {rank}-tuples), so it takes at most a {rank}-tuple like S((c0, ..., c{rank - 1})); got a {got}-tuple."
    | SparseNeedsTuple rank -> $"Sparse index must be a single tuple: write S((c0, ..., cj)) with inner parentheses, not the flat form S(c0, ..., cj). A SparseIdx<keys> axis of rank {rank} is indexed as one joint tuple, full or partial (formalism 3.5)."
    // OrbIdx storage-refusal text, front-end half. Not routed through
    // IR.orbitStorageUnsupported: a TypeError carries strings, not IR
    // structures, so this renderer can't recover depth as a number -- the
    // ONLY difference between the two spellings ("depth >= 2" here, "depth d"
    // there); everything else is identical and corpus-pinned. KEEP THEM IN
    // STEP or a half-updated pair tells the user two different stories.
    | ConstrainedDomainRefused (name, why) ->
        $"range<{name}>: {why}"
    | OrbitStorageUnsupported (levels, where_) ->
        sprintf "%s: OrbIdx<%s, n> is a declarable index class of depth >= 2, and a DEDUCED one can now be \
allocated, written, printed, READ at an arbitrary tuple (the per-level canon fold, the accumulated \
character, the zero set), FULLY DECOMPACTED to its dense tensor, and round-tripped through a Zarr \
store (the spec_version 2 'orbit' head -- providers/ZarrTriangularSpec.md). What is still missing is every \
path that would put a wreath pool anywhere but under its own traversal nest: an OrbIdx ANNOTATION \
(a store is now a producer, but the annotation also admits classes nothing produces), reduce/prodsum \
over the pool, transpose, PARTIAL (per-level) decompaction, a WINDOWED or distributed store read, and \
provider I/O outside Zarr (CSV and NetCDF have no pool axis to carry the class on). So the \
compiler refuses here rather than compute an address it cannot compute. \
The depth-1 spellings work through the existing compact machinery instead: OrbIdx<[(r,+)], n> is \
exactly SymIdx<r, n>, OrbIdx<[(r,-)], n> is exactly AntisymIdx<r, n>, and OrbIdx<[], n> is exactly \
Idx<n>." where_ levels
    | SubscriptArity (arrayTy, flat, perDim, got) ->
        sprintf "%d subscript(s) into %s, which takes %d flat coordinate(s)%s. %s" got arrayTy flat
            (if perDim > flat then
                 sprintf " or %d per-dimension coordinates (each position of a product-framed \
SymIdx<k, <I1, ..., Id>> group is a whole d-tuple, read as A(x1, y1, x2, y2, ...))" perDim
             else "")
            (if got > perDim then "The extra subscripts index nothing: the element is not an array."
             else "A count between the two lands inside a group or leaves records after it free; a compact \
group is read whole, by one spelling or the other -- decompact(A, d) first to read a freed axis.")
    | ProductSubscriptNoStaticExtent (slot, factor) ->
        sprintf "a per-dimension subscript of %s folds each (x1, ..., xd) tuple to its row-major compound \
position, which needs every factor's STATIC extent; %s has none here. Read the group by flat compound \
position instead (p = x * extent(Y) + y)." slot factor
    | SymProductFactorNotDense factor ->
        sprintf "SymIdx<k, <...>>: every factor of a product frame must be a rank-1 dense index type \
(`Idx<n>`, a named alias of one, or an irreps space); %s is not. A compact, compound, sparse, ragged or \
dependent factor has no row-major position to fold to." factor
    | OrbitSubscriptArity (levels, axes, got) ->
        sprintf "OrbIdx<%s, n> acts on %d raw axes, so a subscript of it takes exactly %d flat \
coordinates (W(i0, ..., i%d)) -- the same flat spelling a rank-k SymIdx group takes; got %d. \
%sA wreath record is ONE index slot spanning all %d axes, not %d slots." levels axes axes (axes - 1) got
                (if got < axes then
                    "A PARTIAL subscript has no answer for a wreath class: its rows shrink per LEVEL, \
so no residual index type describes a fibre of the pool -- decompact(W, 0) first and slice the \
dense result. "
                 else "")
                axes axes
    | OrbitDecompactPartial (levels, dim) ->
        sprintf "decompact(W, %d): only FULL decompaction of an OrbIdx<%s, n> class is implemented -- \
write decompact(W, 0), which produces the complete dense tensor (one plain Idx<n> axis per raw axis, \
each cell the class's own read: the per-level canon fold, the accumulated character, and 0 on the \
zero set). For a wreath class the second argument is the number of LEVELS TO KEEP \
(docs/plan-orbidx-decompaction.md section 4.3), not a dimension to free, and the partial/peel lattice of \
that plan's section 3 is not built: peeling level d unties its r_d sub-blocks into a juxtaposition of \
depth-(d-1) classes, which needs a typed residual nothing produces yet." dim levels
    | OrbitFoldUnsupported (levels, op) ->
        sprintf "%s() over OrbIdx<%s, n> compact storage is not supported: folding the canonical POOL \
cells and folding the logical (mirrored) cells differ. The pool holds one cell per ORBIT, so a fold \
over it answers for an array of that many elements instead of the n^rank tensor it stands for -- and \
each cell would need its orbit multiplicity (a Burnside count), with a '-' level's character \
cancelling terms outright. decompact(W, 0) first for the logical fold: full decompaction of a wreath \
class IS implemented, and the dense result folds like any other array." op levels
    | RaggedIdxNeedsPrior func -> $"function '{func}': RaggedIdx requires at least one prior index in the array's index list -- the ragged extent is a per-row function of the OUTER iteration position (formalism 4.4). Add an outer index, e.g. Array<T like Idx<n>, RaggedIdx<lens>>."
    | TagWildcardNotParam where_ -> $"{where_}: the tag wildcard `_` is legal in PARAMETER position only. A parameter may decline to constrain its argument's index tag or unit, but this position has to PRODUCE one -- a wildcard here would erase the tag rather than relax it. Write the concrete index type (e.g. Nat<LatIdx>) or the bare base type."
    | IndexRankMismatch (where_, left, leftRank, right, rightRank) ->
        let components n = if n = 1 then "1 index component" else $"{n} index components"
        $"{where_}: {left} spans {components leftRank} but {right} spans {components rightRank}. A rank-k compact group (SymIdx<k, n> / AntisymIdx<k, n>) is ONE index slot covering k dimensions -- indexed A(i0, ..., i(k-1)), not A(j) -- so it is a different type from a flat axis holding the same cells (SymIdx<2, 3> packs 6 cells, exactly Idx<6>). An equal cell count does NOT make the two interchangeable. Convert with decompact (compact group -> dense axes); an annotation cannot reinterpret one form as the other."
    | DecompactDimRange (dim, totalDims) -> $"decompact: dimension {dim} is out of range for a rank-{totalDims} array (valid dims 0..{totalDims - 1})"
    | DecompactPlainAxis dim -> $"decompact: dimension {dim} is a plain (rank-1, non-symmetric) axis; there is nothing to decompact. decompact pulls a component out of a compact group (SymIdx/AntisymIdx/HermitianIdx)."
    | DecompactLastSlotOnly (slots, slot) -> $"decompact: only a compact group in the LAST index slot, optionally preceded by plain free Idx dimensions, is supported by codegen (the chained to-the-right peel shape). The array here has {slots} index slots with the compact group at slot {slot}."
    | TransposeAxisRange (axis, totalDims) -> $"transpose: axis {axis} is out of range for a rank-{totalDims} array (valid axes 0..{totalDims - 1})"
    | TransposeAxesEqual (axisA, axisB) -> $"transpose: the two axes must differ (got [{axisA}, {axisB}]); swapping an axis with itself is the identity"
    | TransposeWithinGroup rank -> $"transpose: swapping two dimensions within a single rectangular index group (rank {rank}) is not yet supported."
    | StackNeedsArrays (pos, got) -> $"stack: argument {pos} has type {got}, not an array. stack(A1, ..., An) adds a fresh LEADING axis over n arrays of the SAME shape; to build a rank-1 array from scalars write the array literal [a, b, c] instead."
    | StackShapeMismatch (pos, detail) -> $"stack: argument {pos} does not match argument 1 ({detail}). stack(A1, ..., An) requires every operand to have the same rank, extents, and element type -- the fresh leading axis selects among them."
    | JoinNeedsArrays (pos, got) -> $"join: argument {pos} has type {got}, not an array. join(A, B, d) concatenates arrays along dimension d."
    | JoinDimRange (dim, totalDims) -> $"join: dimension {dim} is out of range for a rank-{totalDims} array (valid dims 0..{totalDims - 1})"
    | JoinShapeMismatch (pos, detail) -> $"join: argument {pos} does not match argument 1 ({detail}). join(A, B, d) requires equal rank, equal element type, and equal extents on EVERY axis except the joined dimension d."
    | StackJoinCompactSlot (op, slot) -> $"{op}: index slot {slot} is a compact, ragged, or compound group. {op} materializes a dense rectangular result, so its operands must be dense (plain Idx) on every axis -- decompact the axis first."
    | SubsetForm message -> message
    | SubsetDimRange (dim, totalDims) -> $"subset: dimension {dim} is out of range for a rank-{totalDims} array (valid dims 0..{totalDims - 1}; `split` is two subsets)"
    | SubsetOutOfRange (lo, hi, dim, extent) ->
        let has = match extent with Some n -> $"dimension {dim} has the positions 0..{n}" | None -> "positions are counted from 0"
        $"subset: the range {lo}..{hi} is out of bounds: {has}, and a subset must satisfy 0 <= lo < hi <= the axis's length (`split(A, d, i)` is the subsets 0..i and i to the end)."
    | StackJoinVirtual (op, arg, reversed) ->
        if reversed then $"{op}: argument {arg} is a reversed range, which has no stored cells to copy. Write its values as an array: `method_for(range<I>) <@> lambda(i) -> n - 1 - Int64(i) |> compute` over an axis of n positions."
        else $"{op}: argument {arg} is a range over more than one axis, whose positions are tuples and which has no stored cells to copy. Write the values themselves as an array: `method_for(range<I, J>) <@> lambda(i, j) -> ... |> compute`."
    | ComposeMethLoops why ->
        $"`@>>` composes two applications of one method loop, `(L <@> f) @>> (L <@> g)`, which walk L once with f and then g at each cell; here {why}. To apply a function to each cell of any other computation, write `g <$> c`."
    | RangeKeptVirtual (where, range) ->
        $"{where} is {range}, which has no stored cells: its positions are read by a loop over it. A range over one plain axis is kept as an array, `lo..hi` or `range<I>`; otherwise write the values themselves, `method_for(range<I, J>) <@> lambda(i, j) -> ... |> compute`."
    | SubsetVirtual got -> $"subset: the array is a range ({got}), which has no stored cells to take. Write the smaller range itself: `subset(0..10, 0, 2..4)` is `2..4`."
    | RowMapCompactCell cell -> $"a map whose kernel returns a compact array (each cell {cell}) is not supported: a grouped compact output -- one packed pool per outer cell -- is not built in any lane. Return a DENSE cell instead -- end the callee with `decompact(h, 0)` (`let h = method_for(r, r) <@> ...; decompact(h, 0)`) -- or write the flat map over every axis (`method_for(range<G, P, P>) <@> lambda(g, a, b) -> prodsum(x(g, a), x(g, b))`), or fold or read each compact result inside the kernel instead of storing it per cell."
    // An empty context is `unify`'s own (Unify.unifyUnitContext): it cannot
    // know the seam, so it names none rather than guess one.
    | UnitMismatch ("", left, right) -> $"Unit mismatch: {left} vs {right}"
    | UnitMismatch (context, left, right) -> $"Unit mismatch in {context}: {left} vs {right}"
    | QuantityArgMismatch (where, quantity, got) ->
        $"{where}: the parameter's declared type carries the quantity '{quantity}', and a quantity-typed slot only accepts values ASSERTED to be that quantity -- this argument is {got}. Ascribe it at the call site (e.g. `x : {quantity}`); matching dimensions alone do not imply the quantity."
    | ExtentArgMismatch (pos, dim, expected, actual) ->
        $"argument {pos}: extent mismatch on index slot {dim} -- the parameter declares Idx<{expected}> but the argument has Idx<{actual}>. A LITERAL parameter extent is baked into the emitted loop bounds and result allocations (a symbolic extent like Idx<n> reads the argument's extent at runtime instead), so this reads past the argument's allocation rather than merely disagreeing. Make the extents match, or declare the parameter over a symbolic extent."
    | ExtentAscribeMismatch (site, dim, expected, actual) ->
        $"{site}: extent mismatch on index slot {dim} -- {expected} expected, {actual} found. A LITERAL extent is baked into the emitted copies, loop bounds and subscripts, so the value would be read at the wrong length (past its allocation, or short of it) rather than merely disagreeing. Make the extents match, or annotate over a symbolic extent."
    | ImportNameMissing (modul, name, exported) ->
        let known = if System.String.IsNullOrEmpty exported then "" else $" It exports: {exported}."
        $"module '{modul}' has no export named '{name}', so `from {modul} import {name}` binds nothing.{known}"
    | MutArgAliasesCalleeGlobal (func, mutPos, name) ->
        $"function '{func}': argument {mutPos} is passed to a `mut` parameter, but it is '{name}', a binding '{func}' also uses by name (directly or through a function it calls) -- the callee's writes through the parameter would be visible through its own reads of '{name}' mid-call. Pass a separate array (a copy), or pass '{name}' to the callee as a parameter instead of reading it by name."
    | MutArgAliased (func, mutPos, otherPos, name) ->
        $"function '{func}': argument {mutPos} is passed to a `mut` parameter, and argument {otherPos} is the same binding '{name}' -- the callee's writes through one would be visible through the other mid-call. Pass a separate array (a copy) to one of them."
    | ZipExtentMismatch (pos, expected, actual) ->
        $"elementwise co-iteration: operand {pos} has extent {actual} on the shared axis, but operand 1 has extent {expected}. A zip walks ONE index space, taken from the first operand, so the longer walk reads past the shorter operand's allocation -- silent out-of-bounds, not a broadcast (Blade does not broadcast mismatched extents). Bring the operands to a common extent, or index/slice the longer one first."
    | CoIterArgExtentMismatch (callee, posA, posB, extA, extB) ->
        $"arguments {posA} and {posB} of '{callee}': the body of '{callee}' CO-ITERATES these two parameters (an elementwise zip walks them as one index space), but argument {posA} has extent {extA} on the shared axis and argument {posB} has extent {extB}. The walk takes its bound from the first operand, so the longer one runs off the end of the shorter one's allocation -- silent out-of-bounds, not a broadcast (Blade does not broadcast mismatched extents). Because '{callee}' declares those parameters abstractly (`T^1`), the body has no extents to compare and this call is the first place the disagreement is visible. Pass arrays of equal extent, or slice the longer one to the shorter one's index space first."
    | CoIterBodyExtentMismatch (callee, pos, argExt, bodyExt) ->
        $"argument {pos} of '{callee}': the body of '{callee}' CO-ITERATES this parameter with an array of extent {bodyExt} (an elementwise zip walks them as one index space), but this argument has extent {argExt} on the shared axis. The walk takes its bound from the first operand, so whichever is longer runs off the end of the shorter one's allocation -- silent out-of-bounds, not a broadcast (Blade does not broadcast mismatched extents). The zip has one concrete side and one abstract (`T^1`) side, so the body could not compare them and this call is the first place both are known. Pass an array of extent {bodyExt}, or slice this one to that index space first."
    | CoIterKernelExtentMismatch (owner, posA, posB, extA, extB) ->
        let partner =
            match posB with
            | Some b -> $"kernel operand {b} has extent {extB}"
            | None -> $"the array the body co-iterates it with has extent {extB}"
        $"kernel operand {posA}: the body of {owner} CO-ITERATES its parameters (an elementwise zip walks them as one index space), and this application hands parameter {posA} a fiber of extent {extA} on the shared axis while {partner}. The walk takes its bound from the first operand, so the longer one runs off the end of the shorter one's allocation -- silent out-of-bounds, not a broadcast (Blade does not broadcast mismatched extents). The kernel's parameters are abstract, so its body had no extents to compare and this application is the first place both are known. Iterate operands of equal extent on that axis, or slice the longer one first."
    | CoIterIndexMismatch (what, owner, tagA, tagB, extent) ->
        $"co-iteration operands are over DIFFERENT index types: {what} are CO-ITERATED by the body of {owner} (an elementwise zip walks them as one index space), but the first is indexed by '{tagA}' and the second by '{tagB}'. A named index type carries provenance, so two of them do not interoperate merely by having the same extent ({extent}) -- that is what makes a subscript bounds-safe by construction. The body declares those parameters abstractly, so it had no names to compare and this is the first place both are known. Index one of them through the other's space, or drop the annotation on one operand if they really are the same axis (an UNNAMED index co-iterates with either)."
    | ProviderReadExtentMismatch (provider, dim, annotated, actual) ->
        $"provider read: the annotation declares extent {annotated} on index slot {dim}, but the read's own type has extent {actual}. A provider read is typed BY THE STORE -- the annotation cannot reshape it -- while codegen allocates the store's true shape and compiles every later subscript against the ANNOTATED one, so a disagreement here is an out-of-bounds read with no runtime symptom, not a naming quarrel. Correct the annotation to the {provider} store's shape, or drop it and let the read supply the type (slice or reshape the value afterwards if a different shape is what you want)."
    | HaloExtentMismatch (declared, dim, targetName, actual) ->
        $"halo extent mismatch: the halo declares an inner extent of {declared}, but '{targetName}' (read through the window at index slot {dim}) has extent {actual}. The window walk is bounded by the DECLARED extent, so an oversized halo reads past '{targetName}''s allocation and an undersized one silently emits fewer windows. Make the halo's inner index match the array it windows over."
    | HaloOffsetOutsideSet (offset, declared, targetName) ->
        let set = declared |> List.map string |> String.concat ", "
        $"halo offset outside the declared set: '{targetName}' is read at window offset {offset}, but the halo declares the offsets [{set}], whose reach is {min 0 (List.min declared)}..{max 0 (List.max declared)}. The interior is shrunk for that reach only, so this read lands past the array's allocation at the boundary. Add {offset} to the halo's offset list (which widens the reach), or read within it."
    | QuantityTerminal (quantity, declName) ->
        $"unit '{declName}': the quantity '{quantity}' cannot be used inside a unit expression. Quantities are TERMINAL -- the nominal layer is exactly one level deep -- so a quantity name can neither be composed (`Unit x = {quantity} * m`) nor re-derived from (`Unit q: {quantity}`). Compose from the structural units the quantity was declared over instead."
    | UnknownUnitName (name, declName, candidates) ->
        let where =
            if declName = unitAnnoContext then "unit annotation"
            else $"unit '{declName}'"
        sprintf "%s: '%s' is not a declared unit or a known scale constant. A unit expression composes names already in scope -- only a numeric LITERAL may appear without being declared -- so declare '%s' first (`Unit %s`), import the module that exports it, or fix the spelling.%s" where name name name
            (if List.isEmpty candidates then "" else $""" Did you mean: {(String.concat ", " candidates)}?""")
    | UnknownTypeName (name, why) ->
        (match why with
         | NoSuchType (isGeneric, candidates) ->
             let what = if isGeneric then "generic type" else "type"
             let near = if candidates.IsEmpty then "" else $""" Did you mean: {(String.concat ", " candidates)}?"""
             $"unknown type name `{name}`: this module neither declares nor imports a {what} of that name.{near}"
         | VariableOutsideSignature ->
             $"unknown type name `{name}`: a single capital is a type variable only in the signature of a function or a lambda and in the body under it, and no type of that name is declared"
         | TypeDeclaredLater line ->
             $"the type `{name}` is used above its declaration, which is at line {line}: a type is declared before it is used, so move the declaration up"
         | TypeContainsItself ->
             $"the type `{name}` contains itself: a value of it would hold another one without end")
    | DefaultParamOrder (func, requiredParam, defaultedParam) ->
        $"{func}: parameter '{requiredParam}' has no default but follows the defaulted parameter '{defaultedParam}'. Defaults are TRAILING: once a parameter has a default, every later parameter needs one too (otherwise an omitted-argument call is ambiguous). Reorder the parameters or give '{requiredParam}' a default."
    | DefaultParamScope (func, param, referenced) ->
        $"{func}: the default for parameter '{param}' references '{referenced}', which is itself a defaulted parameter. A default may reference the REQUIRED parameters only -- defaults evaluate left-to-right at call entry with just the required arguments bound, so another default's value is not available."
    | DefaultParamShadowed (func, param, name) ->
        $"{func}: the default for parameter '{param}' reads '{name}' from the scope where the function was declared, but at this call site '{name}' is a different binding (a parameter or local that shadows it). A default keeps its declaration-site meaning, so it cannot be filled in here: pass the argument explicitly, or rename the local '{name}'."
    | FactoryDupQuantityDecl (func, quantity, param1, param2) ->
        $"{func}: defaulted parameters '{param1}' and '{param2}' both carry the quantity '{quantity}'. By-nominal argument routing (`f(x, 3 : {quantity})`) needs each quantity to name exactly ONE defaulted slot -- give the second slot a distinct quantity, or make it a plain (non-quantity) parameter."
    | FactoryDupFill (callee, quantity, slot) ->
        $"call to '{callee}': the quantity slot '{slot}' (quantity '{quantity}') is supplied twice -- a second argument tagged '{quantity}' (or a positional argument already claiming that slot) conflicts with an earlier one. Each slot takes at most one argument."
    | FactoryUnknownTag (callee, quantity, candidates) ->
        $"""call to '{callee}': an argument is tagged with the quantity '{quantity}', but '{callee}' has no defaulted slot of that quantity. Its quantity slots are: {(if List.isEmpty candidates then "none" else String.concat ", " candidates)}."""
    | FactoryAmbiguousMix (callee, pos) ->
        $"call to '{callee}': argument {pos} has no quantity tag but appears AFTER a quantity-tagged argument, so its slot would be a guess. Positional (untagged) arguments must come first, in declared order; tag the stragglers (`v : quantity`) or reorder the call."
    | IntrinsicBindArrayFailed op -> $"{op}(): failed to bind array type after unification"
    | IntrinsicNeedsArray op -> $"{op}() requires an array as argument"
    | IntrinsicNotComplex name -> $"{name} is not defined for complex operands."
    | IntrinsicNeedsNumeric name -> $"{name} expects a numeric operand."
    | InvalidCast msg -> msg
    | ImplicitNumericMix msg -> msg
    | SpecIndexMatchNotStatic (scrutinee, offender) ->
        $"match on {scrutinee}: arm selection happens at specialization (each arity/rank clone keeps exactly one arm), but {offender}. Arms of a specialization-index match must be unguarded integer literals plus at most one catch-all (`_` or a name); move the runtime condition inside the chosen arm's body instead: `| 1 -> if threshold > 0.0 then ... else ...`."
    | AbsNeedsNumericScalar got -> $"abs expects a numeric scalar operand, got {got}"
    | IntrinsicComplexScalarOnly name -> $"{name} applies to complex scalars; map it over the array elementwise (e.g. method_for(A) <@> lambda(z) -> {name}(z) |> compute)."
    | IntrinsicNeedsComplex (name, got) -> $"{name} expects a complex operand, got {got}"
    | ReduceEmptyArray extent -> $"reduce() rejects statically empty arrays (extent = {extent}). Empty input has no defined reduction without an identity; supply one with the 3-arg form `reduce(arr, op, init)`."
    | ProdsumExtentMismatch (a, b) -> $"prodsum() operands must share one extent: got {a} and {b}"
    | GramNeedsRank2 (leftRank, rightRank) -> $"gram(A, B): both operands must be rank-2 (matrix) arrays; got rank-{leftRank} and rank-{rightRank}. gram contracts the trailing axis: A (m x n), B (p x n) -> m x p."
    | GramCompactOperand side -> $"gram(A, B): operands must be rank-2 with two PLAIN index axes; {side} compact rank-2 group storage (SymIdx / AntisymIdx / HermitianIdx, e.g. a gram result), whose single packed axis cannot supply the outer and contracted dimensions separately. Expand to a dense matrix first: decompact(X, 0)."
    | ArrayLitLength (got, expected, axisTag) ->
        let axis = match axisTag with Some t -> $" for axis '{t}'" | None -> ""
        $"Array literal{axis} has {got} elements, but the annotation's extent is {expected}"
    | CompactLitShape (idx, shape, where_, detail) ->
        sprintf "Array literal over the compact group %s: %s %s. A compact group is ONE axis storing \
one cell per canonical tuple, laid out as a left-justified simplex, so its literal is written in that \
same shape -- %s. (A flat list or a rectangular nest names cells the storage does not have.)"
            idx where_ detail shape
    | HermitianLitDiagComplex where_ ->
        sprintf "Hermitian literal: %s is a DIAGONAL cell with a non-zero imaginary part. \
A(i, i) = conj(A(i, i)) forces the diagonal real, and the stored diagonal cell is read unconjugated, \
so this value is not one the class can hold. Write a real diagonal (the off-diagonal cells carry the \
complex half)." where_
    | RaggedLensMismatch (lensName, declared, actual) ->
        $"Ragged literal: the annotation names `RaggedIdx<{lensName}>`, and {lensName} holds {declared}, but the literal's rows are {actual}. A ragged array takes its row lengths from its LITERAL -- the baked lens and offsets are computed from this nesting, and nothing reads `{lensName}` back -- so the annotation would describe a shape the array does not have. Fix whichever one is wrong; if the lengths are meant to come from the data, drop the annotation and let the literal infer the ragged type."
    | RaggedLensNotStatic lensName ->
        $"Ragged literal: the annotation names `RaggedIdx<{lensName}>`, but `{lensName}` is not a compile-time value. A ragged array's row lengths are baked from the LITERAL's own nesting, so a lens known only at run time can neither be honoured nor checked -- it would be accepted and then ignored. Make `{lensName}` a compile-time array of integer literals (so the two can be compared), or drop the annotation and let the literal infer the ragged type. Allocating to lengths only the running program knows is separate, planned work."
    | ObjectForKernel got -> $"object_for kernel must be a lambda, reynolds, or zero, but got {got}"
    | ChainOpNeedsMethodFor leftDesc -> $"<@> requires method_for or object_for on the left side, but got {leftDesc}"
    | ChainOpBadKernel rightDesc -> $"<@> kernel must be a lambda, operator section, named function, reynolds(...), or zero, but got {rightDesc}"
    | ChainOpUndecidable (leftDesc, rightDesc) -> $"cannot infer the roles of the <@> operands: the left side is {leftDesc} and the right side is {rightDesc}, so the arrays/kernel roles are ambiguous. A former is implicit only when one side is decisive: a kernel (lambda, operator section, named function, reynolds(...), zero) or a former. Write it explicitly: method_for(arrays) <@> kernel, or object_for(kernel) <@> (arrays)."
    | CommContradictsBody (p1, p2) -> $"`where comm({p1}, {p2})` contradicts the kernel body, which is provably ANTIcommutative under that swap (f({p2}, {p1}) = -f({p1}, {p2})): triangular storage would silently corrupt half the output. Remove the comm clause, or wrap the kernel in reynolds(...) if a signed iteration license over the permutation sum is what you intend."
    | ClaimOverUnlikeRanks (clause, p1, r1, p2, r2) ->
        let binds r = if r = 0 then "one cell" elif r = 1 then "a row" else $"a rank-{r} array"
        $"`where {clause}({p1}, {p2})` says {p1} and {p2} can be exchanged, but here {p1} binds {binds r1} and {p2} binds {binds r2}, so the exchanged call does not exist. Give them one type (annotate both, e.g. `{p1}: T^{max r1 r2}, {p2}: T^{max r1 r2}`) or drop the clause."
    | CommContradictsWitness (p1, p2, w) -> $"`where comm({p1}, {p2})` contradicts the kernel body, which is provably NOT commutative under that swap: {w}. Triangular storage would compute one of the two and answer the other's reads with it. Remove the comm clause (dense storage computes both triangles), or wrap the kernel in reynolds(...) if symmetrizing it is what you intend."
    | AnticommContradictsWitness (p1, p2, w) -> $"`where anticomm({p1}, {p2})` contradicts the kernel body, which is provably NOT anticommutative under that swap: {w}. Strict-triangular storage would answer the mirrored reads with the negation of a value the body does not produce. Remove the anticomm clause (dense storage computes both triangles), or wrap the kernel in reynolds(..., Antisymmetric) if antisymmetrizing it is what you intend."
    | AnticommDiagonalNonzero (p1, p2, w) -> $"`where anticomm({p1}, {p2})` contradicts the kernel body on the DIAGONAL: {w}. Strict-triangular storage has no diagonal cell and answers every ({p1} = {p2}) read with 0, so the clause asserts a zero diagonal -- the sign law alone does not force one (f(a, a) = -f(a, a) also holds at Int64.MinValue under wrapping arithmetic), and a body can obey the law off the diagonal and differ on it. Remove the anticomm clause (dense storage computes the diagonal), or make the body vanish where {p1} = {p2}."
    | AntisymmContradictsBody (p1, p2) -> $"`where anticomm({p1}, {p2})` contradicts the kernel body, which is provably COMMUTATIVE under that swap (f({p2}, {p1}) = f({p1}, {p2})): strict-triangular anticommutative storage would drop the diagonal and negate half the output. Remove the anticomm clause (use `where comm({p1}, {p2})` for the symmetric triangle), or wrap the kernel in reynolds(..., Antisymmetric) if a signed antisymmetrization is what you intend."
    | CommContradictsConjBody (p1, p2) -> $"`where comm({p1}, {p2})` contradicts the kernel body, which provably CONJUGATES under that swap (f({p2}, {p1}) = conj(f({p1}, {p2}))): symmetric storage recovers mirrored cells by IDENTITY, so every read across the diagonal would return the stored value un-conjugated -- the imaginary part of half the output silently flips sign. Remove the comm clause (dense storage computes both triangles); if the symmetric real part is what you intend, real(...) of this kernel IS commutative; if a Hermitian Gram matrix is the goal, `gram(A, A)` routes to Hermitian storage, whose mirrored reads conjugate."
    | AntisymmContradictsConjBody (p1, p2) -> $"`where anticomm({p1}, {p2})` contradicts the kernel body, which provably CONJUGATES under that swap (f({p2}, {p1}) = conj(f({p1}, {p2}))): strict-triangular storage recovers mirrored cells by NEGATION, but the true mirror is the conjugate -- the real part of half the output silently flips sign (only the imaginary half happens to agree). Remove the anticomm clause (dense storage computes both triangles); if the antisymmetric imaginary part is what you intend, imag(...) of this kernel IS anticommutative."
    | AntisymMapNotOdd (param, proved) -> $"mapping this kernel over an ANTISYMMETRIC (AntisymIdx) array would keep the input's strict-triangular storage, and that is only correct for a SIGN-ODD kernel (f(-x) = -f(x)); the deduction says this one is {proved} in '{param}'. An even or unknown-parity map of an antisymmetric array is SYMMETRIC -- it has a diagonal, and the strict iteration the input forces cannot produce one -- so the compact result would negate every mirrored read. Map over a dense copy instead (`decompact(A, 0)` materializes the full tensor, and the kernel over THAT is symmetric with the right diagonal), or use a sign-odd kernel."
    | WreathTieKernelNotOdd (param, proved, levels) -> $"the declared clause ties every argument over a compact class with a '-' inner level ({levels}), and that tie is only sound for a kernel SIGN-ODD in each argument separately (h(-p, q) = -h(p, q)): a '-' level claims that mirroring ONE argument's sub-block negates the value, so an even or unknown-parity kernel would store a class whose mirrored reads and decompaction answer with signs the values do not satisfy. The deduction says this kernel is {proved} in '{param}'. Use a per-argument sign-odd kernel (e.g. p * q; note p + q is NOT odd in each argument), or map over dense copies instead: decompact(_, 0) materializes the full tensor, and the kernel over THAT carries no wreath claim."
    | HermitianMapNotReal param -> $"mapping this kernel over a HERMITIAN (HermitianIdx) array would keep the input's Hermitian storage, whose mirrored reads recover H(j,i) as conj(H(i,j)); that is only correct when the kernel commutes with conjugation (f(conj z) = conj(f z)), which is not deducible for '{param}'. A kernel built from the parameter, real constants, + - * /, and neg/conj/real qualifies; a complex constant, imag(z), arg(z), `^` and the math intrinsics (exp/log/sqrt/...) do not. Map over a dense copy instead: `decompact(A, 0)` materializes the full conjugate-mirrored matrix, and the kernel over THAT carries no storage claim."
    | FoldOmpNeedsLicense kernelDesc -> $"parallel reduction needs comm(...) or a builtin op: {kernelDesc} carries `omp` but nothing licenses the reorder. A parallel fold splits the axis into per-thread chunks and combines the partials, so the kernel must be COMMUTATIVE and ASSOCIATIVE -- write `where comm(a, b), omp` to declare it (the same word `<@>` uses for symmetric storage, cross-checked against the body's parity), or use a builtin fold body (a + b, a * b, a && b, a || b), which carries both properties outright. Drop `omp` to keep the serial fold."
    | PlaceholderNeedsAllBound (got, total) -> $"the `_` placeholder needs every other parameter bound: this call supplies {got} of {total} args. Combine with prefix partial application in two steps, or use a lambda."
    | GroupKeysRank1 _ -> "group_keys: all key arrays must be rank-1 and share the same outer index (same length). Compound grouping requires each i-th element of every key array to refer to the same record."
    | GroupKeysEscapes (what, pos) -> $"{what} cannot be used {pos}: a `group_keys` result is NAME-KEYED, not a value. It compiles to three locals named after the binding (`<name>__ngroups`, `<name>__offsets`, `<name>__perm`) and the binding itself carries only an opaque sentinel, so `group_by` can find the grouping only under the exact name the keys were bound to. Bind the keys once (`let gk = group_keys(...)`) and pass that same `gk` directly to each `group_by` -- a group_keys result cannot be aliased to a second name, put in a tuple or struct, passed as a function argument, or returned. (Grouping two arrays the same way is what one shared `gk` is FOR: `group_by(a, gk)` and `group_by(b, gk)` co-iterate; two separate `group_keys` calls do not.)"
    | ProviderTypeClash (name, kind, binding, site, other) ->
        $"duplicate C++ type '{name}': the provider load '{binding}' ({site}) generates it (its {kind}), and {other} also defines '{name}'. A provider's generated types are not module-qualified, so the two would be one global name (this used to pass `check` and fail in the C++ back end). Rename one: a load's struct and column-enum names derive from its BINDING name (`<b>__vars`, `<b>__dims`, `<b>_cols`), so binding the store under another name separates them; an axis alias is named after the store's DIMENSION, so rename the clashing declaration instead."
    | GroupedValueEscapes what -> $"{what} cannot be a GROUPED value: a `group_by` result, a per-group map of one, and each of its rows exist only under their grouped type. Their row lengths live in the grouping's side state (`<gk>__ngroups`, `<gk>__offsets`, `<gk>__perm`) in the scope that bound the grouping, which no function signature, plain array annotation or struct field carries -- the same reason a grouped value cannot be passed as an argument. Keep the grouped value unannotated where it is used, and hand on what you compute FROM the groups -- a per-group fold (`reduce(g, (+))` is one value per group, an ordinary array), a statistic of a row -- or group at the call site, where the values and keys are. (A per-group map's row kernel, `lambda(r) -> ...` over a row, may return a row.)"
    | GroupingNeedsName (intrinsic, got) -> $"{intrinsic}(gk) requires the BARE NAME of a `group_keys(...)` binding; got {got}. A grouping is not a value -- its state lives in locals named after the binding (`<gk>__ngroups`, `<gk>__offsets`, `<gk>__perm`), so it cannot be aliased, passed, returned, or built inline. Bind it once (`let gk = group_keys(...)`) and write `{intrinsic}(gk)`."
    | GroupBucketNotGrouping got -> $"group_bucket expects a `group_keys(...)` binding; '{got}' is not one. Bind the keys first: `let gk = group_keys(k)`, then `group_bucket(gk)`."
    | GroupByNotGrouping keys ->
        let got = match keys with Some k -> $"'{k}'" | None -> "this expression"
        let k = keys |> Option.defaultValue "keys"
        $"group_by's second argument must be the name of a `group_keys(...)` binding (or of a `segments(...)` / `files(...)` one); {got} is not one. Bind the keys first: `let gk = group_keys({k})`, then `group_by(values, gk)`. (A grouping cannot be passed to a function: pass the key array and call `group_keys` inside.)"
    | FallbackNeedsArrays (leftDesc, rightDesc) -> $"<|:> (allocated-fallback) reads the LEFT array where its storage holds a cell and the right array elsewhere, so both operands must be arrays; got {leftDesc} and {rightDesc}. For value-level choice (first nonzero wins) over scalars or computations, use <|>."
    | FallbackSymmetricLeft _ -> "<|:> over a symmetric/antisymmetric/Hermitian left operand is not yet supported: symmetric A requires symmetric allocation (formalism 2.6), which the compiler cannot yet verify. decompact(A, d) to dense first."
    | FallbackRightNotDense what -> $"<|:> right operand must be a plain dense array (it supplies the value for every cell the left side lacks); got {what}."
    | FallbackRankMismatch (leftRank, rightRank) -> $"<|:> operands must cover the same index space: the left side spans {leftRank} dimension(s) but the right side has rank {rightRank}."
    | CumulantOrderPositive order -> $"cumulant: order must be >= 1, got {order}"
    | CumulantNeedsDist got -> $"cumulant expects cumulant(d, k) where d is a Dist value (a dist(...) binding or Dist-typed parameter); got {got}"
    | DistOpUndefined (left, right) -> $"this operator is not defined on Dist values (left: {left}, right: {right}): dists support scalar * (multilinearity), + and - of independent dists, and component projection via cumulant(d, k)"
    | EnumIdxMixedKinds (name, problem) -> $"EnumIdx '{name}': {problem}"
    | EnumKeyObserved msg -> msg
    | SubscriptIsArray slot ->
        $"a subscript by a range or an array of positions, `A(lo..hi)`, is not read here, into {slot}. Map over the positions: `method_for(lo..hi) <@> lambda(i) -> A(i)`."
    | EnumIdxUnknownKey (enumName, key, available) ->
        $"""{key} is not a key of EnumIdx '{Blade.IRPrint.typeDisplayName enumName}' (keys: {(available |> String.concat ", ")}). A value of an EnumIdx type -- a subscript into it, a cell of an array of it -- is one of its KEYS, so a literal must be one of the type's keys."""
    | EnumIdxUnknownLabel (enumName, label, available) ->
        $"""'{label}' is not a value of EnumIdx '{Blade.IRPrint.typeDisplayName enumName}'. Available: {(available |> String.concat ", ")}."""
    | ImplMissingMethods (iface, typeName, methods) -> $"impl {iface} for {typeName} is missing required methods: {methods}"
    | StructFieldDuplicate (structName, field) -> $"struct {structName}: field '{field}' assigned more than once"
    | StructNoField (structName, field) -> $"struct {structName} has no field '{field}'"
    | StructFieldUnknown (structName, field, available, steering) ->
        let avail =
            match available with
            | [] -> "; it declares no fields"
            | fs -> $"""; available fields: {(fs |> String.concat ", ")}"""
        $"struct {structName} has no field '{field}'{steering}{avail}"
    | FieldOfNonStruct (field, receiver, advice) ->
        $"`.{field}` reads a field, and its object is {receiver}, which has no fields: only a struct value has them{advice}"
    | StructSpreadBase structName -> $"struct {structName}: a spread base must be a variable or field path -- bind it with let first"
    | StructSpreadNotStruct (structName, got) -> $"struct {structName}: spread base must be a {structName} value, got {got}"
    | StructSpreadRedundant structName -> $"struct {structName}: every field is provided explicitly -- the '..' spread is redundant"
    | StructMissingField (structName, field) -> $"struct {structName}: missing field '{field}' in constructor"
    | StructFieldType (structName, field, expected, actual) -> $"struct {structName}, field '{field}': expected {expected}, got {actual}"
    | UnknownStructType name -> $"unknown struct type '{name}' in constructor"
    | StructWhereNotBool (structName, got) -> $"struct {structName}: where-constraint must be a boolean expression, got {got}"
    | StructWhereError (structName, inner) -> $"struct {structName} where-constraint: {inner}"
    | WherePredicateUnannotated (owner, func) -> $"static function '{func}' is called from a where-clause of '{owner}': annotate all its parameter types and its return type"
    | UnknownWhereConstraint (func, name, vocab) -> $"function '{func}': unknown where-clause constraint '{name}' (registered constraints: {vocab})"
    | DistOrderCompileTime func -> $"function '{func}': Dist order must be a compile-time integer >= 1 (a literal, `let static`, or static-function call): Dist<order, Elem like I1, ..., Ik>"
    | ImmutableStaticAssign name -> $"Cannot assign to '{name}': static bindings are immutable"
    | MutAssignRefused (target, reason) -> $"Cannot assign to '{target}': {reason}"
    | MutArgNotPassable (func, argIndex, got) ->
        $"function '{func}': argument {argIndex} is passed to a `mut` parameter, which writes back into the caller's array, but {got}. Only a `let mut` binding (or another `mut` parameter being forwarded) may be passed there -- declare it `let mut`, or drop `mut` from the parameter if the callee does not write to it."
    | MutParamNotArray (func, param) -> $"function '{func}': parameter '{param}' is `mut` but not array-typed. Only array parameters can be mutated in place (scalars pass by value); return the new scalar instead."
    | MutCaptureEscapes (what, captured, pos) ->
        $"{what} cannot be used {pos}: it captures '{captured}', which is reassigned, so the closure shares that variable with the scope that defines it rather than holding a copy -- and that scope ends while the closure could still be called. Call it, or use it as a kernel, inside the scope that defines '{captured}'; to carry state out, return the updated value (or a tuple of values) instead of a closure that updates it."
    | MutualBindJointly (typeName, describe, lowerNames) -> $"type '{typeName}' belongs to mutual group ({describe}); bind the group jointly: let ({lowerNames}): ({describe}) = ..."
    | MutualDirectElementsOnly describe -> $"mutual member types (group {describe}) may appear only as direct elements of a joint tuple annotation"
    | MutualMixedGroups _ -> "annotation mixes members of different mutual groups"
    | MutualDuplicateMember describe -> $"duplicate mutual member in annotation (group {describe})"
    | MutualIncompleteAnnotation describe -> $"mutual group ({describe}) is incomplete in this annotation; all group members must appear together"
    | MutualJointAnnotationOnly describe -> $"mutual member types (group {describe}) may appear only in a joint let annotation or a function's declared return type"
    | MutualParamMemberType (func, param, memberName) -> $"function '{func}': parameter '{param}' uses mutual member type '{memberName}'; mutual member types may appear only in a joint let annotation or a function's declared return type"
    | MutualBindTuple names -> $"a mutual group ({names}) must be bound jointly with a tuple of variables: let (x, y): ({names}) = ..."
    | MutualReturnTupleElements describe -> $"mutual group ({describe}): declared return type must list every member as a direct tuple element"
    | StructFieldMutualType (structName, field, memberName) -> $"struct {structName}, field '{field}': mutual member type '{memberName}' may not be used as a field type"
    | MutualMemberDupGroup memberName -> $"mutual-group member '{memberName}' is already part of another group"
    | MutualMemberNotStruct (memberName, name) -> $"mutual-group member '{memberName}': '{name}' is not a declared struct"
    | MutualMemberBadAlias (memberName, got) -> $"mutual-group member '{memberName}' must alias a struct or scalar type, got {got}"
    | MutualUnknownField (memberName, field, structName) -> $"mutual constraint references unknown field '{memberName}.{field}' (struct {structName})"
    | MutualScalarBare (memberName, field) -> $"'{memberName}' aliases a scalar; reference it bare, not '{memberName}.{field}'"
    | MutualStructNeedsField memberName -> $"'{memberName}' aliases a struct; reference one of its fields as '{memberName}.<field>'"
    | MutualUnknownIdent name -> $"identifier '{name}' in a mutual-group constraint must be a group member, a member field path, or a static"
    | MutualUnsupportedExpr _ -> "unsupported expression form in a mutual-group constraint"
    | MutualConstraintNotBool (groupId, got) -> $"mutual-group constraint (group {groupId}) must be a boolean expression, got {got}"
    | MutualConstraintError (groupId, inner) -> $"mutual-group constraint (group {groupId}): {inner}"
    | ProviderStreamNeedsVar alias -> $"{alias}.stream expects a provider array variable"
    | ProviderReadWindowBounds (alias, lo, hi, n) -> $"{alias}.read_window bounds [{lo}, {hi}) must satisfy 0 <= lo < hi <= {n} (the packed extent)"
    | ProviderReadWindowLiteralExtent alias -> $"{alias}.read_window needs a literal packed extent"
    | ProviderReadWindowPacked alias -> $"{alias}.read_window applies to PACKED variables (leading SymIdx/AntisymIdx); use {alias}.read for dense variables"
    | ProviderReadWindowNeedsVar alias -> $"{alias}.read_window expects a provider array variable as its first argument"
    | ProviderReadWindowArgs alias -> $"{alias}.read_window expects (variable, lo, hi) with integer-literal bounds"
    | ProviderWriteNeedsArray alias -> $"{alias}.write expects an array as its second argument (the variable to store)"
    | ProviderWriteNamedBinding alias -> $"{alias}.write stores a NAMED array binding (its name becomes the store variable's name): bind the value first (let A = ...; {alias}.write(\"path\", A))"
    | ProviderWriteArgs alias -> $"{alias}.write expects (\"path\", array): a string-literal store path and the array to write"
    | ProviderWriteModuleScope alias -> $"{alias}.write is a MODULE-LEVEL declaration form: it is only allowed as the whole right-hand side of a top-level `let` (let _ = {alias}.write(\"path\", A)). A write nested inside a block, a function or lambda body, a loop, or a branch is not lowered -- hoist it to module scope, or return the array from the block and write it there."
    | IrrepsIdxArgMismatch (pos, expected, actual) -> $"argument {pos}: IrrepsIdx mismatch: the parameter expects {expected} but the argument carries {actual}. IrrepsIdx identity is the spec (plus nominative alias name) -- equal total_dim does not make two irreps spaces interchangeable."
    | BlockSpecArgMismatch (pos, expected, actual) -> $"argument {pos}: block-spec index mismatch: the parameter expects {expected} but the argument carries {actual}. A block-structured index's identity is its GROUP FAMILY plus its spec (plus nominative alias name) -- equal total_dim does not make two block spaces interchangeable, and an O(3) irreps space is never a point-group one."
    | IrrepsIdxSpec detail -> $"IrrepsIdx: {detail}. The spec must be a static array of (l, parity, mult) int triples -- a `let static` binding or an inline literal like IrrepsIdx<[(0, 0, 2), (1, 1, 2)]>."
    | IrrepsIdxSpecFn (func, detail) -> $"function '{func}': IrrepsIdx: {detail}. The spec must be a static array of (l, parity, mult) int triples -- a `let static` binding or an inline literal like IrrepsIdx<[(0, 0, 2), (1, 1, 2)]>."
    | PgIrrepsIdxSpec detail -> $"PgIrrepsIdx: {detail}. The form is PgIrrepsIdx<GROUP, SPEC> with GROUP a registered point group and SPEC a static array of (LABEL_NAME, mult) tuples -- a `let static` binding or an inline literal like PgIrrepsIdx<C4, [(\"A\", 1), (\"E\", 2)]>."
    | PgIrrepsIdxSpecFn (func, detail) -> $"function '{func}': PgIrrepsIdx: {detail}. The form is PgIrrepsIdx<GROUP, SPEC> with GROUP a registered point group and SPEC a static array of (LABEL_NAME, mult) tuples -- a `let static` binding or an inline literal like PgIrrepsIdx<C4, [(\"A\", 1), (\"E\", 2)]>."
    | TreeIdxShape detail -> $"TreeIdx: {detail}. The shape is a PREORDER DEGREE SEQUENCE -- the child count of each node in depth-first order -- as a `let static` binding or an inline literal: `let static crystal = [2, 2, 0, 0, 3, 0, 0, 0]` then `TreeIdx<crystal>`. A well-formed sequence sums to nodes - 1 and its prefix walk closes exactly at the last node."
    | TreeIdxShapeFn (func, detail) -> $"function '{func}': TreeIdx: {detail}. The shape is a PREORDER DEGREE SEQUENCE -- the child count of each node in depth-first order -- as a `let static` binding or an inline literal: `let static crystal = [2, 2, 0, 0, 3, 0, 0, 0]` then `TreeIdx<crystal>`. A well-formed sequence sums to nodes - 1 and its prefix walk closes exactly at the last node."
    // Voice matched to OrbitStorageUnsupported above: name the site, say what
    // the class CAN do today, name what is missing, and steer. No
    // "lands in a later phase" hand-waving -- the user gets the state of the
    // world and a next move.
    | TreeIdxUnsupported (shape, where_) ->
        sprintf "%s: %s is a declarable index class whose cells are its LEAVES, addressed by a \
complete root-to-leaf path. What works today is a tree-typed BINDING and STATIC whole-path reads \
of it: `let static crystal = [2, 2, 0, 0, 3, 0, 0, 0]`, `type CrystalIdx = TreeIdx<crystal>`, \
`let T: Array<Float64 like CrystalIdx> = [1.0, 2.0, 3.0, 4.0, 5.0]` (the literal holds the \
leaves in preorder), then `T((1, 2))` -- whose path folds to a leaf offset at COMPILE time, \
which is exactly why the path has to be literal. `extents`, printing and `reduce` all read the \
pool as the flat rank-1 array it is. This site is not one of those: it needs an address the \
compiler cannot fold, or it would hand a tree slot to machinery that has no reading for one. \
For BULK work take the derived dense leaf axis: `leaves(T)` retypes the very same storage onto \
`LeafIdx<shape>`, an ordinary `Idx` over the leaf count -- zero copy, nothing emitted -- so \
`method_for(leaves(T)) <@> f` and every other array form run with every existing optimization \
intact. A tree IS a flat array with an addressing scheme, and `leaves` is how you ask for the \
array half." where_ shape
    | TreeIdxPath (shape, detail) ->
        sprintf "%s: %s. A tree index's domain is its COMPLETE root-to-leaf paths -- \
every step must name an existing child of the node it reaches, and the path must end at a leaf. \
A path that stops at an internal node names a SUBTREE, not a cell; subtree views are a later \
phase. The valid paths of a shape are exactly its leaves in preorder, which is also the order \
the array's flat storage holds them in." shape detail
    | ComplexArity got -> $"complex expects exactly two float components -- complex(re, im) -- got {got} argument(s)"
    | CumulantOrderExceeds (order, carried) -> $"cumulant: order {order} exceeds the dist's carried order {carried} -- insufficient stochastic order. Construct with a higher order (dist(A, {order})) or project a carried component."
    | DistOrderDisagree (op, leftOrder, rightOrder) -> $"dist {op}: orders disagree ({leftOrder} vs {rightOrder}) -- carry the same stochastic order on both sides"
    | DistNotIndependent (op, source1, source2, steering) -> $"dist {op}: cumulants combine only for independent distributions -- sources '{source1}' and '{source2}' are not declared independent; {steering}"
    | PplConstraintNeedsImport (func, bare) -> $"function '{func}': constraint '{bare}' belongs to the ppl module -- add `import ppl as <alias>` and write `where <alias>.{bare}(...)`"
    | StructBoundScope (structName, field, bad) -> $"struct {structName}, field '{field}': bound references '{bad}' -- bounds may reference only earlier fields and statics"
    | StaticStructField (structName, field, why) -> $"static struct {structName}, field '{field}': {why} -- every field of a `static struct` must have a statically evaluable type (Int32/Int64, Float32/Float64, Bool, String, Char, a tuple of those, or another static struct)"
    | BoundsInverted (where_, lo, hi) -> $"{where_}: bounds cross -- min={lo} is greater than max={hi} (bounds are inclusive on both ends, so this type has no values)"
    | BoundsOnAggregate (where_, noun, subject) -> $"{where_}: bounds apply to primitive types, not aggregates -- the bound is applied to {noun}. A bound is a runtime comparison against {subject} itself (formalism 2.4: bounded PRIMITIVES carry runtime-checked bounds), and an aggregate has no such comparison. Write the bound on the ELEMENT type instead -- `Array<Float64<min=.., max=..> like I, J>` is checked cell by cell."
    // Wording must match Unify.fs's rank-bound block: `got` carries the
    // whole "a scalar" / "a rank-N array" tail, so the sentence stays exact.
    | RankBoundViolation (needed, got) -> $"this value flows into a position that requires a rank-{needed} (or higher) array, but it resolved to {got}"
    | ScalarPinnedArray got ->
        $"rank mismatch: this generic value must be a scalar -- its elementwise result (a comparison or cast of it) is used as a scalar in the function (a declared scalar return such as `-> Bool`, or an `if` condition), or it is of one type with a scalar literal (the arms of an `if` or a `match`, the cells of an array literal) -- but it is given {got}. A call neither broadcasts nor reduces rank: drop the scalar return annotation so the result follows the argument's rank (comparison and arithmetic are elementwise at every rank), or pass a scalar."
    | DeclaredScalarArray (name, got) ->
        $"rank mismatch: `{name}^0` declares a scalar, but it is given {got}. A call site neither broadcasts nor reduces rank, and a result is returned at its declared rank -- pass a scalar, or write the type variable bare (`{name}`), which takes a value of any rank whole."
    | UnitlessPlace (param, other, place) ->
        $"{place} writes no unit, and the value it is given has none that is written either: an unannotated parameter in {param} met a value in {other}, and nothing says in which of the two scales the number is. Write the unit there (`Float64<u>`), or name the value under a written type first (`let y: Float64<u> = ..`)."
    | BareNumberUnscaled (param, other) ->
        $"a bare number meets a value whose unit is not written: an unannotated parameter in {param} met a value in {other}, and nothing says in which of the two scales the number is. Write the unit where they meet: name the value under a written type (`let y: Float64<u> = ..`) and use `y`, or give the parameter its unit (`x: Float64<u>`)."
    | ResultUnitUnwritten (param, other, binding) ->
        $"the unit of {binding} is not written: an unannotated parameter in {param} meets a value in {other} there, and nothing says in which of the two scales the result is. Write the result's unit: on the binding (`let r: Float64<u> = ..`), as the function's return type (`-> Float64<u>`), or on the parameter (`x: Float64<u>`), which fixes the scale of the sum."
    | ProviderImportByModule (suggestion, providers) -> $"provider modules are imported by module name -- write `import {suggestion} as <alias>` (the Providers.* spelling was removed; registered providers: {providers})"
    | ProviderNoSelectiveImport pname -> $"provider module '{pname}' does not support selective import -- use `import {pname} as <alias>` and call <alias>.load/read/write"
    | IndexTypeArithForbidden name -> $"an index value of '{name}' is an integer (an Int64 carrying its index type), and it does not combine with a non-integer operand: Blade converts nothing implicitly. Convert it with the type in call position -- Float64(i) -- or convert the other operand to an integer."
    | BuiltinArgErr msg | ArgCountErr msg | TypeMismatchErr msg | InvalidApplicationErr msg
    | PatternErr msg | UnitMagnitudeErr msg | ExtentErr msg | UnknownAxisPathErr msg
    | UnknownMemberErr msg | UnboundNameErr msg
    | ConstraintErr msg | StaticEvalErr msg | IndexTypeErr msg | DistAlgebraErr msg
    | InternalErr msg | GenericVarErr msg | LetterElementErr msg | ReductionFormErr msg | CompactStorageErr msg
    | IndexSpaceErr msg | StaticValueErr msg | SegmentedDomainErr msg | RecArrayFormErr msg
    | HaloFormErr msg | WildcardErr msg | NotYetSupportedErr msg | WhereClauseErr msg
    | ArrayBracketErr msg | TupleParenErr msg
    | EmptyDimensionErr msg | EmptyStructDomainErr msg | UnsignedPastInt64Err msg
    | Other msg -> msg

/// Render the compiler's INTERNAL type spellings the way a reader can use them.
/// Two families leak into messages through `ppIRType`, which is also the
/// compiler's internal printer (so it keeps printing them faithfully):
///   * an unsolved inference variable, `T?10001` -- rendered `'a`, `'b`, ...
///     in order of first appearance, so two mentions of one variable in one
///     message still read as the same variable;
///   * a compiler-MINTED placeholder extent, `Idx<__elementwise_inferred_n_3>`
///     (`__<op>_inferred_n..`, `__json_inferred_n0`): an extent the program
///     never names, rendered `n` -- the extent is "some length", which is all
///     the placeholder ever meant. Two DIFFERENT placeholders in one message
///     are two lengths that need not agree, so they are numbered in order of
///     first appearance (`n`, `n2`, ...): rendering both `n` claimed a tie.
let humanizeTypeText (msg: string) : string =
    let extentOrder = System.Collections.Generic.Dictionary<string, int>()
    let withExtents =
        System.Text.RegularExpressions.Regex.Replace(
            msg, @"__[A-Za-z0-9_]*?inferred_n[A-Za-z0-9_]*",
            fun (m: System.Text.RegularExpressions.Match) ->
                let k =
                    match extentOrder.TryGetValue m.Value with
                    | true, k -> k
                    | _ ->
                        let k = extentOrder.Count
                        extentOrder[m.Value] <- k
                        k
                if k = 0 then "n" else $"n{k + 1}")
    let order = System.Collections.Generic.Dictionary<string, int>()
    System.Text.RegularExpressions.Regex.Replace(
        withExtents, @"T\?(\d+)",
        fun (m: System.Text.RegularExpressions.Match) ->
            let id = m.Groups[1].Value
            let k =
                match order.TryGetValue id with
                | true, k -> k
                | _ ->
                    let k = order.Count
                    order[id] <- k
                    k
            if k < 26 then "'" + string (char (int 'a' + k)) else $"'t{k}")

/// Format a TypeError as a human-readable string.
let formatTypeError (err: TypeError) : string =
    humanizeTypeText (formatTypeErrorRaw err)

/// A USER error found where the checker has no error channel: the type
/// lowering (`TypeLower.lowerIndexType` and friends return a type, not a
/// Result). Raised with the error and, when the TypeError variant's own code
/// is not the right one, the code to report; `TypeCheck.checkModule` catches
/// it around each declaration and reports it like any other error of that
/// declaration (span from the ambient statement/expression stamp). These
/// sites used to `failwith`, which surfaced as BL9001 "a bug in the Blade
/// compiler" with no span -- for a typo in the user's annotation.
exception TypeErrorRaised of TypeError * string option
    with override this.Message = formatTypeError this.Data0

/// Format a CompileError with location and context
let formatCompileError (err: CompileError) : string =
    let loc =
        if err.Span.StartLine > 0 then
            match err.Span.File with
            | Some f -> $"{f}:{err.Span.StartLine}:{err.Span.StartCol}"
            | None -> $"{err.Span.StartLine}:{err.Span.StartCol}"
        else ""
    let msg = formatTypeError err.Error
    let context =
        err.Context
        |> List.rev
        |> List.map (sprintf "  %s")
        |> String.concat "\n"
    if loc = "" && context = "" then msg
    elif context = "" then $"{loc}: {msg}"
    else $"{loc}: {msg}\n{context}"

/// CompileError -> unified Diagnostic. The code comes from the raiser when
/// present (CompileError.Code), else from the TypeError variant.
let diagnosticOfCompileError (e: CompileError) : Blade.Diagnostics.Diagnostic =
    let code =
        match e.Code with
        | Some c -> c
        | None ->
            match e.Error with
            | UnboundVariable _ | ImportNameMissing _ | UnboundNameErr _ -> "BL2001"
            // Same-scope duplicate `function` name: a name-binding refusal,
            // so it lives in the BL2xxx resolution band, not BL3xxx.
            | DuplicateFunctionDecl _ | DuplicateDecl _ | ProviderTypeClash _ -> "BL2009"
            | AmbiguousImport _ -> "BL2010"
            | UnknownTypeName _ -> "BL2012"
            // Environment condition, not a type judgment: the provider's
            // native library is unloadable, so the store's names cannot
            // resolve -- same band as BL2004's "module not found".
            | ProviderNativeLoadFailure _ -> "BL2007"
            // Same band, same reason: the store named at the load site does not
            // resolve, so no name it binds can. BL2007's sibling, one condition
            // over (library vs store).
            | ProviderStoreUnresolvable _ -> "BL2008"
            | TypeMismatch _ | ArgRankMismatch _ | ArgTypeMismatch _ | DenseCaretCompactArg _ | HaloWindowEscapes _
            | ScalarPinnedArray _ | DeclaredScalarArray _ -> "BL3001"
            | CaretHeadSpelling _ -> "BL1004"
            | ArityMismatch _ | KernelPackArity _ | IndexOverApplied _ -> "BL3002"
            | InvalidApplication _ -> "BL3003"
            | PatternTypeMismatch _ | UnknownConstructorPattern _ -> "BL3004"
            | InvalidArrayCapture _ -> "BL3005"
            // Promoted variants (Stage 5)
            | UnitMismatch _ -> "BL3006"
            | QuantityArgMismatch _ -> "BL3010"
            | ExtentArgMismatch _ | HaloExtentMismatch _ | ZipExtentMismatch _
            | CoIterArgExtentMismatch _ | CoIterBodyExtentMismatch _
            | CoIterKernelExtentMismatch _ -> "BL3016"
            | CoIterIndexMismatch _ -> "BL3027"
            | ProviderReadExtentMismatch _ | ExtentAscribeMismatch _ -> "BL3016"
            | QuantityTerminal _ -> "BL3011"
            | DefaultParamOrder _ | DefaultParamScope _ | DefaultParamShadowed _ -> "BL3012"
            | FactoryDupQuantityDecl _ -> "BL3013"
            | FactoryDupFill _ | FactoryUnknownTag _ | FactoryAmbiguousMix _ -> "BL3014"
            | UnknownUnitName _ -> "BL3015"
            | GroupKeysEscapes _ | GroupedValueEscapes _ -> "BL3017"
            | IntrinsicBindArrayFailed _ | IntrinsicNeedsArray _
            | IntrinsicNotComplex _ | IntrinsicNeedsNumeric _ | AbsNeedsNumericScalar _
            | IntrinsicComplexScalarOnly _ | IntrinsicNeedsComplex _ | ComplexArity _
            | ReduceEmptyArray _ | ProdsumExtentMismatch _ | GramNeedsRank2 _
            | GramCompactOperand _
            | ArrayLitLength _ | CompactLitShape _ | HermitianLitDiagComplex _
            | ObjectForKernel _ | ChainOpNeedsMethodFor _ | ChainOpBadKernel _
            | ChainOpUndecidable _
            | PlaceholderNeedsAllBound _ | GroupKeysRank1 _
            | GroupingNeedsName _ | GroupBucketNotGrouping _ | GroupByNotGrouping _
            | CumulantOrderPositive _
            | CumulantOrderExceeds _ | CumulantNeedsDist _ | DistOrderDisagree _
            | DistNotIndependent _ | DistOpUndefined _ | EnumIdxMixedKinds _
            | EnumIdxUnknownLabel _
            | ImplMissingMethods _
            | FallbackNeedsArrays _ | FallbackSymmetricLeft _
            | FallbackRightNotDense _ | FallbackRankMismatch _ -> "BL3007"
            // Field ACCESS gets its own code: BL3008 reads "struct
            // construction error", and this one is raised nowhere near a
            // constructor.
            | StructFieldUnknown _ | FieldOfNonStruct _ -> "BL3018"
            // Explicit numeric cast refusals get their own code: BL3007's
            // "invalid builtin argument" bucket would bury the one message
            // users need (how to license the conversion they meant).
            | InvalidCast _ -> "BL3019"
            // The mixing rule (formalism 2.4): nothing converts implicitly.
            | ImplicitNumericMix _ -> "BL3020"
            // A guard (or non-int pattern) on a `match arity(p)` /
            // `match rank(p)` scrutinee: arm selection happens at
            // specialization, where a runtime guard has no answer. Its own
            // code, because the fix (move the condition into the arm's
            // body) is nothing like BL3004's pattern-type story.
            | SpecIndexMatchNotStatic _ -> "BL3021"
            | StructFieldDuplicate _ | StructNoField _ | StructMissingField _
            | StructFieldType _ | UnknownStructType _ | StructBoundScope _
            | StaticStructField _
            | StructSpreadBase _ | StructSpreadNotStruct _ | StructSpreadRedundant _ -> "BL3008"
            | RankBoundViolation _ -> "BL3009"
            // A `comm`/`antisymm` clause the deduction PROVED wrong is not
            // BL3007's generic "invalid builtin argument" bucket: it's an
            // annotation contradicting its own body -- drop the clause, or
            // wrap in `reynolds` for the signed iteration license.
            | CommContradictsBody _ | AntisymmContradictsBody _ | CommContradictsWitness _ | ClaimOverUnlikeRanks _
            | AnticommContradictsWitness _ | AnticommDiagonalNonzero _
            | CommContradictsConjBody _ | AntisymmContradictsConjBody _ -> "BL4013"
            // Own code, not BL4013's: nothing is disproved -- the claim is
            // outside what the checker reads, and is refused rather than trusted.
            // Same family, other direction: nothing is DECLARED here -- the
            // output would inherit the input's compact class, and the
            // deduction can't certify the kernel commutes with its mirror
            // involution. WreathTieKernelNotOdd joins deliberately: it DOES
            // declare a clause (the SWAP h(p,q) = h(q,p)), but the failing
            // certificate -- per-argument oddness against the inner class's
            // mirror -- is exactly this family's undeclared gap.
            | AntisymMapNotOdd _ | HermitianMapNotReal _
            | WreathTieKernelNotOdd _ -> "BL4015"
            // Own code, not BL4013's: nothing is CONTRADICTED here -- `omp`
            // asks for a reorder the checker has no licence for. Fix is to
            // add `comm(...)` (or use a builtin body), not remove a disproved annotation.
            | FoldOmpNeedsLicense _ -> "BL4016"
            // Own code, not BL4003's index-type bucket: the index type is
            // well formed and the USE is servable -- it is the LENS, the one
            // part of the annotation construction does not derive for itself,
            // that the literal contradicts. The fix is to reconcile two
            // spellings of one shape, not to stop using RaggedIdx.
            | RaggedLensMismatch _ | RaggedLensNotStatic _ -> "BL4018"
            // BL4021: one code, two mistakes, BL4018's precedent one line up --
            // a non-static shape and a malformed degree sequence are both
            // "invalid tree shape", and the message text is what tells them
            // apart. The `detail` string carries it.
            | TreeIdxShape _ | TreeIdxShapeFn _ -> "BL4021"
            | HaloOffsetOutsideSet _ -> "BL4019"
            // BL4020: a constrained domain that no route can enumerate --
            // not closed-form (class B) and over the box cap for a table.
            | ConstrainedDomainRefused _ -> "BL4020"
            | StructWhereNotBool _ | StructWhereError _ | WherePredicateUnannotated _
            | PplConstraintNeedsImport _
            | UnknownWhereConstraint _ -> "BL4001"
            | DistOrderCompileTime _ -> "BL4002"
            | IndexTagMismatchNamed _ | IndexTagMismatchAnon _ | IndexCastForeignTag _
            | SubscriptNotIntegral _ | SubscriptOutOfRange _ | SubscriptTupleForm _ | EnumIdxUnknownKey _
            | SubscriptIsArray _ | EnumKeyObserved _
            | IndexTypeArithForbidden _ | IrrepsIdxArgMismatch _
            | BlockSpecArgMismatch _
            | CompoundTupleForm _ | CompoundUnderSupplied _ | CompoundOverSupplied _
            | SparseBareWildcard _ | SparseWildcardArity _ | SparseAllFree _
            | SparseOverSupplied _ | SparseNeedsTuple _ | RaggedIdxNeedsPrior _
            // BL4003: the index TYPE is well formed but this USE can't be
            // served. Not BL7001 ("not yet supported by THIS BACKEND") --
            // both backends refuse, in the front end.
            | OrbitStorageUnsupported _ | OrbitSubscriptArity _
            | SubscriptArity _ | ProductSubscriptNoStaticExtent _ | SymProductFactorNotDense _
            | OrbitDecompactPartial _ | OrbitFoldUnsupported _
            | TreeIdxUnsupported _ | TreeIdxPath _
            | IrrepsIdxSpec _ | IrrepsIdxSpecFn _
            | PgIrrepsIdxSpec _ | PgIrrepsIdxSpecFn _ | TagWildcardNotParam _
            | BoundsInverted _ | BoundsOnAggregate _ -> "BL4003"
            | IndexRankMismatch _
            | DecompactDimRange _ | DecompactPlainAxis _ | DecompactLastSlotOnly _
            | TransposeAxisRange _ | TransposeAxesEqual _ | TransposeWithinGroup _
            | StackNeedsArrays _ | StackShapeMismatch _ | JoinNeedsArrays _
            | JoinDimRange _ | JoinShapeMismatch _ | StackJoinCompactSlot _ | StackJoinVirtual _ | RangeKeptVirtual _
            | SubsetForm _ | SubsetDimRange _ | SubsetOutOfRange _ | SubsetVirtual _
            | RowMapCompactCell _ -> "BL4004"
            | ImmutableStaticAssign _ | MutParamNotArray _ | MutAssignRefused _
            | MutArgNotPassable _ | MutArgAliased _ | MutArgAliasesCalleeGlobal _ | MutCaptureEscapes _ -> "BL4005"
            | MutualBindJointly _ | MutualDirectElementsOnly _ | MutualMixedGroups _
            | MutualDuplicateMember _ | MutualIncompleteAnnotation _ | MutualJointAnnotationOnly _
            | MutualParamMemberType _ | MutualBindTuple _ | MutualReturnTupleElements _
            | StructFieldMutualType _ | MutualMemberDupGroup _ | MutualMemberNotStruct _
            | MutualMemberBadAlias _ | MutualUnknownField _ | MutualScalarBare _
            | MutualStructNeedsField _ | MutualUnknownIdent _
            | MutualUnsupportedExpr _ | MutualConstraintNotBool _ | MutualConstraintError _ -> "BL4006"
            | ProviderStreamNeedsVar _ | ProviderReadWindowBounds _ | ProviderReadWindowLiteralExtent _
            | ProviderReadWindowPacked _ | ProviderReadWindowNeedsVar _ | ProviderReadWindowArgs _
            | ProviderWriteNeedsArray _ | ProviderWriteNamedBinding _ | ProviderWriteArgs _
            | ProviderWriteModuleScope _ -> "BL3007"
            | ProviderImportByModule _ | ProviderNoSelectiveImport _ -> "BL2003"
            | BuiltinArgErr _ -> "BL3007"
            | ArgCountErr _ -> "BL3002"
            | TypeMismatchErr _ -> "BL3001"
            | InvalidApplicationErr _ -> "BL3003"
            | PatternErr _ -> "BL3004"
            | UnitMagnitudeErr _ -> "BL3006"
            | ExtentErr _ -> "BL3016"
            | UnknownAxisPathErr _ | UnknownMemberErr _ -> "BL2002"
            | ConstraintErr _ -> "BL4001"
            | StaticEvalErr _ -> "BL4002"
            | IndexTypeErr _ -> "BL4003"
            | DistAlgebraErr _ -> "BL5100"
            | InternalErr _ -> "BL9001"
            | GenericVarErr _ | LetterElementErr _ -> "BL3024"
            | ReductionFormErr _ -> "BL3025"
            | CompactStorageErr _ -> "BL3026"
            | IndexSpaceErr _ -> "BL3027"
            | StaticValueErr _ -> "BL3028"
            | SegmentedDomainErr _ -> "BL3029"
            | RecArrayFormErr _ -> "BL3030"
            | HaloFormErr _ -> "BL3031"
            | WildcardErr _ -> "BL3032"
            | NotYetSupportedErr _ -> "BL3033"
            | WhereClauseErr _ -> "BL3034"
            | ArrayBracketErr _ -> "BL3035"
            | TupleParenErr _ -> "BL3036"
            | EmptyDimensionErr _ -> "BL3039"
            | ComposeMethLoops _ -> "BL3045"
            | EmptyStructDomainErr _ -> "BL3040"
            | ResultUnitUnwritten _ | BareNumberUnscaled _ | UnitlessPlace _ -> "BL3041"
            | UnsignedPastInt64Err _ -> "BL3043"
            // The residual: a type error no family above names.
            | Other _ -> "BL3999"
    Blade.Diagnostics.mkError code (Blade.Diagnostics.Codes.phaseOfCode code) e.Span (formatTypeError e.Error)
    |> Blade.Diagnostics.withContext e.Context

/// Unified Diagnostic -> CompileError, for pipeline stages (elaborators) that
/// produce Diagnostics inside typeCheck's CompileError channel. Code and span survive; extra context appends outermost.
let compileErrorOfDiagnostic (extraContext: string list) (d: Blade.Diagnostics.Diagnostic) : CompileError =
    { Error = Other d.Message
      Span = d.Span
      Context = d.Context @ extraContext
      Code = Some d.Code }

/// A LOCAL of the same spelling as a module's `let static` (or static
/// function) hides it: StaticEval reads both maps by NAME, so an entry left
/// behind would answer for the local -- `replicate(len, 1)` over a parameter
/// `len` would count with the module's `len` (G425).
let hideStatic (name: string) (env: TypeEnv) =
    if env.StaticValues.ContainsKey name || env.StaticFunctions.ContainsKey name then
        { env with StaticQuantities = Map.remove name env.StaticQuantities; StaticValues = Map.remove name env.StaticValues
                   StaticFunctions = Map.remove name env.StaticFunctions }
    else env

/// Bind `name`, hiding a static of that name when the binding is a local one.
/// The static's own binding keeps its entry: it happens at module level,
/// ReadOnly, and a module name is unique (BL2009). The one ReadOnly local
/// outside a callable body, a match arm's binder, hides it at its own site.
let bindVar name info (env: TypeEnv) =
    let env = { env with Variables = Map.add name info env.Variables }
    if env.InCallableBody || info.Assign <> ReadOnly then hideStatic name env else env

let bindVarSimple name varId ty env =
    bindVar name { VarId = varId; Type = ty; Identity = None
                   Assign = ReadOnly; TypedValue = None; Scheme = None } env


let bindVarFull name varId ty identity assign typedValue env =
    bindVar name { VarId = varId; Type = ty; Identity = identity
                   Assign = assign; TypedValue = typedValue; Scheme = None } env

/// Bind a polymorphic (let-generalized) variable.
let bindVarPoly name varId ty identity assign typedValue scheme env =
    bindVar name { VarId = varId; Type = ty; Identity = identity
                   Assign = assign; TypedValue = typedValue
                   Scheme = Some scheme } env

let lookupVar name env = Map.tryFind name env.Variables

/// What the array instances of the declaration `fid` are checked from, if it has any
/// (SharedTables.ArrowDeclSources, OpenLengthSources).
let instanceSourceOf (env: TypeEnv) (fid: IRId) =
    match env.Shared.ArrowDeclSources.TryGetValue fid with
    | true, source -> Some source
    | _ ->
        match env.Shared.OpenLengthSources.TryGetValue fid with
        | true, source -> Some source
        | _ -> None

let lookupTypeDef name env = Map.tryFind name env.TypeDefs

/// An index alias given as an argument, `segments(A)` or `segments(Lib.A)`: its spelling.
[<return: Struct>]
let (|IndexAliasArg|_|) (arg: Expr) : string voption =
    match arg.Kind with
    | ExprKind.ExprVar n -> ValueSome n
    | ExprKind.ExprField ({ Kind = ExprKind.ExprVar through }, n) -> ValueSome $"{through}.{n}"
    | _ -> ValueNone

/// The segmentation of a `Chunked` alias as this scope spells it (`A`,
/// `Lib.A`), with the alias's identity. None = no `Chunked` alias.
let segmentationOf (env: TypeEnv) (name: string) : (string * Segmentation) option =
    match lookupTypeDef name env with
    | Some (TDIIndexType (ident, _, _)) -> Map.tryFind ident env.Segmentations |> Option.map (fun s -> (ident, s))
    | _ -> None

/// Convert AST BindingMut to Assignability.
let assignOfBindingMut = function
    | BindConst -> ReadOnly    // static / let const -> immutable
    | BindLet -> Assignable    // let -> assignable in scope
    | BindMut -> MutPassable   // let mut -> assignable + mut-passable

/// Enter a callable body: snapshot every currently-visible binding into
/// `OuterScope`, and mark the environment as being inside a body.
///
/// The two halves are one operation because the only scope boundary that
/// exists in the checker IS a callable body -- a LAMBDA body, a named-FUNCTION
/// declaration body, or an IMPL-METHOD body. (A `{ ... }` block does not enter
/// a scope; its lets go straight into `Variables`.) Keeping them together is
/// what makes `bodyLocalBinding` below sound.
let enterCallableBody env =
    { env with
        OuterScope = Map.foldBack Map.add env.Variables env.OuterScope
        InCallableBody = true
        DenseAscription = false
        RandContextWidth = None }

/// Is the body being typed a DECLARATION's own -- a top-level function's or a nested
/// one's (formalism 4.3: a function declared in a block is generic as a top-level one
/// is) -- and not a kernel's? An open signature variable in it is decided by each call:
/// a result over one keeps the variable's shape (a cast, a comparison, a scalar
/// partner), and what an instance must satisfy is recorded as an obligation.
let typesDeclarationBody (env: TypeEnv) = not env.InLambdaBody || env.InNestedDeclaration

/// The parameter types of the innermost declaration being checked: CurrentSignature
/// without the return type that ends it.
let currentParamTypes (env: TypeEnv) : IRType list =
    if env.CurrentSignature.IsEmpty then [] else List.take (env.CurrentSignature.Length - 1) env.CurrentSignature

/// Was `name` bound INSIDE the callable body currently being inferred?
///
/// `enterCallableBody` snapshots every visible binding into `OuterScope` at the
/// body boundary, and only a NESTED body extends it again -- so `OuterScope` is
/// always the snapshot taken at the INNERMOST enclosing body, and a name absent
/// from it was bound after that boundary. False at module level (no body, so
/// nothing is body-local) and false for a captured outer binding.
///
/// Shadowing reads conservatively: a body-local `let e` that shadows an outer
/// `e` answers false, because the outer name is in the snapshot. Callers use
/// this to opt OUT of an optimization, so a false negative costs efficiency,
/// never correctness.
let bodyLocalBinding (name: string) (env: TypeEnv) =
    env.InCallableBody && not (Map.containsKey name env.OuterScope)

/// Is `name` a CAPTURE of the lambda currently being inferred -- visible here,
/// but bound outside the innermost enclosing body, so `buildCaptures` will put
/// it in the lambda's `Captures`?
///
/// What the capture entry MEANS depends on the binding. A binding of an
/// enclosing body or a top-level block is forwarded by name at every call
/// site (the C++ lane materializes a deferred one at that boundary:
/// collectDeferredKernelCaptures). A MODULE-LEVEL deferred map is not
/// forwarded at all (decision 6, lead rulings L18 and L22): its entry is only
/// the marker "this body names it", and the body reads it privately where it
/// runs, as a named function's body does. A clause that relies on the
/// forwarding asks `capturedMaterializedBinding` below, not this.
///
/// Gated on `InLambdaBody`, NOT `InCallableBody`, because only a lambda has a
/// capture list: a NAMED function's `Captures` is always empty (IRCallable),
/// and the module bindings its body spells are read by name there.
///
/// False at module level, like `bodyLocalBinding` -- there is no body, so a
/// name is neither body-local nor captured.
let capturedOuterBinding (name: string) (env: TypeEnv) =
    env.InLambdaBody && Map.containsKey name env.OuterScope

/// Is `name` a capture the C++ lane MATERIALIZES at the boundary that forwards
/// it -- a `capturedOuterBinding` that is NOT a module-level let
/// (`SharedTables.ModuleLetBinders`)? A module map's capture is a marker,
/// never forwarded (L18, L22), so every clause that treats a capture as
/// already built (a fold that declines to splice its producer,
/// TypeCheckInferReduce.alreadyMaterializedLet; a join leg that splices a copy
/// instead of keeping the name, TypeCheckInfer.inferReductionJoin) reads a
/// captured module let exactly as a named function's body reads it: the
/// lambda and its named twin get one IR and one cost. A binding of an
/// enclosing body or a top-level block keeps the forwarding reading.
let capturedMaterializedBinding (name: string) (env: TypeEnv) =
    capturedOuterBinding name env
    && not (match Map.tryFind name env.OuterScope with
            | Some vi -> env.Shared.ModuleLetBinders.Contains vi.VarId
            | None -> false)

let registerTypeDef name info (env: TypeEnv) =
    { env with TypeDefs = Map.add name info env.TypeDefs }

/// Register a loaded provider module's struct types and return the binding's
/// module-struct type. The provider's dims/vars structs register as-is; a
/// synthetic top-level struct `name` is added so the binding carries
/// `.dims`/`.vars` fields (e.g. `sample.vars.temp` resolves to the real Array
/// type). Pure (no file IO) -- unit-testable with a mock module; reading `pm`'s file metadata is the caller's concern.
let registerProviderModule (env: TypeEnv) (name: string) (pm: IRModule) : TypeEnv * IRType =
    let envS =
        pm.Types |> List.fold (fun e td ->
            match td with
            | IRTDStruct (n, fields) -> registerTypeDef n (TDIStruct (n, [], fields, [])) e
            | IRTDEnumIdx (n, idx, values) ->
                // Provider-synthesized column enums (CSV headered mode):
                // registration folds string-literal column subscripts to
                // ordinals at dispatchAppOrIndex. Body is a synthesized
                // surface TypeExpr -- no source declaration exists.
                let bodyExpr =
                    mkExpr noSpan (ExprKind.ExprArrayLit (
                        values |> List.map (fun v ->
                            match v with
                            | EVString s -> mkExpr noSpan (ExprKind.ExprLit (LitString s))
                            | EVInt n -> mkExpr noSpan (ExprKind.ExprLit (LitInt n)))))
                registerTypeDef n (TDIEnumIdx (n, idx, values, TyEnumIdx bodyExpr)) e
            | IRTDIndexType (n, idx) ->
                // Axis types the provider derived from the file, exposed as
                // `<binding>.index.<dim>` (e.g. `Array<Float64 like
                // store.index.y>`) instead of hand-copying an extent that goes
                // stale on regeneration. QUALIFIED ONLY, deliberately: bare
                // names like `time` recur across stores and would clobber
                // last-write-wins in the shared TypeDefs map (alias down with
                // `type Y = store.index.y` if needed). Registered EXACTLY as
                // the provider built it (Tag = None, asserted by
                // NetcdfTests); lowerIndexType stamps a fresh Id per use, unifying on extent match like a hand-written Idx<64>.
                let extentExpr =
                    match idx.Extent with
                    | IRLit (IRLitInt v) -> mkExpr noSpan (ExprKind.ExprLit (LitInt v))
                    | _ -> mkExpr noSpan (ExprKind.ExprLit (LitInt 0L))
                let qualified = $"{name}.index.{n}"
                registerTypeDef qualified (TDIIndexType (qualified, idx, TyIdx extentExpr)) e
            | _ -> e) env
    // Module-struct fields point at the dims/vars struct decls the provider
    // emitted, namespaced "<binding>__dims"/"<binding>__vars" so multiple
    // loads don't clobber each other in this flat TypeDefs map (a clobbered
    // entry silently retypes earlier uses). Bare `n = label` covers providers that emit unsuffixed structs.
    let structNames = pm.Types |> List.choose (function IRTDStruct (n, _) -> Some n | _ -> None)
    let fieldFor (label: string) =
        structNames
        |> List.tryFind (fun n -> n = label || n = $"{name}__{label}")
        |> Option.map (fun n -> (label, IRTNamed n))
    let moduleFields = [fieldFor "dims"; fieldFor "vars"] |> List.choose id
    let moduleStruct = TDIStruct (name, [], moduleFields, [])
    (registerTypeDef name moduleStruct envS, IRTNamed name)


/// Check if a variant type is a pure enum (all constructors have no data)
let isEnumType (env: TypeEnv) (parentName: string) : bool =
    match Map.tryFind parentName env.TypeDefs with
    | Some (TDIVariant (_, _, variants)) -> variants |> List.forall (fun (_, d) -> d.IsNone)
    | _ -> false

let registerVariantTag tag parentName payload (env: TypeEnv) =
    { env with VariantTags = Map.add tag (parentName, payload) env.VariantTags }

/// The identity a declaration of `source` in the module being checked gets
/// (D11): `A.P` in a non-main module `A`, `P` in the main module.
let declIdentity (env: TypeEnv) (source: string) : string =
    Blade.Types.TypeOrigins.identityOf env.ModuleQualifier source

/// Register a LOCAL type declaration under its identity and its source name
/// (a local declaration shadows an imported one of that name, and clears an
/// ambiguity between two imports).
let registerDeclaredTypeDef (source: string) (identity: string) (info: TypeDefInfo) (env: TypeEnv) =
    Blade.Types.TypeOrigins.record identity (defaultArg env.ModuleQualifier "") source
    let env = registerTypeDef identity info env
    let env = if source <> identity then registerTypeDef source info env else env
    { env with
        LocalTypeNames = Map.add source identity env.LocalTypeNames
        ImportedTypeNames = Map.remove source env.ImportedTypeNames
        AmbiguousTypes = Map.remove source env.AmbiguousTypes }

/// The constructor counterpart of registerDeclaredTypeDef.
let registerDeclaredCtor (source: string) (identity: string) parentIdentity payload (env: TypeEnv) =
    Blade.Types.TypeOrigins.record identity (defaultArg env.ModuleQualifier "") source
    let env = registerVariantTag identity parentIdentity payload env
    let env = if source <> identity then registerVariantTag source parentIdentity payload env else env
    { env with
        LocalCtorNames = Map.add source identity env.LocalCtorNames
        ImportedCtorNames = Map.remove source env.ImportedCtorNames
        AmbiguousCtors = Map.remove source env.AmbiguousCtors }

/// Bind an IMPORTED type's bare name by the scope rule (D11): a local
/// declaration wins; one import binds it; a second import of ANOTHER
/// identity makes it ambiguous (BL2010 at a use). `explicitly` (a selective
/// `from M import P`) binds it regardless of earlier imports.
let bindImportedTypeName (source: string) (identity: string) (explicitly: bool) (env: TypeEnv) =
    if Map.containsKey source env.LocalTypeNames then env
    else
        match Map.tryFind identity env.TypeDefs with
        | None -> env
        | Some info ->
            match Map.tryFind source env.ImportedTypeNames, Map.tryFind source env.AmbiguousTypes with
            | _ when explicitly ->
                { env with
                    TypeDefs = Map.add source info env.TypeDefs
                    ImportedTypeNames = Map.add source identity env.ImportedTypeNames
                    AmbiguousTypes = Map.remove source env.AmbiguousTypes }
            | Some prev, _ when prev = identity -> env
            | Some prev, _ ->
                { env with
                    TypeDefs = Map.remove source env.TypeDefs
                    ImportedTypeNames = Map.remove source env.ImportedTypeNames
                    AmbiguousTypes = Map.add source [ prev; identity ] env.AmbiguousTypes }
            | None, Some cands ->
                if List.contains identity cands then env
                else { env with AmbiguousTypes = Map.add source (cands @ [ identity ]) env.AmbiguousTypes }
            | None, None ->
                { env with
                    TypeDefs = Map.add source info env.TypeDefs
                    ImportedTypeNames = Map.add source identity env.ImportedTypeNames }

/// The constructor counterpart of bindImportedTypeName.
let bindImportedCtorName (source: string) (identity: string) (explicitly: bool) (env: TypeEnv) =
    if Map.containsKey source env.LocalCtorNames then env
    else
        match Map.tryFind identity env.VariantTags with
        | None -> env
        | Some tag ->
            match Map.tryFind source env.ImportedCtorNames, Map.tryFind source env.AmbiguousCtors with
            | _ when explicitly ->
                { env with
                    VariantTags = Map.add source tag env.VariantTags
                    ImportedCtorNames = Map.add source identity env.ImportedCtorNames
                    AmbiguousCtors = Map.remove source env.AmbiguousCtors }
            | Some prev, _ when prev = identity -> env
            | Some prev, _ ->
                { env with
                    VariantTags = Map.remove source env.VariantTags
                    ImportedCtorNames = Map.remove source env.ImportedCtorNames
                    AmbiguousCtors = Map.add source [ prev; identity ] env.AmbiguousCtors }
            | None, Some cands ->
                if List.contains identity cands then env
                else { env with AmbiguousCtors = Map.add source (cands @ [ identity ]) env.AmbiguousCtors }
            | None, None ->
                { env with
                    VariantTags = Map.add source tag env.VariantTags
                    ImportedCtorNames = Map.add source identity env.ImportedCtorNames }

/// The identity of the constructor a variant type `parent` declares under
/// the source name `ctor` (None when it declares none).
let ctorIdentityIn (env: TypeEnv) (parent: string) (ctor: string) : string option =
    match Map.tryFind parent env.TypeDefs with
    | Some (TDIVariant (_, _, variants)) ->
        variants |> List.tryPick (fun (cid, _) ->
            if Blade.Types.TypeOrigins.sourceName cid = ctor then Some cid else None)
    | _ -> None

/// The identity of the constructor a SCOPE KEY names (`Red`, `U.Red`, or the
/// identity `A.Red` itself), given the parent type the key resolved to.
/// Constructor source names never contain a dot, so an alias key's source
/// name is the part after its last one.
let ctorIdentityOfKey (env: TypeEnv) (parent: string) (key: string) : string =
    let source =
        if Blade.Types.TypeOrigins.isQualified key then Blade.Types.TypeOrigins.sourceName key
        else
            match key.LastIndexOf '.' with
            | -1 -> key
            | i -> key.Substring(i + 1)
    ctorIdentityIn env parent source |> Option.defaultValue key

/// One transposition, or a one-character insert/delete/substitute -- enough
/// for `pii`/`pi` and `metre`/`meter`, tight enough that an unrelated name
/// never shows up as a suggestion.
let private closeSpelling (a: string) (b: string) =
    if abs (a.Length - b.Length) > 1 then false
    elif a.Length = b.Length then
        let diffs = Seq.zip a b |> Seq.filter (fun (x, y) -> x <> y) |> Seq.toList
        match diffs with
        | [] | [_] -> true
        | [(x1, y1); (x2, y2)] -> x1 = y2 && x2 = y1  // transposition
        | _ -> false
    else
        let short, long = if a.Length < b.Length then a, b else b, a
        // One deletion turns `long` into `short`.
        [0 .. long.Length - 1]
        |> List.exists (fun i -> long.Remove(i, 1) = short)

/// The names of `known` that `name` plausibly misspells.
let spellingCandidates (known: string list) (name: string) : string list =
    let lowered = name.ToLowerInvariant()
    known
    |> List.filter (fun n -> n <> name && (n.ToLowerInvariant() = lowered || closeSpelling n name))
    |> List.distinct
    |> List.sort

/// Names already in scope that a misspelling plausibly meant. Quantities are
/// excluded: suggesting one would only trade BL3015 for BL3011. Shared with
/// the ANNOTATION check in TypeCheck.fs, which raises the same BL3015.
let unitSpellingCandidates (units: Map<string, UnitSig>) (name: string) : string list =
    let units = units |> Map.filter (fun n _ -> n.Contains "." = name.Contains "." && not (n.Contains "'"))
    let structural = Map.toList units |> List.filter (fun (_, s) -> s.Nominal.IsNone) |> List.map fst
    spellingCandidates ((Map.toList unitScaleConstants |> List.map fst) @ structural) name

/// Register a unit declaration in the environment. A `Unit` right-hand side
/// composes names already in scope, so a name that is neither a declared unit
/// nor a scale constant is a hard error (BL3015) -- the old warn-and-fallback
/// minted the declared name as a fresh BASE unit, which typechecks a
/// misspelling into a silently wrong dimension. A terminal-quantity misuse
/// stays BL3011.
let registerUnit (env: TypeEnv) (decl: UnitDecl) : Result<TypeEnv, TypeError> =
    let resolveErr (err: UnitResolveErr) =
        match err with
        | UResolveTerminal q -> QuantityTerminal (q, decl.Name)
        | UResolveUnknown n -> UnknownUnitName (n, decl.Name, unitSpellingCandidates env.Units n)
    let sigResult = unitSigOfDecl env.Units decl |> Result.mapError resolveErr
    sigResult |> Result.map (fun sig' ->
        { env with Units = Map.add decl.Name sig' env.Units })

// 2b. Generalization (needs VarInfo defined above)

/// Collect free inference vars across all variable types in scope.
let freeInferVarsInEnv (subst: Subst) (vars: Map<string, VarInfo>) : Set<int> =
    vars |> Map.fold (fun acc _ info ->
        Set.union acc (freeInferVars subst info.Type)) Set.empty

/// Generalize a type: quantify over inference vars free in the type
/// but NOT free in the environment.
let generalize (subst: Subst) (envVars: Map<string, VarInfo>) (ty: IRType) : TypeScheme =
    let envFree = freeInferVarsInEnv subst envVars
    let tyFree = freeInferVars subst (subst.Resolve ty)
    // A synthesized width-flexible literal variable (round 6,
    // Subst.MarkWideDefault) is ONE binding's width, never a scheme variable.
    let quantified = Set.difference tyFree envFree |> Set.toList |> List.filter (fun v -> not (subst.IsWideDefault v))
    { QuantifiedVars = quantified; Body = subst.Resolve ty }

// 3. Constant Expression Evaluation (for index extents)

// Try to evaluate an AST expression to a compile-time int64.
