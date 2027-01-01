// Zonking: final type resolution. After type checking, remaining IRTInfer
// nodes are either solved-but-unresolved or genuinely unconstrained; zonking
// walks the typed AST, resolves every type through the substitution, and
// defaults leftovers to Float64.
module Blade.Zonk

open Blade.IR
open Blade.Types
open Blade.TypedAst
open Blade.Unify

// Stage-2 rank deduction: closing a satisfied lower bound.

/// The array a satisfied rank lower bound closes to: `k` rank-1 SymNone slots
/// with `label`-derived symbolic extents over a caller-supplied element type.
///
/// Shared by both close sites (checkFunctionDecl's decl close and zonk's
/// auto-close below) so the two cannot drift on slot shape. Extent names are
/// cosmetic (unify never compares extents) but must be unique per close so
/// two independently-closed params never read as the same dimension in
/// emitted C++; `label` is the uniquifier the caller supplies.
let mkDeducedRankArray (freshId: unit -> IRId) (elemTy: IRType) (label: string) (k: int) : IRType =
    let slots =
        List.init k (fun i ->
            { Id = freshId ()
              Rank = 1
              Extent = IRParam ($"__{label}_deduced_n{i}", 0, IRTNat None)
              Symmetry = SymNone
              Tag = None; IxKind = IxKPlain
              Kind = SDimension
              Dependencies = [] })
    mkArrayLike { ElemType = elemTy; IndexTypes = slots; IsVirtual = false; Identity = None }

/// Close the body-only rank deduction (stage 2) over a parameter list: a param
/// whose type is still an unresolved inference var but carries a rank lower
/// bound (accumulated from the body's builtin pins and direct-call demands,
/// max-joined) is pinned to a fresh rank-k array with a free element type.
/// The minimum rank the body forces is the cell rank, since bounds only ever
/// came from this body's own uses. Params with no bound stay fully generic
/// (scalar-or-array polymorphism); params under a `T^k` annotation are
/// governed by their exact arity constraint and are skipped.
///
/// Lives here rather than in TypeCheck so zonk's auto-close (see `zonkType`)
/// can share `mkDeducedRankArray` with it -- Zonk compiles before TypeCheck,
/// which already opens this module.
let closeDeducedRanks (subst: Subst) (builder: IRBuilder) (label: string) (paramTypes: IRType list) : unit =
    paramTypes |> List.iter (fun pt ->
        match subst.Resolve pt with
        | IRTInfer id when (subst.GetArityConstraint id).IsNone ->
            (match subst.GetRankLowerBound(id) with
             | Some k when k > 0 ->
                 // The parameter is generic (formalism 4.3), so its element is too, as the
                 // shape synthesis of an intrinsic makes it (requireArrayArgMinRank): a plain
                 // variable took zonk's Float64, and `un(row) = ve(row)` existed at that
                 // one type.
                 let elem =
                     if subst.IsPolymorphicId id then
                         let e = subst.Fresh()
                         (match e with IRTInfer eid -> subst.MarkPolymorphic eid | _ -> ())
                         e
                     else builder.FreshInferType()
                 // Cannot fail: the var is bound-satisfying by construction
                 // (fresh rank-k array, no arity pin, no occurs possibility,
                 // not a literal var).
                 unify subst pt (mkDeducedRankArray (fun () -> builder.FreshId()) elem label k)
                 |> ignore
             | _ -> ())
        | _ -> ())

let rec zonkType (subst: Subst) (ty: IRType) : IRType =
    let resolved = subst.Resolve ty
    match resolved with
    | IRTInfer n ->
        // Function-boundary HM type variables survive zonking -- IR-phase
        // monomorphization substitutes them at call sites. Other unresolved
        // inference vars default to Float64, except literal vars, which
        // default to their seeded value class so an unpinned `let x = 1`
        // stays Int64 rather than becoming Float64.
        if subst.IsPolymorphicId(n) then resolved
        else
            // Stage-2 rank auto-close, checked before the scalar defaults
            // below. checkFunctionDecl closes declared params; a lambda param
            // (or other straggler) carrying an unsatisfied rank lower bound
            // has no such site -- inferLambda deliberately does not close
            // (it cannot know kernel position; for lambdas used as kernels,
            // buildApplyInfo's array-side fallback closes them with strictly
            // more context). Zonk is that leftover case, and reaching it with
            // a bound in hand is the deduction succeeding, so this is
            // infallible: direct construction + Bind, no unify needed. `T^k`
            // params are skipped, mirroring closeDeducedRanks. The element
            // type takes the same default the scalar arm below would have
            // produced -- a rank bound carries no element information.
            let autoCloseRank =
                if (subst.GetArityConstraint n).IsSome then None
                else subst.GetRankLowerBound(n)
            match subst.GetRowDefault n with
            | Some row when (subst.GetArityConstraint n).IsSome ->
                subst.Bind(n, row)
                row
            | _ ->
            match autoCloseRank with
            | Some k when k > 0 ->
                let mkId () = match (subst.Fresh() : IRType) with IRTInfer i -> i | _ -> 0
                let elem =
                    match subst.GetLiteralDefault(n) with
                    | Some et -> IRTScalar et
                    | None -> IRTScalar ETFloat64
                // The label embeds the var id, so two independently-closed
                // lambdas can never collide on an extent name. Bind makes the
                // close idempotent and globally consistent (every later
                // Resolve of `n` sees this same array) and introduces no new
                // inference var, so "no IRTInfer survives zonking" still holds.
                let arr = mkDeducedRankArray mkId elem $"zonk{n}" k
                subst.Bind(n, arr)
                // Zonk-closed ranks also join the deduced-facts channel so
                // `ide check --json`'s deduced[] shows them too.
                Blade.TypeEnv.DeducedFacts.recordZonkClosedRank n k
                arr
            | _ ->
                match subst.GetLiteralDefault(n) with
                | Some et when subst.IsWideDefault n ->
                    IRTScalar (match et with
                               | ETInt32 | ETInt64 | ETNat32 | ETNat64 -> ETInt64
                               | ETFloat32 | ETFloat64 -> ETFloat64
                               | ETComplex64 | ETComplex128 -> ETComplex128
                               | other -> other)
                | Some et -> IRTScalar et
                // A var passed to a concrete scalar PARAMETER takes its type.
                | None when (subst.GetParamDefault n).IsSome -> IRTScalar (subst.GetParamDefault n).Value
                // A var only ever seen as a SUBSCRIPT is an index: Int64.
                | None when subst.IsIndexDefault n -> IRTScalar ETInt64
                | None -> IRTScalar ETFloat64
    | IRTScalar _ | IRTUnit | IRTNat _ | IRTNamed _ -> resolved
    | IRTTuple ts -> IRTTuple (ts |> List.map (zonkType subst))
    | IRTComputation t -> IRTComputation (zonkType subst t)
    | IRTLoop lt ->
        IRTLoop { lt with
                    ArrayTypes = lt.ArrayTypes |> List.map (zonkType subst)
                    KernelType = lt.KernelType |> Option.map (zonkType subst) }
    | IRTPoly (base', var) -> IRTPoly (zonkType subst base', var)
    // (an open unit nothing decided is no claim: the bare type)
    | IRTUnitAnnotated (inner, units) when units.Open -> IR.dropElemUnits (zonkType subst inner)
    | IRTUnitAnnotated (inner, units) -> IR.unitAnnotate (zonkType subst inner) units
    | IRTIdxTagged (inner, idxRef) -> IRTIdxTagged (zonkType subst inner, idxRef)
    | IRTDist (order, elem, axes) ->
        // ERASURE POINT: Dist<r, T> is a typecheck-time invariant. All
        // Dist-aware checking (order guard, operator dispatch, signature
        // unification) happens during inference, before zonking; downstream
        // of the checker a Dist value IS the tuple of its packed cumulant
        // component arrays, so Lowering/IR/CodeGen never see IRTDist (the
        // CodeGen sentinel arm is the backstop if one leaks).
        let e = zonkType subst elem
        IRTTuple (distComponentTypes order e axes)
    | IRTArrow (slots, ret, identity) ->
        let zonkSlot = function
            | SIdx idx -> SIdx (zonkIndexType subst idx)
            | SIdxVirt idx -> SIdxVirt (zonkIndexType subst idx)
            | SVal ty -> SVal (zonkType subst ty)
        let ret' = zonkType subst ret
        // The value of a range over a string EnumIdx is the array of its labels
        // (LABEL ORDINALS below); only a kernel's operand stays a range.
        (match slots, ret' with
         | [ SIdxVirt ix ], IRTIdxTagged (IRTScalar ETString, IRefNamed _) -> IRTArrow ([ SIdx (zonkIndexType subst ix) ], ret', identity)
         | _ when ret.IsIRTArrow -> IRTArrow (slots |> List.map zonkSlot, ret', identity)
         | _ -> IR.flattenArrayArrow (IRTArrow (slots |> List.map zonkSlot, ret', identity)))
    | IRTGroupKeys (outer, source, enumValues) -> IRTGroupKeys (zonkIndexType subst outer, zonkIndexType subst source, enumValues)

/// (Extents are IRExpr, not IRType.) An unnamed axis of a lambda parameter that
/// only ever meets the labels of one integer EnumIdx takes its name.
and zonkIndexType (subst: Subst) (idx: IRIndexType) : IRIndexType =
    if idx.Tag.IsSome || idx.IxKind <> IxKPlain then idx
    else match subst.LabelAxisName idx.Id with Some name -> { idx with Tag = Some name } | None -> idx

/// An array type with the axes that count labels named (Subst.LabelAxisName).
let internal nameLabelAxes (subst: Subst) (at: IRArrayType) : IRType =
    mkArrayLike { at with IndexTypes = at.IndexTypes |> List.map (zonkIndexType subst) }

/// Zonk a TypedParam
let zonkParam (subst: Subst) (p: TypedParam) : TypedParam =
    { p with Type = zonkType subst p.Type }

/// Zonk a TypedVarInfo
let zonkVarInfo (subst: Subst) (v: TypedVarInfo) : TypedVarInfo =
    { v with Type = zonkType subst v.Type }

// ---------------------------------------------------------------------------
// SUBSCRIPT POSITIONS AND GUARDS (formalism 3.10), applied while zonking --
// the one walk that sees every node with its final type.
//
// POSITIONS. Arithmetic on an index value is a POSITION (a plain integer),
// never an index value: `i + 3` with `i : Nat<X>` is not proven to lie in X.
// The node is TYPED `Nat<X>` all the same -- inferArithType gives a position
// its left operand's type, annotated or not (G289), and an unannotated
// kernel parameter's node takes the variable that becomes `Nat<X>` -- so
// the type is no proof: the guard below trusts no type at all, only a
// closed PROVEN list (once that typing let `u(i + 3)` read past u).
//
// GUARDS. A subscript into a slot of a NAMED index type is either PROVEN or
// CHECKED. Proven is a closed list: an integer literal (judged at compile
// time), a bare VARIABLE of exactly that index type that is not bound to an
// unproven value (a lambda parameter a RANGE feeds -- RangeFedParams; every
// other lambda parameter receives data -- a function parameter -- its
// callers are coerced, see below -- or a let of a proven value), an index
// cast or guard already emitted, and a halo window read. EVERYTHING else --
// a position, a plain Int64, a `Nat<_>` wildcard, an `if` / `match` / block,
// an element read out of an index-typed array, a call -- is wrapped in a
// BL8006 guard `0 <= k < extent`, against the static extent or, for a
// runtime extent, `extents(A)` of the array variable. The same guard is
// applied to an argument meeting a `Nat<I>` PARAMETER of a direct call when
// it is not proven (a function's calls to itself are typed before its
// parameter is pinned, so the call judgment's eager coercion misses them).
//
// Stand-downs: compiler-synthesized buffers and indices (`__` names: `let
// rec` prefix buffers, reduce desugars, element-bound loops, and the AD
// sweeps, whose `__hi + offset` walks run over loop bounds already shrunk by
// the halo -- GradSweeps' interior loop) and keyed / compact / ragged slots.
//
// ANONYMOUS SLOTS (G192 (1), user decision 2026-11-09): a plain slot with NO
// named index type is guarded exactly the same way -- proven or checked. It
// carries no nominal tag, so its proof list is shorter (provenForAnonSlot):
// an integer literal, a lambda parameter a RANGE whose static bounds lie
// inside the slot's static extent feeds, or a proven value of a NAMED index
// type whose static extent fits; an anonymous-tagged value is never proof
// (an anonymous ascription `(5 : Idx<3>)` is not checked). The extent is the
// static one, else the array's own `extents` read off the variable, the pack
// element, or the variable a VIEW chain `a(i)(j)` starts from; an array
// expression with none of those (a call result, an `if` of arrays) is bound
// ONCE before the read (zonkExpr's TExprIndex / TExprApp arms) so its extent
// can be read without evaluating it twice.
// ---------------------------------------------------------------------------

/// Per-zonk context: a fresh-id source for guards that must bind their index
/// (an impure one), the let-bound variables that hold UNPROVEN values, and the
/// static extent of a named index type (for call-argument guards, where the
/// function type carries only the tag).
type SubscriptGuardCtx = {
    FreshId: unit -> IRId
    /// Is this `__` name one the COMPILER minted, not one the author wrote
    /// (IRBuilder.IsCompilerName, G409)? The only reading of the prefix here.
    IsCompilerName: string -> bool
    Positions: System.Collections.Generic.HashSet<IRId>
    /// The user variables some statement of the module assigns (TypeCheck.
    /// assignedUserVariables): evaluating a call may change one.
    Assigned: System.Collections.Generic.HashSet<IRId>
    IndexExtent: string -> int64 option
    /// The RUNTIME extent of a named index type whose extent is a program
    /// binding (`type RegionIdx = Idx<nr>` over a plain `let nr = ...`): the
    /// binding, as a variable reference the guard can compare against. The
    /// fallback when `IndexExtent` has no static value -- the named-function
    /// kernel's twin of a lambda kernel's `extents(A)` fallback.
    IndexExtentVar: string -> (string * IRId * IRType) option
    /// The kernel parameters noteDataKernelParams marked: unproven AND exempt
    /// from the `__`-name stand-down (they carry user data).
    DataVars: System.Collections.Generic.HashSet<IRId>
    /// Uses of an integer EnumIdx value zonk cannot read faithfully
    /// (intEnumEdges), reported by TypeCheck.checkModule as BL4003.
    EnumKeyErrors: System.Collections.Generic.List<Blade.Ast.Span * string>
    /// The labels of a STRING-valued EnumIdx, in declaration (= ordinal)
    /// order; None for any other type name.
    EnumLabels: string -> string list option
    /// The keys of an INTEGER-valued EnumIdx, in declaration (= ordinal)
    /// order; None for any other type name.
    EnumKeys: string -> int64 list option
    /// The EnumIdx a static mask chose the values of `tag` among (SharedTables.KeptEnums).
    KeptFrom: string -> string option
    /// Lambda parameters a RANGE operand feeds (`method_for(range<I>) <@>
    /// lambda(i) -> ..`), collected over the whole module before zonk
    /// (TypeCheck.rangeFedLambdaParams). Every OTHER user lambda parameter of
    /// an index type is unproven -- a mask predicate, a sort key, a `>>@`
    /// stage, a kernel over a key column all receive DATA.
    RangeFedParams: System.Collections.Generic.HashSet<IRId>
    /// The STATIC value bounds `[lo, hi)` of the range-fed parameters whose
    /// range has them (TypeCheck.rangeFedLambdaParamsWithBounds): the only
    /// proof an ANONYMOUS slot accepts besides a literal (G192 (1)).
    RangeFedBounds: System.Collections.Generic.Dictionary<IRId, int64 * int64>
    /// The compiler's own COORDINATES (G192 (2)): the `__`-named loop
    /// variables of a TStmtForIn and `__`-named lambda parameters, recorded
    /// at their binders -- never a let (a let holds a value: a hoisted call,
    /// a reduction result) and never a user binder a compiler pass renamed
    /// (isUserProvenanceName).
    CoordVars: System.Collections.Generic.HashSet<IRId>
    /// Calls the checker REPLACED after typing them (SharedTables.ArrowRetargets,
    /// by node): a call handing an array to an arrow parameter is the call of
    /// that declaration's array instance. Zonked in place of the original.
    Retargets: System.Collections.Generic.Dictionary<TypedExpr, TypedExpr>
    /// Arrow applications whose head turned out an array (TypeEnv.
    /// ArrowSubscripts, by HEAD node): the subscript each is, zonked -- and
    /// guarded -- in place of the application.
    Subscripts: System.Collections.Generic.Dictionary<TypedExpr, TypedExpr>
    /// The grouping (`gk`, the bare group_keys name) a `group_by` result's
    /// OUTER slot came from, by that slot's id (SharedTables.GroupOuters): what
    /// its group count, each group's length and its key type are read from.
    GroupOuter: IRId -> TypedExpr option
    /// THE PROVEN BINDERS (formalism 3.10's closed list, G475): a user variable
    /// is a proven index only when its binder was GIVEN proof at one of the
    /// sites that may give it -- a named function's parameter (its callers are
    /// judged), a lambda parameter a range feeds, a TStmtForIn loop variable,
    /// a single-name `let` of a proven value, a match arm binding a proven
    /// variable whole. Every other binder -- a match pattern's binders over a
    /// computed scrutinee, a destructured leaf, a data-fed parameter, and any
    /// binding form added later -- is unproven by default (fail closed).
    /// Compiler-synthesized `__` names keep their own stand-down.
    Proven: System.Collections.Generic.HashSet<IRId>
    /// The variables of a STRING EnumIdx type that hold their label's ORDINAL
    /// (LABEL ORDINALS below): the kernel parameters TypeCheck.
    /// labelOrdinalParams answers, and the `let` names zonkBinding adds.
    LabelOrdinals: System.Collections.Generic.HashSet<IRId>
}

/// A USER index type's values (a compiler tag -- a halo window, a `__`
/// buffer's own index -- belongs to the machinery that made it).
let private userIndexValue (t: IRType) =
    match t with
    | IRTIdxTagged (IRTScalar (ETInt32 | ETInt64), IRefNamed tag) -> not (tag.StartsWith "__")
    | IRTIdxTagged (IRTScalar (ETInt32 | ETInt64), IRefAnon _) -> true
    | _ -> false

let subscriptGuardCtx =
    new System.Threading.ThreadLocal<SubscriptGuardCtx option>(fun () -> None)

/// The integer an UNTAGGED integer slot or value holds: `Int64`, `Int32`, or
/// `Nat<_>`, which carries no more of a promise than they do (formalism 3.10).
let untaggedInt (t: IRType) : ElemType option =
    match IR.stripUnits t with
    | IRTScalar ((ETInt64 | ETInt32 | ETNat32 | ETNat64) as et)
    | IRTIdxTagged (IRTScalar ((ETInt64 | ETInt32 | ETNat32 | ETNat64) as et), IRefAny) -> Some et
    | _ -> None

/// Is every key its own position (`EnumIdx<[0, 1, 2]>`)? Then a value of the
/// type and the integer it stands for are one number.
let keysArePositions (keys: int64 list) : bool =
    keys |> List.indexed |> List.forall (fun (i, k) -> int64 i = k)

// ---------------------------------------------------------------------------
// LABEL ORDINALS (formalism 3.10: an EnumIdx value is a WRITTEN VALUE).
//
// A value of a string EnumIdx `P` is typed as text, and a cell of an
// `Array<P like I>` holds its label. The one place a value of P is NOT stored
// is the index a `range<P>` hands its kernel (or a halo window over P reads):
// the loop counts ordinals. Such a variable is kept as the ordinal -- an Int64
// carrying P's tag -- and `zonkExpr` turns each USE of it into a read of P's
// label table at it, `["a", "b"](i)` (labelRead). A subscript of a slot of P
// takes the ordinal back out (labelSubscripts), so it is direct and unguarded;
// `==` against a label or another ordinal compares ordinals (labelEdges); every
// other use -- printing, a result cell, an argument, a match -- meets the text.
//
// A range over P that feeds no such parameter (bound to a name, sorted, handed
// to a kernel that is also applied to a column) is the array of P's labels.
// ---------------------------------------------------------------------------

/// The labels of the string EnumIdx a type is a value of, with its name. The
/// inner type is text for a label and Int64 for its ordinal.
let private labelsOfTag (tag: string) : string list option =
    subscriptGuardCtx.Value |> Option.bind (fun ctx -> ctx.EnumLabels tag)
[<return: Struct>]
let private (|LabelType|_|) (t: IRType) =
    match IR.stripUnits t with
    | IRTIdxTagged (IRTScalar ETString, IRefNamed tag) ->
        (match labelsOfTag tag with
         | Some labels -> ValueSome (tag, labels)
         | None -> ValueNone)
    | _ -> ValueNone

let private ordinalType (tag: string) = IRTIdxTagged (IRTScalar ETInt64, IRefNamed tag)

/// `t` with a label type replaced by its ordinal's.
let private asOrdinalType (t: IRType) =
    match t with
    | LabelType (tag, _) -> ordinalType tag
    | _ -> t

/// P's labels as an array over P.
let private labelTable (span: Blade.Ast.Span) (tag: string) (labels: string list) : TypedExpr =
    let labelTy = IRTIdxTagged (IRTScalar ETString, IRefNamed tag)
    let id = match subscriptGuardCtx.Value with Some ctx -> ctx.FreshId () | None -> 0
    let at : IRArrayType =
        { ElemType = labelTy
          IndexTypes =
            [ { Id = id; Rank = 1; Extent = IRLit (IRLitInt (int64 labels.Length))
                Symmetry = SymNone; Tag = Some tag; Kind = SDimension; IxKind = IxKPlain
                Dependencies = [] } ]
          IsVirtual = false
          Identity = None }
    mkTypedSpan (TExprArrayLit (labels |> List.map (fun s -> mkTypedSpan (TExprLit (Blade.Ast.LitString s)) labelTy span), at))
                (mkArrayLike at) span

/// The label at an ordinal of P.
let private labelRead (tag: string) (labels: string list) (ordinal: TypedExpr) : TypedExpr =
    mkTypedSpan (TExprIndex (labelTable ordinal.Span tag labels, [ ordinal ], None))
                (IRTIdxTagged (IRTScalar ETString, IRefNamed tag)) ordinal.Span

/// A labelRead: the type's name and labels, and the ordinal. No user expression
/// has the shape: a subscript typed as an ordinal is made only here.
[<return: Struct>]
let private (|LabelRead|_|) (e: TypedExpr) =
    match e.Kind, e.Type with
    | TExprIndex ({ Kind = TExprArrayLit _ }, [ { Type = IntTaggedIndex t } as ordinal ], _), LabelType (tag, labels) when t = tag ->
        ValueSome (tag, labels, ordinal)
    | _ -> ValueNone

/// `==` / `!=` of an ordinal's label against a label of the type, or against
/// another such ordinal: labels are distinct, so equal ordinals are equal labels.
let private labelEdges (e: TypedExpr) : TypedExpr =
    match e.Kind with
    | TExprBinOp (Blade.Ast.Elementwise, ((Blade.Ast.OpEq | Blade.Ast.OpNeq) as op), l, r) ->
        let literal (labels: string list) tag (x: TypedExpr) =
            match x.Kind with
            | TExprLit (Blade.Ast.LitString s) ->
                labels |> List.tryFindIndex ((=) s)
                |> Option.map (fun k -> mkTypedSpan (TExprLit (Blade.Ast.LitInt (int64 k))) (ordinalType tag) x.Span)
            | _ -> None
        let ordinals =
            match l, r with
            | LabelRead (tl, _, ol), LabelRead (tr, _, ord) when tl = tr -> Some (ol, ord)
            | LabelRead (t, labels, ol), _ -> literal labels t r |> Option.map (fun k -> (ol, k))
            | _, LabelRead (t, labels, ord) -> literal labels t l |> Option.map (fun k -> (k, ord))
            | _ -> None
        (match ordinals with
         | Some (a, b) -> { e with Kind = TExprBinOp (Blade.Ast.Elementwise, op, a, b) }
         | None -> e)
    | _ -> e

/// The tag each coordinate a range hands its kernel carries, one per parameter
/// it feeds (TypeLower.iterationComponentTypes).
let private rangeComponentTags (ixs: IRIndexType list) : string option list = ixs |> List.collect coordinateTags

/// The lambda an apply's operands feed: its kernel, or a composition's first stage.
let fedLambda (info: TypedApplyInfo) : TypedLambdaInfo option =
    let rec first (e: TypedExpr) =
        match e.Kind with
        | TExprCompose (_, l, _) -> first l
        | TExprObjectFor o -> first o.Kernel
        | TExprReynolds (k, _) -> first k
        | TExprLambda li -> Some li
        | _ -> None
    first (if info.IsComposeApply then info.Loop else info.Kernel)

/// An operand's leaves: a zip's members apart, anything else itself.
let rec private operandLeaves (a: TypedExpr) : TypedExpr list =
    match a.Kind with
    | TExprZip es -> es |> List.collect operandLeaves
    | _ -> [ a ]

/// What feeds each parameter of an apply's lambda (fedLambda), by operand (a
/// zip's members apart): the operand, the parameters it fills, and for a range
/// their coordinate tags (None: it hands over data). None when the counts do not
/// line up.
let operandFeeds (info: TypedApplyInfo) : (TypedExpr * TypedParam list * string option list option) list option =
    let feeds =
        info.Arrays |> List.collect operandLeaves |> List.map (fun a ->
            match a.Kind with
            | TExprRange ixs -> (a, Some (rangeComponentTags ixs))
            | _ -> (a, None))
    let width = function (_, Some (tags: string option list)) -> tags.Length | _ -> 1
    match fedLambda info with
    | Some li when li.Params.Length = List.sumBy width feeds ->
        feeds
        |> List.mapFold (fun rest f ->
            let ps, rest = List.splitAt (width f) rest
            ((fst f, ps, snd f), rest)) li.Params
        |> fst |> Some
    | _ -> None

/// Is `a` a range with a coordinate over a string EnumIdx?
let private isLabelRange (a: TypedExpr) =
    match a.Kind with
    | TExprRange ixs -> rangeComponentTags ixs |> List.exists (fun t -> t |> Option.bind labelsOfTag |> Option.isSome)
    | _ -> false

let private holdsOrdinal (vid: IRId) =
    match subscriptGuardCtx.Value with
    | Some ctx -> ctx.LabelOrdinals.Contains vid
    | None -> false

/// The type of a range operand whose kernel takes ordinals.
let private asOrdinalRangeType (t: IRType) =
    match t with
    | IRTArrow (slots, elem, identity) ->
        let virtualSlot = function SIdx ix -> SIdxVirt ix | s -> s
        IRTArrow (slots |> List.map virtualSlot, asOrdinalType elem, identity)
    | _ -> t

let private taggedIndexInner (t: IRType) =
    match t with
    | IRTIdxTagged (IRTScalar (ETInt32 | ETInt64) as inner, (IRefNamed _ | IRefAnon _)) -> Some inner
    | _ -> None

/// A kernel parameter carrying index-typed DATA (noteDataKernelParams) is
/// never a compiler-owned walk, whatever its name: the eta wrapper a named
/// kernel becomes names its parameters `__k..`.
let private isDataVar (vid: IRId) =
    match subscriptGuardCtx.Value with
    | Some ctx -> ctx.DataVars.Contains vid
    | None -> false

/// A name under the reserved `__` prefix that the author wrote (G409): an
/// ordinary user name to every rule below.
let private isWrittenReservedName (name: string) =
    name.StartsWith "__"
    && (match subscriptGuardCtx.Value with
        | Some ctx -> not (ctx.IsCompilerName name)
        | None -> false)

/// The AD sort-as-permutation key's parameters (GradExpand).
let private isSortPermutationKey (name: string) =
    (name = "__spk" || name = "__spi") && not (isWrittenReservedName name)

/// A `__` name a compiler pass gave a USER binder (G192 (2)): it keeps the
/// user binder's provenance, so its subscripts are judged as the original
/// was. The AD inliner's `__in<n>_<name>` (callee locals and expression-bound
/// parameters; nested inlines stack the prefix -- a compiler name under it,
/// `__in3___h5`, stays the compiler's), the AD map lowering's loop variable
/// `__mi<n>` and the partial-fold lowering's `__pf<n>` (each replaces a user
/// kernel parameter), the fused pipeline stage parameter `__fs<n>`
/// (GradFusion) and the unrolled pack parameter `__pk<n>` (GradPackUnroll).
/// A `__` name the author wrote is a user binder outright (G409).
[<TailCall>]
let rec internal isUserProvenanceName (name: string) : bool =
    if isWrittenReservedName name then true else
    let m = System.Text.RegularExpressions.Regex.Match(name, "^__in[0-9]+_(.+)$")
    if m.Success then
        let rest = m.Groups[1].Value
        not (rest.StartsWith "__") || isUserProvenanceName rest
    else System.Text.RegularExpressions.Regex.IsMatch(name, "^__(mi|pf|fs|pk)[0-9]+$")

/// A compiler-owned ARRAY: a `__` name that is not a user array a pass
/// renamed -- the inliner's `__in<n>_<name>`, the checkpoint replay
/// snapshot `__cp<n>` (a copy of a user array, GradSweeps).
let private isCompilerArrayName (name: string) : bool =
    name.StartsWith "__"
    && not (isUserProvenanceName name)
    && not (System.Text.RegularExpressions.Regex.IsMatch(name, "^__cp[0-9]+$"))

/// Product induction owns its complete key, not the user-written slice
/// subscripts after it. Carry the number of SUBSCRIPT ARGUMENTS (one for a
/// sparse tuple key, arity for dense/ring storage) across AST rechecking.
/// The doubled compiler prefix distinguishes this from scalar recursion names.
let internal recDomainBufferName (keyArgs: int) (suffix: string) =
    $"{IR.recUninitBufferPrefix}__domain_key{keyArgs}_{suffix}"

/// Recursion buffers own only their leading coordinates. Row views and
/// snapshots expose ordinary slice axes. Other synthetic arrays retain the
/// existing whole-read exemption. These are typechecker names, not emitted
/// C++ locals; CodeGen's per-program name table handles them as bindings.
[<TailCall>]
let rec private recOwnedSubscripts (name: string) : int option =
    if not (name.StartsWith "__") || isWrittenReservedName name then None else
    // AD inlining may rename the buffer too; retain its slice boundary.
    let inlined = System.Text.RegularExpressions.Regex.Match(name, "^__in[0-9]+_(.+)$")
    if inlined.Success then recOwnedSubscripts (inlined.Groups[1].Value)
    elif name.StartsWith (IR.recUninitBufferPrefix + "__domain_key") then
        let m = System.Text.RegularExpressions.Regex.Match(name, "^__recu___domain_key([0-9]+)_")
        match System.Int32.TryParse(m.Groups[1].Value) with
        | true, n when m.Success && n > 0 -> Some n
        | _ -> Blade.Failure.internalError "zonk" "invalid product recursion key boundary"
    elif name.StartsWith "__lagpart_"
         || System.Text.RegularExpressions.Regex.IsMatch(name, "^__(lag[0-9]+|snap_[0-9]+|zs[0-9]+)_") then Some 0
    elif name.StartsWith IR.recUninitBufferPrefix || name.StartsWith "__rec_" || name.StartsWith "__ring_" then Some 1
    else None

/// A subscript the compiler's own walk owns (G192 (2)): a COORDINATE -- a
/// `__` loop variable or lambda parameter (CoordVars), not data, not a
/// renamed user binder -- or that coordinate plus / minus an integer
/// literal (the halo sweeps' `__hi + offset`). It used to be any expression
/// MENTIONING a `__` name, which also exempted a value a coordinate merely
/// reads (`table(Int64(floor(a(__ci))))`), a hoisted call result (`__hc`),
/// a reduction result (`__red`) and every renamed user binder (Codex review
/// of G192 (2)).
let rec private mentionsReservedName (e: TypedExpr) : bool =
    let coord (name: string) (vid: IRId) =
        name.StartsWith "__" && not (isUserProvenanceName name) && not (isDataVar vid)
        && (match subscriptGuardCtx.Value with
            | Some ctx -> ctx.CoordVars.Contains vid
            | None -> true)
    let isLit (x: TypedExpr) =
        match x.Kind with
        | TExprLit (Blade.Ast.LitInt _) -> true
        | TNegIntLit _ -> true
        | _ -> false
    match e.Kind with
    | TExprVar (name, vid, _) -> coord name vid
    | TExprBinOp (Blade.Ast.Elementwise, (Blade.Ast.OpAdd | Blade.Ast.OpSub), ({ Kind = TExprVar (name, vid, _) }), c) when isLit c -> coord name vid
    | TExprBinOp (Blade.Ast.Elementwise, Blade.Ast.OpAdd, c, ({ Kind = TExprVar (name, vid, _) })) when isLit c -> coord name vid
    | TExprBlock ([], Some f) -> mentionsReservedName f
    | _ -> false

/// The static value bounds `[lo, hi)` of a position (G192 (2)): a bounded
/// variable (a range-fed lambda parameter, a literal-bounded loop variable),
/// or one plus / minus an integer literal, shifted without wrapping (an
/// overflowing shift has no bounds).
let rec private positionBounds (e: TypedExpr) : (int64 * int64) option =
    let lit (x: TypedExpr) =
        match x.Kind with
        | TExprLit (Blade.Ast.LitInt v) -> Some v
        | TNegIntLit v -> Some (-v)
        | _ -> None
    let shift (b: (int64 * int64) option) (c: int64) =
        b |> Option.bind (fun (lo, hi) ->
            let lo' = bigint lo + bigint c
            let hi' = bigint hi + bigint c
            if lo' < bigint System.Int64.MinValue || hi' > bigint System.Int64.MaxValue then None
            else Some (int64 lo', int64 hi'))
    match e.Kind with
    | TExprVar (_, vid, _) ->
        (match subscriptGuardCtx.Value with
         | Some ctx when not (ctx.Positions.Contains vid) ->
             (match ctx.RangeFedBounds.TryGetValue vid with
              | true, b -> Some b
              | _ -> None)
         | _ -> None)
    | TExprBinOp (Blade.Ast.Elementwise, Blade.Ast.OpAdd, x, c) when (lit c).IsSome -> shift (positionBounds x) (lit c).Value
    | TExprBinOp (Blade.Ast.Elementwise, Blade.Ast.OpAdd, c, x) when (lit c).IsSome -> shift (positionBounds x) (lit c).Value
    | TExprBinOp (Blade.Ast.Elementwise, Blade.Ast.OpSub, x, c) when (lit c).IsSome && (lit c).Value <> System.Int64.MinValue ->
        shift (positionBounds x) (-(lit c).Value)
    | TExprBlock ([], Some f) -> positionBounds f
    | _ -> None

/// A position whose static bounds lie in [0, n) of a slot of static extent n.
let private boundsProve (slotExt: int64 option) (e: TypedExpr) : bool =
    match slotExt, positionBounds e with
    | Some n, Some (lo, hi) -> lo >= 0L && hi <= n
    | _ -> false

let rec private isPureIndexExpr (e: TypedExpr) : bool =
    match e.Kind with
    | TExprVar _ | TExprLit _ -> true
    | TExprBinOp (Blade.Ast.Elementwise, (Blade.Ast.OpAdd | Blade.Ast.OpSub | Blade.Ast.OpMul), l, r) ->
        isPureIndexExpr l && isPureIndexExpr r
    | TExprUnaryOp (Blade.Ast.OpNeg, x) -> isPureIndexExpr x
    | _ -> false

let private isLiteralIndex (e: TypedExpr) =
    match e.Kind with
    | TExprLit (Blade.Ast.LitInt _) -> true
    | TNegIntLit _ -> true
    | _ -> false

let private unprovenVar (vid: IRId) =
    match subscriptGuardCtx.Value with
    | Some ctx -> ctx.Positions.Contains vid
    | None -> false

/// May a VARIABLE be trusted as a proven index? Only one whose binder was
/// given proof (SubscriptGuardCtx.Proven) or a compiler-synthesized `__` name
/// (its desugarer owns it) -- and in either case not one recorded as holding
/// an unproven value (Positions).
let private provenVar (name: string) (vid: IRId) =
    match subscriptGuardCtx.Value with
    | Some ctx ->
        not (ctx.Positions.Contains vid)
        && (ctx.Proven.Contains vid || (name.StartsWith "__" && not (isUserProvenanceName name)))
    | None -> true

/// Give a binder proof (one of the closed list's sites).
let private giveProof (vid: IRId) =
    match subscriptGuardCtx.Value with
    | Some ctx -> ctx.Proven.Add vid |> ignore
    | None -> ()

/// Is `e` PROVEN to be a position of the index type named `tag` (see the
/// section note)? `tag = None` asks "proven for SOME named index type" (a let
/// binding, whose later use decides the slot).
let rec private isProvenIndex (tag: string option) (e: TypedExpr) : bool =
    let tagOk (t: IRType) =
        match t, tag with
        | IRTIdxTagged (_, IRefNamed n), Some want -> n = want
        | IRTIdxTagged (_, IRefNamed _), None -> true
        | IRTIdxTagged (_, IRefAnon _), _ -> true
        | _ -> false
    match e.Kind with
    | TExprLit (Blade.Ast.LitInt _) -> true
    // A negated literal is never a position: as a subscript it is refused at
    // compile time, and as an index-typed VALUE it is `-1`, group_by's
    // "excluded" key -- a `let` holding it is unproven, its reads guarded.
    | TNegIntLit _ -> false
    | TExprVar (name, vid, _) -> tagOk e.Type && provenVar name vid
    // an index cast / subscript guard already emitted
    | TExprBlock (stmts, Some _) when stmts |> List.exists (function
                                        | TStmtExpr { Kind = TExprConstraintCheck (_, "BL8006", _) } -> true
                                        | _ -> false) -> true
    | TExprBlock ([], Some f) -> isProvenIndex tag f
    | TExprApp (f, os) | TExprIndex (f, os, _) when os |> List.forall isLiteralIndex ->
        // a halo window read `w(o)` at a LITERAL offset: the halo machinery
        // owns the position (a computed offset `w(off)` is a position like
        // any other: Codex design review of G192 (1))
        (match f.Type with
         | IRTIdxTagged (_, IRefNamed t) -> t.StartsWith haloWinTagPrefix
         | _ -> false)
    | _ -> false

/// Is `a` PROVEN to lie in an ANONYMOUS plain slot of static extent
/// `slotExt` (G192 (1))? A closed list that trusts no anonymous tag: an
/// integer literal (judged at compile time against a static extent, at run
/// time by the literal arm otherwise); a lambda parameter a range feeds whose
/// static bounds lie in [0, slotExt); a proven value of a NAMED index type
/// whose static extent is at most slotExt.
let rec private provenForAnonSlot (slotExt: int64 option) (a: TypedExpr) : bool =
    boundsProve slotExt a ||
    match a.Kind with
    // a literal is proved inside a static extent only (anonLiteralInExtent's
    // rule); with no static extent the literal arms check it at run time
    | TExprLit (Blade.Ast.LitInt v) ->
        (match slotExt with Some n -> v >= 0L && v < n | None -> true)
    | TExprBlock ([], Some f) -> provenForAnonSlot slotExt f
    // A halo window read at a LITERAL offset in the reach, `w(1)`, by a window
    // PARAMETER whose own demand -- [0, M + Shrink), recorded per parameter
    // with the range bounds -- lies in the slot. A computed offset `w(off)`
    // is not proof (Codex design review), and neither is the halo TAG alone:
    // two anonymous halos with equal offsets share one (Codex diff review
    // round 2: `v(z(0))` over `halo<Idx<5>, [0]>` beside `halo<Idx<3>, [0]>`).
    | TExprApp ({ Kind = TExprVar (_, wid, _) } as f, [ o ]) | TExprIndex ({ Kind = TExprVar (_, wid, _) } as f, [ o ], _) ->
        let offset =
            match o.Kind with
            | TExprLit (Blade.Ast.LitInt v) -> Some v
            | TNegIntLit v -> Some (-v)
            | _ -> None
        match f.Type, offset, subscriptGuardCtx.Value, slotExt with
        | IRTIdxTagged (_, IRefNamed t), Some ov, Some ctx, Some n when t.StartsWith haloWinTagPrefix ->
            (match haloAccessOfTag t, ctx.RangeFedBounds.TryGetValue wid with
             | Some h, (true, (lo, hi)) -> haloOffsetInReach h (int ov) && lo >= 0L && hi <= n
             | _ -> false)
        | _ -> false
    | TExprVar (_, vid, _) when not (unprovenVar vid)
                                 && not (match a.Type with
                                         | IRTIdxTagged (_, IRefNamed t) -> t.StartsWith haloWinTagPrefix
                                         | _ -> false) ->
        match subscriptGuardCtx.Value, slotExt with
        | Some ctx, Some n ->
            (match ctx.RangeFedBounds.TryGetValue vid with
             | true, (lo, hi) -> lo >= 0L && hi <= n
             | _ ->
                 match IR.stripUnits a.Type with
                 | IRTIdxTagged (IRTScalar (ETInt32 | ETInt64), IRefNamed tag) when not (tag.StartsWith "__") ->
                     isProvenIndex (Some tag) a
                     && (match ctx.IndexExtent tag with Some m -> m <= n | None -> false)
                 | _ -> false)
        | _ -> false
    | _ -> false

/// The BL8006 guard around one unproven index `a` against extent `ext`.
let private guardIndex (a: TypedExpr) (ext: TypedExpr) (what: string) : TypedExpr =
    let span = a.Span
    let mk k ty = mkTypedSpan k ty span
    let intTy = IRTScalar ETInt64
    let boolTy = IRTScalar ETBool
    let msg = $"index out of bounds: {what}"
    let guardOn (v: TypedExpr) =
        let cond =
            mk (TExprBinOp (Blade.Ast.Elementwise, Blade.Ast.OpAnd,
                            mk (TExprBinOp (Blade.Ast.Elementwise, Blade.Ast.OpLe, mk (TExprLit (Blade.Ast.LitInt 0L)) intTy, v)) boolTy,
                            mk (TExprBinOp (Blade.Ast.Elementwise, Blade.Ast.OpLt, v, ext)) boolTy)) boolTy
        TStmtExpr (mk (TExprConstraintCheck (cond, "BL8006", msg)) IRTUnit)
    if isPureIndexExpr a then
        mk (TExprBlock ([ guardOn a ], Some a)) a.Type
    else
        match subscriptGuardCtx.Value with
        | Some ctx ->
            let vid = ctx.FreshId ()
            let name = $"__sub{vid}"
            let v = mk (TExprVar (name, vid, None)) a.Type
            let tb : TypedBinding = {
                Name = name; VarId = vid; Type = a.Type
                Identity = None; IsMutable = false; IsLetMut = false; Ascribed = false; Value = a
                SubBindings = []; Destructure = DSPositional; PostChecks = []; ErasedType = None }
            mk (TExprBlock ([ TStmtLet tb; guardOn v ], Some v)) a.Type
        | None ->
            Blade.Failure.internalError "zonk" "an impure subscript needs a guard binding, but zonk ran without a SubscriptGuardCtx (only TypeCheck.checkModule may zonk a module)"

/// A slot the guard understands: a plain, dense, one-coordinate slot of a
/// user-NAMED index type.
let private guardableSlot (ix: IRIndexType) : string option =
    match ix.Tag with
    | Some tag when not (tag.StartsWith "__") && ix.IxKind = IxKPlain && ix.Symmetry = SymNone && ix.Rank <= 1 ->
        Some tag
    | _ -> None

/// Is the type of a subscript OPEN where its read is judged (gap G750): a
/// generic one (`i: S`, a cell of an `ix: S^1`, the parameter of a lambda bound
/// in a block), or a bare `Nat`? Each instance decides it, and no guard is
/// placed after zonk, so it is judged here, as the integer a subscript is.
let private isOpenIndexType (t: IRType) =
    match IR.stripUnits t with
    | IRTInfer _ | IRTNat _ -> true
    | _ -> false

/// A halo window's read `w(1)` whose own type is still open: the halo machinery
/// owns the position (subscriptClassOrRangeError's rule), and nothing here says
/// what it reads. A head that is itself open is no window: a window is read only
/// in the kernel its halo feeds, where it is typed (a call that hands one to an
/// open parameter is refused), so `c(0)` of an open `c` is a call, and its answer
/// a position like any other (gap G786).
let private isOpenWindowRead (a: TypedExpr) =
    match a.Kind, IR.stripUnits a.Type with
    | (TExprApp (w, [ _ ]) | TExprIndex (w, [ _ ], _)), IRTInfer _ ->
        (match w.Type with
         | IRTIdxTagged (_, IRefNamed t) -> t.StartsWith haloWinTagPrefix
         | _ -> false)
    | _ -> false

/// A STRING key subscripting a string-valued EnumIdx slot -- a cell of a
/// foreign-key column `Array<RegionIdx like StationIdx>` read as
/// `region_weight(r)` -- is mapped to its ORDINAL here, where its final type
/// is known (the kernel parameter carrying it was still open when the
/// subscript was typed). A literal label is folded at type-check time
/// (TypeCheckSupport.foldEnumIdxLabels); this is its run-time twin, built
/// from ordinary nodes both lanes already evaluate:
///     { let __ek = key; check(__ek == l0 || ... , BL8006);
///       if __ek == l0 then 0 else if ... else n-1 }
/// A key outside the label set aborts (BL8006) instead of reading some cell.
///
/// An INTEGER-valued EnumIdx (the D2 ruling) maps the same way: its
/// subscripts are KEYS, so a computed integer subscript -- foreign-key data,
/// a plain Int64 -- is looked up among the keys, and one that is none of
/// them aborts with BL8006. A literal key was folded at type-check time; a
/// PROVEN index (an iteration index of `range<R>`, which counts positions, or
/// an emitted guard) is already a position and is read as one.
let private enumKeyOrdinal (ix: IRIndexType) (a: TypedExpr) : TypedExpr option =
    let isStringKey =
        match IR.stripUnits a.Type with
        | IRTIdxTagged (IRTScalar ETString, _) | IRTScalar ETString -> true
        | _ -> false
    // A value OF the integer EnumIdx type is a key whose representation is
    // already its POSITION (intEnumEdges: literals, data cells and casts
    // convert on the way in), so only a PLAIN integer is a key to look up.
    // (`Nat<_>` declines to name the type, so its value is a plain integer too;
    // and so is one whose type is open: a call hands a generic parameter a
    // value of R as its key, `Int64(r)`, and an array of them makes the callee
    // an instance typed over R, GOKeyObserve.)
    let isOpen = isOpenIndexType a.Type && not (isOpenWindowRead a) && not (mentionsReservedName a)
    let isIntValue = isOpen || (untaggedInt a.Type).IsSome
    let keyLabels (ctx: SubscriptGuardCtx) (tag: string) : (TypedExpr -> TypedExpr) list option =
        if isStringKey then
            ctx.EnumLabels tag
            |> Option.map (List.map (fun s -> fun (v: TypedExpr) -> mkTypedSpan (TExprLit (Blade.Ast.LitString s)) v.Type a.Span))
        elif isIntValue && not a.Kind.IsTExprWildcard then
            ctx.EnumKeys tag
            |> Option.map (List.map (fun k -> fun (v: TypedExpr) ->
                mkTypedSpan (TExprLit (Blade.Ast.LitInt k)) (if isOpen then IRTScalar ETInt64 else v.Type) a.Span))
        else None
    // A value of the integer EnumIdx a static mask chose among, into the axis of the values it kept
    // (decision G1008): it is a POSITION of that EnumIdx, looked up among the kept positions.
    let keptPositions =
        match subscriptGuardCtx.Value, ix.Tag, IR.stripUnits a.Type with
        | Some ctx, Some tag, IntTaggedIndex parent when parent <> tag && ctx.KeptFrom tag = Some parent ->
            (match ctx.EnumKeys tag, ctx.EnumKeys parent with
             | Some kept, Some all ->
                 kept |> List.map (fun k -> fun (v: TypedExpr) -> mkTypedSpan (TExprLit (Blade.Ast.LitInt (int64 (List.findIndex ((=) k) all)))) v.Type a.Span)
                 |> Some
             | _ -> None)
        | _ -> None
    // ... and a kept value into the whole axis: its place there, with nothing to check.
    let widened =
        match subscriptGuardCtx.Value, ix.Tag, IR.stripUnits a.Type with
        | Some ctx, Some tag, IntTaggedIndex own when own <> tag && ctx.KeptFrom own = Some tag ->
            (match ctx.EnumKeys own, ctx.EnumKeys tag with
             | Some kept, Some all when not kept.IsEmpty ->
                 let mk k ty = mkTypedSpan k ty a.Span
                 let intTy = IRTScalar ETInt64
                 let vid = ctx.FreshId ()
                 let name = $"__ek{vid}"
                 let v = mk (TExprVar (name, vid, None)) a.Type
                 let place k = mk (TExprLit (Blade.Ast.LitInt (int64 (List.findIndex ((=) k) all)))) intTy
                 let tb : TypedBinding = {
                     Name = name; VarId = vid; Type = a.Type
                     Identity = None; IsMutable = false; IsLetMut = false; Ascribed = false; Value = a
                     SubBindings = []; Destructure = DSPositional; PostChecks = []; ErasedType = None }
                 let last = kept.Length - 1
                 let ordinal =
                     List.foldBack (fun (i, k) (rest: TypedExpr) ->
                         let here = mk (TExprBinOp (Blade.Ast.Elementwise, Blade.Ast.OpEq, v, mk (TExprLit (Blade.Ast.LitInt (int64 i))) v.Type)) (IRTScalar ETBool)
                         mk (TExprIf (here, place k, rest)) intTy) (List.indexed kept |> List.take last) (place kept[last])
                 Some (mk (TExprBlock ([ TStmtLet tb ], Some ordinal)) intTy)
             | _ -> None)
        | _ -> None
    if widened.IsSome then widened else
    match subscriptGuardCtx.Value, ix.Tag with
    | Some ctx, Some tag when isStringKey || isIntValue || keptPositions.IsSome ->
        match keptPositions |> Option.orElseWith (fun () -> keyLabels ctx tag) with
        | Some labels when not labels.IsEmpty ->
            let span = a.Span
            let mk k ty = mkTypedSpan k ty span
            // (a label's ordinal is a value of the axis's own type)
            let intTy = if isStringKey then ordinalType tag else IRTScalar ETInt64
            let boolTy = IRTScalar ETBool
            let vid = ctx.FreshId ()
            let name = $"__ek{vid}"
            let v = mk (TExprVar (name, vid, None)) a.Type
            let eq (s: TypedExpr -> TypedExpr) =
                mk (TExprBinOp (Blade.Ast.Elementwise, Blade.Ast.OpEq, v, s v)) boolTy
            let cond =
                labels |> List.map eq
                |> List.reduce (fun l r -> mk (TExprBinOp (Blade.Ast.Elementwise, Blade.Ast.OpOr, l, r)) boolTy)
            let what = if isStringKey then "label" else "key"
            let check =
                TStmtExpr (mk (TExprConstraintCheck (cond, "BL8006", $"index out of bounds: a key that is not a {what} of {Blade.IRPrint.typeDisplayName tag}")) IRTUnit)
            let ordinal =
                labels
                |> List.mapi (fun i s -> (i, s))
                |> List.rev
                |> List.fold (fun (acc: TypedExpr option) (i, s) ->
                    let lit = mk (TExprLit (Blade.Ast.LitInt (int64 i))) intTy
                    match acc with
                    | None -> Some lit                                   // the last label: n - 1
                    | Some rest -> Some (mk (TExprIf (eq s, lit, rest)) intTy)) None
                |> Option.get
            let tb : TypedBinding = {
                Name = name; VarId = vid; Type = a.Type
                Identity = None; IsMutable = false; IsLetMut = false; Ascribed = false; Value = a
                SubBindings = []; Destructure = DSPositional; PostChecks = []; ErasedType = None }
            Some (mk (TExprBlock ([ TStmtLet tb; check ], Some ordinal)) intTy)
        | _ -> None
    | _ -> None

/// An element of a parameter pack, `P[0]` with `P: Poly<..>`.
let private isPackElement (arr: TypedExpr) =
    match arr.Kind with
    | TExprTupleIndex ({ Kind = TExprVar _; Type = pt }, { Kind = TExprLit (Blade.Ast.LitInt _) }) ->
        (match IR.stripUnits pt with
         | IRTPoly _ -> true
         | _ -> false)
    | _ -> false

/// A subscript some guard already covers -- an emitted index cast or guard --
/// or a halo window read (isProvenIndex's non-variable cases).
let private guardedOrHaloIndex (a: TypedExpr) =
    match a.Kind with
    | TExprVar _ | TExprLit _ -> false
    | _ -> isProvenIndex None a

/// PER-DIMENSION SUBSCRIPTS of a product-framed compact group, folded to
/// their compound positions (docs/formalism.md 3.2/8.4): `G3(x1, y1, x2, y2,
/// x3, y3)` over `SymIdx<3, <XIdx, YIdx>>` becomes `G3(p1, p2, p3)` with
/// p = x * extent(YIdx) + y, every non-literal coordinate guarded
/// `0 <= c < extent(factor)` FIRST (BL8006 -- guarding the folded position
/// instead would let (0, 2) over a 2-wide YIdx alias into position (1, 0)).
///
/// The typed tree keeps the per-dimension spelling until here, on purpose:
/// the subscript judgment's post-unification half judges every coordinate
/// against ITS factor (`Nat<DayIdx>` into an XIdx factor is BL4003), which
/// the eager check cannot see when the coordinate is a kernel parameter
/// whose type arrives with the iteration. After this fold both back ends see
/// the flat read and canonicalize it exactly as the flat spelling.
///
/// Factor extents: the tag's recorded literal, else the named factor's
/// declared extent. The typecheck arm (dispatchAppOrIndex's product read)
/// refused the read when neither is static, so a miss here is an internal
/// error, not a user one.
let private foldProductSubscripts (arr: TypedExpr) (idxs: TypedExpr list) : TypedExpr list =
    match arr.Type with
    | ArrayElem at when idxs.Length > Blade.IR.flatSubscriptArity at.IndexTypes
                        && idxs.Length = Blade.IR.perDimSubscriptArity at.IndexTypes
                        && not (idxs |> List.exists (_.Kind.IsTExprWildcard)) ->
        let intTy = IRTScalar ETInt64
        let litOf (e: TypedExpr) =
            match e.Kind with
            | TExprLit (Blade.Ast.LitInt v) -> Some v
            | TNegIntLit v -> Some (-v)
            | _ -> None
        let extentOf (f: IRIndexType) : int64 =
            match Blade.IRPrint.tryEvalIntIR f.Extent with
            | Some n -> n
            | None ->
                let declared =
                    match f.Tag, subscriptGuardCtx.Value with
                    | Some tag, Some ctx -> ctx.IndexExtent tag
                    | _ -> None
                match declared with
                | Some n -> n
                | None ->
                    Blade.Failure.internalError "zonk" (sprintf "a per-dimension subscript reached zonk with factor %s of no static extent; the typecheck arm (dispatchAppOrIndex) should have refused it" (Blade.IRPrint.ppIndexType f))
        let foldTuple (factors: IRIndexType list) (coords: TypedExpr list) : TypedExpr =
            let span = (List.head coords).Span
            let mk k ty = mkTypedSpan k ty span
            let ns = factors |> List.map extentOf
            let lits = coords |> List.map litOf
            if lits |> List.forall Option.isSome then
                // Every coordinate a literal (each judged in range at
                // typecheck): a literal position, so codegen sees exactly the
                // flat spelling `G3(p1, p2, p3)`.
                let pos =
                    List.zip lits ns
                    |> List.tail
                    |> List.fold (fun acc (c, n) -> acc * n + c.Value) (List.head lits).Value
                mk (TExprLit (Blade.Ast.LitInt pos)) intTy
            else
                let lit (n: int64) = mk (TExprLit (Blade.Ast.LitInt n)) intTy
                let coordExprs =
                    List.zip3 coords factors ns
                    |> List.map (fun (c, f, n) ->
                        match litOf c with
                        | Some v -> lit v
                        | None ->
                            // (over an integer EnumIdx factor, a written value)
                            (if mentionsReservedName c then None else enumKeyOrdinal f c)
                            |> Option.defaultWith (fun () ->
                                guardIndex c (lit n) $"a coordinate outside {Blade.IRPrint.ppIndexType f} (0 .. {n - 1L})"))
                let mul a b = mk (TExprBinOp (Blade.Ast.Elementwise, Blade.Ast.OpMul, a, b)) intTy
                let add a b = mk (TExprBinOp (Blade.Ast.Elementwise, Blade.Ast.OpAdd, a, b)) intTy
                List.zip (List.tail coordExprs) (List.tail ns)
                |> List.fold (fun acc (c, n) -> add (mul acc (lit n)) c) (List.head coordExprs)
        let rec walk (args: TypedExpr list) (slots: IRIndexType list) (acc: TypedExpr list) =
            match args, slots with
            | [], _ | _, [] -> List.rev acc @ args
            | _, ix :: rest ->
                match Blade.IR.productFrameFactorsOf ix with
                | Some factors ->
                    let need = ix.Rank * factors.Length
                    let positions =
                        List.truncate need args
                        |> List.chunkBySize factors.Length
                        |> List.map (foldTuple factors)
                    walk (List.skip need args) rest (List.rev positions @ acc)
                | None ->
                    let span = max 1 ix.Rank
                    walk (List.skip span args) rest (List.rev (List.truncate span args) @ acc)
        walk idxs at.IndexTypes []
    | _ -> idxs

/// The integer EnumIdx a type names, with its keys: a value of it (`R`, or an
/// array element of it) is a KEY, represented as its POSITION in the key
/// list (the D2 ruling, 2026-10-16).
let private intEnumKeysOfType (ty: IRType) : (string * int64 list) option =
    match IR.stripUnits ty, subscriptGuardCtx.Value with
    | IntTaggedIndex tag, Some ctx ->
        ctx.EnumKeys tag |> Option.filter (fun ks -> not ks.IsEmpty) |> Option.map (fun ks -> (tag, ks))
    | _ -> None

/// THE OBSERVED VALUE of a position-represented EnumIdx value: its key, an
/// Int64, read from the type's KEY TABLE at the position -- `[k0, k1, ...](p)`
/// (F5; it was an O(n) `if p == 0 then k0 else if ...` chain per observation).
/// Positions are in range by construction, so the read is unguarded. The C++
/// lane renders the subscripted all-literal table as the per-type static
/// `blade_arith::key_table<k0, k1, ...>::tab[p]` (CodeGenExpr, the
/// IRIndex-of-IRArrayLit arm): O(1); the interpreter reads the same table.
let private posToKey (keys: int64 list) (p: TypedExpr) : TypedExpr =
    let span = p.Span
    let mk k ty = mkTypedSpan k ty span
    let intTy = IRTScalar ETInt64
    let tableId = match subscriptGuardCtx.Value with Some ctx -> ctx.FreshId () | None -> 0
    let tableTy : IRArrayType =
        { ElemType = intTy
          IndexTypes =
            [ { Id = tableId; Rank = 1; Extent = IRLit (IRLitInt (int64 keys.Length))
                Symmetry = SymNone; Tag = None; Kind = SDimension; IxKind = IxKPlain
                Dependencies = [] } ]
          IsVirtual = false
          Identity = None }
    let table = mk (TExprArrayLit (keys |> List.map (fun k -> mk (TExprLit (Blade.Ast.LitInt k)) intTy), tableTy)) (mkArrayLike tableTy)
    mk (TExprIndex (table, [ p ], None)) intTy

/// WHERE A VALUE OF R MEETS AN UNTAGGED INTEGER SLOT (formalism 3.10: every
/// observation of a value of an integer EnumIdx yields its written value). The
/// value is represented as its position, the slot promises an integer, and the
/// type rules let the pair through at a call and at a kernel (the tag is
/// dropped), so the representation has to change there: `n: Int64`, `n: Nat<_>`,
/// an array or a tuple of either, a function taking or answering one.
///
/// The EnumIdx of such a value. None when its keys are its positions: the two
/// readings are then one, and nothing has to change.
let private keyedType (t: IRType) : string option =
    match intEnumKeysOfType t with
    | Some (tag, keys) when not (keysArePositions keys) -> Some tag
    | _ -> None

let private isWildcardInt (t: IRType) =
    match IR.stripUnits t with
    | IRTIdxTagged (_, IRefAny) -> (untaggedInt t).IsSome
    | _ -> false

/// The EnumIdx whose values an untagged integer of slot type `p` would read
/// out of a value of type `a` as positions, at any depth.
let rec private keysHiddenBy (p: IRType) (a: IRType) : string option =
    match IR.stripUnits p, IR.stripUnits a with
    | ArrayElem pa, ArrayElem aa -> keysHiddenBy pa.ElemType aa.ElemType
    | IRTTuple ps, IRTTuple ts when ps.Length = ts.Length ->
        List.zip ps ts |> List.tryPick (fun (p, t) -> keysHiddenBy p t)
    // A function slot: the caller of the slot and the function handed to it
    // must agree on what the integer is, whichever of them names R.
    | FuncElem (ps, pr), FuncElem (ts, tr) when ps.Length = ts.Length ->
        List.zip (pr :: ps) (tr :: ts)
        |> List.tryPick (fun (p, t) -> keysHiddenBy p t |> Option.orElseWith (fun () -> keysHiddenBy t p))
    | _ when (untaggedInt p).IsSome -> keyedType a
    | _ -> None

let private refuseKeys (span: Blade.Ast.Span) (msg: string) : unit =
    match subscriptGuardCtx.Value with
    | Some ctx -> ctx.EnumKeyErrors.Add((span, msg))
    | None -> ()

/// `Nat<_>` values and values of R in ONE place (two branches, two cells, a
/// variable and what is assigned to it): the wildcard lets the types through,
/// but one is a written value and the other a position.
let private refuseMixedKeys (span: Blade.Ast.Span) (parts: IRType list) : unit =
    if parts |> List.exists isWildcardInt then
        parts |> List.tryPick keyedType |> Option.iter (fun tag ->
            refuseKeys span $"a value of the EnumIdx type '{displayTagName tag}' and a `Nat<_>` value meet here: the first is a KEY, represented as its position, the second a plain integer. Write both as integers, `Int64(c)`, or both as '{displayTagName tag}'")

/// The cells an operand hands a kernel, one type per parameter it fills: the
/// coordinates of a range, else the element (a row's own element, for a kernel
/// that takes rows).
let private coordinateTypes (ixs: IRIndexType list) : IRType list =
    rangeComponentTags ixs |> List.map (function Some tag -> ordinalType tag | None -> IRTScalar ETInt64)
let rec private operandCells (t: IRType) : IRType list =
    match IR.stripUnits t with
    | IRTComputation inner -> operandCells inner
    | ArrayElem at when at.IsVirtual -> coordinateTypes at.IndexTypes
    | ArrayElem at -> [ at.ElemType ]
    | _ -> [ t ]

/// A KERNEL (or a mask predicate, a sort key, a stage) fed the cells `fed`, one
/// per parameter. A parameter that is an untagged integer and is fed values of
/// R takes the value as R and binds the parameter to what it stands for:
///     lambda(n: Int64) -> body   ==>   lambda(__ek: Nat<R>) -> { let n = Int64(__ek); body }
/// so the body, typed over an integer, computes on written values in every lane
/// (the read is posToKey's, by the cast's own edge). Any other pairing the
/// type rules let through -- a row or a tuple of untagged integers, a callable
/// that is no lambda here, a kernel that calls itself -- is refused.
let rec private observeKernel (subst: Subst) (fed: IRType list) (permuted: bool) (k: TypedExpr) : TypedExpr =
    match subscriptGuardCtx.Value with
    | None -> k
    | Some ctx ->
    let cell (t: IRType) =
        match IR.stripUnits (subst.Resolve t) with
        | ArrayElem at -> at.ElemType
        | r -> r
    let cells = fed |> List.map cell
    let clash (p: IRType) (t: IRType) =
        keysHiddenBy (cell p) t
        |> Option.orElseWith (fun () -> if isWildcardInt t then keyedType (cell p) else None)
    // Under `reynolds` a parameter meets every operand.
    let pairs (ps: IRType list) = if permuted then List.allPairs ps cells else List.zip ps cells
    // An inline lambda may carry no span of its own; its body does.
    let at =
        match k.Kind with
        | TExprLambda li when k.Span.StartLine = 0 -> li.Body.Span
        | _ -> k.Span
    let refuse (tag: string) =
        refuseKeys at $"this kernel takes an integer that names no index type, and it is handed values of the EnumIdx type '{displayTagName tag}': each is a KEY, represented as its position. Take the value as it is and spell the key where it is used, `lambda(c) -> f(Int64(c))`, or hand over the keys, `Int64(xs)`"
    match k.Kind with
    | TExprReynolds (inner, anti) ->
        let inner' = observeKernel subst fed true inner
        if obj.ReferenceEquals (inner', inner) then k else { k with Kind = TExprReynolds (inner', anti) }
    | TExprLambda li when li.Params.Length = cells.Length ->
        let ptys = li.Params |> List.map (fun p -> subst.Resolve p.Type)
        (match pairs ptys |> List.tryPick (fun (p, t) -> clash p t) with
         | None -> k
         | Some tag ->
             // The parameters read as keys, each with its integer width; an
             // Int32 one only when every key fits it (nothing converts a value
             // to another number).
             let reads =
                 List.map2 (fun p t ->
                     match untaggedInt p, intEnumKeysOfType t with
                     | Some ETInt32, Some (_, keys)
                         when keys |> List.exists (fun v -> v < int64 System.Int32.MinValue || v > int64 System.Int32.MaxValue) -> None
                     | Some et, Some (tag, _) when (keyedType t).IsSome -> Some (et, tag)
                     | _ -> None) ptys cells
             let oneType = not permuted || (cells |> List.map keyedType |> List.distinct).Length = 1
             let allRead =
                 List.zip3 ptys cells reads |> List.forall (fun (p, t, r) -> r.IsSome || (clash p t).IsNone)
             if li.SelfBinding.IsSome || not oneType || not allRead then
                 refuse tag
                 k
             else
             let parts =
                 List.zip li.Params reads |> List.map (fun (p, read) ->
                     match read with
                     | None -> (p, None)
                     | Some (et, tag) ->
                         let vid = ctx.FreshId ()
                         let held = { p with Name = $"__ek{vid}_{p.Name}"; VarId = vid; Type = ordinalType tag; Default = None }
                         let v = mkTypedSpan (TExprVar (held.Name, vid, None)) held.Type li.Body.Span
                         let width = if et = ETInt32 then "Int32" else "Int64"
                         let key = mkTypedSpan (TExprUnaryOp (Blade.Ast.OpCast width, v)) (IRTScalar et) li.Body.Span
                         // The proof a range gives is the position's: the
                         // parameter now holds a key.
                         if ctx.RangeFedParams.Remove p.VarId then ctx.RangeFedParams.Add vid |> ignore
                         ctx.RangeFedBounds.Remove p.VarId |> ignore
                         (held, Some (p, key)))
             let body =
                 List.foldBack (fun (_, bound) (body: TypedExpr) ->
                     match bound with
                     | Some ((p: TypedParam), key) -> mkTypedSpan (TExprLet (p.Name, p.VarId, key, body)) body.Type body.Span
                     | None -> body) parts li.Body
             // `omp(n: 1)` names its parameter, and Lowering finds it by name.
             let renamed (n: string) =
                 parts
                 |> List.tryPick (fun (held, bound) ->
                     match bound with
                     | Some (p, _) when p.Name = n -> Some held.Name
                     | _ -> None)
                 |> Option.defaultValue n
             let licences =
                 li.Parallel |> List.map (function
                     | Blade.Ast.Omp o -> Blade.Ast.Omp { o with Vars = o.Vars |> List.map (fun (n, dims) -> (renamed n, dims)) }
                     | s -> s)
             let ty =
                 match k.Type with
                 | FuncElem (ps, ret) when ps.Length = parts.Length ->
                     mkFuncArrow (List.map2 (fun t (held: TypedParam, bound) -> if Option.isSome bound then held.Type else t) ps parts) ret
                 | t -> t
             { k with Kind = TExprLambda { li with Params = parts |> List.map fst; Body = body; Parallel = licences }; Type = ty })
    | TExprLambda _ -> k
    | _ ->
        match IR.stripUnits (subst.Resolve k.Type) with
        | FuncElem (ps, _) when ps.Length = cells.Length ->
            pairs ps |> List.tryPick (fun (p, t) -> clash p t) |> Option.iter refuse
            k
        | _ -> k

/// observeKernel through a composition's stages, each fed what the one before
/// it answers. Answers the cells the last stage makes.
let rec private observeStages (subst: Subst) (fed: IRType list) (e: TypedExpr) : TypedExpr * IRType list =
    match e.Kind with
    | TExprCompose (op, l, r) ->
        let l', mid = observeStages subst fed l
        let r', out = observeStages subst mid r
        let same = obj.ReferenceEquals (l', l) && obj.ReferenceEquals (r', r)
        (if same then e else { e with Kind = TExprCompose (op, l', r') }), out
    | TExprObjectFor o ->
        let k = observeKernel subst fed false o.Kernel
        let out =
            match IR.stripUnits (subst.Resolve k.Type) with
            | FuncElem (_, ret) -> [ ret ]
            | _ -> []
        (if obj.ReferenceEquals (k, o.Kernel) then e else { e with Kind = TExprObjectFor { o with Kernel = k } }), out
    | _ -> e, []

/// observeKernel at an apply: every kernel its operands reach.
let private observeApply (subst: Subst) (info: TypedApplyInfo) : TypedApplyInfo =
    let fed =
        info.ArrayTypes |> List.collect (fun at ->
            if at.IsVirtual then coordinateTypes at.IndexTypes else [ at.ElemType ])
    if info.IsComposeApply then
        let loop, _ = observeStages subst fed info.Loop
        if obj.ReferenceEquals (loop, info.Loop) then info else { info with Loop = loop }
    else
        let kernel = observeKernel subst fed false info.Kernel
        // THE RESULT'S SIDE. The output's element type is chosen while the
        // kernel's own may still be open (buildApplyBodyUnits falls back to the
        // operand's): cells that hold integers typed R, or the reverse, would be
        // read as the other.
        (match kernel.Kind, IR.stripUnits (subst.Resolve info.OutputType) with
         | TExprLambda li, ArrayElem out ->
             let ret =
                 match IR.stripUnits (subst.Resolve li.ReturnType) with
                 | ArrayElem at -> at.ElemType
                 | r -> r
             let haloOrInteger (t: IRType) =
                 match IR.stripUnits t with
                 | IntTaggedIndex tag -> tag.StartsWith haloWinTagPrefix
                 | _ -> (untaggedInt t).IsSome
             let tag =
                 if (untaggedInt ret).IsSome then keyedType out.ElemType
                 elif haloOrInteger out.ElemType then keyedType ret
                 else None
             tag |> Option.iter (fun tag ->
                 refuseKeys kernel.Span $"this kernel's value and the element type its map was given disagree on whether it is a key of the EnumIdx type '{displayTagName tag}' or a plain integer: spell the result as an integer, `Int64(..)`")
         | _ -> ())
        if obj.ReferenceEquals (kernel, info.Kernel) then info else { info with Kernel = kernel }

/// A fold kernel's parameters: the cell (and, with no seed, the accumulator,
/// which starts as one) is a value of R. Refused rather than bound: the fold's
/// answer has the accumulator's type, so the keys are folded as an array.
let private refuseFoldOverKeys (subst: Subst) (a: TypedExpr) (kernel: TypedExpr) (init: TypedExpr option) : unit =
    let rec leaves (t: IRType) =
        match IR.stripUnits t with
        | IRTTuple ts -> ts |> List.collect leaves
        | _ -> [ t ]
    let kernels = match kernel.Kind with TExprTuple ks -> ks | _ -> [ kernel ]
    let operands = leaves (subst.Resolve a.Type)
    if kernels.Length = operands.Length then
        List.iter2 (fun (k: TypedExpr) (t: IRType) ->
            match IR.stripUnits (subst.Resolve k.Type), IR.stripUnits t with
            | FuncElem ([ acc; cell ], _), ArrayElem at ->
                keysHiddenBy cell at.ElemType
                |> Option.orElseWith (fun () -> if init.IsNone then keysHiddenBy acc at.ElemType else None)
                |> Option.iter (fun tag ->
                    refuseKeys k.Span $"a fold whose kernel takes an integer that names no index type, over values of the EnumIdx type '{displayTagName tag}': each is a KEY, represented as its position. Fold the keys, `reduce(Int64(xs), ..)`")
            | _ -> ()) kernels operands

/// An ANONYMOUS slot: no tag, or the `__anon` tag a stored anonymous range
/// (`let v = 10..13`) carries (TypeCheckInfer, Lowering) -- user storage,
/// never a compiler buffer (Codex diff review of G192 (1)) -- or the name of
/// an index type the author declared under the `__` prefix (`type __L =
/// Idx<3>`). Such a name gates nothing (Unify.indexPairIncompatible: a `__`
/// tag is structural), so its axis is an anonymous one, judged like any other
/// (G409); only a tag the compiler itself writes marks a compiler's axis.
let private isAnonSlotTag (ix: IRIndexType) =
    match ix.Tag with
    | None -> true
    | Some t -> t = "__anon" || (t.StartsWith "__" && not (isCompilerTag t))

/// A literal subscript `a` PROVED in slot `ix`: its extent, as folded at zonk
/// time, is a static integer n and 0 <= a < n (the decision-6 round's ruling
/// for an anonymous slot; a negated literal is never proved).
let private anonLiteralInExtent (ix: IRIndexType) (a: TypedExpr) : bool =
    match a.Kind, Blade.IRPrint.tryEvalIntIR ix.Extent with
    | TExprLit (Blade.Ast.LitInt v), Some n -> v >= 0L && v < n
    | _ -> false

/// The guard text of a literal outside an anonymous slot of static extent n.
let private anonLiteralOutside (n: int64) : string =
    if n <= 0L then "a literal position into an empty array"
    else $"a literal position outside the array (0 .. {n - 1L})"

/// The slot each (zonked, product-folded) subscript addresses, aligned with
/// the subscripts -- TypeCheckSupport.subscriptSlotPairs' rule: a COMPOUND /
/// SPARSE head takes one packed tuple, a compound head otherwise k flat
/// coordinates, each of its own axis (IR.coordinateRecords), a rank-k compact
/// group (a wreath class is one over its base axis, IR.coordinateSlot) read with
/// more coordinates than records takes k of them; one slot per subscript
/// otherwise. None past the last slot.
let internal subscriptSlots (at: IRArrayType) (idxs: TypedExpr list) : IRIndexType option list =
    let slots =
        match at.IndexTypes |> List.map IR.coordinateSlot, idxs with
        | h :: rest, a0 :: _ when (h.IxKind = IxKCompound || h.IxKind = IxKSparse) && a0.Kind.IsTExprTuple ->
            h :: rest
        | ixs, _ ->
            let isCompact (ix: IRIndexType) =
                ix.Rank >= 2
                && (match ix.Symmetry with
                    | SymSymmetric | SymAntisymmetric | SymHermitian -> true
                    | SymNone | SymWreath -> false)
            let flatCompact = idxs.Length > ixs.Length
            ixs |> List.collect (fun ix ->
                if ix.IxKind = IxKCompound || (ix.IxKind = IxKSparse && ix.Rank <= 1) then coordinateRecords ix
                elif flatCompact && isCompact ix then List.replicate ix.Rank ix
                else [ ix ])
    idxs |> List.mapi (fun k _ -> if k < slots.Length then Some slots[k] else None)

/// The subscripts of one read with every ordinal's label that meets a slot of its
/// own type back at the ordinal (LABEL ORDINALS), inside a sparse key's tuple too.
let private labelSubscripts (arr: TypedExpr) (idxs: TypedExpr list) : TypedExpr list =
    let isLabelRead (a: TypedExpr) = match a with LabelRead _ -> true | _ -> false
    let at (slot: string option) (a: TypedExpr) =
        match a with
        | LabelRead (tag, _, ordinal) when slot = Some tag -> ordinal
        | _ -> a
    let mentions (a: TypedExpr) =
        isLabelRead a || (match a.Kind with TExprTuple es -> es |> List.exists isLabelRead | _ -> false)
    match arr.Type with
    | ArrayElem arrTy when idxs |> List.exists mentions ->
        List.map2 (fun (a: TypedExpr) (slot: IRIndexType option) ->
            match a.Kind, slot with
            | TExprTuple es, Some ix ->
                let tags = rangeComponentTags [ ix ]
                { a with Kind = TExprTuple (es |> List.mapi (fun k e -> at (List.tryItem k tags |> Option.flatten) e)) }
            | _, Some ix -> at ix.Tag a
            | _, None -> a) idxs (subscriptSlots arrTy idxs)
    | _ -> idxs

/// An integer or index-typed subscript: the only kind the anonymous arms
/// guard. The provider verbs keep a generic application shape whose head
/// is typed as the array (`z.stream(view)`: TypeCheckInfer) and whose
/// argument is the view itself -- never a position. (One whose type is open
/// is a position at every instance: isOpenIndexType.)
let private isPositionType (t: IRType) =
    match IR.stripUnits t with
    | IRTScalar (ETInt32 | ETInt64 | ETNat32 | ETNat64)
    | IRTIdxTagged (IRTScalar (ETInt32 | ETInt64), _) -> true
    | _ -> isOpenIndexType t

/// A plain, dense, one-coordinate slot with NO user index name (G192 (1)).
let private anonPlainSlot (ix: IRIndexType) =
    isAnonSlotTag ix && ix.IxKind = IxKPlain && ix.Symmetry = SymNone && ix.Rank <= 1

/// Every record of the array a plain dense one-coordinate slot: its
/// `extents` tuple then lines up with its subscripts.
let private allPlainRecords (at: IRArrayType) =
    at.IndexTypes |> List.forall (fun ix -> isDenseAxisKind ix.IxKind && ix.Symmetry = SymNone && ix.Rank <= 1)

/// THE AXIS OF A PER-GROUP RESULT (`reduce(r, (+))` per row of a group_by,
/// `extents(gk)`) IS COUNTED BY POSITION: one dense coordinate, 0 .. groups - 1,
/// judged as an anonymous plain slot. Its kind (IxKGroupOuter) fits none of the
/// rules below, so every subscript of one was read unchecked. The GROUPED value
/// itself, which has a group's rows beside that axis, is no such result:
/// groupReadSubscripts judges it.
let private asPlainGroupAxes (at: IRArrayType) : IRArrayType =
    let isGroupAxis (ix: IRIndexType) = ix.IxKind = IxKGroupOuter && ix.Symmetry = SymNone && ix.Rank <= 1
    if List.exists isGroupAxis at.IndexTypes
       && not (at.IndexTypes |> List.exists (fun ix -> isRaggedRowKind ix.IxKind)) then
        { at with IndexTypes = at.IndexTypes |> List.map (fun ix -> if isGroupAxis ix then { ix with Tag = None; IxKind = IxKPlain } else ix) }
    else at

/// AN IRREPS OR SEQUENCE AXIS IS JUDGED AS AN ANONYMOUS PLAIN ONE. Its `__` tag
/// carries the axis's parameters (a spec, a kind), and read as a compiler
/// buffer's name it stood every rule below down: `A(0, 4)` over an axis of 3
/// read the cell beyond, a write went there, and a view crashed, where the
/// interpreter fails BL8006. As an anonymous slot its proofs are positional (an
/// in-range literal, a range parameter whose static bounds fit) and no tag is
/// trusted, so an index of another spec is checked too. (A per-group result's
/// axis likewise: asPlainGroupAxes.) The OUTER axis of a dependent-index array
/// (`DepIdx<Idx<3>, ..>`) counts its rows, so a row `t(k)` is judged there too.
/// A wreath class is judged as the compact group its coordinates address
/// (IR.coordinateSlot).
let private asGuardedSlots (arrTy: IRArrayType) : IRArrayType =
    let at = asPlainGroupAxes arrTy
    let special (ix: IRIndexType) =
        ix.IxKind <> IxKPlain && (isDenseAxisKind ix.IxKind || ix.IxKind = IxKDepOuter)
        && ix.Symmetry = SymNone && ix.Rank <= 1
    let at =
        if at.IndexTypes |> List.exists (fun ix -> ix.Symmetry = SymWreath)
        then { at with IndexTypes = at.IndexTypes |> List.map IR.coordinateSlot } else at
    if List.exists special at.IndexTypes then
        { at with IndexTypes = at.IndexTypes |> List.map (fun ix -> if special ix then { ix with Tag = None; IxKind = IxKPlain } else ix) }
    else at

/// The VARIABLE a view chain `a(i)(j)..` starts from, with that variable's
/// rank and the number of its slots the chain consumed: a slot k of the view
/// is slot `consumed + k` of the variable, whose extents are read off the
/// variable -- never by evaluating the view (or its indices) again.
[<TailCall>]
let rec private viewBase (e: TypedExpr) (consumed: int) : (TypedExpr * int * int) option =
    match e.Kind with
    | TExprIndex (b, xs, _) | TExprApp (b, xs) ->
        match b.Type with
        | ArrayElem bat when allPlainRecords (asPlainGroupAxes bat) && xs.Length <= bat.IndexTypes.Length
                             && not (xs |> List.exists (_.Kind.IsTExprTuple)) ->
            (match b.Kind with
             | TExprVar _ -> Some (b, bat.IndexTypes.Length, consumed + xs.Length)
             | _ -> viewBase b (consumed + xs.Length))
        | _ -> None
    | _ -> None

/// `extents(b)` at record `slot` of an array of `rank` records.
let internal recordExtent (b: TypedExpr) (rank: int) (slot: int) (span: Blade.Ast.Span) : TypedExpr =
    let intTy = IRTScalar ETInt64
    let mk kind ty = mkTypedSpan kind ty span
    if rank = 1 then mk (TExprExtents b) intTy
    else mk (TExprTupleIndex (mk (TExprExtents b) (IRTTuple (List.replicate rank intTy)),
                              mk (TExprLit (Blade.Ast.LitInt (int64 slot))) intTy)) intTy

/// The extent of slot k of `arr` read without evaluating `arr` again: off a
/// variable, a literal element of a parameter pack (`P[0]`, a variable once
/// arity monomorphization expands the pack), the variable a view chain starts
/// from, or `hi - lo` of an anonymous range over pure bounds. None when the
/// array is any other expression (a call result: zonkExpr binds it first).
let private arrayExtentExpr (arr: TypedExpr) (span: Blade.Ast.Span) (k: int) : TypedExpr option =
    let intTy = IRTScalar ETInt64
    let mk kind ty = mkTypedSpan kind ty span
    let extOf (b: TypedExpr) (brank: int) (slot: int) = recordExtent b brank slot span
    let directArray =
        match arr.Kind with
        | TExprVar _
        | TExprTupleIndex ({ Kind = TExprVar _ }, { Kind = TExprLit (Blade.Ast.LitInt _) }) -> true
        // G208 (floor round): a FIELD of a named struct value (`s.f(k)`) --
        // reading the field again is a pure read of the same storage
        | TExprField ({ Kind = TExprVar _ }, _, _) -> true
        | _ -> false
    match arr.Kind, arr.Type with
    | _, ArrayElem at when directArray ->
        Some (extOf arr at.IndexTypes.Length k)
    | TExprDotDot (lo, hi), _ when k = 0 && isPureIndexExpr lo && isPureIndexExpr hi ->
        Some (mk (TExprBinOp (Blade.Ast.Elementwise, Blade.Ast.OpSub, hi, lo)) intTy)
    | _ ->
        match viewBase arr 0 with
        | Some (b, brank, consumed) -> Some (extOf b brank (consumed + k))
        | None -> None

/// A COMPACT GROUP: k coordinates that share one extent, stored packed.
let private isCompactGroup (ix: IRIndexType) =
    ix.Rank >= 2 && (match ix.Symmetry with SymSymmetric | SymAntisymmetric | SymHermitian -> true | _ -> false)

/// Every record a plain one-coordinate slot or a compact group: `extents` then
/// answers one number a record (IR.recordPhysicalAxis).
let private onlyPlainAndGroups (at: IRArrayType) =
    at.IndexTypes |> List.forall (fun ix ->
        ix.IxKind = IxKPlain && (isCompactGroup ix || (ix.Symmetry = SymNone && ix.Rank <= 1)))

/// The record that flat coordinate `s` of an array addresses: a compact group
/// takes as many coordinates as its rank.
let private recordOfCoordinate (at: IRArrayType) (s: int) : int option =
    at.IndexTypes
    |> List.mapi (fun r ix -> List.replicate (if isCompactGroup ix then ix.Rank else 1) r)
    |> List.concat |> List.tryItem s

/// The run-time extent of record r of `arr`, a compact group's among them, read
/// without evaluating `arr` again: arrayExtentExpr's answer, or off the variable
/// a view of whole rows starts from (`P(i)` of a P over an axis and a group).
let private groupExtentExpr (arr: TypedExpr) (span: Blade.Ast.Span) (r: int) : TypedExpr option =
    let rec rowsOf (e: TypedExpr) (consumed: int) =
        match e.Kind with
        | TExprIndex (b, xs, _) | TExprApp (b, xs) ->
            (match b.Type with
             | ArrayElem bat when onlyPlainAndGroups (asGuardedSlots bat) && xs.Length < bat.IndexTypes.Length
                                  && not (bat.IndexTypes |> List.truncate xs.Length |> List.exists isCompactGroup) ->
                 (match b.Kind with
                  | TExprVar _ -> Some (recordExtent b bat.IndexTypes.Length (consumed + xs.Length + r) span)
                  | _ -> rowsOf b (consumed + xs.Length))
             | _ -> None)
        | _ -> None
    match arr.Type with
    | ArrayElem at when onlyPlainAndGroups (asGuardedSlots at) ->
        arrayExtentExpr arr span r |> Option.orElseWith (fun () -> rowsOf arr 0)
    | _ -> None

/// A subscript that is a COORDINATE THE COMPILER MINTS over the group it
/// reads -- `p0 + p1 + 1` over the `__sg<uid>_<m>` parameters of the gather
/// an elementwise sign rule builds over `range<AntisymIdx<2, n>>` -- is proven
/// by its construction. Exactly the coordinate set the plain-slot stand-down
/// trusts (mentionsReservedName, G192 (2)): every variable in
/// `SubscriptGuardContext.CoordVars` (`__`-named TStmtForIn loop variables and
/// `__`-named lambda parameters, recorded at their binders: never a let --
/// a hoisted call, a reduction result, a user `let __k` -- and never a user
/// binder a pass renamed) and none in `DataVars` (kernel parameters bound to
/// elements of a data array), combined only by literals, `+ - *` and
/// negation. Anything else -- a user-written position, a let-bound value --
/// is checked.
let private isMintedCoordinate (e: TypedExpr) : bool =
    match subscriptGuardCtx.Value with
    | None -> false
    | Some ctx ->
        let mutable sawVar = false
        let rec go (x: TypedExpr) =
            match x.Kind with
            | TExprVar (name, vid, _) ->
                sawVar <- true
                name.StartsWith "__" && not (isUserProvenanceName name)
                && ctx.CoordVars.Contains vid && not (ctx.DataVars.Contains vid)
            | TExprLit (Blade.Ast.LitInt _) -> true
            | TExprBinOp (Blade.Ast.Elementwise, (Blade.Ast.OpAdd | Blade.Ast.OpSub | Blade.Ast.OpMul), l, r) -> go l && go r
            | TExprUnaryOp (Blade.Ast.OpNeg, y) -> go y
            | TExprBlock ([], Some v) -> go v
            | _ -> false
        go e && sawVar
/// G208 (1): a Boolean condition that evaluating twice cannot change -- a
/// pure index expression (variables, literals, `+ - *`), or comparisons and
/// logic over such.
let rec private isPureCondExpr (e: TypedExpr) : bool =
    isPureIndexExpr e
    || (match e.Kind with
        | TExprBinOp (_, op, l, r) when (match op with Blade.Ast.OpEq | Blade.Ast.OpNeq | Blade.Ast.OpLt | Blade.Ast.OpLe | Blade.Ast.OpGt | Blade.Ast.OpGe | Blade.Ast.OpAnd | Blade.Ast.OpOr | Blade.Ast.OpAdd | Blade.Ast.OpSub | Blade.Ast.OpMul -> true | _ -> false) ->
            isPureCondExpr l && isPureCondExpr r
        | TExprUnaryOp ((Blade.Ast.OpNot | Blade.Ast.OpNeg), x) -> isPureCondExpr x
        // an extent read of a named array (nothing between two reads with no
        // call in between can change its shape)
        | TExprExtents { Kind = TExprVar _ } -> true
        | TExprTupleIndex ({ Kind = TExprExtents { Kind = TExprVar _ } }, { Kind = TExprLit _ }) -> true
        | _ -> false)

/// G208 (1): the extent of slot k of an assignment TARGET's array expression
/// that is a SELECTION TREE -- array variables chosen by `if`s over pure
/// conditions (`(if c then a else b)(k) = v`). A target is no lvalue once
/// bound to a temporary, so the selected array's extent is read by the same
/// selection: `if c then extents(a) else extents(b)`. Sound because nothing
/// between the selection and the check can change a pure condition: every
/// lane evaluates the right-hand side before the target (C++17's assignment
/// order, the interpreter) or the whole target before it (the LLVM lane), and
/// the target's subscripts are pure too (the caller requires it). None for
/// any other expression (a call result, a block).
let rec private pureSelectionExtent (arr: TypedExpr) (span: Blade.Ast.Span) (k: int) : TypedExpr option =
    match arr.Kind with
    | TExprVar _ -> arrayExtentExpr arr span k
    | TExprIf (c, t, f) when isPureCondExpr c ->
        match pureSelectionExtent t span k, pureSelectionExtent f span k with
        | Some et, Some ef -> Some (mkTypedSpan (TExprIf (c, et, ef)) (IRTScalar ETInt64) span)
        | _ -> None
    | _ -> None

/// The written value of an integer label, as posToKey builds it: a table of
/// literals read at a pure position. Reading it twice changes nothing.
let private isKeyRead (e: TypedExpr) : bool =
    match e.Kind with
    | TExprIndex ({ Kind = TExprArrayLit (keys, _) }, [ p ], _) -> List.forall isLiteralIndex keys && isPureIndexExpr p
    | _ -> false

/// A read `w(1)` of a dense halo window at a LITERAL offset, by a window
/// parameter whose halo has static bounds. The loop over that halo compares the
/// halo's declared extent with the array's own before it starts (BL8009), when
/// the array's extent is only known at run time; the comparison finds the read by
/// its shape, which a guard around the subscript would hide.
let private isStaticHaloRead (a: TypedExpr) : bool =
    match a.Kind, subscriptGuardCtx.Value with
    | (TExprApp ({ Kind = TExprVar (_, wid, _) } as w, [ o ]) | TExprIndex ({ Kind = TExprVar (_, wid, _) } as w, [ o ], _)), Some ctx ->
        (match w.Type with
         | IRTIdxTagged (_, IRefNamed t) ->
             t.StartsWith (haloWinTagPrefix + "d:") && isLiteralIndex o && ctx.RangeFedBounds.ContainsKey wid
         | _ -> false)
    | _ -> false

/// A subscript that a second evaluation repeats exactly: a pure index, or a
/// guard block over one (`{ check(0 <= i < n); i }`, the outer coordinate's own
/// guard), which repeats the same check.
let private isRepeatableIndex (x: TypedExpr) : bool =
    isPureIndexExpr x
    || (match x.Kind with
        | TExprBlock (stmts, Some v) ->
            isPureIndexExpr v
            && stmts |> List.forall (function
                | TStmtExpr { Kind = TExprConstraintCheck _ } -> true
                | _ -> false)
        | _ -> false)

/// isRepeatableIndex, or a halo window's cell.
let private isRepeatableCoordinate (x: TypedExpr) : bool = isRepeatableIndex x || isStaticHaloRead x

/// A coordinate, or the condition of an `if` of rows, that no other operand's
/// evaluation can change: a repeatable one that reads no assigned variable.
let private isFixedInput (x: TypedExpr) : bool =
    let assigned (vid: IRId) =
        match subscriptGuardCtx.Value with
        | Some ctx -> ctx.Assigned.Contains vid
        | None -> true
    let rec fixedValue (e: TypedExpr) =
        match e.Kind with
        | TExprVar (_, vid, _) -> not (assigned vid)
        | TExprLit _ -> true
        | TExprBinOp (_, _, l, r) -> fixedValue l && fixedValue r
        | TExprUnaryOp (_, y) -> fixedValue y
        | TExprBlock (_, Some v) -> fixedValue v
        | _ -> false
    isStaticHaloRead x || ((isRepeatableIndex x || isPureCondExpr x) && fixedValue x)

/// An array expression that a second evaluation repeats exactly: a name, a
/// struct field or tuple member of one, rows of one at repeatable subscripts, or
/// a choice of those under a pure condition. The check of a ragged cell read
/// spells its row a second time; anything else is bound first (boundRaggedRead).
let rec private isRepeatableRow (e: TypedExpr) : bool =
    match e.Kind with
    | TExprVar _ -> true
    | TExprField (b, _, _)
    | TExprTupleIndex (b, { Kind = TExprLit (Blade.Ast.LitInt _) }) -> isRepeatableRow b
    | TExprIndex (f, xs, _) -> isRepeatableRow f && xs |> List.forall isRepeatableIndex
    | TExprApp (f, xs) ->
        (match f.Type with ArrayElem _ -> true | _ -> false)
        && isRepeatableRow f && xs |> List.forall isRepeatableIndex
    | TExprIf (c, t, f) -> isPureCondExpr c && isRepeatableRow t && isRepeatableRow f
    | _ -> false

/// Does `accept` hold of every coordinate and every `if` condition of a
/// repeatable row?
let rec private rowInputsAre (accept: TypedExpr -> bool) (e: TypedExpr) : bool =
    match e.Kind with
    | TExprVar _ -> true
    | TExprField (b, _, _) | TExprTupleIndex (b, _) -> rowInputsAre accept b
    | TExprIndex (b, xs, _) | TExprApp (b, xs) -> rowInputsAre accept b && List.forall accept xs
    | TExprIf (c, t, f) -> accept c && rowInputsAre accept t && rowInputsAre accept f
    | _ -> false

/// An array whose own extents can be read off it: a repeatable row that is no
/// subscripted view.
let private hasOwnExtents (e: TypedExpr) : bool =
    match e.Kind with
    | TExprIndex _ | TExprApp _ -> false
    | _ -> isRepeatableRow e

/// The inner axis of a ragged array, a dependent-index one included: every row
/// carries its own length. (A group_by result's rows are materialized as plain
/// arrays and keep their own discipline.)
let private isRaggedAxis (ix: IRIndexType) : bool =
    match ix.IxKind with
    | IxKRaggedInline | IxKRagged | IxKRaggedOpaque | IxKDepInner -> true
    | _ -> false

/// Subscript `a` of slot `ix` in a read that mixes slots, as the position it
/// names (formalism 3.10): Choice1Of2 a written value of the slot's EnumIdx,
/// looked up and checked; Choice2Of2 the subscript itself, a value of ANOTHER
/// EnumIdx observed. A compiler's own coordinate is a position already.
let private labelCoordinate (ix: IRIndexType) (a: TypedExpr) : Choice<TypedExpr, TypedExpr> =
    if ix.IxKind <> IxKPlain || a.Kind.IsTExprTuple || a.Kind.IsTExprWildcard
       || isMintedCoordinate a || mentionsReservedName a then Choice2Of2 a
    else
        let a =
            match intEnumKeysOfType a.Type with
            | Some (tag, keys) when ix.Tag <> Some tag -> posToKey keys a
            | _ -> a
        match enumKeyOrdinal ix a with
        | Some ordinal -> Choice1Of2 ordinal
        | None -> Choice2Of2 a

/// Is coordinate `a` of a compact group PROVEN: a literal inside the group's
/// static extent, a value of the group's own index type, or a position whose
/// static bounds fit?
let private provenInGroup (ix: IRIndexType) (a: TypedExpr) : bool =
    let extent = Blade.IRPrint.tryEvalIntIR ix.Extent
    if isLiteralIndex a then anonLiteralInExtent ix a
    else
        match ix.Tag |> Option.filter (fun t -> not (t.StartsWith "__")) with
        | Some tag -> isProvenIndex (Some tag) a || boundsProve extent a
        | None -> provenForAnonSlot extent a

/// THE KEY OF A COMPOUND OR SPARSE READ, each coordinate as its axis stores it
/// (gaps G753, G754): over an `EnumIdx` axis a written value is looked up and a
/// value of that type is its ordinal already; into any other axis a value of an
/// integer `EnumIdx` is observed. The table then checks the key. A tuple VALUE
/// with such a coordinate is taken apart, bound once first.
let private keyedSubscripts (arr: TypedExpr) (idxs: TypedExpr list) : TypedExpr list =
    let coordinate (ix: IRIndexType) (a: TypedExpr) =
        match labelCoordinate ix a with
        | Choice1Of2 e | Choice2Of2 e -> e
    match arr.Type, idxs with
    | ArrayElem { IndexTypes = head :: _ }, key :: rest when isKeyedRecord head ->
        let records = coordinateRecords head
        let members (xs: TypedExpr list) =
            let xs = List.map2 coordinate (List.truncate xs.Length records) xs
            TExprTuple xs, IRTTuple (xs |> List.map (_.Type))
        (match key.Kind, IR.stripUnits key.Type with
         | TExprTuple xs, _ when xs.Length <= records.Length ->
             let kind, ty = members xs
             { key with Kind = kind; Type = ty } :: rest
         | _, IRTTuple ts when ts.Length <= records.Length ->
             let differs (ix: IRIndexType) (t: IRType) =
                 match intEnumKeysOfType t with
                 | Some (tag, _) -> ix.Tag <> Some tag
                 | None ->
                     ix.Tag |> Option.exists (fun tag ->
                         match subscriptGuardCtx.Value with
                         | Some ctx -> (ctx.EnumKeys tag).IsSome || (ctx.EnumLabels tag).IsSome
                         | None -> false)
             (match subscriptGuardCtx.Value with
              | Some ctx when List.exists2 differs (List.truncate ts.Length records) ts ->
                  let mk k ty = mkTypedSpan k ty key.Span
                  let vid = ctx.FreshId ()
                  let v = mk (TExprVar ($"__key{vid}", vid, None)) key.Type
                  let projections =
                      ts |> List.mapi (fun i t -> mk (TExprTupleIndex (v, mk (TExprLit (Blade.Ast.LitInt (int64 i))) (IRTScalar ETInt64))) t)
                  let kind, ty = members projections
                  let tb : TypedBinding = {
                      Name = $"__key{vid}"; VarId = vid; Type = key.Type
                      Identity = None; IsMutable = false; IsLetMut = false; Ascribed = false; Value = key
                      SubBindings = []; Destructure = DSPositional; PostChecks = []; ErasedType = None }
                  mk (TExprBlock ([ TStmtLet tb ], Some (mk kind ty))) ty :: rest
              | _ -> idxs)
         | _ when records.Length = 1 -> coordinate records.Head key :: rest
         // (a compound's flat coordinates, where the reader has not packed them:
         // an application typed before its head was known to be one)
         | _ when head.IxKind = IxKCompound ->
             idxs |> List.mapi (fun k a -> match List.tryItem k records with Some ix -> coordinate ix a | None -> a)
         | _ -> idxs)
    | _ -> idxs

/// Wrap the unproven subscripts of one (zonked) read in their guards.
/// `boundTemp`: `arr` is the `__arr` binding zonkExpr made of an array
/// expression (a user read, not a compiler buffer).
let rec private guardSubscriptsPlainAt (boundTemp: bool) (arr: TypedExpr) (idxs: TypedExpr list) : TypedExpr list =
    guardSubscriptsPlainAtWith (fun span k -> arrayExtentExpr arr span k) boundTemp arr idxs

/// guardSubscriptsPlainAt with the RUN-TIME extent of slot k supplied by
/// `extentOf` (an assignment target's selection tree reads it through the
/// selection: pureSelectionExtent).
and private guardSubscriptsPlainAtWith (extentOf: Blade.Ast.Span -> int -> TypedExpr option)
                                       (boundTemp: bool) (arr: TypedExpr) (idxs: TypedExpr list) : TypedExpr list =
    let recOwned =
        if boundTemp then None else
        match arr.Kind with TExprVar (n, _, _) -> recOwnedSubscripts n | _ -> None
    let synthetic = recOwned.IsNone && not boundTemp && (match arr.Kind with TExprVar (n, _, _) -> isCompilerArrayName n | _ -> false)
    // Only recursion's leading key has the zero-history/membership guard.
    // Compiler copy coordinates remain trusted; every user slice coordinate
    // below goes through exactly the ordinary subscript judgment.
    let owned k a = recOwned |> Option.exists (fun count -> k < count || isMintedCoordinate a)
    let judged = match arr.Type with ArrayElem at -> mkArrayLike (asGuardedSlots at) | t -> t
    match judged with
    | ArrayElem at when not synthetic && idxs.Length <= at.IndexTypes.Length
                        && not (idxs |> List.exists (_.Kind.IsTExprTuple)) ->
        let rank = at.IndexTypes.Length
        // The extent of slot k read off the array itself (arrayExtentExpr).
        let runtimeExtent (a: TypedExpr) (k: int) : TypedExpr option = extentOf a.Span k
        // A RAGGED row's own length, for its inner coordinate, checked in ONE
        // short-circuit condition that first checks the OUTER coordinate
        // (when its row count is static) -- `0 <= i < rows && 0 <= j <
        // extents(u(i))` -- so the row is never formed from a bad `i`. Placed
        // on the OUTER subscript of a flat read `u(i, j)`: C++ evaluates an
        // operator[]'s argument before the call, so the check runs before the
        // row view exists. A curried read `u(i)(j)` checks on `j`. Only for row
        // expressions that are safe to evaluate twice (isRepeatableRow; a read
        // of any other is bound first, boundRaggedRead).
        let intTy = IRTScalar ETInt64
        let boolTy = IRTScalar ETBool
        let mkAt (a: TypedExpr) k ty = mkTypedSpan k ty a.Span
        let inRange (a: TypedExpr) (v: TypedExpr) (ext: TypedExpr) =
            [ mkAt a (TExprBinOp (Blade.Ast.Elementwise, Blade.Ast.OpLe, mkAt a (TExprLit (Blade.Ast.LitInt 0L)) intTy, v)) boolTy
              mkAt a (TExprBinOp (Blade.Ast.Elementwise, Blade.Ast.OpLt, v, ext)) boolTy ]
        // The row count: static when the extent is, else read off the array
        // (`extents(u)[0]`, as the plain guard below reads it). Never dropped:
        // the row view must not be formed from an unchecked outer coordinate.
        let outerConds (baseArr: TypedExpr) (baseAt: IRArrayType) (i: TypedExpr) =
            match Blade.IRPrint.tryEvalIntIR baseAt.IndexTypes[0].Extent with
            | Some n -> inRange i i (mkAt i (TExprLit (Blade.Ast.LitInt n)) intTy)
            | None ->
                if not (hasOwnExtents baseArr) then [] else
                let r = baseAt.IndexTypes.Length
                let exts =
                    if r = 1 then mkAt i (TExprExtents baseArr) intTy
                    else mkAt i (TExprTupleIndex (mkAt i (TExprExtents baseArr) (IRTTuple (List.replicate r intTy)),
                                                  mkAt i (TExprLit (Blade.Ast.LitInt 0L)) intTy)) intTy
                inRange i i exts
        let checkedBlock (a: TypedExpr) (conds: TypedExpr list) =
            let cond = conds |> List.reduce (fun l r -> mkAt a (TExprBinOp (Blade.Ast.Elementwise, Blade.Ast.OpAnd, l, r)) boolTy)
            mkAt a (TExprBlock ([ TStmtExpr (mkAt a (TExprConstraintCheck (cond, "BL8006", "index out of bounds: a position outside its ragged row")) IRTUnit) ], Some a)) a.Type
        // The same check on a coordinate that is evaluated once: an impure one
        // is bound inside its own subscript, as guardIndex binds it.
        let checkedOnce (a: TypedExpr) (condsOf: TypedExpr -> TypedExpr list) =
            match subscriptGuardCtx.Value with
            | Some ctx when not (isPureIndexExpr a || isKeyRead a) ->
                let vid = ctx.FreshId ()
                let name = $"__sub{vid}"
                let v = mkAt a (TExprVar (name, vid, None)) a.Type
                let tb : TypedBinding = {
                    Name = name; VarId = vid; Type = a.Type
                    Identity = None; IsMutable = false; IsLetMut = false; Ascribed = false; Value = a
                    SubBindings = []; Destructure = DSPositional; PostChecks = []; ErasedType = None }
                match (checkedBlock v (condsOf v)).Kind with
                | TExprBlock (check, final) -> mkAt a (TExprBlock (TStmtLet tb :: check, final)) a.Type
                | _ -> a
            | None when not (isPureIndexExpr a || isKeyRead a) ->
                Blade.Failure.internalError "zonk" "an impure ragged subscript needs a guard binding, but zonk ran without a SubscriptGuardCtx (only TypeCheck.checkModule may zonk a module)"
            | _ -> checkedBlock a (condsOf a)
        // Slot k is the axis of a per-group result (asPlainGroupAxes).
        let isGroupAxis (k: int) =
            at.IndexTypes[k].IxKind = IxKPlain
            && (match arr.Type with
                | ArrayElem written -> written.IndexTypes[k].IxKind = IxKGroupOuter
                | _ -> false)
        // An integer EnumIdx VALUE subscripting a slot of ANOTHER type (an
        // anonymous axis) is observed: its key is the position read there. Not
        // on a per-group axis: there the value names a GROUP, as it does in
        // `gv(p)`, its written value counts none, and the two would answer with
        // different groups. Refused, as a text label is.
        let observed (k: int) (a: TypedExpr) =
            match intEnumKeysOfType a.Type, subscriptGuardCtx.Value with
            | Some (tag, _), Some ctx when isGroupAxis k ->
                ctx.EnumKeyErrors.Add((a.Span, $"a value of the EnumIdx type '{displayTagName tag}' does not index a per-group result, whose axis is counted by position: give the result its key type, `let s: Array<Float64 like {displayTagName tag}> = ...`, and index that, or write the position itself (`Int64(..)` of the value is its written value)"))
                a
            // (a compound's or a sparse array's key: keyedSubscripts)
            | _ when isKeyedRecord at.IndexTypes[k] -> a
            | Some (tag, keys), _ when at.IndexTypes[k].Tag <> Some tag -> posToKey keys a
            | _ -> a
        let raggedCell =
            rank = 2 && idxs.Length = 2 && isRaggedAxis at.IndexTypes[1] && isRepeatableRow arr
            && ((Blade.IRPrint.tryEvalIntIR at.IndexTypes[0].Extent).IsSome || hasOwnExtents arr)
            && not idxs[1].Kind.IsTExprWildcard && not (mentionsReservedName idxs[1])
        // (a halo window's read at a literal offset keeps its shape, as below)
        let raggedFlat =
            raggedCell && isRepeatableIndex idxs[1] && not idxs[0].Kind.IsTExprWildcard
            && (isPureIndexExpr idxs[0] || (isPositionType idxs[0].Type && not (isStaticHaloRead idxs[0])))
        // Otherwise the inner coordinate is checked in its own subscript, after
        // the row's: one that must be evaluated once, a halo window's cell
        // `u(i, w(1))`, or any beside a row coordinate `w(1)`, which keeps its
        // shape for the halo's own comparison. (A read whose row coordinate the
        // inner one could change is bound instead, boundRaggedRead.)
        let raggedInner =
            raggedCell && not raggedFlat && isRepeatableCoordinate idxs[0]
            && (isRepeatableIndex idxs[1] || isPositionType idxs[1].Type)
        let raggedConds (i: TypedExpr) (j: TypedExpr) =
            let rowTy = mkArrayLike { at with IndexTypes = [ at.IndexTypes[1] ] }
            let row = mkAt i (TExprIndex (arr, [ i ], None)) rowTy
            outerConds arr at i @ inRange j j (mkAt j (TExprExtents row) intTy)
        let raggedFlatCheck (i: TypedExpr) =
            // the coordinate the read uses: a label's written value
            let j = observed 1 (idxs[1])
            checkedOnce i (fun i -> raggedConds i j)
        let raggedCurriedCheck (j: TypedExpr) =
            let outer =
                match arr.Kind with
                | TExprIndex (b, [ i ], _) | TExprApp (b, [ i ]) ->
                    (match b.Type with
                     | ArrayElem bat when bat.IndexTypes.Length = 2 -> outerConds b bat i
                     | _ -> [])
                | _ -> []
            checkedOnce j (fun j -> outer @ inRange j j (mkAt j (TExprExtents arr) intTy))
        List.mapi (fun k (a: TypedExpr) ->
            if owned k a then a else
            let ix = at.IndexTypes[k]
            let a = observed k a
            match enumKeyOrdinal ix a with
            | Some ord -> ord
            | None ->
            // A label into a per-group result's axis (`reduce(g, (+))` per row of
            // a group_by): that axis is counted by position, and the text of a
            // label is none. The grouped value itself takes one (groupReadSubscripts).
            (match a.Type, subscriptGuardCtx.Value with
             | LabelType (tag, _), Some ctx when ix.IxKind = IxKGroupOuter || isGroupAxis k ->
                 ctx.EnumKeyErrors.Add((a.Span, $"a label of '{displayTagName tag}' does not index a per-group result, whose axis is counted by position: give the result its key type, `let s: Array<Float64 like {displayTagName tag}> = ...`, and index that"))
             | _ -> ())
            // THE RAGGED INNER COORDINATE (formalism 3.10): checked at run
            // time against its row's own length, `extents(u(i))` (BL8006). It
            // was never checked: `u(0, 2)` on a length-1 row read row 1's
            // cell. A literal one the checker could see is judged at compile
            // time too (TypeCheckSupport.raggedInnerLiteralError).
            match k with
            | 0 when raggedFlat -> raggedFlatCheck a
            | 1 when raggedFlat -> a
            | 1 when raggedInner -> checkedOnce a (fun j -> raggedConds (observed 0 (idxs[0])) j)
            | 0 when rank = 1 && isRaggedAxis ix && isRepeatableRow arr
                     && (isPureIndexExpr a || isKeyRead a || isPositionType a.Type)
                     && not a.Kind.IsTExprWildcard && not (mentionsReservedName a) -> raggedCurriedCheck a
            // A halo's window read of a per-group result whose group count is a
            // run-time value: the halo loop's own comparison covers it.
            | _ when isGroupAxis k && not boundTemp && arr.Kind.IsTExprVar
                     && (Blade.IRPrint.tryEvalIntIR ix.Extent).IsNone && isStaticHaloRead a -> a
            | _ ->
            // A LITERAL position into a plain slot with NO static extent --
            // `m(5)` with `m: T^1`, or `m: Array<Float64 like Idx<n>>` (formalism
            // 3.10 rule 3). Rule 3 checks a literal at compile time against the
            // static extent; here there is none, so it was checked nowhere and a
            // read past a short argument returned whatever lay beyond it. It is
            // checked at run time against the array's own extent instead, named
            // slot or anonymous alike -- rule 3 is not limited to named slots,
            // only the guarantee for COMPUTED subscripts is. In a shape-
            // specialized copy the extent is a literal again, and the test of
            // an in-range literal folds away.
            match ix.IxKind, ix.Symmetry with
            // A direct static range can lower to offset + ordinal, with no
            // array storage left to check the ordinal. Preserve its indexing
            // check explicitly, including an anonymous range's computed
            // position (which the named-axis rule below does not cover).
            | IxKPlain, SymNone when ix.Rank = 1 && rank = 1
                                     && (match arr.Kind with TExprRange _ | TExprDotDot _ -> true | _ -> false)
                                     && (Blade.IRPrint.tryEvalIntIR ix.Extent).IsSome
                                     && not (isLiteralIndex a)
                                     && not a.Kind.IsTExprWildcard
                                     && not (ix.Tag |> Option.exists (fun tag -> isProvenIndex (Some tag) a))
                                     && not (isAnonSlotTag ix && provenForAnonSlot (Blade.IRPrint.tryEvalIntIR ix.Extent) a)
                                     && not (guardedOrHaloIndex a) ->
                let n = (Blade.IRPrint.tryEvalIntIR ix.Extent).Value
                let ext = mkAt a (TExprLit (Blade.Ast.LitInt n)) intTy
                guardIndex a ext $"a position outside the range (0 .. {n - 1L})"
            // A LITERAL position into an ANONYMOUS plain slot with a STATIC
            // extent (`Int64(0..n) |> compute`, an anonymous map axis). The type
            // checker's literal rule stands down on a `__`-tagged slot (its
            // extent may still fold, TypeCheckSupport.subscriptStaticExtent), and
            // the anonymous-slot arm below takes no literal, so `a(5)` of a
            // two-cell array was read -- or written -- out of bounds, silently,
            // in both compiled lanes, where the interpreter fails BL8006. It is
            // PROVED only inside the folded extent (no guard: an in-range
            // literal emits as before); any other literal (past the end, of an
            // empty slot, negative) gets the run-time guard a computed position
            // gets (the decision-6 round's ruling: not a compile-time refusal).
            | IxKPlain, SymNone when ix.Rank <= 1
                                     && isLiteralIndex a
                                     // Synthetic buffers skipped inference's literal
                                     // rule too. A user slice literal needs this
                                     // judgment even when the axis is named.
                                     && (isAnonSlotTag ix || recOwned.IsSome)
                                     && (Blade.IRPrint.tryEvalIntIR ix.Extent).IsSome
                                     && not (anonLiteralInExtent ix a) ->
                let n = (Blade.IRPrint.tryEvalIntIR ix.Extent).Value
                guardIndex a (mkAt a (TExprLit (Blade.Ast.LitInt n)) intTy) (anonLiteralOutside n)
            | IxKPlain, SymNone when ix.Rank <= 1
                                     && isLiteralIndex a
                                     && (match ix.Tag with Some t -> not (t.StartsWith "__") || isAnonSlotTag ix | None -> true)
                                     && (Blade.IRPrint.tryEvalIntIR ix.Extent).IsNone
                                     && (runtimeExtent a k).IsSome ->
                let shown = match ix.Tag with Some t -> $"{t} (its extent)" | None -> "the array's extent"
                guardIndex a (runtimeExtent a k).Value $"a literal position outside {shown}"
            // A COMPUTED position into an element of a parameter PACK
            // (`P[0](k)`, `P: Poly<T^1>`). The element's axis is unnamed here,
            // but the arity specialization hands it each caller's array --
            // a NAMED axis included, whose reads formalism 3.10 guarantees --
            // and no guard is placed after zonk. A plain declaration's
            // parameter gets an ARRAY INSTANCE per named axis instead
            // (SharedTables.FuncAxisSubscriptParams); a pack's elements cannot be
            // fixed one by one, so the read is checked against the element's
            // own extent for every caller, named or anonymous alike.
            | IxKPlain, SymNone when ix.Rank <= 1
                                     && ix.Tag.IsNone
                                     && isPackElement arr
                                     && not (isLiteralIndex a)
                                     && not a.Kind.IsTExprWildcard
                                     && not (mentionsReservedName a)
                                     && not (guardedOrHaloIndex a)
                                     && (runtimeExtent a k).IsSome ->
                guardIndex a (runtimeExtent a k).Value "a position outside the pack element's extent"
            | _ ->
            match guardableSlot ix with
            | Some tag when not a.Kind.IsTExprWildcard
                            && not (isLiteralIndex a)
                            && not (mentionsReservedName a)
                            && not (isProvenIndex (Some tag) a)
                            && not (boundsProve (Blade.IRPrint.tryEvalIntIR ix.Extent) a) ->
                let intTy = IRTScalar ETInt64
                let mkT k ty = mkTypedSpan k ty a.Span
                let extent =
                    match Blade.IRPrint.tryEvalIntIR ix.Extent with
                    | Some n -> Some (mkT (TExprLit (Blade.Ast.LitInt n)) intTy, $"0 .. {n - 1L}")
                    | None ->
                        // runtime extent: read it off the array itself
                        runtimeExtent a k |> Option.map (fun exts -> (exts, "its extent"))
                match extent with
                | Some (ext, shown) -> guardIndex a ext $"a position outside {tag} ({shown})"
                | None -> a
            | Some _ -> a
            | None ->
            // AN ANONYMOUS SLOT (G192 (1)): proven or checked, like a named one.
            if anonPlainSlot ix && isPositionType a.Type && not (isOpenWindowRead a)
               && not a.Kind.IsTExprWildcard && not (isLiteralIndex a)
               && not (mentionsReservedName a)
               && not (provenForAnonSlot (Blade.IRPrint.tryEvalIntIR ix.Extent) a) then
                let intTy = IRTScalar ETInt64
                match Blade.IRPrint.tryEvalIntIR ix.Extent with
                | Some n -> guardIndex a (mkTypedSpan (TExprLit (Blade.Ast.LitInt n)) intTy a.Span) $"a position outside the array (0 .. {n - 1L})"
                | None ->
                    match runtimeExtent a k with
                    | Some exts -> guardIndex a exts "a position outside the array (its extent)"
                    | None -> a
            else a) idxs
    | ArrayElem at when not synthetic ->
        // A read mixing a structured slot (a compact group read by its flat
        // coordinates, a compound / sparse tuple key) with plain slots: each
        // plain one-coordinate slot is still proven or checked, against its
        // STATIC extent (G192 (1); the structured coordinates keep their own
        // disciplines).
        let slots = subscriptSlots at idxs
        // G208 (2): a plain slot with a RUN-TIME extent beside a compact group
        // (`Array<Float64 like Idx<n>, SymIdx<2, 3>>` read flat, `A(i, 0, 1)`).
        // A record position is no extent accessor here: `extents` lowers to
        // the PHYSICAL axes (a rank-r compact group spans r of them), and a
        // flat read's subscript s addresses physical axis s. So the extent is
        // read off a directly named array as physical axis s -- an extents
        // tuple typed with one entry per physical axis (Lowering honours the
        // node's own tuple length). Compound / sparse storage has no such
        // axes (a trailing stride, gap G208's remainder): not placed here.
        let isCompactRec = isCompactGroup
        let physCount =
            at.IndexTypes |> List.sumBy (fun ix -> if isCompactRec ix then ix.Rank else 1)
        let physicalExtent (a: TypedExpr) (s: int) : TypedExpr option =
            let flat = idxs.Length > at.IndexTypes.Length
            let simpleRecords =
                at.IndexTypes |> List.forall (fun ix ->
                    isCompactRec ix || (ix.IxKind = IxKPlain && ix.Symmetry = SymNone && ix.Rank <= 1))
            match arr.Kind, recordOfCoordinate at s with
            | TExprVar _, Some r when flat && simpleRecords && s < physCount ->
                // `extents(arr)` at the slot's RECORD position: every lane maps
                // a record to its physical axis (IR.recordPhysicalAxis, G295),
                // before a compact group or after one
                let intTy = IRTScalar ETInt64
                let mk k ty = mkTypedSpan k ty a.Span
                Some (mk (TExprTupleIndex (mk (TExprExtents arr) (IRTTuple (List.replicate at.IndexTypes.Length intTy)),
                                           mk (TExprLit (Blade.Ast.LitInt (int64 r))) intTy)) intTy)
            | _ -> None
        // A flat mixed access whose array is an EXPRESSION (an `if` of arrays,
        // a call result) at an unproven run-time plain position: its extent
        // cannot be read without evaluating the array again, so the access is
        // REFUSED here, never read unchecked (gap G208).
        let refuseAfterGroup (a: TypedExpr) =
            match subscriptGuardCtx.Value with
            | Some ctx ->
                ctx.EnumKeyErrors.Add((a.Span, "a position into a plain slot whose extent is known only at run time, of an array EXPRESSION (an `if` of arrays, a call result) whose type also holds a compact group (SymIdx / AntisymIdx / HermitianIdx), read flat: its bounds check needs the array's extent, which cannot be read without evaluating the expression again (gap G208), so the access is refused rather than read unchecked. Bind the array to a name first."))
            | None -> ()
            a
        List.mapi2 (fun (s: int) (a: TypedExpr) (slot: IRIndexType option) ->
            if owned s a then a else
            match slot |> Option.map (fun ix -> labelCoordinate ix a) |> Option.defaultValue (Choice2Of2 a) with
            | Choice1Of2 ordinal -> ordinal
            | Choice2Of2 a ->
            match slot with
            | Some ix when ix.IxKind = IxKPlain && ix.Symmetry = SymNone && ix.Rank <= 1
                           && isPositionType a.Type && not (isOpenWindowRead a)
                           && not a.Kind.IsTExprWildcard && not a.Kind.IsTExprTuple
                           && (not (isLiteralIndex a) || (Blade.IRPrint.tryEvalIntIR ix.Extent).IsNone
                               // a literal outside an anonymous slot's static
                               // extent: guarded, like a computed position
                               || ((isAnonSlotTag ix || recOwned.IsSome) && not (anonLiteralInExtent ix a)))
                           && not (mentionsReservedName a) ->
                let userTag = ix.Tag |> Option.filter (fun t -> not (t.StartsWith "__"))
                let proven =
                    if recOwned.IsSome && isLiteralIndex a then anonLiteralInExtent ix a else
                    match userTag with
                    | Some tag -> isProvenIndex (Some tag) a
                    | None -> not (isAnonSlotTag ix) || provenForAnonSlot (Blade.IRPrint.tryEvalIntIR ix.Extent) a
                let shown = match userTag with Some t -> t | None -> "the array"
                match Blade.IRPrint.tryEvalIntIR ix.Extent with
                | Some n when not proven ->
                    guardIndex a (mkTypedSpan (TExprLit (Blade.Ast.LitInt n)) (IRTScalar ETInt64) a.Span)
                        $"a position outside {shown} (0 .. {n - 1L})"
                // G208 (2): a run-time extent -- a computed position, or a
                // literal (formalism 3.10 rule 3: no static extent to judge
                // it against) -- checked against the array's physical axis
                | None when isLiteralIndex a || not proven ->
                    (match physicalExtent a s with
                     | Some ext ->
                         let what = if isLiteralIndex a then $"a literal position outside {shown} (its extent)" else $"a position outside {shown} (its extent)"
                         guardIndex a ext what
                     | None when idxs.Length > at.IndexTypes.Length
                                 && at.IndexTypes |> List.forall (fun ix -> isCompactRec ix || (ix.IxKind = IxKPlain && ix.Symmetry = SymNone && ix.Rank <= 1)) ->
                         refuseAfterGroup a
                     | None -> a)
                | _ -> a
            // A COORDINATE of a compact group read flat (`M(i, j)`, M over
            // SymIdx<2, J>): each coordinate lies in 0 .. n - 1 of the group's
            // base extent. A literal is judged at type checking where that
            // extent is static and named (the compact literal rule), and proved
            // here inside a static one; a COMPUTED coordinate was checked
            // nowhere, and `M(6, 0)` canonicalized to a cell past its row (floor
            // round, the F4 neighbour audit). Proven by the group's index tag or
            // a coordinate the anonymous rule proves, checked otherwise: against
            // the static extent, or the one the array carries when only the run
            // knows it (gap G751). An array expression with no such extent to
            // read is bound first (needsBoundArray).
            | Some ix when isCompactRec ix && ix.IxKind = IxKPlain
                           && isPositionType a.Type && not (isOpenWindowRead a) && not (isMintedCoordinate a)
                           && not a.Kind.IsTExprWildcard && not a.Kind.IsTExprTuple
                           && not (mentionsReservedName a) ->
                if provenInGroup ix a then a
                else
                    let shown =
                        match ix.Tag |> Option.filter (fun t -> not (t.StartsWith "__")) with
                        | Some t -> $"the coordinates of {t}"
                        | None -> "the group's coordinates"
                    match Blade.IRPrint.tryEvalIntIR ix.Extent with
                    | Some n ->
                        guardIndex a (mkTypedSpan (TExprLit (Blade.Ast.LitInt n)) (IRTScalar ETInt64) a.Span)
                            $"a position outside {shown} (0 .. {n - 1L})"
                    | None ->
                        recordOfCoordinate at s
                        |> Option.filter (fun _ -> onlyPlainAndGroups at)
                        |> Option.bind (fun r ->
                            extentOf a.Span r |> Option.orElseWith (fun () -> groupExtentExpr arr a.Span r))
                        |> Option.map (fun ext -> guardIndex a ext $"a position outside {shown} (its extent)")
                        |> Option.defaultValue a
            | _ -> a) idxs slots
    | _ -> idxs

/// A read of a `group_by` result's STORAGE (G1; see groupReadSubscripts for
/// the rules): `grouped(i)` -- the group coordinate, judged on the
/// subscript -- or `grouped(i, j)`, judged as ONE block that binds each
/// coordinate once (`__gi`, `__gj`), checks both, and reads with the
/// bindings, so an impure or non-trivial row coordinate (`k % 3`, `f(k)`) is
/// checked too and evaluated once. Answers the read (or the guarded row
/// read), None when `arr` is not grouped storage.
let private groupStorageRead (arr: TypedExpr) (idxs: TypedExpr list) (nodeTy: IRType) : TypedExpr option =
    let intTy = IRTScalar ETInt64
    let boolTy = IRTScalar ETBool
    let mkAt (a: TypedExpr) k ty = mkTypedSpan k ty a.Span
    let wild (a: TypedExpr) = a.Kind.IsTExprWildcard || mentionsReservedName a
    let inRange (a: TypedExpr) (v: TypedExpr) (ext: TypedExpr) =
        [ mkAt a (TExprBinOp (Blade.Ast.Elementwise, Blade.Ast.OpLe, mkAt a (TExprLit (Blade.Ast.LitInt 0L)) intTy, v)) boolTy
          mkAt a (TExprBinOp (Blade.Ast.Elementwise, Blade.Ast.OpLt, v, ext)) boolTy ]
    let conj (a: TypedExpr) (conds: TypedExpr list) =
        conds |> List.reduce (fun l r -> mkAt a (TExprBinOp (Blade.Ast.Elementwise, Blade.Ast.OpAnd, l, r)) boolTy)
    match subscriptGuardCtx.Value, arr.Type with
    | Some ctx, ArrayElem at when at.IndexTypes.Length = 2 && at.IndexTypes[0].IxKind = IxKGroupOuter
                                   // the GROUPED storage itself (its rows are a group's members), not
                                   // a per-group kernel's result over the same group axis
                                   && at.IndexTypes[1].IxKind = IxKGroupMember
                                   && (idxs.Length = 1 || idxs.Length = 2) && arr.Kind.IsTExprVar
                                   && not (match arr.Kind with TExprVar (n, _, _) -> isCompilerArrayName n | _ -> true) ->
        match ctx.GroupOuter at.IndexTypes[0].Id with
        | Some { Type = IRTGroupKeys (gko, _, enumVals) } when not (wild idxs[0]) ->
            let i = idxs[0]
            let gname = match arr.Kind with TExprVar (n, _, _) -> n | _ -> "the grouped value"
            let keyTag = gko.Tag |> Option.filter (fun t -> not (t.StartsWith "__"))
            let staticCount =
                match enumVals with
                | Some vs -> Some (int64 vs.Length)
                | None -> Blade.IRPrint.tryEvalIntIR gko.Extent
            let keyTyped =
                match IR.stripUnits i.Type, keyTag with
                | IRTIdxTagged (_, IRefNamed t), Some r -> t = r
                | _ -> false
            let isString = match IR.stripUnits i.Type with IRTIdxTagged (IRTScalar ETString, _) -> true | _ -> false
            // A string LABEL becomes its position (checked); an integer key
            // already is one (D2).
            let i1 = if keyTyped && isString then enumKeyOrdinal gko i |> Option.defaultValue i else i
            let litValue =
                match i.Kind with
                | TExprLit (Blade.Ast.LitInt n) -> Some n
                | TNegIntLit n -> Some (-n)
                | _ -> None
            let outerProven =
                keyTyped
                || (match litValue, staticCount with
                    | Some v, Some n ->
                        if v < 0L || v >= n then
                            ctx.EnumKeyErrors.Add((i.Span, $"group position {v} is outside the groups of '{gname}' (0 .. {n - 1L}): a plain integer subscript of a grouped value is a group POSITION (a key is a value of the grouping's key type)"))
                        true
                    | _ -> false)
            let jOpt = if idxs.Length = 2 && not (wild idxs[1]) then Some idxs[1] else None
            if outerProven && jOpt.IsNone then Some (mkAt i (TExprIndex (arr, i1 :: List.tail idxs, None)) nodeTy)
            else
                let letOf (name: string) (vid: IRId) (ty: IRType) (value: TypedExpr) =
                    TStmtLet { Name = name; VarId = vid; Type = ty
                               Identity = None; IsMutable = false; IsLetMut = false; Ascribed = false; Value = value
                               SubBindings = []; Destructure = DSPositional; PostChecks = []; ErasedType = None }
                let gvid = ctx.FreshId ()
                let gv = mkAt i (TExprVar ($"__gi{gvid}", gvid, None)) i1.Type
                // The group count: static, or the grouped value's own extent.
                let count =
                    match staticCount with
                    | Some n -> mkAt i (TExprLit (Blade.Ast.LitInt n)) intTy
                    | None ->
                        mkAt i (TExprTupleIndex (mkAt i (TExprExtents arr) (IRTTuple [ intTy; intTy ]),
                                                 mkAt i (TExprLit (Blade.Ast.LitInt 0L)) intTy)) intTy
                let outerConds = if outerProven then [] else inRange i gv count
                let check (a: TypedExpr) (conds: TypedExpr list) =
                    TStmtExpr (mkAt a (TExprConstraintCheck (conj a conds, "BL8006",
                                         $"index out of bounds: a position outside the groups of {gname} or outside its group's rows")) IRTUnit)
                match jOpt with
                | None ->
                    // A row read: the guarded group coordinate.
                    let guarded = mkAt i (TExprBlock ([ letOf $"__gi{gvid}" gvid i1.Type i1; check i outerConds ], Some gv)) i1.Type
                    Some (mkAt i (TExprIndex (arr, guarded :: List.tail idxs, None)) nodeTy)
                | Some j ->
                    // A cell read: both coordinates bound once, checked, read.
                    let gjid = ctx.FreshId ()
                    let gj = mkAt j (TExprVar ($"__gj{gjid}", gjid, None)) j.Type
                    let rowTy = mkArrayLike { at with IndexTypes = [ at.IndexTypes[1] ] }
                    let rowLen = mkAt i (TExprExtents (mkAt i (TExprIndex (arr, [ gv ], None)) rowTy)) intTy
                    let stmts =
                        [ letOf $"__gi{gvid}" gvid i1.Type i1
                          letOf $"__gj{gjid}" gjid j.Type j
                          check i (outerConds @ inRange j gj rowLen) ]
                    Some (mkAt i (TExprBlock (stmts, Some (mkAt i (TExprIndex (arr, [ gv; gj ], None)) nodeTy))) nodeTy)
        | _ -> None
    | _ -> None

/// GROUP_BY READS (G1). A `group_by` result is ragged -- groups x the
/// group's rows -- and neither coordinate was checked: over two-row groups
/// `lambda(g) -> g(2)` read past its group, and `grouped(0, 5)` read row 5 of
/// group 0. The rules are formalism 3.10's, with D2's for keys:
///   * the GROUP coordinate. A value whose TYPE is the grouping's key type
///     (`Nat<R>` over an `EnumIdx R` or `Idx` grouping) is a KEY: an integer
///     key is already its position (D2), a string label is mapped to its
///     position (BL8006 for one the type does not declare). A plain integer
///     is a POSITION -- what `group_bucket` returns, and every position of a
///     dynamic grouping -- checked against the group count: a literal at
///     type checking when the count is static (BL4003), at run time
///     otherwise (BL8006);
///   * the ROW coordinate: checked at run time against the group's own
///     length, `extents(grouped(i))` -- the grouping's offsets, which the
///     grouped value's extents table carries (CodeGenExprSupport.
///     emitGroupedExtentsTable; the interpreter's rows know their lengths),
///     so the check holds wherever the value goes, a captured kernel
///     included (BL8006); a peeled row (`lambda(g) -> g(2)`, `let g0 =
///     grouped(0)`) against `extents(g)`.
/// Answers None when `arr` is not such a read.
let private groupReadSubscripts (arr: TypedExpr) (idxs: TypedExpr list) : TypedExpr list option =
    let intTy = IRTScalar ETInt64
    let mkAt (a: TypedExpr) k ty = mkTypedSpan k ty a.Span
    let wild (a: TypedExpr) = a.Kind.IsTExprWildcard || mentionsReservedName a
    match subscriptGuardCtx.Value, arr.Type with
    // A PEELED ROW: a group kernel's row parameter or a let-bound row.
    | Some _, ArrayElem at when at.IndexTypes.Length = 1 && at.IndexTypes[0].IxKind = IxKGroupMember
                                 && idxs.Length = 1 && arr.Kind.IsTExprVar
                                 && not (match arr.Kind with TExprVar (n, _, _) -> isCompilerArrayName n | _ -> true)
                                 && not (wild idxs[0]) ->
        let j = idxs[0]
        Some [ guardIndex j (mkAt j (TExprExtents arr) intTy) "a position outside its group's rows" ]
    // A ROW READ OF THE GROUPED VALUE, `grouped(i)`: the group coordinate
    // (groupStorageRead judges a read of one CELL, `grouped(i, j)`).
    | Some _, ArrayElem at when at.IndexTypes.Length = 2 && idxs.Length = 1 ->
        groupStorageRead arr idxs (mkArrayLike { at with IndexTypes = [ at.IndexTypes[1] ] })
        |> Option.bind (fun e ->
            match e.Kind with
            | TExprIndex (_, [ i' ], _) -> Some [ i' ]
            | _ -> None)
    | _ -> None

/// The subscripts of one read as the positions and keys its storage takes, before
/// their guards.
let private subscriptPositions (arr: TypedExpr) (idxs: TypedExpr list) : TypedExpr list =
    keyedSubscripts arr (foldProductSubscripts arr (labelSubscripts arr idxs))

let private guardSubscripts (arr: TypedExpr) (idxs: TypedExpr list) : TypedExpr list =
    match groupReadSubscripts arr idxs with
    | Some guarded -> guarded
    | None -> guardSubscriptsPlainAt false arr idxs

/// Set while zonking an ASSIGNMENT TARGET (zonkStmt / TExprAssign), read and
/// cleared by the very next zonkExpr: the outermost subscript of a target
/// is never bound once (a `{ let __arrN = ..; __arrN(k) }` value is no
/// lvalue); its read-side checks stand (gap G208: a write through a call
/// result or an `if` of arrays with a runtime extent is not checked).
let private lvalueTarget = new System.Threading.ThreadLocal<bool>(fun () -> false)

/// Set while zonking an ELEMENT of an array literal, read and cleared by the
/// next zonkExpr: an inner row of a ragged parent literal carries the opaque
/// row type structurally and is no standalone opaque-leading literal (G190
/// (a), Codex diff review round 2: `[[1.0], [2.0, 3.0]]` typed
/// `Array<Float64 like Idx<2>, RaggedIdx<_>>`).
let private literalRow = new System.Threading.ThreadLocal<bool>(fun () -> false)

/// Does this read need its ARRAY bound once before it (G192 (1))? A plain
/// one-coordinate slot whose extent is only known at run time, read at an
/// unproven position, of an array expression arrayExtentExpr cannot read the
/// extent of without evaluating it again (a call result, an `if` of arrays). So
/// does an unproven coordinate of a COMPACT group whose extent only the run
/// knows (gap G751: `gram(M, M)(0, k)`, `packed(v)(i, j)`).
let private needsBoundArray (arr: TypedExpr) (idxs: TypedExpr list) : bool =
    let unreadableGroup =
        match arr.Type with
        | ArrayElem written when idxs.Length > written.IndexTypes.Length ->
            let at = asGuardedSlots written
            onlyPlainAndGroups at && (groupExtentExpr arr arr.Span 0).IsNone
            && List.exists2 (fun (a: TypedExpr) (slot: IRIndexType option) ->
                match slot with
                | Some ix when isCompactGroup ix && (Blade.IRPrint.tryEvalIntIR ix.Extent).IsNone ->
                    isPositionType a.Type && not (isOpenWindowRead a) && not (isMintedCoordinate a)
                    && not a.Kind.IsTExprWildcard && not (mentionsReservedName a) && not (provenInGroup ix a)
                | _ -> false) idxs (subscriptSlots at idxs)
        | _ -> false
    unreadableGroup ||
    match arr.Kind, arr.Type with
    | TExprVar _, _ | TExprField _, _ -> false
    | _, ArrayElem at when idxs.Length <= at.IndexTypes.Length
                          && not (idxs |> List.exists (_.Kind.IsTExprTuple))
                          && (arrayExtentExpr arr arr.Span 0).IsNone
                          && not (isPackElement arr) ->
        List.zip idxs (List.truncate idxs.Length (asPlainGroupAxes at).IndexTypes)
        |> List.exists (fun (a, ix) ->
            ix.IxKind = IxKPlain && ix.Symmetry = SymNone && ix.Rank <= 1
            && isPositionType a.Type && not (isOpenWindowRead a)
            && (Blade.IRPrint.tryEvalIntIR ix.Extent).IsNone
            && not (ix.Tag |> Option.exists (fun t -> t.StartsWith "__" && not (isAnonSlotTag ix)))
            && not a.Kind.IsTExprWildcard && not (mentionsReservedName a)
            && (match ix.Tag with
                | Some tag when not (isAnonSlotTag ix) -> not (isProvenIndex (Some tag) a)
                | _ -> true))
    | _ -> false

/// `{ let __arrN = arr; __arrN(guarded idxs) }`: the read of an array
/// expression whose runtime extent must be read without evaluating it twice.
let private boundArrayRead (arr: TypedExpr) (idxs: TypedExpr list) (nodeTy: IRType)
                           (mkRead: TypedExpr -> TypedExpr list -> TypedExprKind) : TypedExpr =
    match subscriptGuardCtx.Value with
    | Some ctx ->
        let vid = ctx.FreshId ()
        let name = $"__arr{vid}"
        let v = mkTypedSpan (TExprVar (name, vid, None)) arr.Type arr.Span
        let tb : TypedBinding = {
            Name = name; VarId = vid; Type = arr.Type
            Identity = None; IsMutable = false; IsLetMut = false; Ascribed = false; Value = arr
            SubBindings = []; Destructure = DSPositional; PostChecks = []; ErasedType = None }
        let read = mkTypedSpan (mkRead v (guardSubscriptsPlainAt true v idxs)) nodeTy arr.Span
        mkTypedSpan (TExprBlock ([ TStmtLet tb ], Some read)) nodeTy arr.Span
    | None -> mkTypedSpan (mkRead arr (guardSubscripts arr idxs)) nodeTy arr.Span

/// The row coordinate of a ragged cell whose rows an `EnumIdx` names, `u(p, j)`:
/// a label or key is looked up here, before the cell is judged, so the row's
/// check compares its ordinal -- a position like any other, bound once -- and
/// never the label itself (gap G656).
let private raggedRowOrdinals (arr: TypedExpr) (idxs: TypedExpr list) : TypedExpr list =
    match arr.Type, idxs with
    | ArrayElem at, [ i; j ] when at.IndexTypes.Length = 2 && isRaggedAxis at.IndexTypes[1] ->
        (match enumKeyOrdinal at.IndexTypes[0] i, at.IndexTypes[0].Tag with
         | Some ordinal, Some tag -> [ { ordinal with Type = ordinalType tag }; j ]
         | _ -> idxs)
    | _ -> idxs

/// The coordinates of the views an array expression is made of, outermost first.
let rec private raggedCoordinates (e: TypedExpr) : TypedExpr list =
    match e.Kind with
    | TExprIndex (b, xs, _) -> raggedCoordinates b @ xs
    | TExprApp (b, xs) when (match b.Type with ArrayElem _ -> true | _ -> false) -> raggedCoordinates b @ xs
    | TExprField (b, _, _) | TExprTupleIndex (b, { Kind = TExprLit (Blade.Ast.LitInt _) }) -> raggedCoordinates b
    | _ -> []

/// `extents(G(k))` of a row at a checked position (gap G797). The compiled lanes
/// answer an extent off the type or off G's own table and never render the row, so
/// the check of k went with it: a row whose coordinates are more than names and
/// literals is bound first, as `let row = G(k)` then `extents(row)` is written.
let private extentsOfChecked (arr: TypedExpr) (resultTy: IRType) : TypedExprKind =
    let rec holdsCheck (e: TypedExpr) : bool =
        match e.Kind with
        | TExprBlock (stmts, Some last) -> not stmts.IsEmpty || holdsCheck last
        | TExprIf (_, t, f) -> holdsCheck t || holdsCheck f
        | TExprMatch (_, arms) -> arms |> List.exists (fun arm -> holdsCheck arm.Body)
        | _ -> raggedCoordinates e |> List.exists (isPureIndexExpr >> not)
    match subscriptGuardCtx.Value with
    | Some ctx when holdsCheck arr ->
        let vid = ctx.FreshId ()
        let name = $"__exs{vid}"
        let tb : TypedBinding = {
            Name = name; VarId = vid; Type = arr.Type
            Identity = None; IsMutable = false; IsLetMut = false; Ascribed = false; Value = arr
            SubBindings = []; Destructure = DSPositional; PostChecks = []; ErasedType = None }
        let v = mkTypedSpan (TExprVar (name, vid, None)) arr.Type arr.Span
        TExprBlock ([ TStmtLet tb ], Some (mkTypedSpan (TExprExtents v) resultTy arr.Span))
    | _ -> TExprExtents arr

/// One cell of a ragged array or row, at coordinates that are positions of the
/// author's (no hole, no compiler's walk).
let private isRaggedCell (arr: TypedExpr) (idxs: TypedExpr list) : bool =
    (match arr.Type with
     | ArrayElem at when at.IndexTypes.Length = idxs.Length ->
         (match at.IndexTypes with
          | [ row ] | [ _; row ] -> isRaggedAxis row
          | _ -> false)
     | _ -> false)
    && raggedCoordinates arr @ idxs |> List.forall (fun a ->
        isPositionType a.Type && not a.Kind.IsTExprWildcard && not (mentionsReservedName a))

/// Does guardSubscripts check this ragged cell where it stands? Its check spells
/// the row a second time, so the row must repeat; and a coordinate evaluated
/// once, or a halo window's cell, is checked after the row is chosen, so what
/// chose the row must then be `settled`.
let private raggedCheckedInPlace (settled: TypedExpr -> bool) (arr: TypedExpr) (idxs: TypedExpr list) : bool =
    let inner = List.last idxs
    let rows = List.take (idxs.Length - 1) idxs
    isRepeatableRow arr
    && (isRepeatableIndex inner
        || (isStaticHaloRead inner && List.forall isRepeatableCoordinate rows)
        || (rowInputsAre settled arr && List.forall settled rows))

/// THE READ OF A RAGGED CELL WHOSE CHECK CANNOT SPELL ITS ROW A SECOND TIME
/// (gap G642): `make()(1, j)`, `make()(1)(j)`, `pair(k)[0](1, j)`,
/// `t.rows(i, next())`. The inner coordinate is checked against its row's own
/// length, so what a second evaluation would repeat is bound first, once, in
/// written order -- the call (never its row alone: whoever frees the call's
/// result needs the name of all of it), then the coordinates:
/// `{ let __arrN = make(); __arrN({ check; 1 }, j) }`. Of an `if` or a `match`
/// of rows, each arm reads its own cell, and of a block its last value does (gap
/// G656). None where the read needs no block
/// (guardSubscripts judges it in place) or is not one of these; a row no binding
/// here can name is refused.
let rec private boundRaggedRead (arr: TypedExpr) (idxs: TypedExpr list) (nodeTy: IRType)
                                (mkRead: TypedExpr -> TypedExpr list -> TypedExprKind) : TypedExpr option =
    let isArrayRead (f: TypedExpr) = match f.Type with ArrayElem _ -> true | _ -> false
    match subscriptGuardCtx.Value with
    | Some ctx when isRaggedCell arr idxs
                    // judged in place: the check may spell the row again, and the
                    // inner coordinate cannot change which row that is
                    && not (raggedCheckedInPlace (fun a -> isLiteralIndex a || isStaticHaloRead a) arr idxs) ->
        let coords = raggedCoordinates arr @ idxs
        let stmts = System.Collections.Generic.List<TypedStmt>()
        let bind (prefix: string) (e: TypedExpr) : TypedExpr =
            let vid = ctx.FreshId ()
            let name = $"{prefix}{vid}"
            stmts.Add(TStmtLet {
                Name = name; VarId = vid; Type = e.Type
                Identity = None; IsMutable = false; IsLetMut = false; Ascribed = false; Value = e
                SubBindings = []; Destructure = DSPositional; PostChecks = []; ErasedType = None })
            mkTypedSpan (TExprVar (name, vid, None)) e.Type e.Span
        // with one coordinate that must be evaluated once, every other keeps its
        // place in the order
        let mayChange = coords |> List.exists (isRepeatableIndex >> not)
        let coord (a: TypedExpr) =
            if isLiteralIndex a || (not mayChange && isRepeatableIndex a) then a
            else
                let v = bind "__sub" a
                // a compiler's name is no proof here
                (match v.Kind with TExprVar (_, vid, _) -> ctx.Positions.Add vid |> ignore | _ -> ())
                v
        let refuse () =
            ctx.EnumKeyErrors.Add((arr.Span, "a cell of a ragged row that an expression computes: the bounds check needs the row's own length, which cannot be read without evaluating the expression again (gap G656), so the read is refused rather than left unchecked. Read the cell and compute with that -- `u(1, j) * 2.0` for `(u(1) * 2.0)(j)`, `if c then u(0, j) else v(1, j)` for a choice of rows."))
        let block (e: TypedExpr) =
            if stmts.Count = 0 then e else mkTypedSpan (TExprBlock (List.ofSeq stmts, Some e)) nodeTy arr.Span
        // `e` with what must be evaluated once replaced by the name bound to it;
        // None = an expression no binding here can name
        let rec named (e: TypedExpr) : TypedExpr option =
            match e.Kind with
            | TExprVar (name, _, _) -> if isCompilerArrayName name then None else Some e
            | TExprField (b, f, slot) -> named b |> Option.map (fun b -> { e with Kind = TExprField (b, f, slot) })
            | TExprTupleIndex (b, ({ Kind = TExprLit (Blade.Ast.LitInt _) } as k)) ->
                named b |> Option.map (fun b -> { e with Kind = TExprTupleIndex (b, k) })
            | TExprIndex (b, xs, id) ->
                named b |> Option.map (fun b -> { e with Kind = TExprIndex (b, List.map coord xs, id) })
            | TExprApp (b, xs) when isArrayRead b ->
                named b |> Option.map (fun b -> { e with Kind = TExprApp (b, List.map coord xs) })
            // a row boundArrayRead made of a call's result: its binding goes first
            | TExprBlock ([ TStmtLet tb ], Some row) when tb.Name.StartsWith "__arr" && ctx.IsCompilerName tb.Name ->
                stmts.Add(TStmtLet tb)
                (match row.Kind with
                 | TExprIndex (b, xs, id) when b.Kind.IsTExprVar -> Some { row with Kind = TExprIndex (b, List.map coord xs, id) }
                 | TExprApp (b, xs) when b.Kind.IsTExprVar -> Some { row with Kind = TExprApp (b, List.map coord xs) }
                 | _ -> None)
            | _ when not mayChange && isRepeatableRow e -> Some e
            // the checker judged a literal's cell at literal coordinates (BL4003)
            | TExprArrayLit _ when List.forall isLiteralIndex coords -> None
            | _ ->
                match IR.stripUnits e.Type with
                // a ROW is bound where a call hands it over; no other row
                // expression has a C++ declaration here (gap G656)
                | ArrayElem at when at.IndexTypes.Length = 1 && isRaggedAxis at.IndexTypes[0] && not e.Kind.IsTExprApp ->
                    refuse ()
                    None
                | ArrayElem _ | IRTNamed _ | IRTTuple _ -> Some (bind "__arr" e)
                | _ -> None
        let cellOf (idxs: TypedExpr list) (row: TypedExpr) =
            boundRaggedRead row idxs nodeTy mkRead
            |> Option.defaultWith (fun () -> mkTypedSpan (mkRead row (guardSubscripts row idxs)) nodeTy row.Span)
        match arr.Kind with
        // A CHOICE of rows or arrays: each arm's cell is read, and checked, in
        // its own arm. The coordinates stand in both arms, so one that must be
        // evaluated once is bound first, after the condition, where that cannot
        // change which row an arm names.
        | TExprIf (c, t, f)
                when List.forall isRepeatableCoordinate idxs
                     || ([ t; f ] |> List.forall (fun row -> isRepeatableRow row && rowInputsAre isFixedInput row)) ->
            let c, idxs' =
                if List.forall isRepeatableCoordinate idxs then c, idxs
                else
                    let c = bind "__sub" c
                    c, List.map coord idxs
            Some (block (mkTypedSpan (TExprIf (c, cellOf idxs' t, cellOf idxs' f)) nodeTy arr.Span))
        // ...and of a `match` of rows, on the same terms (a guard runs between the
        // scrutinee and the coordinates, so nothing is bound around one).
        | TExprMatch (scr, cases)
                when List.forall isRepeatableCoordinate idxs
                     || (IR.stripUnits scr.Type).IsIRTScalar
                        && cases |> List.forall (fun c -> c.Guard.IsNone && isRepeatableRow c.Body && rowInputsAre isFixedInput c.Body) ->
            let scr, idxs' =
                if List.forall isRepeatableCoordinate idxs then scr, idxs
                else
                    let scr = bind "__sub" scr
                    scr, List.map coord idxs
            Some (block (mkTypedSpan (TExprMatch (scr, cases |> List.map (fun c -> { c with Body = cellOf idxs' c.Body }))) nodeTy arr.Span))
        // A block's row: its statements run first, then the coordinates. (One
        // boundArrayRead made is taken apart by `named`.)
        | TExprBlock (inner, Some row)
                when not (inner |> List.exists (function TStmtLet tb -> tb.Name.StartsWith "__arr" && ctx.IsCompilerName tb.Name | _ -> false)) ->
            Some (mkTypedSpan (TExprBlock (inner, Some (cellOf idxs row))) nodeTy arr.Span)
        | (TExprIf _ | TExprMatch _) when idxs.Length = 1 -> refuse (); None
        | _ ->
        match named arr with
        | None -> None
        | Some arr' ->
            let idxs' = List.map coord idxs
            let read = mkTypedSpan (mkRead arr' (guardSubscriptsPlainAt true arr' idxs')) nodeTy arr.Span
            Some (block read)
    | _ -> None

/// G208 (1): the subscripts of an ASSIGNMENT TARGET whose array is an
/// expression needsBoundArray would bind for a read (`(if c then a else b)(k)
/// = v`, a call result). A bound temporary is no lvalue, so a SELECTION TREE
/// with pure subscripts is checked against the selected array's own extent,
/// read through the same selection (pureSelectionExtent); anything else --
/// an impure subscript, a call result, an impure condition -- cannot be
/// checked without evaluating the target twice and is REFUSED here (BL4003,
/// the subscript family), never written unchecked: assign in each branch.
let private guardTargetSubscripts (arr: TypedExpr) (idxs: TypedExpr list) : TypedExpr list =
    let pureIdx (a: TypedExpr) = isPureIndexExpr a || isLiteralIndex a || a.Kind.IsTExprWildcard
    if idxs |> List.forall pureIdx && (pureSelectionExtent arr arr.Span 0).IsSome then
        guardSubscriptsPlainAtWith (fun span k -> pureSelectionExtent arr span k) false arr idxs
    else
        (match subscriptGuardCtx.Value with
         | Some ctx ->
             ctx.EnumKeyErrors.Add((arr.Span, "an element assignment through an array EXPRESSION (an `if` of arrays, a call result) into a slot whose extent is known only at run time, at a position the compiler cannot prove: the bounds check needs the selected array's extent, which cannot be read without evaluating the target again (its condition, its call, or the subscript itself may change in between; gap G208). Assign in each branch instead -- `if c then a(k) = v else b(k) = v` -- or give the subscript a pure form (variables, literals, `+ - *`) and the condition a pure one."))
         | None -> ())
        guardSubscripts arr idxs

/// The subscripts of an element assignment into a ragged row, `u(i, j) = v`. A
/// bound copy is no assignment target (boundRaggedRead's way), so a cell whose
/// check would have to evaluate the target twice -- a call's result, two called
/// coordinates, a row coordinate the inner one's call may change -- is refused
/// (BL4003), never written unchecked (gap G656).
let private guardRaggedTarget (arr: TypedExpr) (idxs: TypedExpr list) : TypedExpr list =
    let rec ofCompilerArray (e: TypedExpr) =
        match e.Kind with
        | TExprVar (name, _, _) -> isCompilerArrayName name
        | TExprIndex (b, _, _) | TExprApp (b, _) | TExprField (b, _, _) | TExprTupleIndex (b, _) -> ofCompilerArray b
        | _ -> false
    (match subscriptGuardCtx.Value with
     | Some ctx when isRaggedCell arr idxs && not (ofCompilerArray arr)
                     && not (raggedCheckedInPlace isFixedInput arr idxs) ->
         ctx.EnumKeyErrors.Add((arr.Span, "an element assignment into a ragged row that cannot be checked in place: the bounds check needs the row's own length, and reading it would evaluate the target again (the call that returns the array, a coordinate's call, or a variable that call may change; gap G656). Assign through the array's own name, and bind each called coordinate first -- `let j = f()`, then `u(i, j) = v`."))
     | _ -> ())
    guardSubscripts arr idxs

/// The same guard on an argument meeting a `Nat<I>` PARAMETER of a direct
/// call, when it is not proven (the call judgment coerces a CLOSED plain
/// integer eagerly -- this catches what was open there: a function's calls to
/// itself, typed before its parameter was pinned; eta wrappers).
let private guardIndexArgs (f: TypedExpr) (args: TypedExpr list) : TypedExpr list =
    match f.Type, subscriptGuardCtx.Value with
    | FuncElem (ps, _), Some ctx ->
        args |> List.mapi (fun k a ->
            if k >= ps.Length then a
            else
                match ps[k] with
                | IRTIdxTagged (IRTScalar (ETInt32 | ETInt64), IRefNamed tag)
                    when not (tag.StartsWith "__")
                         && not (isLiteralIndex a)
                         && not (mentionsReservedName a)
                         && not (isProvenIndex (Some tag) a) ->
                    (match ctx.IndexExtent tag with
                     | Some n ->
                         let ext = mkTypedSpan (TExprLit (Blade.Ast.LitInt n)) (IRTScalar ETInt64) a.Span
                         guardIndex a ext $"an argument outside {tag} (0 .. {n - 1L})"
                     | None ->
                         // A RUNTIME extent (formalism 3.10's guarantee does
                         // not depend on the extent being static): compare
                         // against the binding the extent names, read at the
                         // call -- the named-function kernel's eta wrapper
                         // `lambda(__k) -> wt(__k)` over a key column included.
                         match ctx.IndexExtentVar tag with
                         | Some (name, vid, ty) ->
                             let ext = mkTypedSpan (TExprVar (name, vid, None)) ty a.Span
                             guardIndex a ext $"an argument outside {tag} (its extent, {name})"
                         | None -> a)
                | _ -> a)
    | _ -> args

/// A kernel parameter bound to the ELEMENTS of an index-typed DATA array (a
/// foreign-key column: `method_for(station_region) <@> lambda(r) ->
/// region_weight(r)`) holds whatever the column stores -- data, not an
/// iteration index -- so it is UNPROVEN, exactly like a `let` of a read out
/// of that column: its subscripts are guarded. Only a range operand
/// (`range<I>`, `0..n`) hands its kernel proven positions. Must run before
/// the kernel body is zonked (the guards are placed there). A NAMED function
/// kernel (`method_for(station_region) <@> wt`) reaches the slot as its eta
/// wrapper `lambda(__k) -> wt(__k)`: marking `__k` makes the call argument
/// unproven, and guardIndexArgs guards it against `wt`'s `Nat<I>` parameter
/// (the function body keeps trusting its parameter, as for every caller).
/// A `mask` predicate's or a `sort` key's parameters receive the operand's
/// CELLS -- data, unless a range feeds them (RangeFedParams) -- whatever they
/// are spelled: a user may name one `__k`, which the compiler-name stand-down
/// would otherwise trust (G476, the class review of G475).
let private noteDataPredicateParams (subst: Subst) (kernel: TypedExpr) : unit =
    match subscriptGuardCtx.Value, kernel.Kind with
    | Some ctx, TExprLambda li ->
        for p in li.Params do
            // The AD sort-as-permutation key (GradExpand: `__spk`, `__spi`) reads its own
            // identity permutation, in range by construction -- the one compiler-made
            // predicate parameter; its spelling is the only mark it has (G477).
            if not (ctx.RangeFedParams.Contains p.VarId) && not (isSortPermutationKey p.Name)
               && userIndexValue (zonkType subst p.Type) then
                ctx.Positions.Add p.VarId |> ignore
                ctx.DataVars.Add p.VarId |> ignore
    | _ -> ()
let private noteDataKernelParams (subst: Subst) (info: TypedApplyInfo) : unit =
    match subscriptGuardCtx.Value with
    | Some ctx when not info.IsComposeApply ->
        let operands =
            info.Arrays |> List.collect (fun a ->
                match a.Kind with
                | TExprZip es -> es
                | _ -> [ a ])
        let isData (a: TypedExpr) =
            match a.Kind with
            | TExprRange _ | TExprDotDot _ -> false
            | _ -> true
        match info.Kernel.Kind with
        | TExprLambda li
        | TExprReynolds ({ Kind = TExprLambda li }, _) when operands.Length = li.Params.Length ->
            List.iter2 (fun (p: TypedParam) (a: TypedExpr) ->
                if isData a && userIndexValue (zonkType subst p.Type) then
                    ctx.Positions.Add p.VarId |> ignore
                    ctx.DataVars.Add p.VarId |> ignore) li.Params operands
        | _ -> ()
        // The coordinates a runtime key list hands out are cells of it: data.
        operandFeeds info |> Option.iter (List.iter (fun (a, ps, _) ->
            match a.Kind with
            | TExprRange ixs when ixs |> List.exists isRuntimeKeyRecord ->
                for p in ps do
                    if userIndexValue (zonkType subst p.Type) then
                        ctx.Positions.Add p.VarId |> ignore
                        ctx.DataVars.Add p.VarId |> ignore
            | _ -> ()))
    | _ -> ()

/// R3: a LITERAL PATTERN matched against a value of an integer EnumIdx names
/// one of its KEYS, as a literal typed R does: folded here to the key's
/// position, the representation the scrutinee is compared in. It was left
/// as written, so `match codes(0) with | 100 -> ..` compared the position
/// with 100 (a silent wrong arm). `expected` is the type the enclosing
/// position gives the pattern (the scrutinee's at the top); a nested
/// pattern's own (zonked) type takes precedence. A literal that is none of
/// R's keys stays unfolded and is refused by
/// TypeCheckValidate.collectUnknownEnumKeys (BL4003).
let rec private foldEnumKeyPattern (expected: IRType) (pat: TypedPattern) : TypedPattern =
    let own = if (intEnumKeysOfType pat.Type).IsSome then pat.Type else expected
    let kind =
        match pat.Kind with
        | TPatLit (Blade.Ast.LitInt v) ->
            (match intEnumKeysOfType own with
             | Some (_, keys) ->
                 (match keys |> List.tryFindIndex ((=) v) with
                  | Some ord -> TPatLit (Blade.Ast.LitInt (int64 ord))
                  | None -> pat.Kind)
             | None -> pat.Kind)
        | TPatTuple ps -> TPatTuple (ps |> List.map (fun p -> foldEnumKeyPattern p.Type p))
        | TPatCons (h, t) -> TPatCons (foldEnumKeyPattern h.Type h, foldEnumKeyPattern t.Type t)
        | TPatVariant (tag, payload, isEnum) ->
            TPatVariant (tag, payload |> Option.map (fun p -> foldEnumKeyPattern p.Type p), isEnum)
        | TPatStruct (tn, flds) -> TPatStruct (tn, flds |> List.map (fun (n, p) -> (n, foldEnumKeyPattern p.Type p)))
        | TPatGuarded (p, g) -> TPatGuarded (foldEnumKeyPattern own p, g)
        | k -> k
    { pat with Kind = kind }

/// The EDGES of an integer EnumIdx value (D2): it is a key represented as its
/// position. On the way IN, a literal typed `R` is folded to its key's
/// position (an unknown key is BL4003 at type checking,
/// TypeCheckValidate.collectUnknownEnumKeys). On the way OUT, anything that
/// OBSERVES the value -- arithmetic, a comparison, a numeric cast, an integer
/// parameter -- reads the key (posToKey). Subscripting a slot of `R` itself
/// reads the position directly.
let private intEnumEdges (e: TypedExpr) : TypedExpr =
    let observe (x: TypedExpr) =
        match intEnumKeysOfType x.Type with
        | Some (_, keys) -> posToKey keys x
        | None -> x
    let isR (x: TypedExpr) = (intEnumKeysOfType x.Type).IsSome
    let isRArray (x: TypedExpr) =
        match IR.stripUnits x.Type with
        | ArrayElem at -> (intEnumKeysOfType at.ElemType).IsSome
        | _ -> false
    let report (sp: Blade.Ast.Span) (msg: string) =
        match subscriptGuardCtx.Value with
        | Some ctx -> ctx.EnumKeyErrors.Add((sp, msg))
        | None -> ()
    match e.Kind with
    | TExprLit (Blade.Ast.LitInt v) ->
        (match intEnumKeysOfType e.Type with
         | Some (_, keys) ->
             (match keys |> List.tryFindIndex ((=) v) with
              | Some ord -> { e with Kind = TExprLit (Blade.Ast.LitInt (int64 ord)) }
              | None -> e)
         | None -> e)
    | TNegIntLit v when isR e ->
        (match intEnumKeysOfType e.Type with
         | Some (_, keys) ->
             (match keys |> List.tryFindIndex ((=) (-v)) with
              | Some ord -> { e with Kind = TExprLit (Blade.Ast.LitInt (int64 ord)) }
              | None -> e)
         | None -> e)
    | TExprBinOp (Blade.Ast.Elementwise, op, l, r) when isR l || isR r ->
        (match op with
         | Blade.Ast.OpAdd | Blade.Ast.OpSub | Blade.Ast.OpMul | Blade.Ast.OpDiv | Blade.Ast.OpMod | Blade.Ast.OpCaret ->
             // Arithmetic whose RESULT was typed as the EnumIdx itself: the
             // operand was a kernel parameter still open when the body was
             // typed, and the kernel's result, its loop output and its binding
             // all carry that type -- a key plus one read as a value of R.
             if isR e then
                 let tag = (intEnumKeysOfType e.Type).Value |> fst
                 report e.Span
                     ($"arithmetic on a value of the EnumIdx type '{displayTagName tag}' computes on its KEY, an Int64, but this result "
                      + $"was typed as '{displayTagName tag}' itself: the operand is a kernel parameter typed before it met '{displayTagName tag}'. "
                      + "Spell the key where it is computed on -- `Int64(c) + 1` -- or write the kernel as "
                      + "`method_for(range<R>) <@> lambda(r) -> ...` / `method_for(xs) <@> lambda(c) -> ...`, which types it as R.")
                 e
             else
             { e with Kind = TExprBinOp (Blade.Ast.Elementwise, op, observe l, observe r) }
         | Blade.Ast.OpEq | Blade.Ast.OpNeq | Blade.Ast.OpLt | Blade.Ast.OpLe | Blade.Ast.OpGt | Blade.Ast.OpGe ->
             { e with Kind = TExprBinOp (Blade.Ast.Elementwise, op, observe l, observe r) }
         | _ -> e)
    // R3: a math intrinsic (`sqrt(c)`, `abs(c)`) over a value of R computes on
    // its KEY. An operand still open when the intrinsic was typed (a lambda
    // value's parameter) reaches here as R: observed when the result is not
    // typed R, refused when it is (abs keeps its operand's type).
    | TExprUnaryOp ((Blade.Ast.OpMath _) as op, x) when isR x ->
        if isR e then
            report e.Span "an intrinsic of a value of an EnumIdx type computes on its KEY, an Int64, but this result was typed as the EnumIdx itself (the operand is a kernel parameter typed before it met it): spell the key, `abs(Int64(c))`"
            e
        else { e with Kind = TExprUnaryOp (op, observe x) }
    | TExprUnaryOp (Blade.Ast.OpNeg, x) when isR x && isR e ->
        report e.Span "negating a value of an EnumIdx type computes on its KEY: spell it `-Int64(c)`"
        e
    | TExprUnaryOp ((Blade.Ast.OpCast _ | Blade.Ast.OpNeg) as op, x) when isR x ->
        let ty = if isR e then IRTScalar ETInt64 else e.Type
        { e with Kind = TExprUnaryOp (op, observe x); Type = ty }
    // A cast of a whole ARRAY of EnumIdx values, a fold over them with an
    // arithmetic section, a display of them: each would read the positions
    // that represent the keys.
    | TExprUnaryOp (Blade.Ast.OpCast _, x) when isRArray x ->
        report e.Span "a cast of an array of EnumIdx values converts each KEY: map it, `method_for(xs) <@> lambda(c) -> Int64(c)`"
        e
    | TExprProdSum args when args |> List.exists isRArray ->
        report e.Span "prodsum over EnumIdx values computes on their KEYS: map them to Int64 first, `method_for(xs) <@> lambda(c) -> Int64(c)`"
        e
    | (TExprGram (l, r, _) | TExprMatmul (l, r)) when isRArray l || isRArray r ->
        report e.Span "a contraction over EnumIdx values computes on their KEYS: map them to Int64 first, `method_for(xs) <@> lambda(c) -> Int64(c)`"
        e
    | TExprGramApply (l, r, x) when isRArray l || isRArray r || isRArray x ->
        report e.Span "a contraction over EnumIdx values computes on their KEYS: map them to Int64 first, `method_for(xs) <@> lambda(c) -> Int64(c)`"
        e
    | TExprReduce (a, { Kind = TExprSection (Blade.Ast.OpAdd | Blade.Ast.OpSub | Blade.Ast.OpMul | Blade.Ast.OpDiv | Blade.Ast.OpMod | Blade.Ast.OpCaret) }, _)
        when isRArray a ->
        report e.Span "a fold over EnumIdx values computes on their KEYS: map them to Int64 first, `reduce(method_for(xs) <@> lambda(c) -> Int64(c), (+))`"
        e
    // A sort KEY that is a value of the EnumIdx: sorted by its key, which
    // the key kernel reads (posToKey) -- positions follow declaration order.
    | TExprSort (a, ({ Kind = TExprLambda li } as k)) when isR li.Body ->
        let keys = (intEnumKeysOfType li.Body.Type).Value |> snd
        let li' = { li with Body = posToKey keys li.Body; ReturnType = IRTScalar ETInt64 }
        { e with Kind = TExprSort (a, { k with Kind = TExprLambda li' }) }
    | TExprSort (_, k) when (match IR.stripUnits k.Type with
                             | FuncElem (_, ret) -> (intEnumKeysOfType ret).IsSome
                             | _ -> false) ->
        report e.Span "a sort key that is a value of an EnumIdx sorts by its KEY: spell it, `lambda(c) -> Int64(c)`"
        e
    | (TExprDisplayEmit (_, _, d, _, _) | TExprDisplayJson (_, d, _) | TExprDisplayNum d) when isRArray d || isR d ->
        report e.Span "displaying EnumIdx values: map them to their keys first, `method_for(xs) <@> lambda(c) -> Int64(c)`"
        e
    | TExprApp (f, args) ->
        (match IR.stripUnits f.Type with
         // A GENERIC parameter reached by an EnumIdx value only here (a named
         // function used as a kernel: its eta wrapper's parameter was open at
         // the call) -- the instance would compute on positions.
         | FuncElem (ps, _) when List.zip (List.truncate args.Length ps) (List.truncate ps.Length args)
                                 |> List.exists (fun (p, a) -> (IR.stripUnits p).IsIRTInfer && isR a) ->
             report e.Span "a generic function applied to values of an EnumIdx (here as a kernel) would compute on the positions that represent their keys: spell the key, `lambda(c) -> f(Int64(c))`"
             e
         | FuncElem (ps, _) ->
             // R3 (Codex review round 2): a value of R meeting a NUMERIC
             // parameter slot is observed -- at the top of an argument, and
             // inside a TUPLE argument too (`m((codes(0), 1.0))` against
             // `m(t: (Int32, Float64))` handed the position over). A tuple
             // VALUE whose R component meets a numeric slot cannot be
             // observed in place: refused.
             let numeric (t: IRType) =
                 match IR.stripUnits t with
                 | IRTScalar (ETInt64 | ETInt32 | ETNat32 | ETNat64 | ETFloat64 | ETFloat32) -> true
                 | _ -> isWildcardInt t
             let rec observeInto (p: IRType) (a: TypedExpr) : TypedExpr =
                 match IR.stripUnits p, a.Kind with
                 | pt, _ when numeric pt && isR a -> observe a
                 | IRTTuple pts, TExprTuple es when pts.Length = es.Length ->
                     let es' = List.map2 observeInto pts es
                     if List.forall2 (fun (x: TypedExpr) y -> obj.ReferenceEquals (x, y)) es es' then a
                     else { a with Kind = TExprTuple es'; Type = IRTTuple (es' |> List.map (_.Type)) }
                 | IRTTuple _, _ ->
                     // Any depth (Codex review round 3: a NESTED tuple value
                     // passed the one-level check).
                     let rec mismatch (at: IRType) (pt: IRType) =
                         match IR.stripUnits at, IR.stripUnits pt with
                         | a', p' when numeric p' && (intEnumKeysOfType a').IsSome -> true
                         | IRTTuple ats, IRTTuple pts when ats.Length = pts.Length -> List.exists2 mismatch ats pts
                         | _ -> false
                     if mismatch a.Type p then
                         report a.Span "a tuple holding a value of an EnumIdx type meets a numeric component of this parameter: the value is a KEY, represented as its position -- spell the key in the tuple, `(Int64(c), ..)`"
                     a
                 | _ -> a
             let args' = args |> List.mapi (fun i a -> match List.tryItem i ps with Some p -> observeInto p a | None -> a)
             // What is left is no single value to observe: an array of R (one
             // whose type was open at the call; prepareCallArgs hands over the
             // others' keys), or a function that reads the integer the other way.
             for (p, a) in List.zip (List.truncate args'.Length ps) (List.truncate ps.Length args') do
                 keysHiddenBy p a.Type |> Option.iter (fun tag ->
                     report a.Span $"this argument holds values of the EnumIdx type '{displayTagName tag}' where the parameter takes integers that name no index type: each value is a KEY, represented as its position. Hand over the keys, `Int64(xs)` for an array, `lambda(n) -> f(..)` over an Int64 for a function")
             if List.forall2 (fun (x: TypedExpr) y -> obj.ReferenceEquals (x, y)) args args' then e
             else { e with Kind = TExprApp (f, args') }
         | _ -> e)
    // The places the wildcard's rule (`Nat<_>` meets any index type) lets one
    // value be either: refused, since neither reading fits both.
    | TExprIf (_, t, f) ->
        refuseMixedKeys e.Span [ t.Type; f.Type ]
        e
    | TExprMatch (_, cases) ->
        refuseMixedKeys e.Span (cases |> List.map (fun (c: TypedMatchCase) -> c.Body.Type))
        e
    | TExprArrayLit (es, _) ->
        refuseMixedKeys e.Span (es |> List.map (fun (x: TypedExpr) -> x.Type))
        e
    | TExprAssign (l, r) ->
        refuseMixedKeys e.Span [ l.Type; r.Type ]
        e
    | TExprContains (a, v) ->
        refuseMixedKeys e.Span (v.Type :: operandCells a.Type)
        e
    | TExprBind (a, { Type = FuncElem (p :: _, _) }) ->
        let source = match a.Type with IRTComputation t -> t | t -> t
        keysHiddenBy p source |> Option.iter (fun tag ->
            report e.Span $"this continuation takes integers that name no index type, and it is handed values of the EnumIdx type '{displayTagName tag}': each is a KEY, represented as its position. Hand over the keys, `Int64(xs)`")
        e
    | _ -> e

/// The range operands of an apply with a coordinate over a string EnumIdx, by
/// leaf: does the kernel take that range's ordinals? It does when each of the
/// labels it hands over fills a parameter TypeCheck.labelOrdinalParams answered.
let private labelOperandsOf (info: TypedApplyInfo) : (TypedExpr * bool) list =
    match operandFeeds info with
    | Some feeds ->
        feeds |> List.map (fun (a, ps, tags) ->
            let takesOrdinals =
                isLabelRange a
                && List.forall2 (fun (p: TypedParam) tag ->
                    (tag |> Option.bind labelsOfTag).IsNone || holdsOrdinal p.VarId) ps (Option.defaultValue [] tags)
            (a, takesOrdinals))
    | None -> info.Arrays |> List.map (fun a -> (a, false))

/// A node of a label type where it is OBSERVED: a variable that holds an ordinal
/// and a halo window read are read through the label table, a range that feeds no
/// ordinal parameter is the array of the labels, and a lambda takes its
/// parameters as they are held. `source` is the node before zonking.
let private labelValue (source: TypedExpr) (e: TypedExpr) : TypedExpr =
    match source.Kind, e.Kind, e.Type with
    | TExprVar (_, vid, _), _, LabelType (tag, labels) when holdsOrdinal vid ->
        labelRead tag labels { e with Type = ordinalType tag }
    | _, (TExprApp (w, _) | TExprIndex (w, _, _)), LabelType (tag, labels)
            when (match w.Type with IRTIdxTagged (_, IRefNamed t) -> t.StartsWith haloWinTagPrefix | _ -> false) ->
        labelRead tag labels { e with Type = ordinalType tag }
    | _, TExprRange [ ix ], _ when ix.Rank = 1 && isLabelRange e ->
        let tag = ix.Tag.Value
        labelTable e.Span tag (labelsOfTag tag).Value
    | _, TExprRange _, _ when isLabelRange e ->
        subscriptGuardCtx.Value |> Option.iter (fun ctx ->
            ctx.EnumKeyErrors.Add((e.Span, "a range over several coordinates, one of them over an EnumIdx of labels, is an operand of a kernel written where it is applied: its labels are read inside that kernel. Write the kernel in the application, `method_for(range<P, I>) <@> lambda(p, i) -> ..`.")))
        e
    | _, TExprReverse ix, _ ->
        (match ix.Tag |> Option.bind labelsOfTag with
         | Some labels -> labelTable e.Span ix.Tag.Value (List.rev labels)
         | None -> e)
    | _, TExprLambda li, FuncElem (ps, ret) when li.Params |> List.exists (fun p -> holdsOrdinal p.VarId) && ps.Length = li.Params.Length ->
        { e with Type = mkFuncArrow (li.Params |> List.map (_.Type)) ret }
    | _, TExprReynolds ({ Type = kernelTy }, _), FuncElem _ when kernelTy.IsIRTArrow -> { e with Type = kernelTy }
    | _ -> e

/// Zonk all types in a TypedExpr tree (bottom-up)
let rec zonkExpr (subst: Subst) (expr: TypedExpr) : TypedExpr =
    // TAILCALLS-OFF: grows with the depth of nested expressions; guarded by StackGuard.
    StackGuard.check "type checking" expr.Span
    match subscriptGuardCtx.Value, expr.Kind with
    | Some ctx, _ when ctx.Retargets.Count > 0 && ctx.Retargets.ContainsKey expr ->
        zonkExpr subst ctx.Retargets[expr]
    | Some ctx, TExprApp (f, _) when ctx.Subscripts.Count > 0 && ctx.Subscripts.ContainsKey f ->
        zonkExpr subst ctx.Subscripts[f]
    | _ ->
    let isTarget = lvalueTarget.Value
    lvalueTarget.Value <- false
    let isLiteralRow = literalRow.Value
    literalRow.Value <- false
    let z = zonkExpr subst
    let zs = List.map z
    let zt = zonkType subst
    let kind =
        match expr.Kind with
        // Leaves
        | TExprLit _ | TExprVar _ | TExprQualified _
        | TExprArity _ | TExprRange _ | TExprReverse _
        | TExprWildcard
        | TExprSection _ -> expr.Kind
        // Unary expr
        | TExprUnaryOp (op, e) -> TExprUnaryOp (op, z e)
        | TExprPure e -> TExprPure (z e)
        | TExprCompute e -> TExprCompute (z e)
        | TExprRead e -> TExprRead (z e)
        | TExprFillRandom e -> TExprFillRandom (z e)
        // The weights extent is a resolved static int, not a type -- only the
        // paired expression is zonked.
        | TExprRandGen (k, key, pars, weights, address, dims, inl) ->
            TExprRandGen (k, z key, List.map z pars, weights |> Option.map (fun (w, n) -> (z w, n)), address |> Option.map (fun (s, o) -> (z s, z o)), dims, Option.map z inl)
        | TExprRank e -> TExprRank (z e)
        | TExprDotDot (lo, hi) -> TExprDotDot (z lo, z hi)
        | TExprReynolds (k, a) -> TExprReynolds (z k, a)
        // Binary expr
        | TExprBinOp (m, op, l, r) -> TExprBinOp (m, op, z l, z r)
        | TExprBind (a, b) -> TExprBind (z a, z b)
        | TExprParallel (a, b) -> TExprParallel (z a, z b)
        | TExprFusion (a, b) -> TExprFusion (z a, z b)
        | TExprFunctorMap (f, c) ->
            let f = observeKernel subst (operandCells (subst.Resolve c.Type)) false f
            TExprFunctorMap (z f, z c)
        | TExprChoice (a, b) -> TExprChoice (z a, z b)
        | TExprFallback (a, b) -> TExprFallback (z a, z b)
        | TExprCompose (op, a, b) -> TExprCompose (op, z a, z b)
        | TExprGuard (c, b) -> TExprGuard (z c, z b)
        | TExprMask (a, p) ->
            let p = observeKernel subst (operandCells (subst.Resolve a.Type)) false p
            noteDataPredicateParams subst p
            TExprMask (z a, z p)
        | TExprCompound (d, m) -> TExprCompound (z d, z m)
        | TExprSparse (v, k) -> TExprSparse (z v, z k)
        | TExprIntersect (a, b) -> TExprIntersect (z a, z b)
        | TExprUnion (a, b) -> TExprUnion (z a, z b)
        | TExprUnique a -> TExprUnique (z a)
        | TExprContains (a, v) -> TExprContains (z a, z v)
        | TExprDisplayEmit (h, q, d, m, idOpt) -> TExprDisplayEmit (h, q, z d, m, Option.map z idOpt)
        | TExprDisplayJson (r, d, m) -> TExprDisplayJson (r, z d, Option.map z m)
        | TExprDisplayNum d -> TExprDisplayNum (z d)
        | TExprDisplayStr d -> TExprDisplayStr (z d)
        | TExprGroupBy (v, k) -> TExprGroupBy (z v, z k)
        | TExprGroupKeys ks -> TExprGroupKeys (List.map z ks)
        | TExprGroupBucket gk -> TExprGroupBucket (z gk)
        | TExprSegments _ -> expr.Kind
        | TExprUngroup (g, src) -> TExprUngroup (z g, src)
        | TExprUngroupRows (rows, offs, src) -> TExprUngroupRows (zs rows, offs, src)
        | TExprSegmentsGrid _ -> expr.Kind
        | TExprUngroupGrid (g, srcs, b) -> TExprUngroupGrid (z g, srcs, b)
        | TExprSort (a, k) ->
            let k = observeKernel subst (operandCells (subst.Resolve a.Type)) false k
            noteDataPredicateParams subst k
            TExprSort (z a, z k)
        | TExprReduce (a, k, i) ->
            refuseFoldOverKeys subst a k i
            TExprReduce (z a, z k, Option.map z i)
        | TExprProdSum args -> TExprProdSum (List.map z args)
        | TExprTranspose (a, d1, d2) -> TExprTranspose (z a, d1, d2)
        | TExprDecompact (a, d) -> TExprDecompact (z a, d)
        | TExprGram (l, r, s) -> TExprGram (z l, z r, s)
        | TExprGramApply (l, r, x) -> TExprGramApply (z l, z r, z x)
        | TExprMatmul (l, r) -> TExprMatmul (z l, z r)
        | TExprEigh a -> TExprEigh (z a)
        | TExprLu a -> TExprLu (z a)
        | TExprLuSolve (l, p, b, t) -> TExprLuSolve (z l, z p, z b, t)
        | TExprSolve (a, b) -> TExprSolve (z a, z b)
        | TExprArrayNegate a -> TExprArrayNegate (z a)
        | TExprArrayConjugate a -> TExprArrayConjugate (z a)
        | TExprExtents a -> extentsOfChecked (z a) (zt expr.Type)
        | TExprZero -> TExprZero
        | TExprReplicate (c, b) -> TExprReplicate (z c, z b)
        | TExprAssign (l, r) ->
            lvalueTarget.Value <- true
            let l' = z l
            TExprAssign (l', z r)
        | TExprConstraintCheck (c, code, msg) -> TExprConstraintCheck (z c, code, msg)
        | TExprBreakIf c -> TExprBreakIf (z c)
        | TExprPartialApp (op, arg, isL) -> TExprPartialApp (op, z arg, isL)
        // Ternary
        | TExprIf (c, t, e) -> TExprIf (z c, z t, z e)
        // Indexing
        | TExprApp (f, args) ->
            let f' = z f
            let args' = zs args
            // Inference can resolve an application to an array only after
            // the original call node was built (including virtual ranges).
            // Lowering treats it as indexing, so install the same guards here.
            match f'.Type with
            | ArrayElem _ ->
                let args'' = raggedRowOrdinals f' (subscriptPositions f' args')
                if not isTarget && not (isRaggedCell f' args'') && needsBoundArray f' args'' then
                    (boundArrayRead f' args'' (zt expr.Type) (fun a xs -> TExprApp (a, xs))).Kind
                elif isTarget && needsBoundArray f' args'' then
                    TExprApp (f', guardTargetSubscripts f' args'')
                elif isTarget then
                    TExprApp (f', guardRaggedTarget f' args'')
                else
                    match boundRaggedRead f' args'' (zt expr.Type) (fun a xs -> TExprApp (a, xs)) with
                    | Some read -> read.Kind
                    | None -> TExprApp (f', guardSubscripts f' args'')
            | fty ->
                // G190 (a), the ARGUMENT case: a parameter whose leading slot
                // is an OPAQUE RaggedIdx (`a: Array<T like RaggedIdx<_>>`, a
                // row peeled from a ragged parent) receiving an argument whose
                // own type is NOT ragged there -- a dense literal `f([2.0])`,
                // directly or through a let, a tuple component, a block --
                // has no row to stand for: the interpreter read it as a plain
                // array, the C++ lane could not convert it (BL9002). Refused
                // like the literal itself (BL4003, index-types/579-581).
                (match subscriptGuardCtx.Value, IR.stripUnits fty with
                 | Some ctx, FuncElem (ps, _) ->
                     let leadingKind (t: IRType) =
                         match IR.stripUnits t with
                         | ArrayElem at -> (match at.IndexTypes with ix :: _ -> Some ix.IxKind | [] -> None)
                         | _ -> None
                     List.zip (List.truncate args'.Length ps) (List.truncate ps.Length args')
                     |> List.iter (fun (p, a) ->
                         match leadingKind (zt p), leadingKind a.Type with
                         | Some IxKRaggedOpaque, Some k when not (isRaggedRowKind k) ->
                             ctx.EnumKeyErrors.Add((a.Span, "a dense array passed to a parameter whose leading slot is an opaque `RaggedIdx<_>`: that form is the type of a row PEELED from a ragged parent, and a dense array (an array literal, here) has no ragged parent to stand for (formalism 4.4). Pass a row of a ragged array (`R(0)` for `R: Array<T like Idx<n>, RaggedIdx<lens>>`), or declare the parameter dense (`Array<T like Idx<k>>`, or `T^1`)."))
                         | _ -> ())
                 | _ -> ())
                TExprApp (f', guardIndexArgs f' args')
        | TExprTupleIndex (t, i) -> TExprTupleIndex (z t, z i)
        | TExprPolyTail (p, drop) -> TExprPolyTail (z p, drop)
        // A CURRIED read of a grouped value, `grouped(i)(j)`, is judged as the
        // flat `grouped(i, j)` (G1): the row coordinate is checked against
        // group i's length, which only the pair knows.
        | TExprIndex (({ Kind = TExprIndex (b, [ i ], _) } as inner), [ j ], id)
                when (match b.Type with
                      | ArrayElem bat -> bat.IndexTypes.Length = 2 && bat.IndexTypes[0].IxKind = IxKGroupOuter
                                         && bat.IndexTypes[1].IxKind = IxKGroupMember
                      | _ -> false) && b.Kind.IsTExprVar ->
            let b' = z b
            match groupStorageRead b' (labelSubscripts b' [ z i; z j ]) (zt expr.Type) with
            | Some e -> e.Kind
            | None ->
                let arr' = z inner
                TExprIndex (arr', guardSubscripts arr' [ z j ], id)
        // A CELL read of a grouped value, `grouped(i, j)` (G1).
        | TExprIndex (b, [ i; j ], id)
                when (match b.Type with
                      | ArrayElem bat -> bat.IndexTypes.Length = 2 && bat.IndexTypes[0].IxKind = IxKGroupOuter
                                         && bat.IndexTypes[1].IxKind = IxKGroupMember
                      | _ -> false) && b.Kind.IsTExprVar ->
            let b' = z b
            match groupStorageRead b' (labelSubscripts b' [ z i; z j ]) (zt expr.Type) with
            | Some e -> e.Kind
            | None -> TExprIndex (b', guardSubscripts b' [ z i; z j ], id)
        | TExprIndex (arr, idxs, id) ->
            let arr' = z arr
            // Per-dimension coordinates of a product-framed compact group
            // fold to compound positions here, after the judgment has seen
            // every coordinate against its factor; then the ordinary guards.
            let idxs' = raggedRowOrdinals arr' (subscriptPositions arr' (zs idxs))
            if not isTarget && not (isRaggedCell arr' idxs') && needsBoundArray arr' idxs' then
                (boundArrayRead arr' idxs' (zt expr.Type) (fun a xs -> TExprIndex (a, xs, id))).Kind
            elif isTarget && needsBoundArray arr' idxs' then
                TExprIndex (arr', guardTargetSubscripts arr' idxs', id)
            elif isTarget then
                TExprIndex (arr', guardRaggedTarget arr' idxs', id)
            else
                match boundRaggedRead arr' idxs' (zt expr.Type) (fun a xs -> TExprIndex (a, xs, id)) with
                | Some read -> read.Kind
                | None -> TExprIndex (arr', guardSubscripts arr' idxs', id)
        | TExprField (obj, fld, idx) -> TExprField (z obj, fld, idx)
        // Collections
        | TExprTuple es -> TExprTuple (zs es)
        | TExprComplexLit (re, im) -> TExprComplexLit (z re, z im)
        | TExprFma (a, b, c) -> TExprFma (z a, z b, z c)
        // THE LITERAL'S OWN ARRAY TYPE TOO, for TExprApply's reason (see its
        // ArrayTypes note below). `inferArrayLitType` snapshots the ELEMENT
        // type off `exprs.[0].Type` at the moment the literal is inferred, so
        // a literal whose first element is an as-yet-unresolved var --
        // `lambda(t) -> [t, 2.0 * t]`, where `t` is an unannotated kernel
        // param resolved later by the apply -- kept that stale var here. The
        // param itself zonks (via zonkParam), so nothing in the FUNCTION
        // signature looks wrong; only the literal's ElemType stays open, and
        // it reaches IR validation as BL6001 "unresolved type variable T?N in
        // body". Writing `[2.0 * t, t]` instead hid the bug entirely, since
        // element 0 was then already Float64.
        | TExprArrayLit (es, arrTy) ->
            // G190 (a): an array LITERAL whose final type's leading slot is an
            // OPAQUE RaggedIdx (`RaggedIdx<_>`, the type of a row peeled from
            // a ragged parent) has no outer axis to vary its row lengths over
            // -- the interpreter read it as a plain array, the C++ lane as a
            // ragged literal of zero rows. Refused here, where every literal
            // has its final type (a block, a tuple component, a function
            // return -- Codex diff review of A4), as BL4003.
            let leadingOpaque (t: IRType) =
                match t with
                | ArrayElem at -> (match at.IndexTypes with ix :: _ -> ix.IxKind = IxKRaggedOpaque | [] -> false)
                | _ -> false
            (match subscriptGuardCtx.Value with
             | Some ctx when not isLiteralRow
                             && (leadingOpaque (zt expr.Type)
                                 || (match arrTy.IndexTypes with ix :: _ -> ix.IxKind = IxKRaggedOpaque | [] -> false)) ->
                 ctx.EnumKeyErrors.Add((expr.Span, "RaggedIdx requires at least one prior index in the array's index list: an array literal typed with a leading `RaggedIdx<_>` has no outer axis for its row lengths to vary over (formalism 4.4; the opaque form is the type of a row PEELED from a ragged parent). Add an outer index, e.g. Array<T like Idx<n>, RaggedIdx<lens>>."))
             | _ -> ())
            TExprArrayLit (es |> List.map (fun e -> literalRow.Value <- true; z e),
                           IR.flattenArrayCells
                               { arrTy with ElemType = zt arrTy.ElemType
                                            IndexTypes = arrTy.IndexTypes |> List.map (zonkIndexType subst) })
        | TExprZip es -> TExprZip (zs es)
        | TExprStack es -> TExprStack (zs es)
        | TExprJoin (es, d) -> TExprJoin (zs es, d)
        | TExprSubset (a, d, lo, hi) -> TExprSubset (z a, d, z lo, z hi)
        | TExprSequence es -> TExprSequence (zs es)
        | TExprAlign (es, sp) -> TExprAlign (zs es, sp)
        // Structured
        | TExprLet (name, vid, value, body) ->
            let value' = z value
            notePosition vid (zt value.Type) value'
            TExprLet (name, vid, value', z body)
        | TExprMatch (scr, cases) ->
            let scr' = z scr
            // A pattern binder is unproven by default (G475): `match i + 1 with
            // | k -> u(k)` binds a POSITION. Only an arm that binds a proven
            // VARIABLE whole (`match i with | k -> ..`) passes the proof on.
            let wholeProven =
                match scr'.Kind with
                | TExprVar _ -> isProvenIndex None scr'
                | _ -> false
            for c in cases do
                match c.Pattern.Kind with
                | TPatVar (_, id) | TPatGuarded ({ Kind = TPatVar (_, id) }, _) when wholeProven -> giveProof id
                | _ ->
                    // Every other pattern binder holds an unproven value, whatever its
                    // spelling: a user may write a `__` name, which the compiler-name
                    // stand-down would otherwise trust (Codex review of G475).
                    match subscriptGuardCtx.Value with
                    | Some ctx ->
                        for (_, id, ty) in c.Pattern.Bindings do
                            if userIndexValue (zt ty) && not (ctx.Proven.Contains id) then ctx.Positions.Add id |> ignore
                    | None -> ()
            TExprMatch (scr', cases |> List.map (fun c ->
                let c' = zonkMatchCase subst c
                { c' with Pattern = foldEnumKeyPattern scr'.Type c'.Pattern }))
        | TExprLambda info -> TExprLambda (zonkLambdaInfo subst info)
        | TExprStruct (tn, flds) -> TExprStruct (tn, flds |> List.map (fun (n, e) -> (n, z e)))
        // (a literal whose width an ascription fixed: the widths are settled)
        | TExprBlock ([], Some literal) when literalShaped literal -> (z literal).Kind
        | TExprBlock (stmts, final) ->
            TExprBlock (stmts |> List.map (zonkStmt subst), final |> Option.map z)
        // Loop constructs
        | TExprMethodFor info ->
            // A stored loop's own operands are never read (each apply carries its
            // operands): a range over labels stays the range it is.
            TExprMethodFor { info with
                                Arrays = info.Arrays |> List.map (fun a ->
                                    if isLabelRange a then { a with Type = asOrdinalRangeType (zt a.Type) } else z a)
                                ArrayTypes = info.ArrayTypes |> List.map (fun at ->
                                    { at with ElemType = zt at.ElemType
                                              IndexTypes = at.IndexTypes |> List.map (zonkIndexType subst) }) }
        | TExprObjectFor info ->
            TExprObjectFor { info with Kernel = z info.Kernel }
        | TExprApply info ->
            let info = observeApply subst info
            noteDataKernelParams subst info
            // G190 (a), the KERNEL boundary (Codex design review of C3): a
            // kernel parameter whose leading slot is an opaque RaggedIdx<_>
            // receiving a per-iteration operand slice that is NOT a ragged row
            // (a dense matrix's row, `object_for(f) <@> [2.0]`'s whole dense
            // operand) is the argument case at a loop: refused the same way.
            // The slice is the operand's trailing slots after the iterated
            // ones (operand rank - parameter rank).
            (match subscriptGuardCtx.Value, IR.stripUnits (zt info.Kernel.Type) with
             | Some ctx, FuncElem (ps, _) when ps.Length = info.ArrayTypes.Length && ps.Length = info.Arrays.Length ->
                 List.zip3 ps info.ArrayTypes info.Arrays
                 |> List.iter (fun (p, at, a) ->
                     match IR.stripUnits (zt p) with
                     | ArrayElem pat ->
                         (match pat.IndexTypes with
                          | pix :: _ when pix.IxKind = IxKRaggedOpaque ->
                              let pr = pat.IndexTypes.Length
                              let ar = at.IndexTypes.Length
                              if ar >= pr then
                                  let slot = at.IndexTypes[ar - pr]
                                  if not (isRaggedRowKind slot.IxKind) then
                                      ctx.EnumKeyErrors.Add((a.Span, "a dense array slice reaches a kernel parameter whose leading slot is an opaque `RaggedIdx<_>`: that form is the type of a row PEELED from a ragged parent, and a dense slice has no ragged parent to stand for (formalism 4.4). Iterate a ragged array (`Array<T like Idx<n>, RaggedIdx<lens>>`), or declare the parameter dense (`Array<T like Idx<k>>`, or `T^1`)."))
                          | _ -> ())
                     | _ -> ())
             | _ -> ())
            let labelOperands = labelOperandsOf info
            // Leaf by leaf, by POSITION: one range node may be two operands
            // (a stored loop joined with itself), each read its own way.
            let rec operand (rest: (TypedExpr * bool) list) (a: TypedExpr) =
                let leaves = operandLeaves a
                let after = List.skip (min leaves.Length rest.Length) rest
                match a.Kind, rest with
                | TExprZip es, _ when leaves |> List.exists isLabelRange ->
                    let es', _ = es |> List.mapFold operand rest
                    ({ a with Kind = TExprZip es'; Type = zt a.Type }, after)
                | TExprRange _, (_, true) :: _ -> ({ a with Type = asOrdinalRangeType (zt a.Type) }, after)
                | _ -> (z a, after)
            let labelArrayType (k: int) (at: IRArrayType) =
                match List.tryItem k labelOperands with
                | Some (_, true) -> { at with ElemType = asOrdinalType at.ElemType }
                | Some (o, false) when isLabelRange o -> { at with IsVirtual = false }
                | _ -> at
            TExprApply { info with
                            Loop = z info.Loop
                            Kernel = z info.Kernel
                            Arrays = info.Arrays |> List.mapFold operand labelOperands |> fst
                            // ELEMENT TYPES TOO, not just the index records. A
                            // loop's ArrayTypes are a SNAPSHOT taken while the
                            // body was being typed, so an element that was an
                            // open var then and got unified later (two `T^1`
                            // params' synthesized elements merging, say) kept
                            // the stale var here and reached codegen as
                            // `BLADE_UNRESOLVED_ELEM_TYPE_N`. Invisible before
                            // the element could legitimately still be a var at
                            // this point -- `loopOperandArrayType` used to
                            // hard-default every unresolved element to Float64.
                            ArrayTypes = info.ArrayTypes |> List.mapi (fun k at ->
                                { at with ElemType = zt at.ElemType
                                          IndexTypes = at.IndexTypes |> List.map (zonkIndexType subst) }
                                |> labelArrayType k)
                            SharedIndexTypes = info.SharedIndexTypes |> List.map (zonkIndexType subst)
                            OutputType = zt info.OutputType }
    // Types are left as inference made them: a position keeps the `Nat<X>`
    // its open operand gave it, because the guard (guardSubscripts) trusts no
    // type -- only the closed PROVEN list -- and retyping a value node without
    // its binding / kernel return / apply output would only make them disagree.
    // (a unit that reached a bare literal through its variable, `if far then t * t else
    // 0.0` over cells t, is the other value's: the settle pass would read it as written)
    let zonkedType = match expr.Kind, expr.Type with TExprLit _, IRTInfer _ -> IR.stripUnits (zt expr.Type) | _ -> zt expr.Type
    let zonked = intEnumEdges { expr with Kind = kind; Type = zonkedType } |> labelEdges |> labelValue expr
    // An index cast `(e : I)` whose operand was still OPEN when it was typed
    // got the checked conversion (TypeCheckInfer.inferIndexCast); when the
    // operand turned out to be a PROVEN index of I itself (a same-tag
    // ascription on a range-fed kernel parameter), the guard proves nothing
    // and is dropped -- the cast is the operand, retyped.
    match zonked.Kind, zonked.Type with
    | TExprBlock ([ TStmtLet tb; TStmtExpr { Kind = TExprConstraintCheck (_, "BL8006", _) } ], Some _),
      IRTIdxTagged (_, IRefNamed tag)
        when tb.Name.StartsWith indexCastBindingPrefix && not (isWrittenReservedName tb.Name) && isProvenIndex (Some tag) tb.Value ->
        { tb.Value with Type = zonked.Type }
    | _ -> zonked

/// A `let` of an index type whose zonked VALUE is not PROVEN (a position, a
/// read out of an index-typed array, a call, a branch...) holds an unproven
/// value: its uses are guarded like the value itself would have been. (A
/// destructured let's LEAVES are always unproven: see zonkBinding.)
and notePosition (vid: IRId) (bindingTy: IRType) (value: TypedExpr) : unit =
    match subscriptGuardCtx.Value with
    | Some ctx when (taggedIndexInner bindingTy).IsSome && not (isProvenIndex None value) ->
        ctx.Positions.Add vid |> ignore
    // A single-name `let` of a proven value is proven (G475's giving site).
    | Some ctx when isProvenIndex None value -> ctx.Proven.Add vid |> ignore
    | _ -> ()

and zonkMatchCase (subst: Subst) (case: TypedMatchCase) : TypedMatchCase =
    { Pattern = zonkPattern subst case.Pattern
      Guard = case.Guard |> Option.map (zonkExpr subst)
      Body = zonkExpr subst case.Body }

and zonkPattern (subst: Subst) (pat: TypedPattern) : TypedPattern =
    let zt = zonkType subst
    let kind =
        match pat.Kind with
        | TPatWild | TPatLit _ -> pat.Kind
        | TPatVar (n, id) -> TPatVar (n, id)
        | TPatTuple ps -> TPatTuple (ps |> List.map (zonkPattern subst))
        | TPatCons (h, t) -> TPatCons (zonkPattern subst h, zonkPattern subst t)
        | TPatVariant (tag, payload, isEnum) -> TPatVariant (tag, payload |> Option.map (zonkPattern subst), isEnum)
        | TPatStruct (tn, flds) -> TPatStruct (tn, flds |> List.map (fun (n, p) -> (n, zonkPattern subst p)))
        | TPatGuarded (p, e) -> TPatGuarded (zonkPattern subst p, zonkExpr subst e)
    { Kind = kind
      Type = zt pat.Type
      Bindings = pat.Bindings |> List.map (fun (n, id, ty) -> (n, id, zt ty)) }

and zonkStmt (subst: Subst) (stmt: TypedStmt) : TypedStmt =
    match stmt with
    | TStmtLet b -> TStmtLet (keepOrdinal (zonkBinding subst b))
    | TStmtAssign (l, r) ->
        lvalueTarget.Value <- true
        let l' = zonkExpr subst l
        let r' = zonkExpr subst r
        refuseMixedKeys l'.Span [ l'.Type; r'.Type ]
        TStmtAssign (l', r')
    | TStmtExpr e -> TStmtExpr (zonkExpr subst e)
    | TStmtForIn (name, vid, lo, hi, body) ->
        let lo' = zonkExpr subst lo
        let hi' = zonkExpr subst hi
        // The compiler's own loop variable (no surface loop exists, BL1003).
        giveProof vid
        // G192 (2): a loop variable is a COORDINATE when the compiler named
        // it, and has static bounds [lo, hi) over literal bounds -- unless the
        // body assigns it (fail closed; no surface loop exists, BL1003).
        (match subscriptGuardCtx.Value with
         | Some ctx ->
             let rec assigns (s: TypedStmt) =
                 match s with
                 | TStmtAssign ({ Kind = TExprVar (_, v, _) }, _) -> v = vid
                 | TStmtForIn (_, _, _, _, b) -> b |> List.exists assigns
                 | _ -> false
             if not (body |> List.exists assigns) then
                 if name.StartsWith "__" && not (isUserProvenanceName name) then ctx.CoordVars.Add vid |> ignore
                 let litOf (x: TypedExpr) =
                     match x.Kind with
                     | TExprLit (Blade.Ast.LitInt v) -> Some v
                     | TNegIntLit v -> Some (-v)
                     | _ -> None
                 match litOf lo', litOf hi' with
                 | Some l, Some h when not (ctx.RangeFedBounds.ContainsKey vid) -> ctx.RangeFedBounds[vid] <- (l, h)
                 | _ -> ()
         | None -> ())
        TStmtForIn (name, vid, lo', hi', body |> List.map (zonkStmt subst))

and zonkBinding (subst: Subst) (b: TypedBinding) : TypedBinding =
    let zt = zonkType subst
    let value' = zonkExpr subst b.Value
    notePosition b.VarId (zt b.Type) value'
    // `let (a, b) = (keys(3), keys(0))`: a leaf of an index type is a
    // component of a value nobody proved -- unproven, whatever it holds.
    (match subscriptGuardCtx.Value with
     | Some ctx ->
         for (_, id, ty) in b.SubBindings do
             if userIndexValue (zt ty) then ctx.Positions.Add id |> ignore
     | None -> ())
    { b with
        Type = zt b.Type
        Value = value'
        SubBindings = b.SubBindings |> List.map (fun (n, id, ty) -> (n, id, zt ty))
        PostChecks = b.PostChecks |> List.map (fun (id, e) -> (id, zonkExpr subst e)) }

/// A block's `let j = i` of an ordinal, never reassigned, holds the ordinal too:
/// a subscript by `j` is a subscript by `i`. (The assigned variables of the module
/// were unproven before its value was: SubscriptGuardCtx.Positions.)
and keepOrdinal (b: TypedBinding) : TypedBinding =
    match subscriptGuardCtx.Value, b.Value with
    | Some ctx, LabelRead (tag, _, ordinal) when b.SubBindings.IsEmpty && b.PostChecks.IsEmpty && not b.IsLetMut
                                                 && not (ctx.Positions.Contains b.VarId) ->
        ctx.LabelOrdinals.Add b.VarId |> ignore
        if isProvenIndex None ordinal then giveProof b.VarId
        { b with Type = ordinalType tag; Value = ordinal }
    | _ -> b

and zonkLambdaInfo (subst: Subst) (info: TypedLambdaInfo) : TypedLambdaInfo =
    // A user lambda parameter of an index type is PROVEN only when a range
    // feeds it; anything else hands it data (see RangeFedParams). `__`
    // parameters belong to the desugarers (noteDataKernelParams marks the
    // eta wrapper's when data feeds it).
    (match subscriptGuardCtx.Value with
     | Some ctx ->
         for p in info.Params do
             if not (p.Name.StartsWith "__" && not (isUserProvenanceName p.Name))
                && not (ctx.RangeFedParams.Contains p.VarId)
                && userIndexValue (zonkType subst p.Type) then
                 ctx.Positions.Add p.VarId |> ignore
             // A range-fed parameter is proven (G475's giving site), of the
             // range's type: a `Nat<_>` one names none to be proven of.
             if ctx.RangeFedParams.Contains p.VarId && not (isWildcardInt (zonkType subst p.Type)) then
                 ctx.Proven.Add p.VarId |> ignore
             // A compiler-named parameter is one of its COORDINATES (G192 (2)).
             if p.Name.StartsWith "__" && not (isUserProvenanceName p.Name) then
                 ctx.CoordVars.Add p.VarId |> ignore
     | None -> ())
    { info with
        Params = info.Params |> List.map (fun p ->
            let p = zonkParam subst p
            if holdsOrdinal p.VarId then { p with Type = asOrdinalType p.Type } else p)
        Body = zonkExpr subst info.Body
        ReturnType = zonkType subst info.ReturnType
        Captures = info.Captures |> List.map (fun v ->
            let v = zonkVarInfo subst v
            if holdsOrdinal v.VarId then { v with Type = asOrdinalType v.Type } else v) }

/// Zonk a TypedFunctionDecl
let zonkFunctionDecl (subst: Subst) (decl: TypedFunctionDecl) : TypedFunctionDecl =
    // A named function's parameter is proven: its callers pass through the
    // call judgment's checks (G475's giving site). A `Nat<_>` parameter's do
    // not -- it takes any integer -- so `let r: Nat<Lat> = n` of one is data.
    for p in decl.Params do
        if not (isWildcardInt (zonkType subst p.Type)) then giveProof p.VarId
    { decl with
        Params = decl.Params |> List.map (zonkParam subst)
        ReturnType = zonkType subst decl.ReturnType
        Body = zonkExpr subst decl.Body }

/// Zonk a TypedTypeDef
let zonkTypeDef (subst: Subst) (td: TypedTypeDef) : TypedTypeDef =
    let zt = zonkType subst
    match td with
    | TTDAlias (n, tp, ty) -> TTDAlias (n, tp, zt ty)
    | TTDStruct (n, tp, flds) ->
        TTDStruct (n, tp, flds |> List.map (fun (fn, ft) -> (fn, zt ft)))
    | TTDVariant (n, tp, vs) ->
        TTDVariant (n, tp, vs |> List.map (fun (vn, vt) -> (vn, vt |> Option.map zt)))
    | TTDIndexType _ | TTDEnumIdx _ ->
        // Index aliases carry concrete extents (literal int) and (for EnumIdx)
        // concrete value lists. No inference variables to resolve, pass through.
        td
    | TTDMutualGroup members ->
        TTDMutualGroup (members |> List.map (fun (n, ty) -> (n, zt ty)))

/// Zonk a TypedDecl
let zonkDecl (subst: Subst) (decl: TypedDecl) : TypedDecl =
    match decl with
    | TDeclLet b -> TDeclLet (zonkBinding subst b)
    | TDeclStatic b -> TDeclStatic (zonkBinding subst b)
    | TDeclFunction fd -> TDeclFunction (zonkFunctionDecl subst fd)
    | TDeclType td -> TDeclType (zonkTypeDef subst td)
    | TDeclImpl impl ->
        TDeclImpl { impl with Methods = impl.Methods |> List.map (zonkFunctionDecl subst) }
    | TDeclInterface _ | TDeclUnit _ | TDeclImport _ -> decl

/// Zonk an entire TypedModule
let zonkModule (subst: Subst) (modul: TypedModule) : TypedModule =
    { modul with Decls = modul.Decls |> List.map (zonkDecl subst) }
