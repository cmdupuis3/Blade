// Common logical walk proof. No backend or scheduling decisions.
module Blade.OrbitWalk

open Blade.IR
open Blade.IRPrint
open Blade.Types

let readVarId : IRId = -770001

type OrbitLevel =
    { VarId: IRId
      ParamName: string
      Fold: IRCallable
      Seed: IRExpr
      /// The level's MAP kernel asked for threads (`where omp(...)`).
      MapOmp: bool
      MapRepro: bool }

/// The largest rank whose orbit weights fit the Int64 the combine counts in
/// (20! < 2^63 < 21!).
let maxOrbitRank = 20

/// A zero LITERAL inner seed the licensed orbit-class fold may drop. A `-0.0`
/// literal is accepted beside `+0.0` (gap G74): it is the seed a STRICT route
/// gives an unseeded fold (Lowering.lowerUnseededSeed), where this licensed
/// plan then declines for the strict reason itself (the repro build / the
/// repro kernel), as it did over the base `+0.0`; dropping it is exact. A
/// source `-0.0` / `-zero` is a negation node, not a literal, and declines.
/// A 32-bit zero has its own spelling: a Float32 literal, and an Int32 cast
/// of the integer literal.
let internal isZeroSeed (acc: ElemType) (e: IRExpr) : bool =
    match e with
    | IRLit (IRLitFloat32 v) -> acc = ETFloat32 && v = 0.0f
    | IRUnaryOp (IRCast (ETInt32, _), IRLit (IRLitInt 0L)) -> acc = ETInt32
    | IRLit (IRLitFloat v) -> (acc = ETFloat64 || acc = ETFloat32) && v = 0.0
    | IRLit (IRLitInt 0L) -> acc = ETInt64 || acc = ETInt32
    | _ -> false

let rec internal scalarElem (t: IRType) : ElemType option =
    match t with
    | IRTScalar et -> Some et
    | IRTIdxTagged (inner, _) -> scalarElem inner
    | _ -> None

let internal realNumeric (et: ElemType) =
    match et with
    | ETFloat64 | ETFloat32 | ETInt64 | ETInt32 | ETNat32 | ETNat64 -> true
    | _ -> false

/// The compact group of a source array's type: (rank, extent, strict, elem,
/// tag, symmetry).
let internal compactGroupOf (ty: IRType) =
    match ty with
    | ArrayElem at when not at.IsVirtual ->
        (match at.IndexTypes with
         | [ ix ] when ix.Rank >= 2 && ix.Symmetry <> SymNone -> Some (ix, at.ElemType)
         | _ -> None)
    | _ -> None

/// All reads of compact arrays in `e` whose index list consists only of
/// level variables (by VarId or by the current level's parameter name).
let internal collectReads (isLevel: IRExpr -> bool) (e: IRExpr) (acc: ResizeArray<IRId * IRType * IRExpr list>) : unit =
    e |> visitTopDown (fun n ->
        match n with
        | IndexOfNamed (gid, gty, idxs, _) when (compactGroupOf gty).IsSome && not idxs.IsEmpty && idxs |> List.forall isLevel ->
            acc.Add((gid, gty, idxs))
            false
        | _ -> true)

/// Replace every read of `gid` AT the recognised coordinate tuple (`sameTuple`)
/// by the read variable. A read of the same array anywhere else (`g(i, 0)`)
/// stays an IRIndex, which `pureScalarBody` then refuses.
let internal substReads (gid: IRId) (sameTuple: IRExpr list -> bool) (readTy: IRType) (e: IRExpr) : IRExpr =
    e |> rewriteTopDown (fun n ->
        match n with
        | IndexOfNamed (g, _, idxs, _) when g = gid && sameTuple idxs -> ValueSome (IRVar (readVarId, readTy))
        | _ -> ValueNone)

/// Is the substituted body a pure scalar function of the read (and of
/// loop-invariant scalars)? Returns the reason it is not.
// WALKER: whitelist -- admits a pure scalar function of the read (lit, read var, bound/scalar names, ops, if, let, fma); default Some reason = refusal, so the orbit-class fold declines
let rec internal pureScalarBody (levelIds: Set<IRId>) (levelNames: Set<string>) (bound: Set<IRId>) (e: IRExpr) : string option =
    let go = pureScalarBody levelIds levelNames bound
    let first (xs: IRExpr list) = xs |> List.tryPick go
    match e with
    | IRLit _ -> None
    | IRVar (id, _) when id = readVarId -> None
    | IRVar (id, _) when levelIds.Contains id -> Some "the kernel uses a level coordinate beyond the read"
    | IRVar (id, _) when bound.Contains id -> None
    | IRVar (_, ty) ->
        (match scalarElem ty with
         | Some _ -> None
         | None -> Some "the kernel reads a non-scalar value besides the cell")
    | IRParam (name, _, _) when levelNames.Contains name -> Some "the kernel uses a level coordinate beyond the read"
    | IRParam _ -> Some "the kernel reads a parameter the fold cannot place"
    | IRBinOp (_, _, a, b, _) -> first [ a; b ]
    | NanTested _ -> Some "the kernel holds a NaN test (BLADE_NAN_POISON)"
    | IRUnaryOp (_, a) -> go a
    | IRIf (c, a, b) -> first [ c; a; b ]
    | IRFma (a, b, c) -> first [ a; b; c ]
    | IRLet (id, v, body) ->
        (match go v with
         | Some why -> Some why
         | None -> pureScalarBody levelIds levelNames (bound.Add id) body)
    | IRIndex _ -> Some "the kernel reads another array (or the same array at another coordinate order)"
    | _ -> Some "the kernel body is not a pure scalar function of the read"

/// One level of the nest: `reduce(method_for(range<I>) <@> lambda(v) -> body,
/// fold, seed)`.
let internal levelOf (resolveCl: IRExpr -> IRCallable option) (comp: IRExpr) (kernel: IRExpr) (seed: IRExpr) =
    match comp, kernel, seed with
    | _, IRTuple _, _ | _, _, IRTuple _ -> None
    | IRApplyCombinator info, _, _ ->
        (match info.Arrays, resolveCl info.Kernel, resolveCl kernel with
         | [ IRRange ([ ix ], None) ], Some cl, Some fold
                when info.KernelOutputRank = 0 && not info.IsCoIteration && not info.HasReynolds
                     && cl.Params.Length = 1 && fold.Params.Length = 2 ->
            let p = cl.Params.Head
            Some ({ VarId = p.VarId; ParamName = p.Name; Fold = fold; Seed = seed; MapOmp = cl.IsOmpParallel; MapRepro = cl.IsRepro }, ix, cl.Body)
         | _ -> None)
    | _ -> None

/// The logical walk's SHAPE: everything the licensed plan (the orbit-class
/// fold) and the strict plan (the ordered orbit scatter) share -- the levels,
/// reads of ONE compact cell at permutations of the level coordinates, the group,
/// the cell function `f` (Body, the read substituted by `readVarId`), static
/// extent and accumulator type. Below `recogniseWalk`'s structural checks the
/// program IS a logical walk over a compact array.
type WalkShape =
    { SourceId: IRId
      SourceType: IRType
      SourceName: string
      Rank: int
      Extent: int64
      Strict: bool
      ElemTy: ElemType
      AccTy: ElemType
      Body: IRExpr
      /// Outermost first.
      Levels: OrbitLevel list
      LevelIds: Set<IRId>
      LevelNames: Set<string> }

type WalkRecognition =
    | WalkNotOrbit
    | WalkDeclined of reason: string
    | Walk of WalkShape

/// Recognise the logical walk's shape. `resolve` sees through a lane's
/// deferred bindings; `resolveCl` resolves a callable reference. Every
/// refusal here is shared by both plans (and keeps today's order and text).
/// `regroups`: may the terms of this fold change places? The licence is judged
/// in a later file than this one, so the caller passes its answer.
let recogniseWalk (regroups: IRCallable -> bool) (resolve: IRExpr -> IRExpr) (resolveCl: IRExpr -> IRCallable option)
                  (sourceName: IRId -> string) (comp: IRExpr) (kernel: IRExpr) (seed: IRExpr) : WalkRecognition =
    // WALKER: spine -- follows nested level folds; default (List.rev acc, body) = "innermost body", which pureScalarBody / strictWalk then audit in full
    let rec collect (comp: IRExpr) (kernel: IRExpr) (seed: IRExpr) acc =
        match levelOf resolveCl (resolve comp) kernel seed with
        | None -> None
        | Some (lvl, ix, body) ->
            let acc = (lvl, ix) :: acc
            match body with
            | IRReduceCompute (c2, k2, s2) ->
                (match collect c2 k2 s2 acc with
                 | Some r -> Some r
                 // the inner reduce is not a level: it is part of the body
                 | None -> Some (List.rev acc, body))
            | _ -> Some (List.rev acc, body)
    match collect comp kernel seed [] with
    | None -> WalkNotOrbit
    | Some (levels, _) when levels.Length < 2 -> WalkNotOrbit
    | Some (levelsIx, body) ->
    let levels = levelsIx |> List.map fst
    let levelIds = levels |> List.map _.VarId |> Set.ofList
    let innerName = (List.last levels).ParamName
    let isLevel (e: IRExpr) =
        match e with
        | IRVar (id, _) -> levelIds.Contains id
        | IRParam (name, _, _) -> name = innerName
        | _ -> false
    let reads = ResizeArray()
    collectReads isLevel body reads
    if reads.Count = 0 then WalkNotOrbit else
    let (gid, gty, idxs0) = reads[0]
    let r = levels.Length
    let (gix, gelemTy) = (compactGroupOf gty).Value
    // Structural: a read of a compact group whose every coordinate is a level
    // variable. Below this line the program IS a logical walk over a compact
    // array, so every refusal is a census line.
    if gix.Rank <> r || idxs0.Length <> r then WalkNotOrbit else
    let keyOf (e: IRExpr) =
        match e with
        | IRVar (id, _) -> Some (string id)
        | IRParam (name, _, _) -> Some ("p:" + name)
        | _ -> None
    let tupleKey (xs: IRExpr list) = xs |> List.map keyOf
    let levelKeys =
        levels |> List.mapi (fun i l -> if i = r - 1 then [ Some (string l.VarId); Some ("p:" + l.ParamName) ] else [ Some (string l.VarId) ])
    let coversEveryLevel =
        let ks = tupleKey idxs0
        levelKeys |> List.forall (fun alts -> ks |> List.exists (fun k -> alts |> List.contains k))
        && (ks |> List.distinct |> List.length) = r
    // A symmetric accessor is constant on permutations (BladeRep.orbit_perm).
    // Compare the entire multiset, so g(i,i) cannot alias g(i,j). Keep the
    // strict route's order checks and never discard an antisymmetric sign.
    let original = tupleKey idxs0
    let sameCell xs =
        let keys = tupleKey xs
        keys = original
        || (gix.Symmetry = SymSymmetric
            && List.sort keys = List.sort original
            && levels |> List.forall (fun l -> regroups l.Fold))
    let decline why = WalkDeclined why
    if not coversEveryLevel then decline "the read does not use every level coordinate exactly once"
    elif reads |> Seq.exists (fun (g, _, xs) -> g <> gid || not (sameCell xs)) then
        decline "the kernel reads the compact array at more than one coordinate order, or reads a second compact array"
    else
    match gix.Symmetry with
    | SymHermitian -> decline "Hermitian storage: a conjugate mirror is not a real orbit (no whitelisted kernel)"
    | SymWreath -> decline "wreath (OrbIdx) storage: the orbit-class fold covers SymIdx / AntisymIdx groups"
    | _ ->
    let strict = (gix.Symmetry = SymAntisymmetric)
    match scalarElem gelemTy |> Option.filter realNumeric with
    | None -> decline "the compact array's elements are not real numbers (complex / non-numeric storage has no real orbit)"
    | Some et ->
    let readTy = IRTScalar et
    let body' = substReads gid (fun xs -> List.forall isLevel xs && sameCell xs) readTy body
    match pureScalarBody levelIds (Set.ofList (levels |> List.map _.ParamName)) Set.empty body' with
    | Some why -> decline why
    | None ->
    let nOpt = tryEvalIntIR gix.Extent
    let levelExtentsOk =
        levelsIx |> List.forall (fun (_, ix) ->
            ix.Rank = 1 && ix.Symmetry = SymNone && ix.IxKind = IxKPlain
            && tryEvalIntIR ix.Extent = nOpt
            && (match ix.Tag, gix.Tag with
                | Some a, Some b -> a = b
                | _ -> true))
    match nOpt with
    | None -> decline "the compact group's extent is not static"
    | Some n when not levelExtentsOk -> decline $"the level ranges do not each cover the group's {n} logical positions"
    | Some n when n < 1L -> decline "an empty group (the logical fold's emptiness rules stay with the walk)"
    | Some _ when r > maxOrbitRank -> decline $"rank {r} > {maxOrbitRank} (an orbit weight of {r}! does not fit Int64)"
    | Some n ->
    let accTys = levels |> List.map (fun l -> scalarElem l.Fold.RetType)
    let accOpt =
        match accTys |> List.distinct with
        | [ Some a ] when realNumeric a -> Some a
        | _ -> None
    match accOpt with
    | None -> decline "the folds' accumulator is not one real numeric type"
    | Some acc ->
    Walk
        { SourceId = gid
          SourceType = gty
          SourceName = sourceName gid
          Rank = r
          Extent = n
          Strict = strict
          ElemTy = et
          AccTy = acc
          Body = body'
          Levels = levels
          LevelIds = levelIds
          LevelNames = Set.ofList (levels |> List.map _.ParamName) }
