/// A flat logical range reduced over a suffix of independent index groups.
/// Restrict the action to the slots actually folded. For a fixed prefix the
/// remaining positions permute among themselves, so the suffix multinomial
/// is exactly BladeRep.sliceWeight for one fixed slot. Crossing the cut in a
/// strict block still goes through the ordinary signed, zero-aware accessor.
module Blade.OrbitProjection

open Blade.IR
open Blade.IRPrint
open Blade.Types
open Blade.CodeGenState
open Blade.CodeGenExprSupport
open Blade.OptimizeGates
open Blade.OrbitWalk
open Blade.OrbitFold

type private Block = { N: int64; Rank: int; Law: OrbitCardinality }

/// Levels refer to previously bound coordinates by depth. A repeated
/// coordinate reuses a level, so each leaf has a constant weight.
type Nest =
    | Loop of depth: int * previous: int option * gap: int * extent: int64 * body: Nest list
    | Cell of levels: int list * weight: int64

type Projection =
    { Fold: OrbitPlan
      Read: IRExpr
      Variables: IRId list
      Tree: Nest list
      /// Empty: every Cell carries its weight (the pattern nest). Otherwise
      /// RUN-TIME CLASSES: the tree is one loop per folded coordinate, a
      /// Cell carries no weight, and entry k is the value of the running
      /// product of run-length factorials that names weight class k.
      Divisors: uint64 list
      Column: byte[] option
      Arithmetic: Arithmetic
      Logical: int64
      Kept: int }

let private strict (b: Block) =
    match b.Law with OrbitCardinality.Strict _ -> true | _ -> false

let private sizes (b: Block) =
    let dense = bigint b.N ** b.Rank
    if strict b then
        let stored = binom b.N b.Rank
        dense, stored, stored * OrbitCardinality.factorial b.Rank
    else dense, binom (b.N + int64 b.Rank - 1L) b.Rank, dense

/// Only for a small, reused suffix with licensed weight products. Enumerate the suffix itself,
/// never the full array or the dense words. The order follows the value nest.
let private column (b: Block) =
    let weights = ResizeArray<byte>()
    let rec fill lo left key =
        if left = 0 then weights.Add(byte (OrbitCardinality.count b.Law key))
        else
            for x in lo .. b.N - 1L do fill x (left - 1) (x :: key)
    fill 0L b.Rank []
    weights.ToArray()

/// RUN-TIME CLASSES (OrbitFold.runTimeClasses has the argument for one
/// group; independent groups multiply). One loop per folded coordinate: a
/// symmetric block walks each coordinate from the previous one up (gap 0), a
/// strict block from the previous one plus one, and a block's first
/// coordinate starts at 0. The emitters carry the length of the current run
/// and the product d of the run-length factorials over all the blocks; the
/// cell's weight is the product of the blocks' factorials over d.
let private runTimeNest (blocks: Block list) =
    let rec group depth vars remaining =
        match remaining with
        | [] -> [Cell (List.rev vars, 0L)]
        | b :: tail ->
            let rec step depth (vars: int list) first left =
                if left = 0 then group depth vars tail
                else
                    let prev = if first then None else Some (List.head vars)
                    [Loop (depth, prev, (if strict b then 1 else 0), b.N,
                           step (depth+1) (depth :: vars) false (left-1))]
            step depth vars true b.Rank
    group 0 [] blocks

/// The weights a block's cells can have: one for a plain axis, r! for a
/// strict block, a multinomial per partition of r into at most N runs.
let private blockWeights (b: Block) =
    match b.Law with
    | OrbitCardinality.Singleton -> [1L]
    | OrbitCardinality.Strict r -> [orbitWeight (List.replicate r 1)]
    | OrbitCardinality.Multinomial r ->
        partitions r r |> List.filter (fun parts -> int64 parts.Length <= b.N)
        |> List.map orbitWeight |> List.distinct

/// The pattern nest: at most `patternNestMaxRank` folded coordinates, hence
/// at most 32 distinct leaves.
let private nest (table: bool) (blocks: Block list) =
    let rec group depth vars weight remaining =
        match remaining with
        | [] -> [Cell (List.rev vars, weight)]
        | b :: tail ->
            let rec step depth (vars: int list) (runs: int list) left =
                if left = 0 then
                    let w = if table then 1L else orbitWeight runs
                    group depth vars (weight * w) tail
                else
                    let prev = if runs.IsEmpty then None else Some vars.Head
                    [ match runs with
                      | r :: more when not (strict b || table) ->
                          yield! step depth (vars.Head :: vars) ((r+1) :: more) (left-1)
                      | _ -> ()
                      if table || int64 runs.Length < b.N then
                          let body = step (depth+1) (depth :: vars) (1 :: runs) (left-1)
                          yield Loop (depth, prev, (if table then 0 else 1), b.N, body) ]
            step depth vars [] b.Rank
    group 0 [] 1L blocks

let private combine (weights: int64 list) (signed: bool) parity zeros =
    let parts = if signed && parity = PUnknown then 2 else 1
    let terms =
        weights |> List.mapi (fun i w ->
            let pos = CAcc (i * parts)
            if signed && parity <> PEven then
                let neg = if parity = POdd then CNeg pos else CAcc (i * parts + 1)
                CAdd (CRep (pos,w/2L), CRep (neg,w/2L))
            elif w = 1L then pos else CRep (pos,w))
    let terms = if zeros = 0L then terms else CRep (CZero,zeros) :: terms
    parts * weights.Length, List.reduce (fun a b -> CAdd (a,b)) terms

let private makePlan mode (source: IRExpr) sid sourceName et acc body (fold: IRCallable) seed
                     (read: IRExpr) vars kept (blocks: Block list) =
    let dense, stored, live =
        blocks |> List.map sizes |> List.fold (fun (d,s,l) (x,y,z) -> d*x,s*y,l*z) (1I,1I,1I)
    if dense > bigint System.Int64.MaxValue || stored = 0I then
        Error "empty packed suffix or logical count outside Int64"
    else
    // When the same short suffix is visited across rows, a byte per
    // suffix cell buys a single branch-free nest. Integer multiplication
    // wraps like repeated addition. A floating column requires the
    // stronger weight-product licence and uses one FMA per cell.
    let table =
        match blocks with
        | [b] when kept > 0 && b.Rank >= 3 && b.Rank <= 5 && not (strict b)
                   && b.N >= 4L && stored <= 4096I && (acc = ETInt64 || mode = WeightFma) -> Some (column b)
        | _ -> None
    let top = blocks |> List.fold (fun a b -> a * OrbitCardinality.maximum b.Law) 1I
    let runTime = List.length vars > patternNestMaxRank
    let tree = if runTime then runTimeNest blocks else nest table.IsSome blocks
    let rec leaves = function
        | Loop (_,_,_,_,nodes) -> List.collect leaves nodes
        | Cell (_,w) -> [w]
    let weights =
        if runTime then
            blocks |> List.fold (fun (acc: int64 list) b ->
                [ for x in acc do for y in blockWeights b -> x * y ] |> List.distinct) [1L]
            |> List.sort
        else tree |> List.collect leaves |> List.distinct |> List.sort
    let divisors = if runTime then weights |> List.map (classDivisor top) else []
    // All nonempty strict suffixes have balanced signs. A singleton
    // suffix (even inside a strict group) has only its read orientation.
    let _, negatives =
        blocks |> List.fold (fun pair b ->
            OrbitCardinality.product pair (OrbitCardinality.signed b.Law (OrbitCardinality.maximum b.Law))) (1I,0I)
    let signed = negatives <> 0I
    let parity = if signed then parityOf body else PEven
    let zeros = int64 (dense - live)
    let count, total = combine weights signed parity zeros
    let level = { VarId = List.head vars; ParamName = ""; Fold = fold; Seed = seed; MapOmp = false; MapRepro = false }
    let p =
        { SourceId = sid; SourceExpr = source; SourceName = sourceName; ElemTy = et; AccTy = acc
          Rank = List.length vars; Extent = blocks.Head.N; Strict = signed
          Body = body; Levels = [level]; OuterSeed = seed; Parity = parity
          PoolCells = int64 stored; ZeroCells = zeros; Weights = weights; AccCount = count
          Total = total; ClassCount = weights.Length }
    Ok { Fold = p; Read = read; Variables = vars; Tree = tree; Divisors = divisors; Column = table
         Logical = int64 dense; Kept = kept; Arithmetic = mode }

let private suffix (axes: IRIndexType list) kept =
    let _, blocks =
        axes |> List.fold (fun (skip,bs) (ix: IRIndexType) ->
            let r = ix.Rank - min skip ix.Rank
            let rest = max 0 (skip - ix.Rank)
            if r = 0 then rest, bs
            else
                let part = { ix with Rank = r; Symmetry = if r = 1 then SymNone else ix.Symmetry }
                let b = { N = Option.get (tryEvalIntIR ix.Extent); Rank = r; Law = Option.get part.OrbitCardinality }
                rest, b :: bs) (kept, [])
    List.rev blocks

let private plainScalar = function
    | IRTScalar (ETFloat64 | ETInt64 as et) -> Ok et
    | _ -> Error "the value and accumulator must be Float64 or Int64"

let private plan allowContract resolve name (axes: IRIndexType list) (range: IRIndexType list)
                 (map: IRCallable) (fold: IRCallable) seed sid ty (idx: IRExpr list) read elem =
    let vars = map.Params |> List.map _.VarId
    let ids = Set.ofList vars
    let names = map.Params |> List.map _.Name |> Set.ofList
    let kept = idx.Length - vars.Length
    let staticPlain (ix: IRIndexType) =
        ix.OrbitCardinality.IsSome && ix.Symmetry <> SymHermitian &&
        (match tryEvalIntIR ix.Extent with Some n -> n > 0L && n < System.Int64.MaxValue - 6L | _ -> false)
    let matches (ix: IRIndexType) (r: IRIndexType) =
        Blade.IRStorage.isPlainDenseAxis r && tryEvalIntIR ix.Extent = tryEvalIntIR r.Extent
        && (match ix.Tag,r.Tag with Some x,Some y -> x = y | _ -> true)
    let same coords =
        List.length coords = idx.Length && List.forall2 (fun x y ->
            match x,y with IRVar (a,_), IRVar (b,_) -> a = b | _ -> false) idx coords
    let total expr =
        Blade.IRTotality.walk resolve (fun _ -> None) (fun _ -> false) Map.empty Map.empty Set.empty Set.empty Set.empty expr
        |> Result.map ignore
    admission {
        do! require (orbitFoldEnabled ()) "disabled by BLADE_ORBIT_FOLD=0"
        do! require (not (fpReproEnabled ()) && foldReorderLicensed fold && isPlainAdd fold)
                "the fold needs a licensed builtin + without reproducible mode"
        do! require (not map.IsRepro) "the map requires separate rounding (where repro)"
        do! require (not (map.IsOmpParallel || fold.IsOmpParallel)) "retain the requested thread schedule"
        do! require (vars.Length >= 2 && vars.Length = range.Length &&
                     kept >= 0 && idx.Length = (axes |> List.sumBy _.Rank) && List.forall staticPlain axes)
                "need at least two folded axes of independent static groups"
        let logical = axes |> List.collect (fun axis -> List.replicate axis.Rank axis)
        let prefix, coords = List.splitAt kept idx
        let fixedCoord = function IRVar (v,_) -> not (ids.Contains v) | _ -> false
        do! require (List.forall fixedCoord prefix &&
                     List.forall2 (fun x id -> match x with IRVar (v,_) -> v = id | _ -> false) coords vars &&
                     List.forall2 matches (List.skip kept logical) range)
                "the range must cover the folded suffix in order, once per axis"
        let blocks = suffix axes kept
        do! require (blocks |> List.exists (fun b -> b.Rank >= 2)) "no permutations remain after fixing the prefix"
        do! require (blocks |> List.fold (fun a b -> a * OrbitCardinality.maximum b.Law) 1I <= bigint System.Int64.MaxValue)
                "the largest orbit weight of the folded groups does not fit Int64"
        let! et = plainScalar elem
        let! acc = plainScalar fold.RetType
        let body = substReads sid same (IRTScalar et) map.Body
        do! noProblem (pureScalarBody ids names Set.empty body)
        do! total body
        // When a fixed coordinate collides with the suffix, both orders
        // read +0. A nonlinear kernel might distinguish -0 from +0.
        let strictPrefix = logical |> List.take kept |> List.exists (fun ix -> ix.Symmetry = SymAntisymmetric)
        let identity = match body with IRVar (id,_) -> id = readVarId | _ -> false
        do! require (not strictPrefix || not (List.exists strict blocks) || et = ETInt64 ||
                     identity || parityOf body = PEven)
                "a strict prefix collision needs both positive-zero reads"
        do! require (match seed with IRLit _ -> true | _ -> false) "keep the seed's evaluation order"
        return! makePlan (arithmetic allowContract acc) (IRVar (sid,ty)) sid (name sid) et acc body fold seed read vars kept blocks
    }

/// Only a complete range over plain logical slots. The nested single-group
/// path and the ordered scatter stay with OrbitFold.
let recognise allowContract (resolve: IRExpr -> IRCallable option) name comp kernel seed =
    match comp with
    | IRApplyCombinator info when info.KernelOutputRank = 0 && not info.HasReynolds && not info.IsCoIteration ->
        match info.Arrays, resolve info.Kernel, resolve kernel with
        | [IRRange (range,None)], Some map, Some fold when range.Length >= 2 ->
            let mutable found = None
            map.Body |> visitTopDown (fun node ->
                if found.IsSome then false else
                match node with
                | IndexOfNamed (sid,(ArrayElem a as ty),idx,_) when not a.IsVirtual &&
                     (a.IndexTypes |> List.exists (fun ix -> ix.Symmetry <> SymNone)) ->
                    found <- Some (plan allowContract resolve name a.IndexTypes range map fold seed sid ty idx node a.ElemType)
                    false
                | _ -> true)
            found
        | _ -> None
    | _ -> None

let form (p: Projection) =
    let mode =
        match p.Column with
        | Some bytes -> $"static suffix column ({bytes.Length} bytes)"
        | None when p.Fold.Weights.Length = 1 -> "constant counts"
        | None when not p.Divisors.IsEmpty -> $"run-time classes ({p.Fold.Weights.Length} weights, one nest)"
        | None -> "factorized runs"
    let operations =
        if p.Column.IsSome && p.Arithmetic = WeightFma then "orbit-weight FMA per suffix cell"
        else arithmeticForm p.Arithmetic p.Fold
    $"orbit cardinality: {mode}, {p.Kept} fixed, {p.Fold.PoolCells} canonical visits for {p.Logical} logical terms, {p.Fold.ZeroCells} suffix collisions; {operations}"
