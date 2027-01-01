// HOW LONG IS A LOOP THE `omp` LICENCE COVERS (ledger G430).
//
// `where omp(...)` is a licence, not an order: opening a team costs a fixed
// time (30 to 75 us measured on ucrt64 libgomp, 2 to 16 threads), so a short
// loop runs several times slower with threads than without. This file prices
// the loops of one emitted binding in PLAIN CELLS -- one cell of simple
// arithmetic is about 1 -- and the generator keeps the serial (still
// vectorized) form below `Knobs.ompMinLength` of them.
//
// THE UNIT. Work is counted in eighths of a plain cell:
//
//   a cell of a loop (its load and store)         8   (1 cell)
//   `+ - *`, a comparison, a cast, abs, floor     1
//   a division, `%`, `sqrt`                       8   (1 cell more)
//   any other math function, `^`                  256 (32 cells more)
//
// The weights are the measured ratios of vectorized simple arithmetic, a
// vectorized division and one libm call (ledger G430 has the table): the three
// break-even lengths, about 400,000, 200,000 and 13,000 cells, are then one
// number. They are NOT CostModel's, which counts operations, not time.
//
// FAIL OPEN. A form this walker does not price, and a kernel that calls
// itself, gives `Unpriced`: the request stands and the loop is threaded, as it
// was before. An extent only the run knows gives `RunTime`; the nest and fold
// emitters test it there. Nothing here changes a value or a licence.
module Blade.LoopLength

open Blade.Types
open Blade.IR

/// What is known at compile time about the work of an expression's loops.
type Length =
    /// Plain cells, all extents literal.
    | Cells of float
    /// Some extent is a run-time value.
    | RunTime
    /// A form the estimate does not price (named).
    | Unpriced of string

let private cellUnits = 8.0
let private divisionUnits = 8.0
let private libmUnits = 256.0

/// One multiply-add of a contraction (gram, matmul, gram_apply): a cell and two operations.
let private multiplyAddUnits = cellUnits + 2.0
/// The same in plain cells.
let multiplyAddCells = multiplyAddUnits / cellUnits

let private isArrayType (t: IRType) = match stripUnits t with ArrayElem _ -> true | _ -> false

/// Work in eighths of a cell: a constant, plus so much for each cell of a ROW
/// the kernel receives, whose length only the run knows (`Rows`, by the
/// kernel's parameter).
type private Units =
    { Fixed: float
      Rows: Map<IRId, float> }
let private units (x: float) = { Fixed = x; Rows = Map.empty }

/// The work of an expression, or why there is none.
type private Work = Result<Units, Length>
let private ok (x: float) : Work = Ok (units x)

let private sum (a: Units) (b: Units) =
    { Fixed = a.Fixed + b.Fixed
      Rows = b.Rows |> Map.fold (fun m k v -> Map.add k (v + (Map.tryFind k m |> Option.defaultValue 0.0)) m) a.Rows }
let private scale (n: float) (a: Units) = { Fixed = n * a.Fixed; Rows = a.Rows |> Map.map (fun _ v -> n * v) }

let private add (a: Work) (b: Work) : Work =
    match a, b with
    | Ok x, Ok y -> Ok (sum x y)
    | Error (Unpriced _ as e), _ | _, Error (Unpriced _ as e) -> Error e
    | Error e, _ | _, Error e -> Error e

let private dearer (a: Work) (b: Work) : Work =
    match a, b with
    | Ok x, Ok y when x.Rows.IsEmpty && y.Rows.IsEmpty -> ok (max x.Fixed y.Fixed)
    | Ok x, Ok y -> Ok { Fixed = max x.Fixed y.Fixed; Rows = (sum x y).Rows }
    | _ -> add a b

/// `n` times `each` (both may be unknown).
let private times (n: Work) (each: Work) : Work =
    match n, each with
    | Ok x, Ok y when x.Rows.IsEmpty -> Ok (scale x.Fixed y)
    | Ok x, Ok y when y.Rows.IsEmpty -> Ok (scale y.Fixed x)
    | Ok _, Ok _ -> Error RunTime
    | _ -> add n each

/// Cells of an index list; a pool with a run-time extent is `RunTime`.
let private cellsOfIndexes (ixs: IRIndexType list) (elem: IRType) : Work =
    match Blade.CostModel.cellsOf string (IRTArrow (ixs |> List.map SIdx, elem, None)) with
    | Ok p ->
        (match Blade.CostModel.Poly.tryConst p with
         | Some n -> ok (float n)
         | None -> Error RunTime)
    | Error _ -> Error RunTime

let private cellsOfType (t: IRType) : Work =
    match stripUnits t with
    | ArrayElem at -> cellsOfIndexes at.IndexTypes at.ElemType
    | _ -> ok 1.0

/// The cells of one of these operands (they agree): the first whose extents are
/// literal, else a row the kernel receives.
let private cellsOfOneOf (rows: Set<IRId>) (xs: IRExpr list) : Work =
    let known = xs |> List.tryPick (fun x -> if isArrayType (typeOf x) then (match cellsOfType (typeOf x) with Ok n -> Some (Ok n) | Error _ -> None) else None)
    match known with
    | Some n -> n
    | None ->
        match xs |> List.tryPick (function IRVar (id, _) when rows.Contains id -> Some id | _ -> None) with
        | Some id -> Ok { Fixed = 0.0; Rows = Map.ofList [ (id, 1.0) ] }
        | None -> Error RunTime

/// How often an application runs its kernel: the cells it writes, less those
/// one kernel call fills itself.
let private iterations (rows: Set<IRId>) (p: ApplyInfo) : Work =
    let whole =
        match Blade.CostModel.mapCells string p with
        | Ok n ->
            (match Blade.CostModel.Poly.tryConst n with
             | Some n -> ok (float n)
             | None -> Error RunTime)
        | Error _ -> Error RunTime
    let whole =
        match whole with
        | Error RunTime when p.IsCoIteration || p.Arrays.Length = 1 -> cellsOfOneOf rows p.Arrays
        | w -> w
    match p.KernelOutputRank, stripUnits p.OutputType with
    | 0, _ -> whole
    | r, ArrayElem at when at.IndexTypes |> List.forall (fun ix -> ix.Rank = 1) && at.IndexTypes.Length >= r ->
        cellsOfIndexes (at.IndexTypes |> List.take (at.IndexTypes.Length - r)) at.ElemType
    | _ -> Error (Unpriced "a kernel that returns an array over a compact group")

let private operatorUnits (op: IRBinOp) =
    match op with
    | IRDiv | IRMod -> divisionUnits
    | IRMath2 ("min" | "max") -> 1.0
    | IRCaret | IRMath2 _ -> libmUnits
    | _ -> 1.0

let private unaryUnits (op: IRUnaryOp) =
    match op with
    | IRMath ("abs" | "floor" | "ceil" | "trunc" | "round" | "sign") -> 1.0
    | IRMath "sqrt" -> divisionUnits
    | IRMath _ | IRArg -> libmUnits
    | _ -> 1.0

/// `resolve` names a kernel's or a callee's callable; `deferred` gives the map
/// an uncomputed name stands for (a stored name costs nothing here: its read
/// is part of the reading loop's cell).
let rec private work (rows: Set<IRId>) (resolve: IRExpr -> IRCallable option) (deferred: IRId -> IRExpr option) (visiting: Set<IRId>) (e: IRExpr) : Work =
    let go = work rows resolve deferred visiting
    let all (xs: IRExpr list) (own: Work) = xs |> List.fold (fun acc x -> add acc (go x)) own
    let body (kernel: IRExpr) : Work =
        match resolve (fst (peelReynolds kernel)) with
        | Some cl when visiting.Contains cl.Id -> Error (Unpriced "a kernel that calls itself")
        | Some cl -> work rows resolve deferred (visiting.Add cl.Id) cl.Body
        | None -> Error (Unpriced "a kernel that does not resolve to a callable")
    // An operator over whole arrays is a loop of its own.
    let lifted (units: float) =
        if isArrayType (typeOf e) then times (cellsOfOneOf rows (e :: childrenOf e)) (ok (cellUnits + units)) else ok units
    // Every cell of `cells` handed to `kernel`.
    let sweep (cells: Work) (kernel: Work) = times cells (add (ok cellUnits) kernel)
    match e with
    | IRLit _ | IRParam _ | IRRange _ | IRVirtualReverse _ | IRZero _ | IRNth | IRArity _ | IRExtent _ | IRRank _ | IRUninit _ -> ok 0.0
    | IRVar (id, _) ->
        if visiting.Contains id then Error (Unpriced "a name defined by itself")
        else
        (match deferred id with
         | Some v -> work rows resolve deferred (visiting.Add id) v
         | None -> ok 0.0)
    | IRBinOp (_, op, a, b, _) -> all [ a; b ] (lifted (operatorUnits op))
    | IRUnaryOp (op, a) -> all [ a ] (lifted (unaryUnits op))
    | IRFma (a, b, c) -> all [ a; b; c ] (lifted 2.0)
    | IRComplex (a, b) -> all [ a; b ] (ok 0.0)
    | IRIf (c, a, b) -> add (go c) (dearer (go a) (go b))
    | IRLet (_, v, b) -> all [ v; b ] (ok 0.0)
    | IRTuple xs | IRArrayLit (xs, _) | IRZip xs | IRSequence xs -> all xs (ok 0.0)
    | IRTupleProj (x, _, _) | IRFieldAccess (x, _) | IRPure x -> go x
    | IRIndex (a, ixs, _) -> all (a :: ixs) (ok 1.0)
    | IRHaloUnhash (w, _) -> all [ w ] (ok 1.0)
    // The run-time check of a subscript or a cast (BL8006) and of a declared
    // constraint: the cost is its condition; the failing arm is never priced.
    | IRConstraintCheck (cond, _, _, _) -> go cond
    | IRApp (f, args, _) -> all args (body f)
    | IRCompute (IRVar (id, t)) when (deferred id).IsNone -> times (cellsOfType t) (ok cellUnits)
    | IRCompute x -> go x
    | IRApplyCombinator p -> all p.Arrays (sweep (iterations rows p) (body p.Kernel))
    | IRFusion (a, b) | IRParallel (a, b, _) -> all [ a; b ] (ok 0.0)
    | IRReduce (a, k, init) ->
        all (a :: Option.toList init) (sweep (cellsOfOneOf rows [ a ]) (foldBody rows resolve deferred visiting k))
    | IRReduceCompute (c, k, init) ->
        let inner = match c with IRApplyCombinator p -> times (iterations rows p) (foldBody rows resolve deferred visiting k) | _ -> ok 0.0
        all [ c; init ] inner
    | IRProdSum args ->
        let cells = if args.IsEmpty then ok 0.0 else cellsOfOneOf rows args
        all args (sweep cells (ok (float args.Length)))
    // (one array twice: half of the pairs, as CodeGenState.intrinsicRowLoop prices its loop)
    | IRGram (a, b, same) -> all [ a; b ] (times (contraction (typeOf a) (typeOf b) true) (ok (if same then 0.5 else 1.0)))
    | IRMatmul (a, b) -> all [ a; b ] (contraction (typeOf a) (typeOf b) false)
    | IRGramApply (a, b, v) -> all [ a; b; v ] (add (sweep (cellsOfType (typeOf a)) (ok 2.0)) (sweep (cellsOfType (typeOf b)) (ok 2.0)))
    | other -> Error (Unpriced (other.GetType().Name))

/// One application of a fold kernel (a join's tuple of kernels: all of them).
// WALKER: spine -- a join's tuple of kernels, then the kernel's callable; default = "one kernel", safe because one that does not resolve is Unpriced (the loop keeps its threads)
and private foldBody (rows: Set<IRId>) (resolve: IRExpr -> IRCallable option) (deferred: IRId -> IRExpr option) (visiting: Set<IRId>) (k: IRExpr) : Work =
    match k with
    | IRTuple ks -> ks |> List.fold (fun acc k -> add acc (foldBody rows resolve deferred visiting k)) (ok 0.0)
    | _ ->
    match resolve k with
    | Some cl when visiting.Contains cl.Id -> Error (Unpriced "a fold kernel that calls itself")
    | Some cl -> work rows resolve deferred (visiting.Add cl.Id) cl.Body
    | None -> Error (Unpriced "a fold kernel that does not resolve to a callable")

/// `gram(a, b)` (m x k, p x k) and `matmul(a, b)` (m x k, k x n): every pair of
/// an output row and column walks the shared axis.
and private contraction (ta: IRType) (tb: IRType) (gram: bool) : Work =
    match stripUnits ta, stripUnits tb with
    | ArrayElem a, ArrayElem b when not a.IndexTypes.IsEmpty && b.IndexTypes.Length = 2 ->
        let free = if gram then b.IndexTypes[0] else b.IndexTypes[1]
        times (cellsOfIndexes a.IndexTypes a.ElemType) (times (cellsOfIndexes [ free ] b.ElemType) (ok multiplyAddUnits))
    | _ -> Error (Unpriced "a contraction of other than two matrices")

let private guarded (f: unit -> Work) : Work =
    try f ()
    with ex when not (Blade.Failure.mustSurface ex) -> Error (Unpriced "an expression the estimate cannot type")

/// The loops of `e`, evaluated once.
let estimate (resolve: IRExpr -> IRCallable option) (deferred: IRId -> IRExpr option) (e: IRExpr) : Length =
    match guarded (fun () -> work Set.empty resolve deferred Set.empty e) with
    | Ok w -> Cells (w.Fixed / cellUnits)
    | Error l -> l

/// Plain cells of ONE iteration of a loop whose body is `bodies`, evaluated in
/// turn (the kernel, then a fold's combine): a constant, and so many for each
/// cell of every row in `rows` (the kernel's array parameters). None when it is
/// not priced.
let perIteration (rows: Set<IRId>) (resolve: IRExpr -> IRCallable option) (deferred: IRId -> IRExpr option) (bodies: IRExpr list) : (float * Map<IRId, float>) option =
    match guarded (fun () -> bodies |> List.fold (fun acc b -> add acc (work rows resolve deferred Set.empty b)) (ok cellUnits)) with
    | Ok w -> Some (w.Fixed / cellUnits, w.Rows |> Map.map (fun _ v -> v / cellUnits))
    | Error _ -> None

/// `12345678.0` as `12,345,678`.
let spell (cells: float) : string =
    cells.ToString("#,##0", System.Globalization.CultureInfo.InvariantCulture)

/// The decline reason of a loop under the cutoff (`Knobs.ompMinLength`).
let shortReason (cells: float) (cutoff: int64) : string =
    $"the loop is {spell cells} plain cells long, under the {spell (float cutoff)} that pay for a thread team (BLADE_OMP_MIN_LENGTH / --omp-min-length)"
