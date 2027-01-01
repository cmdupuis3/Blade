/// Induction over the canonical enumeration of one leading index type.
/// Tuple binders expose the key, never the packed offset or the current schedule.
module Blade.TypeCheckDomainInduction

open Blade.Ast
open Blade.Unify
open Blade.Types
open Blade.IR
open Blade.TypedAst
open Blade.TypeEnv
open Blade.TypeCheckSupport
open Blade.TypeCheckInferEntries
open Blade.OptimizeGates

/// A non-source iterator spelling transports the proof through the
/// ordinary checked for-in node. Lowering keys the plan by its fresh IR id.
let private tileMarker = "__tile$"
let tileWork (name: string) =
    if not (name.StartsWith tileMarker) then None else
    match System.Int64.TryParse(name.Substring tileMarker.Length) with
    | true, w when w > 0L -> Some w
    | _ -> None

/// The block loop carries the work of one band/block tile. It remains an
/// ordinary serial nest in the interpreter and LLVM lane.
let private bandMarker = "__band$"
let bandWork (name: string) =
    if not (name.StartsWith bandMarker) then None else
    match System.Int64.TryParse(name.Substring bandMarker.Length) with
    | true, w when w > 0L -> Some w
    | _ -> None

/// Recover the boundary between the leading index and its slice before
/// unrestricted products erase to ordinary, row-major dense axes.
let private shape env (at: IRArrayType) head =
    let home, resolved =
        match head with
        | TyNamed (n, []) ->
            match lookupTypeDef n env with
            | Some (TDIIndexType (ident, _, body)) -> Blade.TypeLower.aliasHome env ident, body
            | _ -> env, head
        | _ -> env, head
    match resolved, at.IndexTypes with
    | _, { Extent = IRSparseKeys (SkDomain p) } :: tail -> Ok (p, true, tail)
    | TyProduct factors, axes ->
        let factors = Blade.TypeLower.productFactors home factors
        if factors.Length > axes.Length then Error "missing product factors in the lowered array" else
        let leading, tail = List.splitAt factors.Length axes
        let constant c = [{ Const = c; Coefs = []; Divisor = 1L }]
        let rec levels i acc card = function
            | [] ->
                Ok ({ Name = "product"; Levels = List.rev acc; Card = card }, false, tail)
            | { Extent = IRLit (IRLitInt n); IxKind = IxKPlain; Rank = 1; Symmetry = SymNone; Tag = tag } :: rest
                when n > 0L && card <= System.Int64.MaxValue / n ->
                let l = { Field = $"x{i}"; Axis = tag; Lo = constant 0L; Hi = constant (n-1L) }
                levels (i+1) (l :: acc) (card*n) rest
            | _ -> Error "product induction needs positive static plain factors and a representable cardinality"
        levels 0 [] 1L leading
    | _ -> Error "a tuple step destructures one leading product index (<X, Y> or a linear static struct)"

/// A stationarity proof is only needed for the alternative traversal. Each
/// unproved read retains its full membership and strict prefix tests.
/// `rowFront`: may the first coordinate alone be the front, weights (1, 0, .., 0)? Every read is then of an earlier row,
/// a front is a row in the written order, and the ring holds rows: fewer slots than a slanted front needs, and every
/// operand the row walks is read forwards.
let private schedule (rowFront: bool) (p: DomainPlan) (lags: int64 list option list) =
    let box = Blade.StructIdxFence.domainBox p
    let small (n: int64) = n >= -2147483647L && n <= 2147483647L
    let safe (f: DomainAffine) =
        small f.Const && small f.Divisor && (f.Coefs |> List.forall (fun (_, a) -> a >= -1000000L && a <= 1000000L))
    let rec candidates n = seq {
        if n = 1 then yield [1L]
        else
            for tail in candidates (n-1) do
                for a in 0L..2L do yield a :: tail }
    let dot a b = List.map2 (*) a b |> List.sum
    admission {
        do! require (recFrontEnabled ()) "disabled by BLADE_REC_FRONT"
        do! require (box.Length >= 2 && box.Length <= 6) "front search supports two to six coordinates"
        do! require (box |> List.forall (fun b -> small b.Lo && small b.Hi)) "coordinate outside the safe projection range"
        do! require (p.Levels |> List.forall (fun l -> List.forall safe (l.Lo @ l.Hi))) "bound outside the safe projection range"
        do! require (not lags.IsEmpty && List.forall Option.isSome lags) "no uniform dependence proof"
        let deps = List.choose id lags
        do! require (deps |> List.forall (List.forall small)) "large shift"
        let widths = box |> List.map (fun b -> b.Hi - b.Lo)
        let best =
            Seq.append (candidates box.Length) (if rowFront then Seq.singleton (1L :: List.replicate (box.Length - 1) 0L) else Seq.empty)
            |> Seq.filter (fun t -> deps |> List.forall (fun d -> dot t d > 0L))
            |> Seq.map (fun t -> 1L + dot t widths, t)
            |> Seq.sort |> Seq.tryHead
        let! len, tau = best |> function Some x -> Ok x | None -> Error "no separating affine front with a unit last coordinate"
        do! require (len > 0L && p.Card / len >= 8L) "short fronts (mean width below eight cells)"
        let! walk = Blade.StructIdxFence.frontPlan p tau
        return tau, walk
    }

/// Inequalities a*q <= rhs(outer) for membership of every shifted key.
/// Use bigint while deriving them; refuse if emitted Int64 arithmetic could wrap.
let private interiorForms (domain: DomainPlan) (walk: DomainPlan) (tau: int64 list) (deps: int64 list list) =
    let rank = tau.Length
    let box = Blade.StructIdxFence.domainBox walk
    let limit = bigint System.Int64.MaxValue / 4I
    let forms = ResizeArray<int64 * DomainAffine>()
    // The walk's coordinates are the front and every axis but `solved`.
    let solved = Blade.StructIdxFence.frontSolvedAxis tau
    let walked = [| 0 .. rank - 1 |] |> Array.removeAt solved
    let mutable safe = true
    for d in List.distinct deps do
        if (d |> List.tryFind ((<>) 0L) |> Option.exists (fun n -> n > 0L)) |> not then
            safe <- false
        for i, level in List.indexed domain.Levels do
            for lower, b in (List.map (fun b -> true, b) level.Lo @ List.map (fun b -> false, b) level.Hi) do
                // Lower forms are ceilings, upper forms floors. Unit divisors agree.
                if b.Divisor = 0L || (lower && b.Divisor > 1L) || (not lower && b.Divisor < -1L) then
                    safe <- false
                let sign = if lower then -1I else 1I
                let c = Array.create rank 0I
                c[i] <- abs (bigint b.Divisor)
                for j, a in b.Coefs do c[j] <- c[j] - bigint a
                let k = sign * (bigint b.Const + (List.indexed d |> List.sumBy (fun (j,v) -> c[j] * bigint v)))
                let cs = Array.init rank (fun j ->
                    sign * (if j = 0 then c[solved] else c[walked[j-1]] - c[solved] * bigint (tau[walked[j-1]])))
                let magnitude =
                    abs k + (List.indexed box |> List.sumBy (fun (j,bx) ->
                        abs (cs[j]) * max (abs (bigint bx.Lo)) (abs (bigint bx.Hi))))
                if magnitude > limit || (cs |> Array.exists (fun n -> abs n > limit)) || abs k > limit then
                    safe <- false
                elif safe then
                    forms.Add (int64 (cs[rank-1]),
                        { Const = int64 k; Divisor = 1L
                          Coefs = [for j in 0 .. rank-2 do if cs[j] <> 0I then yield j, int64 (-cs[j])] })
    if safe then Some (List.ofSeq forms) else None

/// Only the compiler can spell '$' in this binder. Lowering attaches the proof
/// to its fresh IR id; a cloned loop without that id simply loses the hint.
/// The name carries the mean number of cells a front has, so that a short loop is not given wide vectors: `<prefix><n>$..`.
let private frontInteriorName (cells: int64) (unique: string) = $"{frontInteriorPrefix}{cells}${unique}"
let frontInteriorCells (name: string) : int64 option =
    if not (name.StartsWith frontInteriorPrefix) then None else
    match name.Substring(frontInteriorPrefix.Length).Split('$')[0] |> System.Int64.TryParse with
    | true, n -> Some n
    | _ -> None

/// Retain a point or a complete column. Linear constraints make the
/// intersection with a fixed column an interval, so checking both endpoints
/// proves membership for every row of the requested axis.
let private fixedResult env (def: RecArrayDef) keyed arity (domain: DomainPlan) (tailShape: int64 list) (expr: Expr) =
    let ordinal (x: Expr) =
        match x.Kind with
        | ExprLit (LitInt n) -> Some n
        | _ -> None
    // A component of the retained key: any compile-time integer, its cast to
    // the component's own factor included (`(n - 1 : I)`): the domain test
    // below proves membership, so the cast adds nothing.
    let fixedOrdinal (shadows: string list) axis (x: Expr) =
        let x =
            match x.Kind with
            | ExprTyped (e, TyNamed (tag, [])) when Some tag = axis -> e
            | _ -> x
        match ordinal x with
        | Some v -> Some v
        | None ->
            let names = collectFreeVars Set.empty x
            if names.IsEmpty || (names |> Set.exists (fun k -> k = def.Name || List.contains k shadows || not (env.StaticValues.ContainsKey k)))
            then None
            else Blade.TypeLower.evalStaticInt64Expr env x
    let valid (values: int64 array) =
        domain.Levels |> List.mapi (fun i l ->
            values[i] >= domainLower l.Lo values && values[i] <= domainUpper l.Hi values) |> List.forall id
    let read edge (e: Expr) =
        match e.Kind with
        | ExprApp ({ Kind = ExprVar n }, args) when n = def.Name ->
            let key, rest =
                match args with
                | { Kind = ExprTuple xs } :: rs when keyed -> xs, rs
                | _ when not keyed && args.Length >= arity -> List.splitAt arity args
                | _ -> [], []
            let parts = List.choose ordinal rest
            if key.Length <> arity || rest.Length <> tailShape.Length || parts.Length <> rest.Length ||
               not (List.forall2 (fun x lim -> x >= 0L && x < lim) parts tailShape) then None else
            match edge, key with
            | None, _ ->
                let values = List.map2 (fun (l: DomainLevel) x -> fixedOrdinal [] l.Axis x) domain.Levels key |> List.choose id |> Array.ofList
                if values.Length = arity && valid values then
                    Some (None, List.map2 (fun (x: Expr) v -> mkExpr x.Span (ExprLit (LitInt v))) key (List.ofArray values), rest)
                else None
            | Some (axis, param, size), [{ Kind = ExprVar v }; col] when v = param ->
                // A checked ascription to the column's own factor is redundant
                // after the endpoint proof. Keep all other conversions intact.
                let col =
                    match col.Kind with
                    | ExprTyped (e, TyNamed (tag, [])) when Some tag = domain.Levels[1].Axis -> e
                    | _ -> col
                let column =
                    match col.Kind with
                    | ExprBinOp (_, OpSub, { Kind = ExprVar k }, { Kind = ExprLit (LitInt _) })
                        when k <> param && k <> n && env.StaticValues.ContainsKey k ->
                        Blade.TypeLower.evalStaticInt64Expr env col
                    | _ -> ordinal col
                match column with
                | Some j when valid [|0L;j|] && valid [|size-1L;j|] ->
                    Some (Some axis, [mkExpr col.Span (ExprLit (LitInt j))], rest)
                | _ -> None
            | _ -> None
        | _ -> None
    match expr.Kind with
    | ExprCompute { Kind = ExprBinOp (Elementwise, OpApply,
                       { Kind = ExprMethodFor [{ Kind = ExprRange [(TyNamed (alias, []) as axis)] }] },
                       { Kind = ExprLambda ([p], None, body) }) }
        when arity = 2 && p.Type.IsNone && p.Default.IsNone && p.Name <> def.Name ->
        match lookupTypeDef alias env with
        | Some (TDIIndexType (id, { Extent = IRLit (IRLitInt n) }, TyIdx _))
            when Some id = domain.Levels.Head.Axis && n > 0L -> read (Some (axis,p.Name,n)) body
        | _ -> None
    | _ -> read None expr

let lower window (ie: InferEntries) (env: TypeEnv) annot (annotTy: IRType) (at: IRArrayType) (def: RecArrayDef) span =
    let error reason = Error (RecArrayFormErr $"recursive array '{def.Name}': {reason}")
    match annot with
    | TyArray (elem, head :: slices) ->
      match shape env at head with
      | Error why -> error why
      | Ok (domain, keyed, tail) ->
        let vars = def.StepVar :: def.StepRest
        let arity = vars.Length
        let extent (ix: IRIndexType) =
            match ix.IxKind, ix.Symmetry, ix.Rank, ix.Extent with
            | IxKPlain, SymNone, 1, IRLit (IRLitInt n) when n > 0L -> Some n
            | _ -> None
        let tailShape = List.choose extent tail
        if domain.Levels.Length <> arity then error $"the leading index has {domain.Levels.Length} components, the pattern has {arity}"
        elif def.Guard.IsSome || def.SeedArm.IsSome then error "use a cell condition for product boundaries; seed and while arms require a scalar step"
        elif domain.Card < 1L then error "the induction domain must be nonempty"
        elif Blade.StructIdxFence.domainBox domain |> List.exists (fun b -> b.Hi = System.Int64.MaxValue) then
            error "the exclusive upper endpoint of each induction axis must fit Int64"
        elif tailShape.Length <> tail.Length || tail.Length <> slices.Length || (keyed && tail.Length > 1) then
            error "product steps require static plain slice axes (at most one after a constrained key)"
        else
        let syn k = mkExpr span k
        let lit n = syn (ExprLit (LitInt n))
        let var x = syn (ExprVar x)
        let bin op a b = syn (ExprBinOp (Elementwise, op, a, b))
        let choose a b c = syn (ExprIf (a,b,c))
        let integer e = syn (ExprUnaryOp (OpCast "Int64", e))
        let scalar n = integer (lit n)
        let add = bin OpAdd
        let coeff a x = if a = 1L then x else bin OpMul (scalar a) x
        let bind n ty v =
            StmtLet { Mutability = BindLet; Pattern = mkPat span (PatVar n); Type = ty; Value = v }
        let rawZero =
            match env.Shared.Subst.Resolve at.ElemType with
            | IRTScalar (ETInt32 | ETInt64 | ETNat32 | ETNat64) -> Some (lit 0L)
            | IRTScalar (ETFloat32 | ETFloat64) -> Some (syn (ExprLit (LitFloat 0.0)))
            | IRTScalar (ETComplex64 | ETComplex128) ->
                let z = syn (ExprLit (LitFloat 0.0))
                Some (syn (ExprApp (var "complex", [z; z])))
            | _ -> None
        match rawZero with
        | None -> error "induction requires a numeric element with a zero history"
        | Some z ->
        let zero = syn (ExprTyped (z, elem))
        let fresh label = $"__domain_{label}_{env.Shared.Builder.FreshId()}"
        let bufId = env.Shared.Builder.FreshId()
        // The membership guard owns the key; Zonk still judges slice reads.
        let buf = Blade.Zonk.recDomainBufferName (if keyed then 1 else arity) $"{bufId}"
        let step = fresh "value"
        let prefix = fresh "history"
        let names = vars |> List.map (fun _ -> fresh "key")
        let here = List.map var names
        let replacements = (def.PrefixVar :: vars, var prefix :: here) ||> List.zip |> Map.ofList
        let body = Blade.Unfold.substFree replacements def.SliceExpr
        let address xs trailing =
            let key = if keyed && arity > 1 then [syn (ExprTuple xs)] else xs
            syn (ExprApp (var buf, key @ trailing))
        let bound lower (xs: Expr list) (forms: DomainBound) =
            let render (f: DomainAffine) =
                let x = f.Coefs |> List.fold (fun a (j,k) -> add a (coeff k (integer xs[j]))) (scalar f.Const)
                if f.Divisor = 1L then x else
                let m = scalar (abs f.Divisor)
                let q = bin OpDiv x m
                let r = bin OpMod x m
                let cmp, delta = if f.Divisor > 0L then OpLt, -1L else OpGt, 1L
                choose (bin cmp r (scalar 0L)) (add q (scalar delta)) q
            forms |> List.distinct |> List.map render
            |> List.reduce (fun x y -> choose (bin (if lower then OpGt else OpLt) x y) x y)
        let inside (xs: Expr list) =
            domain.Levels |> List.mapi (fun j l ->
                let x = integer xs[j]
                bin OpAnd (bin OpGe x (bound true xs l.Lo)) (bin OpLe x (bound false xs l.Hi)))
            |> List.reduceBack (bin OpAnd)
        let rec earlier xs ys =
            match xs, ys with
            | [x], [y] -> bin OpLt (integer x) (integer y)
            | x :: rest, y :: tail ->
                bin OpOr (bin OpLt (integer x) (integer y))
                    (bin OpAnd (bin OpEq (integer x) (integer y)) (earlier rest tail))
            | _ -> Blade.Failure.unreachable "product induction" "coordinate count changed"
        let shift name (x: Expr) =
            match x.Kind with
            | ExprVar n when n = name -> Some 0L
            | ExprBinOp (_, ((OpSub | OpAdd) as op), { Kind = ExprVar n }, { Kind = ExprLit (LitInt c) })
                when n = name && c >= 0L -> Some (if op = OpSub then c else -c)
            | _ -> None
        let lags = ResizeArray<int64 list option>()
        // Does every history read name its slice cell by a literal inside the
        // slice? (The type checker leaves a literal out of range to the check the
        // read carries, which a guard may keep from running.)
        let mutable literalParts = true
        let mutable problem = None
        // What every INTERIOR cell satisfies: the domain's box, narrowed by each
        // lag (the key minus the lag is in the box too, or the cell would be on an
        // edge). It decides the conditions a user guards the reads with (`if i > 0
        // then h(i - 1, j) else ..`), so the interior has no branch around a read.
        let interiorBox =
            lazy (
                Blade.StructIdxFence.domainBox domain |> List.mapi (fun k b ->
                    let ds = lags |> Seq.choose id |> Seq.map (List.item k) |> List.ofSeq
                    names[k], (b.Lo + max 0L (List.max (0L :: ds)), b.Hi + min 0L (List.min (0L :: ds)))) |> Map.ofList)
        // None = not decided here.
        let rec decided (e: Expr) : bool option =
            let compare op (lo, hi) (c: int64) =
                match op with
                | OpGt -> if lo > c then Some true elif hi <= c then Some false else None
                | OpGe -> if lo >= c then Some true elif hi < c then Some false else None
                | OpLt -> if hi < c then Some true elif lo >= c then Some false else None
                | OpLe -> if hi <= c then Some true elif lo > c then Some false else None
                | OpEq -> if lo = c && hi = c then Some true elif c < lo || c > hi then Some false else None
                | OpNeq -> if lo = c && hi = c then Some false elif c < lo || c > hi then Some true else None
                | _ -> None
            match e.Kind with
            | ExprBinOp (Elementwise, OpAnd, a, b) ->
                // (left to right, as the condition runs: an undecided left operand
                // may be a checked read, which must still happen)
                (match decided a with
                 | Some true -> decided b
                 | left -> left)
            | ExprBinOp (Elementwise, OpOr, a, b) ->
                (match decided a with
                 | Some false -> decided b
                 | left -> left)
            | ExprBinOp (Elementwise, op, { Kind = ExprVar v }, { Kind = ExprLit (LitInt c) }) ->
                Map.tryFind v (interiorBox.Force()) |> Option.bind (fun range -> compare op range c)
            | _ -> None
        let readsHistory (e: Expr) = (collectFreeVars Set.empty e).Contains prefix
        let rec rewrite proved (e: Expr) =
            Blade.Unfold.mapExprPre (fun x ->
                match x.Kind with
                // (only to an arm that reads the history: an arm of literals would
                // lose the width the other arm gives it)
                | ExprIf (c, t, _) when proved && decided c = Some true && readsHistory t -> Some (rewrite proved t)
                | ExprIf (c, _, f) when proved && decided c = Some false && readsHistory f -> Some (rewrite proved f)
                | ExprApp ({ Kind = ExprVar n }, args) when n = prefix ->
                    let coords, trail =
                        match args with
                        | { Kind = ExprTuple key } :: rest -> key, rest
                        | _ when not keyed && args.Length >= arity -> List.splitAt arity args
                        | _ when arity = 1 && not args.IsEmpty -> [args.Head], args.Tail
                        | _ -> [], []
                    if coords.Length <> arity || trail.Length <> tail.Length then
                        problem <- Some "a history read needs a complete leading key and all slice subscripts"
                        Some zero
                    else
                    let offsets = List.map2 shift names coords
                    let lag = if List.forall Option.isSome offsets then Some (List.choose id offsets) else None
                    if not proved then
                        lags.Add lag
                        if not (List.forall2 (fun (x: Expr) n -> match x.Kind with ExprLit (LitInt c) -> c >= 0L && c < n | _ -> false) trail tailShape) then literalParts <- false
                    let lets, xs =
                        match lag with
                        | Some _ -> [], coords
                        | None ->
                            let ks = coords |> List.map (fun _ -> fresh "read")
                            List.map2 (fun k v -> bind k None (rewrite proved v)) ks coords, List.map var ks
                    let ok = bin OpAnd (inside xs) (earlier xs here)
                    let access = { address xs (List.map (rewrite proved) trail) with Span = x.Span }
                    let read = if proved then access else choose ok access zero
                    Some (if lets.IsEmpty then read else syn (ExprBlock (lets, Some read)))
                | ExprVar n when n = prefix ->
                    problem <- Some "the history must be read at a key"
                    Some zero
                | _ -> None) e
        let value = rewrite false body
        match problem with
        | Some why -> error why
        | None ->
        // A row front is taken for a consumer of ONE cell. The capture of a kept column divides by the row's weight in
        // the front and takes the row as a walked axis, and the bands of a licensed step cut the first factor.
        let rowFront =
            not def.FrontOmp
            && (match window with
                | Some (request, _) ->
                    (match fixedResult env def keyed arity domain tailShape request with
                     | Some (None, _, _) -> true
                     | _ -> false)
                | None -> false)
        let outcome = schedule rowFront domain (List.ofSeq lags)
        // Componentwise backward dependencies stay backward when each
        // coordinate is divided by its tile edge. Different tiles on the
        // same tile diagonal are therefore disjoint and independent.
        let axisEdge = function
            | (home, TyNamed (alias, [])) ->
                match segmentationOf home alias with
                | Some (_, { Levels = [SegRegular k] }) -> Some k
                | _ -> None
            | _ -> None
        let factors =
            match head with
            | TyProduct factors -> factors |> List.map (fun f -> (env, f))
            | TyNamed (alias, []) ->
                match lookupTypeDef alias env with
                | Some (TDIIndexType (ident,_,TyProduct factors)) ->
                    let home = Blade.TypeLower.aliasHome env ident
                    factors |> List.map (fun f -> (home, f))
                | _ ->
                    match env.StructStatics.TryFind alias with
                    | Some info -> info.FieldDecls |> List.map (fun f ->
                        (env, match f.Type with TyNamed (("Nat" | "Nat32" | "Nat64"),[t]) -> t | _ -> f.Type))
                    | None -> []
            | _ -> []
        let factorEdges = List.map axisEdge factors
        let tiles =
            match outcome, factorEdges with
            | Ok _, [h;w] when (def.FrontOmp || h.IsSome || w.IsSome) &&
                                (lags |> Seq.choose id |> Seq.forall (List.forall (fun d -> d >= 0L))) ->
                Some (defaultArg h 64L, defaultArg w 64L)
            | _ -> None
        let bandCandidate =
            def.FrontOmp && arity = 2 && recStepOmpEnabled () &&
            (lags |> Seq.choose id |> Seq.forall (List.forall (fun d -> d >= 0L)))
        let windowCandidate =
            match window, outcome with
            | Some (request, snapshot), Ok (tau, _) when recWindowEnabled () && (tiles.IsNone || bandCandidate) ->
                let box = Blade.StructIdxFence.domainBox domain
                let kept = List.removeAt (Blade.StructIdxFence.frontSolvedAxis tau) box
                let depth = 1L + (lags |> Seq.choose id |> Seq.map (fun d -> List.map2 (*) tau d |> List.sum) |> Seq.max)
                let widths = kept |> List.map (fun b -> b.Hi - b.Lo + 1L)
                let size = widths |> List.fold (fun (n: bigint) w -> n * bigint w) (bigint depth)
                if size >= bigint domain.Card || (box |> List.exists (fun b -> b.Lo < 0L)) then None else
                fixedResult env def keyed arity domain tailShape request
                |> Option.filter (fun _ ->
                    // The original consumer must also type-check before it disappears.
                    let caller = bindVarSimple def.Name (env.Shared.Builder.FreshId()) annotTy env
                    ie.InferExpr caller request |> Result.isOk)
                |> Option.map (fun point -> snapshot, point, tau, depth, widths, kept)
            | _ -> None
        let bandPad =
            match env.Shared.Subst.Resolve at.ElemType with
            | IRTScalar (ETInt32 | ETNat32 | ETFloat32) -> 16L
            | _ -> 8L
        let bandSpec =
            match windowCandidate, outcome with
            | Some (_, (edge,_,_), tau, depth, [rows], _), Ok (_, walk)
                when bandCandidate && (edge.IsNone || tau.Head > 0L) &&
                     (interiorForms domain walk tau (lags |> Seq.choose id |> List.ofSeq)).IsSome ->
                let h = lags |> Seq.choose id |> Seq.map List.head |> Seq.max
                let defaultRows =
                    factorEdges |> List.tryHead |> Option.flatten
                    |> Option.defaultValue (8L * (max 64L (min 256L (rows / 48L)) / 8L))
                let p = min rows (max (h + 1L) (defaultArg (Blade.Knobs.recBandRowsValue ()) defaultRows))
                // A block is the unit the threads hand on: long enough to pay for the hand-over,
                // short enough that a band waits little for the one above (measured flat from
                // 128 to 1024 fronts at 224 rows; plan-scheduled-recurrences 8.4).
                let defaultFronts =
                    factorEdges |> List.tryItem 1 |> Option.flatten
                    |> Option.defaultValue (max 64L (131072L / p))
                let w = defaultArg (Blade.Knobs.recBandFrontsValue ()) defaultFronts
                let bands = 1L + (rows - 1L) / p
                let front = (Blade.StructIdxFence.domainBox walk).Head
                let blocks = 1L + (front.Hi - front.Lo) / w
                let fd = 2I * bigint w + bigint depth
                let padded = bigint rows + bigint (bandPad + h) * bigint bands
                let parts = tailShape |> List.fold (fun n x -> n * bigint x) 1I
                // Knobs must not turn address arithmetic or a static extent into
                // wrapping Int64 arithmetic. Decline back to today's tile path.
                let limit = bigint System.Int64.MaxValue
                let sizes =
                    [ bigint p * bigint w; fd; padded; bigint blocks * bigint bands
                      bigint front.Hi + bigint w + 1I
                      bigint depth * padded * parts
                      bigint bands * fd * bigint (max 1L h) * parts ]
                // Below the length cutoff no team would open: that recurrence keeps
                // the walk it had (the normal cutoff, BLADE_OMP_MIN_LENGTH).
                let short = bigint domain.Card * parts < bigint (Blade.Knobs.ompMinLengthValue ())
                if short || sizes |> List.exists (fun n -> n > limit) then None
                else Some (p, w, h, bands, blocks, int64 fd)
            | _ -> None
        let windowSpec = if tiles.IsNone || bandSpec.IsSome then windowCandidate else None
        let tiles = if bandSpec.IsSome then None else tiles
        // The front order pays for itself through the ring it allows. Over the
        // whole stored array it only strides across the rows (measured: edit
        // distance 8000 x 8100, 0.45 s against 0.16 s), so that walk stays canonical.
        let plan = match outcome, windowSpec with Ok (_, walk), Some _ -> walk | _ -> domain
        let ivs = vars |> List.map (fun _ -> fresh "iv")
        let indices = List.map var ivs
        let coords =
            match outcome, windowSpec with
            | Error _, _ | _, None -> indices
            | Ok (tau, _), Some _ ->
                let kept = indices.Tail
                let solved = Blade.StructIdxFence.frontSolvedAxis tau
                let last =
                    (indices.Head, List.zip (List.removeAt solved tau) kept)
                    ||> List.fold (fun a (w,x) -> if w = 0L then a else bin OpSub a (coeff w x))
                List.insertAt solved last kept
        let coordBindings =
            List.map3 (fun name (l: DomainLevel) coord ->
                let tagged =
                    match l.Axis with
                    | None -> coord
                    | Some axis -> syn (ExprTyped (coord, TyNamed (axis, [])))
                bind name None tagged) names domain.Levels coords
        // The interior's coordinates lie in the domain (interiorForms), so their
        // casts to the factors need no check (Types.frontInteriorPrefix).
        let provedCoordBindings =
            List.map3 (fun name (l: DomainLevel) coord ->
                match l.Axis with
                | None -> [bind name None coord]
                | Some axis ->
                    let at = frontInteriorPrefix + fresh "at"
                    [bind at None coord; bind name None (syn (ExprTyped (var at, TyNamed (axis, []))))])
                names domain.Levels coords
            |> List.concat
        let sliceType = if slices.IsEmpty then elem else TyArray (elem, slices)
        let inner = tail |> List.map (fun _ -> fresh "slice")
        let offsets = List.map var inner
        let rhs = if offsets.IsEmpty then var step else syn (ExprApp (var step, offsets))
        let store = StmtExpr (syn (ExprAssign (address here offsets, rhs)))
        let loop iv lo hi body = [StmtForIn (iv, syn (ExprDotDot (lo, hi)), body)]
        let copy =
            (List.zip inner tailShape, [store]) ||> List.foldBack (fun (v,n) rest -> loop v (lit 0L) (lit n) rest)
        let cellFor value = coordBindings @ (bind step (Some sliceType) value :: copy)
        let provedCell value = provedCoordBindings @ (bind step (Some sliceType) value :: copy)
        let cell = cellFor value
        let sweep body =
            (List.zip ivs plan.Levels, body)
            ||> List.foldBack (fun (v,l) rest ->
                loop v (bound true indices l.Lo) (add (bound false indices l.Hi) (scalar 1L)) rest)
        let nest =
            match tiles, Blade.StructIdxFence.domainBox domain with
            | Some (h,w), [a;b] ->
                let rows, cols = 1L + (a.Hi-a.Lo)/h, 1L + (b.Hi-b.Lo)/w
                let s = fresh "tilefront"
                let t = if def.FrontOmp then tileMarker + string (h*w) else fresh "tile"
                let maximum x y = choose (bin OpGt x y) x y
                let minimum x y = choose (bin OpLt x y) x y
                let within i offset edge body =
                    let l = domain.Levels[i]
                    let lo = maximum offset (bound true indices l.Lo)
                    let hi = minimum (add offset (scalar edge)) (add (bound false indices l.Hi) (scalar 1L))
                    loop ivs[i] lo hi body
                let row = add (scalar a.Lo) (coeff h (var t))
                let col = add (scalar b.Lo) (coeff w (bin OpSub (var s) (var t)))
                let start = maximum (scalar 0L) (add (var s) (scalar (1L-cols)))
                let stop = minimum (scalar rows) (add (var s) (scalar 1L))
                cell |> within 1 col w |> within 0 row h |> loop t start stop
                     |> loop s (lit 0L) (lit (rows+cols-1L))
            | _ -> sweep cell
        // Build an uninitialized array of the declared shape. No zero former
        // or key table is needed to type the step. The full-key guard above
        // dominates every read, independently of the physical traversal.
        let innerEnv = bindVarFull buf bufId annotTy None MutPassable None env
        let block = syn (ExprBlock (nest, Some (var buf)))
        if window.IsSome && windowSpec.IsNone then error "no smaller front ring for this consumer" else
        ie.CheckExpr innerEnv annotTy block |> Result.bind (fun tv ->
            let rec findStep stmts =
                stmts |> List.tryPick (function
                    | TStmtForIn (_,_,_,_,ss) -> findStep ss
                    | TStmtLet b when b.Name = step -> Some b.Value
                    | _ -> None)
            match tv.Kind with
            | TExprBlock (stmts, fin) ->
                match findStep stmts with
                | None -> Error (InternalErr "product induction lost its step")
                | Some checkedCell ->
                    let effects = effectsOfBody innerEnv None checkedCell
                    if not (Blade.Effects.isRepeatable effects) then
                        error ("a product step must be repeatable: " + Blade.Effects.describe effects)
                    else
                    let decision, evidence =
                        match outcome, tiles with
                        | Ok _, Some (h,w) ->
                            let threads = if def.FrontOmp then "omp licensed" else "serial"
                            Blade.Effects.Applied, [$"tile diagonals, {h} by {w}, {threads}, canonical storage"]
                        | Ok (tau, _), None ->
                            let t = tau |> List.map string |> String.concat ", "
                            match windowSpec with
                            | Some (_, (edge,_,_), _, depth, _, _) ->
                                let target = if edge.IsSome then "column" else "point"
                                let bands =
                                    match bandSpec with
                                    | Some (p,w,_,_,_,_) -> $"; bands of {p} rows, blocks of {w} fronts, omp licensed"
                                    | None -> ""
                                Blade.Effects.Applied, [$"tau = ({t}); projected integer bounds; ring of {depth} fronts with a {target} snapshot{bands}"]
                            | None ->
                                Blade.Effects.Declined "the array is stored whole, where fronts only stride across its rows",
                                [$"tau = ({t}) is legal; canonical enumeration"]
                        | Error why, _ -> Blade.Effects.Declined why, ["canonical enumeration"]
                    Blade.Effects.Decisions.record
                        { Blade.Effects.Rule = "rec-front"; Version = 1; Span = span
                          Subject = def.Name; Outcome = decision; Evidence = evidence }
                    // A licence the schedule cannot use is reported, never dropped in silence.
                    if def.FrontOmp && tiles.IsNone && bandSpec.IsNone then
                        let why =
                            match outcome with
                            | Error reason -> reason
                            | Ok _ when arity <> 2 -> $"tile teams are formed over two factors, this key has {arity}"
                            | Ok _ -> "a history read moves forward on one factor, so rectangular tiles are not independent"
                        Blade.Effects.Decisions.record
                            { Blade.Effects.Rule = "omp"; Version = 1; Span = span; Subject = def.Name
                              Outcome = Blade.Effects.Declined why
                              Evidence = ["[omp] requested but emitted serial"] }
                    match windowSpec with
                    | Some (snapshot, (edge,key,rest), tau, depth, widths, kept) ->
                        // Future reads cannot observe a recycled slot: the logical
                        // membership and earlier-key guard encloses this rewrite.
                        // The capture happens after its front, outside the SIMD loop: a point lies
                        // on one front, and a front crosses a column at one row at most when the
                        // row's weight is positive. (With weight zero the whole column lies on
                        // one front, and that walk keeps its capture in every cell.)
                        let split =
                            if edge.IsNone || tau.Head > 0L then
                                interiorForms domain plan tau (lags |> Seq.choose id |> List.ofSeq)
                            else None
                        // A step that ends in a literal row stores scalars (rule literal-row), so
                        // each part gets a row of its own, contiguous along the front: ring(slot,
                        // part, rows..). With the parts last, every cell is reached through its own
                        // row pointer, which no compiler vectorizes. Every history read is scalar
                        // and complete (checked above), so the layout is this ring's own business;
                        // with every part a literal in range, all of its subscripts are the
                        // compiler's own (Zonk.recOwnedSubscripts).
                        let partsFirst =
                            let rec literalRow (e: Expr) =
                                match e.Kind with
                                | ExprBlock (_, Some last) -> literalRow last
                                | ExprArrayLit es -> es.Length <= 16
                                | _ -> false
                            split.IsSome && tail.Length = 1 && literalParts && literalRow def.SliceExpr
                        let placed cols parts = if partsFirst then parts @ cols else cols @ parts
                        let ring = Blade.Zonk.recDomainBufferName (if partsFirst then arity + 1 else arity) (fresh "ring")
                        let bandState =
                            bandSpec |> Option.map (fun spec ->
                                spec, fresh "band", fresh "band_lo", fresh "band_hi",
                                Blade.Zonk.recDomainBufferName 3 (fresh "face"), fresh "band_at")
                        let distances =
                            0L :: (lags |> Seq.choose id |> Seq.map (fun d -> List.map2 (*) tau d |> List.sum) |> List.ofSeq)
                            |> List.distinct
                        let slots = distances |> List.map (fun d -> d, fresh "slot") |> Map.ofList
                        let slotBindings =
                            distances |> List.map (fun d ->
                                bind (slots[d]) None (bin OpMod (bin OpSub indices.Head (scalar d)) (scalar depth)))
                        let redirect (e: Expr) =
                            match e.Kind with
                            | ExprApp ({ Kind = ExprVar v }, args) when v = buf ->
                                let xs, parts =
                                    match args with
                                    | { Kind = ExprTuple xs } :: parts -> xs, parts
                                    | _ -> List.splitAt arity args
                                let s = List.map2 (fun a x -> coeff a (integer x)) tau xs |> List.reduce add
                                let offsets = List.map2 shift names xs
                                let slot =
                                    if List.forall Option.isSome offsets then
                                        let distance = List.map2 (*) tau (List.choose id offsets) |> List.sum
                                        match Map.tryFind distance slots with
                                        | Some name -> var name
                                        | None -> bin OpMod s (scalar depth)
                                    else bin OpMod s (scalar depth)
                                let cols = List.map2 (fun x (b: Blade.StructIdxFence.FieldBox) -> bin OpSub (integer x) (scalar b.Lo))
                                                     (List.removeAt (Blade.StructIdxFence.frontSolvedAxis tau) xs) kept
                                // A band's rows stand at its own offset in the ring, after a halo
                                // of the H rows above it (the reads that leave the band land there).
                                let cols =
                                    match bandState, cols with
                                    | Some (_,_,_,_,_,at), [row] -> [add row (var at)]
                                    | _ -> cols
                                Some (syn (ExprApp (var ring, slot :: placed cols parts)))
                            | _ -> None
                        let ringWidths =
                            match bandSpec, widths with
                            | Some (_,_,h,bands,_,_), [rows] -> [rows + (bandPad + h) * bands]
                            | _ -> widths
                        let axes = TyIdx (lit depth) :: placed (List.map (lit >> TyIdx) ringWidths) slices
                        let fill dims =
                            let ps : LambdaParam list =
                                dims |> List.map (fun _ -> { Name = fresh "fill"; Type = None; Default = None; NameSpan = noSpan })
                            let range = syn (ExprMethodFor [syn (ExprRange dims)])
                            syn (ExprCompute (syn (ExprBinOp (Elementwise, OpApply, range, syn (ExprLambda (ps,None,zero))))))
                        let mutableLet n t v =
                            StmtLet { Mutability = BindMut; Pattern = mkPat span (PatVar n); Type = Some t; Value = v }
                        let init, target, tested =
                            match edge with
                            | None -> mutableLet snapshot elem zero, var snapshot, here
                            | Some axis ->
                                mutableLet snapshot (TyArray (elem,[axis])) (fill [axis]),
                                syn (ExprApp (var snapshot,[here.Head])), here.Tail
                        let hit = List.map2 (fun x y -> bin OpEq (integer x) (integer y)) tested key |> List.reduce (bin OpAnd)
                        // A slice component is read back from the slot it was just stored in,
                        // so a literal slice needs no array of its own (rule literal-row).
                        let captured = if rest.IsEmpty then var step else address here rest
                        let save = StmtExpr (syn (ExprAssign (target, choose hit captured target)))
                        let mapped = List.map (Blade.Unfold.mapStmtPre redirect)
                        // cells of one interior loop on average (a banded front is cut into bands of p rows)
                        let meanFront =
                            let front = (Blade.StructIdxFence.domainBox plan).Head
                            let outer = widths |> List.rev |> List.tail |> List.fold (*) 1L
                            let mean = domain.Card / max 1L (front.Hi - front.Lo + 1L) / max 1L outer
                            match bandSpec with Some (p,_,_,_,_,_) -> min p mean | None -> mean
                        Blade.Effects.Decisions.record
                            { Blade.Effects.Rule = "rec-front-interior"; Version = 1; Span = span
                              Subject = def.Name
                              Outcome = if split.IsSome then Blade.Effects.Applied else Blade.Effects.Declined "requires representable uniform prefix intervals, and a kept column a front crosses once"
                              Evidence = ["shared lowering; guarded edges; front-invariant ring slots" + (if partsFirst then "; a row of the ring per part" else "")] }
                        let faceInit =
                            match bandState with
                            | Some ((_,_,h,bands,_,fd),_,_,_,face,_) when h > 0L && bands > 1L ->
                                let dims = [TyIdx (lit bands); TyIdx (lit fd); TyIdx (lit h)] @ slices
                                [mutableLet face (TyArray (elem,dims)) (fill dims)]
                            | _ -> []
                        let ringSweep =
                            match bandState, split with
                            | Some ((p,w,h,bands,blocks,fd),band,bandLoName,bandHiName,face,bandAt), Some forms ->
                                let maximum x y = choose (bin OpGt x y) x y
                                let minimum x y = choose (bin OpLt x y) x y
                                let binds = ResizeArray<Stmt>()
                                let named tag e =
                                    let n = fresh tag
                                    binds.Add (bind n None e)
                                    var n
                                let maximum x y = maximum (named "x" x) (named "y" y)
                                let minimum x y = minimum (named "x" x) (named "y" y)
                                let bandLo, bandHi = var bandLoName, var bandHiName
                                let owns row = bin OpAnd (bin OpLe bandLo row) (bin OpLt row bandHi)
                                let guarded test stmts =
                                    StmtExpr (choose test (syn (ExprBlock (stmts,None))) (syn (ExprLit LitUnit)))
                                let q = ivs.Tail.Head
                                let level = plan.Levels.Tail.Head
                                let lo = named "lo" (maximum bandLo (bound true indices level.Lo))
                                let hi = named "hi" (maximum lo (minimum bandHi (add (bound false indices level.Hi) (scalar 1L))))
                                let lower, upper, tests =
                                    ((lo,hi,[]), forms) ||> List.fold (fun (l,u,ts) (a,f) ->
                                        if a > 0L then
                                            l, minimum u (add (bound false indices [{ f with Divisor = a }]) (scalar 1L)), ts
                                        elif a < 0L then
                                            let neg = { Const = -f.Const; Coefs = f.Coefs |> List.map (fun (j,c) -> j,-c); Divisor = a }
                                            maximum l (bound true indices [neg]), u, ts
                                        else l, u, bin OpGe (bound true indices [f]) (scalar 0L) :: ts)
                                let clamp x = maximum lo (minimum hi x)
                                let feasible = tests |> List.fold (bin OpAnd) (syn (ExprLit (LitBool true)))
                                let a = named "interior_lo" (choose feasible (clamp lower) lo)
                                let b = named "interior_hi" (choose feasible (maximum a (clamp upper)) lo)
                                let simd = frontInteriorName meanFront (fresh "iv")
                                let interior = mapped (provedCell (rewrite true body))
                                let interior = interior |> List.map (Blade.Unfold.mapStmtPre (fun e ->
                                    match e.Kind with ExprVar n when n = q -> Some (var simd) | _ -> None))
                                let segments =
                                    List.ofSeq binds
                                    @ loop q lo a (mapped cell)
                                    @ loop simd a b interior
                                    @ loop q b hi (mapped cell)
                                // Guard the STORE itself. A self-assignment in another
                                // band would race with the band which owns the snapshot.
                                let finish =
                                    match edge with
                                    | None ->
                                        let targetFront = List.map2 (fun a x -> coeff a (integer x)) tau key |> List.reduce add
                                        let capture = Blade.Unfold.mapExprPre redirect (address key rest)
                                        [guarded (bin OpAnd (owns (integer key.Head)) (bin OpEq indices.Head targetFront))
                                            [StmtExpr (syn (ExprAssign (target,capture)))]]
                                    | Some axis ->
                                        let box = kept.Head
                                        let row, meets = fresh "row", integer key.Head
                                        let crossing = bin OpDiv (bin OpSub indices.Head meets) (scalar tau.Head)
                                        binds.Clear ()
                                        let clamped = maximum (scalar box.Lo) (minimum (scalar box.Hi) crossing)
                                        let target = syn (ExprApp (var snapshot,[syn (ExprTyped (var row,axis))]))
                                        let capture = Blade.Unfold.mapExprPre redirect (address [var row;key.Head] rest)
                                        List.ofSeq binds @
                                        [bind row None clamped
                                         guarded (bin OpAnd (owns (var row)) (bin OpEq (add (coeff tau.Head (var row)) meets) indices.Head))
                                             [StmtExpr (syn (ExprAssign (target,capture)))]]
                                // The H rows a band hands down travel through the face: after each
                                // front the band copies them out, and before each front the band
                                // below copies the fronts it may read into its halo, so every cell
                                // reads the ring and nothing else. A cell that does not exist on a
                                // front is copied as it lies and never read (the guard, or the
                                // interior's proof, comes first).
                                let r = fresh "face_row"
                                let overParts copy =
                                    (List.zip inner tailShape, copy) ||> List.foldBack (fun (v,n) ss -> loop v (lit 0L) (lit n) ss)
                                let ringAt slot row =
                                    let col = add (bin OpSub row (scalar kept.Head.Lo)) (var bandAt)
                                    syn (ExprApp (var ring, slot :: placed [col] offsets))
                                let faceAt owner front =
                                    syn (ExprApp (var face, [owner; bin OpMod front (scalar fd); var r] @ offsets))
                                let faceCopy =
                                    if h = 0L || bands = 1L then [] else
                                    let row = add (bin OpSub bandHi (scalar h)) (var r)
                                    let copy = overParts [StmtExpr (syn (ExprAssign (faceAt (var band) indices.Head, ringAt (var (slots[0L])) row)))]
                                    [guarded (bin OpLt (var band) (scalar (bands-1L))) (loop r (lit 0L) (lit h) copy)]
                                let haloFill =
                                    if h = 0L || bands = 1L then [] else
                                    let row = add (bin OpSub bandLo (scalar h)) (var r)
                                    let above = bin OpSub (var band) (scalar 1L)
                                    // The first fronts have no front d before them: no cell to hand down,
                                    // and no ring slot either (the slot of a negative front is negative).
                                    let first = (Blade.StructIdxFence.domainBox plan).Head.Lo
                                    distances |> List.filter (fun d -> d > 0L) |> List.map (fun d ->
                                        let front = bin OpSub indices.Head (scalar d)
                                        let copy = overParts [StmtExpr (syn (ExprAssign (ringAt (var (slots[d])) row, faceAt above front)))]
                                        guarded (bin OpAnd (bin OpGt (var band) (scalar 0L)) (bin OpGe front (scalar first)))
                                            (loop r (lit 0L) (lit h) copy))
                                let block = bandMarker + string (p*w)
                                let front = (Blade.StructIdxFence.domainBox plan).Head
                                binds.Clear ()
                                binds.Add (bind bandLoName None (add (scalar kept.Head.Lo) (coeff p (var band))))
                                binds.Add (bind bandAt None (add (coeff (bandPad + h) (var band)) (scalar h)))
                                let bandEnd = minimum (scalar (kept.Head.Hi+1L)) (add bandLo (scalar p))
                                binds.Add (bind bandHiName None bandEnd)
                                let start = named "block_lo" (add (scalar front.Lo) (coeff w (var block)))
                                let stop = named "block_hi" (minimum (scalar (front.Hi+1L)) (add start (scalar w)))
                                let last = domain.Levels.Tail.Head
                                let start, stop =
                                    if (last.Lo @ last.Hi) |> List.forall (fun f -> abs f.Divisor = 1L) then
                                        let r1 = named "last_row" (bin OpSub bandHi (scalar 1L))
                                        let at row f = add (coeff tau.Head row) (bound true [row] [f])
                                        let low = last.Lo |> List.map (fun f -> minimum (at bandLo f) (at r1 f)) |> List.reduce maximum
                                        let high = last.Hi |> List.map (fun f -> maximum (at bandLo f) (at r1 f)) |> List.reduce minimum
                                        named "active_lo" (maximum start low), named "active_hi" (minimum stop (add high (scalar 1L)))
                                    else start, stop
                                let tile = List.ofSeq binds @ loop ivs.Head start stop (slotBindings @ haloFill @ segments @ finish @ faceCopy)
                                loop band (lit 0L) (lit bands) tile |> loop block (lit 0L) (lit blocks)
                            | _ ->
                            match split with
                            | None ->
                                let inner =
                                    (List.zip ivs.Tail plan.Levels.Tail, mapped (cell @ [save]))
                                    ||> List.foldBack (fun (v,l) rest ->
                                        loop v (bound true indices l.Lo) (add (bound false indices l.Hi) (scalar 1L)) rest)
                                loop ivs.Head (bound true indices plan.Levels.Head.Lo)
                                    (add (bound false indices plan.Levels.Head.Hi) (scalar 1L)) (slotBindings @ inner)
                            | Some forms ->
                                let maximum x y = choose (bin OpGt x y) x y
                                let minimum x y = choose (bin OpLt x y) x y
                                let level = List.last plan.Levels
                                let loName, hiName = fresh "lo", fresh "hi"
                                let aName, bName = fresh "interior_lo", fresh "interior_hi"
                                let lo, hi = var loName, var hiName
                                // Every intermediate bound has a name: `maximum x y` spells both operands
                                // twice, so nested ones doubled with each inequality.
                                let binds = ResizeArray<Stmt>()
                                let named tag e =
                                    let n = fresh tag
                                    binds.Add (bind n None e)
                                    var n
                                let maximum x y = maximum (named "x" x) (named "y" y)
                                let minimum x y = minimum (named "x" x) (named "y" y)
                                let lower, upper, tests =
                                    ((lo,hi,[]), forms) ||> List.fold (fun (l,h,ts) (a,f) ->
                                        if a > 0L then
                                            l, minimum h (add (bound false indices [{ f with Divisor = a }]) (scalar 1L)), ts
                                        elif a < 0L then
                                            let neg = { Const = -f.Const; Coefs = f.Coefs |> List.map (fun (j,c) -> j,-c); Divisor = a }
                                            maximum l (bound true indices [neg]), h, ts
                                        else l, h, bin OpGe (bound true indices [f]) (scalar 0L) :: ts)
                                let clamp x = maximum lo (minimum hi x)
                                let feasible = tests |> List.fold (bin OpAnd) (syn (ExprLit (LitBool true)))
                                let a = choose feasible (clamp lower) lo
                                binds.Add (bind aName None a)
                                let b = maximum (var aName) (clamp upper)
                                let q = List.last ivs
                                let simd = frontInteriorName meanFront (fresh "iv")
                                let interior = mapped (provedCell (rewrite true body))
                                let interior = interior |> List.map (Blade.Unfold.mapStmtPre (fun e ->
                                    match e.Kind with ExprVar n when n = q -> Some (var simd) | _ -> None))
                                let segments =
                                    [bind loName None (bound true indices level.Lo)
                                     bind hiName None (add (bound false indices level.Hi) (scalar 1L))]
                                    @ List.ofSeq binds
                                    @ [bind bName None (choose feasible b lo)]
                                    @ loop q lo (var aName) (mapped cell)
                                    @ loop simd (var aName) (var bName) interior
                                    @ loop q (var bName) hi (mapped cell)
                                let middle =
                                    (List.zip (ivs.Tail |> List.take (arity-2)) (plan.Levels.Tail |> List.take (arity-2)), segments)
                                    ||> List.foldBack (fun (v,l) rest ->
                                        loop v (bound true indices l.Lo) (add (bound false indices l.Hi) (scalar 1L)) rest)
                                let finish =
                                    match edge with
                                    | None ->
                                        let targetFront = List.map2 (fun a x -> coeff a (integer x)) tau key |> List.reduce add
                                        let capture = Blade.Unfold.mapExprPre redirect (address key rest)
                                        [StmtExpr (syn (ExprAssign (target,
                                            choose (bin OpEq indices.Head targetFront) capture target)))]
                                    | Some axis ->
                                        // The row where this front meets the column, clamped into the column:
                                        // the test after it is false when there is none. Every row of the
                                        // column is in the domain (fixedResult).
                                        let box = kept.Head
                                        let row, meets = fresh "row", integer key.Head
                                        let crossing = bin OpDiv (bin OpSub indices.Head meets) (scalar tau.Head)
                                        let cell = syn (ExprApp (var snapshot, [syn (ExprTyped (var row, axis))]))
                                        let capture = Blade.Unfold.mapExprPre redirect (address [var row; key.Head] rest)
                                        binds.Clear ()
                                        let clamped = maximum (scalar box.Lo) (minimum (scalar box.Hi) crossing)
                                        List.ofSeq binds @
                                        [bind row None clamped
                                         StmtExpr (syn (ExprAssign (cell,
                                            choose (bin OpEq (add (coeff tau.Head (var row)) meets) indices.Head) capture cell)))]
                                loop ivs.Head (bound true indices plan.Levels.Head.Lo)
                                    (add (bound false indices plan.Levels.Head.Hi) (scalar 1L)) (slotBindings @ middle @ finish)
                        Ok (RecWindowStmts (mutableLet ring (TyArray (elem,axes)) (fill axes) :: init :: (faceInit @ ringSweep)))
                    | None ->
                    let init =
                        TStmtLet { Name = buf; VarId = bufId; Type = annotTy; Identity = None
                                   IsMutable = true; IsLetMut = true; Ascribed = false
                                   Value = mkTypedSpan TExprZero annotTy span
                                   SubBindings = []; Destructure = DSPositional; PostChecks = []; ErasedType = None }
                    Ok (RecFullTyped { tv with Kind = TExprBlock (init :: stmts, fin); Type = annotTy })
            | _ -> Error (InternalErr "product induction expected a checked block"))
    | _ -> error "use an explicit Array annotation for product induction"

/// Only fuse the literal, returned inner recurrence. The outer prefix has
/// NO current row. A full-key use of that prefix may therefore cross into
/// the product only with a proved positive row lag and the current column.
/// Other outer reads keep the two independent history boundaries.
let tryNested (ie: InferEntries) env annot ty (outer: RecArrayDef) span =
    let named = function TyNamed (n,[]) -> Some n | _ -> None
    let strip = function StmtSpanned (s,_) -> s | s -> s
    match annot, ty, outer.SliceExpr.Kind with
    | TyArray (elem, [a;b]), ArrayElem ({ IndexTypes = [i;j] } as at),
      ExprBlock ([stmt], Some { Kind = ExprVar result })
        when outer.SeedArm.IsNone && outer.Guard.IsNone && outer.StepRest.IsEmpty &&
             recFrontEnabled () && i.IxKind = IxKPlain && j.IxKind = IxKPlain &&
             i.Rank = 1 && j.Rank = 1 && i.Symmetry = SymNone && j.Symmetry = SymNone ->
        match strip stmt with
        | StmtLet { Type = Some (TyArray (_, [axis])); Value = { Kind = ExprRecArray row } }
            when row.Name = result && row.StepRest.IsEmpty && row.Guard.IsNone &&
                 (named b).IsSome && named b = named axis ->
            let names = [outer.StepVar; outer.PrefixVar; row.StepVar; row.PrefixVar; row.Name; outer.Name]
            let fresh = $"__history_{env.Shared.Builder.FreshId()}"
            let read x y = mkExpr span (ExprApp (mkExpr span (ExprVar fresh), [x;y]))
            let mutable ok = List.distinct names = names && Set.isEmpty (Set.intersect (set names) (recBindersOf row.SliceExpr))
            let mutable sawInner, sawOuter = false, false
            let cell = row.SliceExpr |> Blade.Unfold.mapExprPre (fun e ->
                match e.Kind with
                | ExprApp ({ Kind = ExprVar p }, [({ Kind = ExprBinOp (_, OpSub, { Kind = ExprVar v }, { Kind = ExprLit (LitInt d) }) } as x);
                                                   ({ Kind = ExprVar col } as y)])
                    when p = outer.PrefixVar && v = outer.StepVar && d > 0L && col = row.StepVar ->
                    sawOuter <- true
                    Some (read x y)
                | ExprApp ({ Kind = ExprVar p }, [({ Kind = ExprBinOp (_, OpSub, { Kind = ExprVar v }, { Kind = ExprLit (LitInt d) }) } as y)])
                    when p = row.PrefixVar && v = row.StepVar && d > 0L ->
                    sawInner <- true
                    Some (read (mkExpr span (ExprVar outer.StepVar)) y)
                | ExprVar v when v = row.PrefixVar || v = outer.PrefixVar || v = row.Name || v = outer.Name ->
                    ok <- false
                    None
                | _ -> None)
            let cell =
                match row.SeedArm with
                | None -> cell
                | Some (_, ({ Kind = ExprLit _ } as seed)) ->
                    let zero = mkExpr span (ExprLit (LitInt 0L))
                    let atStart = mkExpr span (ExprBinOp (Elementwise, OpEq, mkExpr span (ExprVar row.StepVar), zero))
                    mkExpr span (ExprIf (atStart, seed, cell))
                | _ -> ok <- false; cell
            if not (ok && sawInner && sawOuter) then None else
            let product = { outer with PrefixVar = fresh; StepRest = [row.StepVar]; SliceExpr = cell }
            match lower None ie env (TyArray (elem, [TyProduct [a;b]])) ty at product span with
            | Ok (RecFullTyped value) -> Some value
            | _ -> None
        | _ -> None
    | _ -> None
