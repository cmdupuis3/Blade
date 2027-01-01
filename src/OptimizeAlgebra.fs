// Scoped algebra. Work only on checked maps. Never rewrite a loop domain.
module internal Blade.OptimizeAlgebra

open Blade
open Blade.IR
open Blade.Types
open Blade.AlgebraRing
open Blade.OptimizePlans
open Blade.OrbitWalk

type private Limits = { Visits: int; Terms: int; Pairs: int; Degree: int }
let private fast = { Visits = 128; Terms = 32; Pairs = 128; Degree = 16 }
let private thorough = { Visits = 4096; Terms = 256; Pairs = 10000; Degree = 64 }
let private explicitLimits = { Visits = 50000; Terms = 512; Pairs = 20000; Degree = 128 }

type private Proof =
    { Normal: Poly
      Simpler: IRExpr option
      Even: IRExpr option
      Bound: float option
      Visits: int
      Peak: int
      Pairs: int }

exception private Limit of string

let private zero = function
    | ETFloat64 -> IRLit (IRLitFloat 0.0)
    | ETFloat32 -> IRLit (IRLitFloat32 0.0f)
    | ETInt32 -> IRUnaryOp (IRCast (ETInt32, SrcLoc.Nowhere), IRLit (IRLitInt 0L))
    | _ -> IRLit (IRLitInt 0L)

let private scalarConstant = function
    | IRLit (IRLitInt i)
    | IRUnaryOp (IRCast (ETInt32, _), IRLit (IRLitInt i)) when i >= -2147483648L && i <= 2147483647L ->
        Some (Rat.ofInt i, float i)
    | IRLit (IRLitInt i) -> Some (Rat.ofInt i, float i)
    | IRLit (IRLitFloat f) -> Rat.ofFloat f |> Option.map (fun q -> q, f)
    | IRLit (IRLitFloat32 f) -> Rat.ofFloat (float f) |> Option.map (fun q -> q, float f)
    | _ -> None

// Integer-valued float inputs exclude subnormal intermediates. A generous
// safety margin covers rounding on every sum and product. An unknown range
// is useful for proof but cannot grant a floating-point rewrite.
let private bounded et x =
    let ceiling = if et = ETFloat32 then 1e35 else 1e300
    if System.Double.IsFinite x && abs x < ceiling && truncate x = x then Some (abs x) else None

let private combineBound et op a b =
    match a, b with
    | Some x, Some y -> bounded et (2.0 * (if op = IRMul then x * y else x + y))
    | _ -> None

// Rebuild only a cheaper subtree, a factored pair, or the surviving
// additive terms. Never print a polynomial and parse it back as source.
let private factor expr =
    let product = function
        | IRBinOp (IRElementwise, IRMul, a, b, _) -> [ a,b; b,a ]
        | _ -> []
    match expr with
    | IRBinOp (IRElementwise, ((IRAdd | IRSub) as op), l, r, loc) ->
        product l |> List.tryPick (fun (a,b) ->
            product r |> List.tryPick (fun (x,y) ->
                if a = x then Some (IRBinOp (IRElementwise, IRMul, a, IRBinOp (IRElementwise, op, b, y, loc), loc))
                else None))
    | _ -> None

/// Only scalar parameters and literal coefficients may disappear. An opaque
/// leaf ends this rewrite, even if another copy would algebraically cancel.
let private analyze (limits: Limits) et (atoms: Map<IRId, float option>) (expr: IRExpr) =
    let mutable visits = 0
    let mutable peak = 0
    let mutable pairs = 0
    let mutable opaque = false
    let mutable leaves : Map<Poly,IRExpr> = Map.empty
    // Remember a factored subtree when a later term cancels against a
    // sibling. The root must never become its own replacement.
    let mutable subtrees : Map<Poly,IRExpr> = Map.empty
    let atom id e =
        let p = Pn.atom (string id)
        leaves <- Map.add p e leaves
        p, Map.find id atoms
    let check (p: Poly) =
        peak <- max peak p.Count
        if peak > limits.Terms then raise (Limit "terms")
        if p |> Map.exists (fun m c -> m.Length > limits.Degree || c.Num.GetBitLength() + c.Den.GetBitLength() > 8192L) then
            raise (Limit "degree or coefficient bits")
    // WALKER: whitelist -- only ring nodes and the exact bound atoms below.
    let rec go e : Poly * float option * IRExpr option =
        StackGuard.check "algebra" Ast.noSpan
        visits <- visits + 1
        if visits > limits.Visits then raise (Limit "visits")
        let p, bound, even =
            match e with
            | IRBinOp (IRElementwise, ((IRAdd | IRSub | IRMul) as op), a, b, loc) ->
                let l, lb, le = go a
                let r, rb, re = go b
                let p =
                    match op with
                    | IRMul ->
                        pairs <- pairs + l.Count * r.Count
                        if pairs > limits.Pairs then raise (Limit "product pairs")
                        Pn.mul l r
                    | IRAdd -> Pn.add l r
                    | _ -> Pn.add l (Pn.neg r)
                let even =
                    match op, le, re with
                    | IRMul, _, _ -> None
                    | _, Some x, Some y -> Some (IRBinOp (IRElementwise, op, x, y, loc))
                    | _, Some x, None -> Some x
                    | IRSub, None, Some y -> Some (IRUnaryOp (IRNeg, y))
                    | _, None, y -> y
                p, combineBound et op lb rb, even
            | IRUnaryOp (IRNeg, v) ->
                let a, b, ev = go v
                Pn.neg a, b, Option.map (fun x -> IRUnaryOp (IRNeg, x)) ev
            | IRVar (id, _) when Map.containsKey id atoms ->
                let p, bound = atom id e
                p, bound, None
            | _ ->
                match scalarConstant e with
                | Some (c,v) ->
                    let p = Pn.constQ c
                    leaves <- Map.add p e leaves
                    p, bounded et v, Some e
                | None ->
                    opaque <- true
                    Pn.atom ("opaque" + string visits), None, None
        check p
        if not opaque && not (obj.ReferenceEquals(e,expr)) && not (Map.containsKey p subtrees) then
            subtrees <- Map.add p e subtrees
        // The only variable in an orbit proof is the representative cell.
        let allEven = p |> Map.forall (fun m _ -> m.Length % 2 = 0)
        let allOdd = p |> Map.forall (fun m _ -> m.Length % 2 = 1)
        p, bound, (if allEven then Some e elif allOdd then None else even)
    try
        let p, bound, ev = go expr
        let simpler =
            if opaque || visits < 2 then None
            elif p.IsEmpty then Some (zero et)
            else
                Map.tryFind p leaves
                |> Option.orElseWith (fun () -> Map.tryFind p subtrees)
                |> Option.orElseWith (fun () -> factor expr)
        let even =
            if opaque || not (p |> Map.exists (fun m _ -> m.Length % 2 = 1)) then None
            else
                // A mixed product cannot be projected by discarding either
                // factor. The caller checks ev against the full projection.
                let projected = Map.filter (fun (m: string list) _ -> m.Length % 2 = 0) p
                if projected.IsEmpty then Some (zero et)
                else ev
        Ok ({ Normal = p; Simpler = simpler; Even = even; Bound = bound
              Visits = visits; Peak = peak; Pairs = pairs }, opaque)
    with Limit what ->
        Error $"{what} limit at {visits} visits, {peak} terms, {pairs} product pairs"

let private plus (f: IRCallable) =
    match f.Params, f.Body with
    | [a;b], IRBinOp (IRElementwise, IRAdd, l, r, _) when not f.IsRepro ->
        let matches (p: IRParam) = function
            | IRVar (id, _) -> id = p.VarId
            | IRParam (_, i, _) -> i = p.Index
            | _ -> false
        (matches a l && matches b r) || (matches b l && matches a r)
    | _ -> false

let private issue span message =
    Blade.Failure.refuse (Diagnostics.Codes.backendLimit span ("algebra: " + message))

let private record subject span outcome evidence =
    Effects.Decisions.record
        { Effects.Rule = "algebra"; Version = 1; Span = span
          Subject = subject; Outcome = outcome; Evidence = evidence }

let private costs (proof: Proof) =
    $"visits={proof.Visits}, peak terms={proof.Peak}, product pairs={proof.Pairs}, remaining terms={proof.Normal.Count}"

let private kernelId = function IRVar (id, _) -> Some id | _ -> None

/// No shared callable is mutated. A private clone is installed only at the
/// accepted use. Rebind nested captures too (the inner index map captures i).
let private cloneMap (builder: IRBuilder) (created: ResizeArray<IRCallable>) resolve
                     (info: ApplyInfo) (kernel: IRCallable) =
    let ps, body, nested = IRMono.freshenCallableWith builder resolve kernel
    created.AddRange nested
    let id = builder.FreshId()
    created.Add { kernel with Id = id; Name = $"__lambda_{id}"; Params = ps; Body = body }
    let k = match info.Kernel with IRVar (_, ty) -> IRVar (id, ty) | other -> other
    let loop =
        match info.Loop with
        | IRObjectFor o -> IRObjectFor { o with Kernel = k }
        | l -> l
    IRApplyCombinator { info with Kernel = k; Loop = loop }

let private literalBound et values =
    let folder bound e =
        match bound, scalarConstant e with
        | Some b, Some (_, v) when System.BitConverter.DoubleToInt64Bits v <> System.Int64.MinValue ->
            bounded et v |> Option.map (max b)
        | _ -> None
    if List.length values > 4096 then None else List.fold folder (Some 0.0) values

/// Only read through proved-stable bindings. A literal difference map used
/// to construct a strict array gives a bound on *stored* representatives.
let private bounds (functions: IRCallable list) foreign (m: IRModule) resolve =
    // IsMutable means assignable, even for ordinary let. Prove stability
    // from actual writes through every alias instead.
    let stable = lazy (OptimizeTranspose.aliasWriteClosure functions foreign m)
    let stored = lazy (OptimizeStorage.storedArrayProof m)
    let bindings = lazy (m.Bindings |> List.map (fun b -> b.Id,b) |> Map.ofList)
    // WALKER: whitelist -- no range assumption about unknown inputs or calls.
    let rec bound fuel et e =
        if fuel = 0 then None else
        match e with
        | IRArrayLit (xs, _) -> literalBound et xs
        | IRVar (id, _) ->
            match Map.tryFind id bindings.Value with
            | Some b when Result.isOk (stored.Value b)
                          && Result.isOk (stable.Value (Set.singleton id)) ->
                bound (fuel-1) et b.Value
            | _ -> None
        | IRCompute v -> bound (fuel-1) et v
        | IRApplyCombinator a ->
            match a.Arrays, resolve a.Kernel with
            | [x;y], Some (k: IRCallable) ->
                match k.Params, k.Body with
                | [p;q], IRBinOp (IRElementwise, IRSub, IRVar (i,_), IRVar (j,_), _)
                    when p.VarId = i && q.VarId = j && k.RetType = IRTScalar et ->
                    combineBound et IRSub (bound (fuel-1) et x) (bound (fuel-1) et y)
                | _ -> None
            | _ -> None
        | _ -> None
    bound 6

let private isFloat = function ETFloat32 | ETFloat64 -> true | _ -> false
let private requestMode request enabled deep =
    match request with
    | Some _ -> "explicit", explicitLimits
    | None when not enabled -> "off", fast
    | None when deep -> "thorough", thorough
    | None -> "fast", fast

let private finish request span subject mode result =
    match result with
    | Error reason ->
        let explanation = $"{reason}. Mark smaller deferred producers independently."
        if Option.isSome request then issue span explanation
        record subject span (Effects.Declined reason) [mode; "partial"]
        None
    | Ok (proof,opaque) ->
        let evidence = [mode; "complete"; costs proof; if opaque then "opaque leaves retained"]
        Some (proof, evidence, opaque)

let private report span subject evidence why =
    record subject span (Effects.Declined why) evidence

let private scalarType (f: IRCallable) =
    match f.RetType with
    | IRTScalar ((ETFloat32 | ETFloat64 | ETInt32 | ETInt64) as et) -> Some et
    | _ -> None

let private productAdvice (a: ApplyInfo) (k: IRCallable) (proof: Proof) =
    // Both axes are kept. A factor occurrence is identified by its parameter,
    // including the two different positions of a self-product.
    match a.ArrayTypes, a.SDimsPerArray, k.Params with
    | [l;r], [1;1], [x;y] when not a.IsCoIteration && not a.HasReynolds
                                  && a.TriangularLevels |> List.forall not ->
        let plain (t: IRArrayType) =
            match t.IndexTypes with
            | [i] -> i.Symmetry = SymNone && i.Rank = 1 && i.IxKind = IxKPlain
            | _ -> false
        if plain l && plain r && not proof.Normal.IsEmpty then
            let deps =
                proof.Normal |> Map.toList |> List.map (fun (m,_) ->
                    match List.contains (string x.VarId) m, List.contains (string y.VarId) m with
                    | true,true -> "I*J" | true,false -> "I" | false,true -> "J" | _ -> "constant")
                |> List.distinct |> String.concat ", "
            [ $"Cartesian factors [{deps}]. Advice only: a full additive reduction may separate O(I*J) into O(I+J). Source axes retained." ]
        else []
    | _ -> []

let run (builder: IRBuilder) (functions: IRCallable list) foreign (m: IRModule) =
    let enabled = OptimizeGates.gateOn Knobs.algebra
    let deep = Knobs.word Knobs.algebra = Some "thorough"
    let repro = Toolchain.fpReproEnabled()
    let funcs = lazy (functions @ m.Functions |> List.map (fun f -> f.Id,f) |> Map.ofList)
    let byId id = Map.tryFind id funcs.Value
    let resolve e = kernelId e |> Option.bind byId
    let bound = bounds functions foreign m resolve
    let storage = lazy (OptimizeStorage.storedArrayProof m)
    let isStored id =
        m.Bindings |> List.exists (fun b -> b.Id = id && Result.isOk (storage.Value b))
    let created = ResizeArray<IRCallable>()
    // A range is evidence about this use. Do not reuse it for a different
    // instantiation of a named kernel or an invocation under other operands.
    let memo = System.Collections.Generic.Dictionary<IRId * ElemType * float option list, IRCallable * Result<Proof * bool,string>>()
    // A fused use of a marked producer can have a fresh kernel ID. Reuse
    // only after matching its body modulo a bijection of parameter IDs.
    // Captured and opaque expressions never cross a specialization here.
    let replay (old: IRCallable) (current: IRCallable) result =
        match result with
        | _ when old.Id = current.Id -> Some result
        | Ok (proof, false) when old.Params.Length = current.Params.Length && proof.Visits <= 512 ->
            let renaming =
                List.map2 (fun (x: IRParam) (y: IRParam) -> x.VarId,IRVar (y.VarId,y.Type)) old.Params current.Params
                |> Map.ofList
            let rename = substituteIRVars renaming
            if rename old.Body <> current.Body then None
            else
                let names =
                    List.map2 (fun (x: IRParam) (y: IRParam) -> string x.VarId,string y.VarId) old.Params current.Params
                    |> Map.ofList
                let normal =
                    proof.Normal |> Map.toList
                    |> List.map (fun (m,c) -> (m |> List.map (fun id -> names[id]) |> List.sort),c)
                    |> Map.ofList
                let rebound =
                    { proof with
                        Normal = normal
                        Simpler = Option.map rename proof.Simpler
                        Even = Option.map rename proof.Even }
                Some (Ok (rebound, false))
        | _ -> None
    let simplify subject strict (a: ApplyInfo) =
        let request = a.AlgebraRequest
        let span = request |> Option.map snd |> Option.defaultWith (fun () -> declSpanOf subject)
        let mode, limits = requestMode request enabled deep
        let decline why =
            if request.IsSome then issue span why
            None
        match resolve a.Kernel with
        | None -> decline "expected a resolved scalar kernel"
        | Some k when request.IsNone && (match k.Body with IRBinOp _ | IRUnaryOp (IRNeg, _) -> false | _ -> true) -> None
        | Some k ->
        match scalarType k with
        | None -> decline "unsupported root. Use a single Int32, Int64, Float32 or Float64 cell."
        | Some et ->
        let fp = isFloat et
        let region = request |> Option.map fst |> Option.defaultValue k.Id
        let key = region,k.Id
        let ranges =
            if fp && request.IsSome && k.Params.Length = a.Arrays.Length then List.map (bound et) a.Arrays
            else List.replicate k.Params.Length None
        let cacheKey = region, et, ranges
        let prior =
            match memo.TryGetValue cacheKey with
            | true, (old, proof) -> replay old k proof
            | _ -> None
        let reused, result =
            match prior with
            | Some proof -> true, proof
            | None ->
                let atoms = List.map2 (fun (p: IRParam) r -> p.VarId,r) k.Params ranges |> Map.ofList
                let proof = analyze limits et atoms k.Body
                memo[cacheKey] <- (k,proof)
                false, proof
        match finish request span subject mode result with
        | None -> None
        | Some (proof, evidence, opaque) ->
        let rank =
            match a.OutputType with
            | ArrayElem t -> t.IndexTypes |> List.sumBy _.Rank
            | _ -> List.sum a.SDimsPerArray
        let evidence =
            evidence @ [ $"rank={rank} source dimensions"; if reused then "reused region" ]
            @ (if opaque then [] else productAdvice a k proof)
        if request.IsSome then
            updatePlans (fun p -> { p with AlgebraRegions = Map.add key evidence p.AlgebraRegions })
        let keep why =
            if request.IsSome || proof.Simpler.IsSome || (not opaque && a.Arrays.Length = 2 && not a.IsCoIteration) then
                report span subject evidence why
            None
        match proof.Simpler with
        | None -> keep "no cheaper admitted scalar expression"
        // An integer ring identity is exact modulo the width: the same bits as
        // written, so a reproducible build has nothing to veto.
        | Some _ when fp && (strict || repro || k.IsRepro) -> keep "reproducible evaluation"
        | Some _ when a.HasReynolds || k.IsCudaKernel || k.IsMpiParallel -> keep "special execution policy"
        | Some _ when k.Params |> List.exists (fun p -> p.Type <> IRTScalar et) -> keep "different input widths or units"
        | Some _ when fp && request.IsNone -> keep "float cancellation requires explicit algebra"
        // Owner ruling 2026-12-25: do not rewrite what the back end rewrites
        // anyway. g++ and LLVM fold an integer ring identity inside one cell.
        // A request still rewrites it, for the interpreter.
        | Some _ when request.IsNone -> keep "an integer cell identity is left to the compiled lanes, which fold it; mark the map to rewrite it"
        | Some _ when fp && proof.Bound.IsNone -> keep "finite integral range not proven"
        | Some candidate when fp && (match candidate with IRVar _ -> false | _ -> true) ->
            keep "float factoring and constant replacement require a separate stability proof"
        | Some candidate ->
            match IRTotality.auditCallable resolve (fun _ -> None) (fun _ -> false) k [] with
            | Error why -> keep why
            | Ok () ->
                record subject span Effects.Applied (evidence @ ["scalar ring identity; same iteration"])
                Some (cloneMap builder created byId a { k with Body = candidate })

    // Reduce at the consumer only. The body recovered by recogniseWalk has
    // exactly one representative variable, even if the read occurs many times.
    let orbit subject strict (outer: ApplyInfo) fold seed =
        match resolve outer.Kernel with
        | Some ko ->
          match ko.Body with
          | IRReduceCompute (IRApplyCombinator inner, _, _) when enabled || inner.AlgebraRequest.IsSome ->
            match resolve inner.Kernel, recogniseWalk (fun f -> not repro && plus f) id resolve string (IRApplyCombinator outer) fold seed with
            | Some ki, Walk shape when shape.Strict && shape.Rank = 2 && shape.AccTy = shape.ElemTy ->
                let req = inner.AlgebraRequest
                let span = req |> Option.map snd |> Option.defaultWith (fun () -> declSpanOf subject)
                let mode, limits = requestMode req enabled deep
                let et = shape.ElemTy
                let fp = isFloat et
                let input =
                    if fp && req.IsSome then bound et (IRVar (shape.SourceId, shape.SourceType))
                    else None
                let atoms = Map.ofList [(readVarId,input)]
                let prove = analyze limits et atoms
                match finish req span subject mode (prove shape.Body) with
                | Some (proof, evidence, false) when proof.Even.IsSome ->
                    let ev = proof.Even.Value
                    let target = proof.Normal |> Map.filter (fun m _ -> m.Length % 2 = 0)
                    let verified =
                        match prove ev with
                        | Ok (p, false) -> p.Normal = target && (not fp || p.Bound.IsSome)
                        | _ -> false
                    let evidence = evidence @ [ $"complete {shape.Extent} x {shape.Extent} antisymmetric orbit; cancel odd terms; retain {target.Count} even terms" ]
                    let keep why = report span subject evidence why; None
                    let safeSum =
                        match proof.Bound, scalarConstant seed with
                        | Some b, Some (_,s) ->
                            let n = float shape.Extent
                            (bounded et (abs s + 4.0 * n * n * b)).IsSome && n <= 4096.0
                        | _ -> false
                    let admission =
                        OptimizeGates.admission {
                            // Integers: the projection is exact modulo the width, so reproducible builds take it too.
                            do! OptimizeGates.require (not fp || not (strict || repro || ko.IsRepro || ki.IsRepro)) "reproducible evaluation"
                            do! OptimizeGates.require (shape.Levels |> List.forall (fun l -> plus l.Fold)) "requires two licensed additive folds"
                            do! OptimizeGates.require (isZeroSeed et shape.Levels[1].Seed) "nonzero inner seed"
                            do! OptimizeGates.require (not (ki.IsCudaKernel || ko.IsCudaKernel || ki.IsMpiParallel || ko.IsMpiParallel)) "special execution policy"
                            do! OptimizeGates.require (isStored shape.SourceId) "the representative may force an unproved deferred producer"
                            do! OptimizeGates.require (not fp || req.IsSome) "float orbit projection requires explicit algebra on the inner map"
                            do! OptimizeGates.require (not fp || safeSum) "finite integral orbit range not proven"
                            return! OptimizeGates.require verified "no safe reconstruction of the even projection" }
                    match admission with
                    | Error why -> keep why
                    | Ok () ->
                        let mutable read = None
                        ki.Body |> visitTopDown (fun node ->
                            match node with
                            | IndexOfNamed (id,_,_,_) when id = shape.SourceId -> read <- Some node; false
                            | _ -> true)
                        match read with
                        | None -> keep "representative read unavailable"
                        | Some cell ->
                            let evenBody = substituteIRVars (Map.ofList [(readVarId,cell)]) ev
                            let replacement = { ki with Body = evenBody }
                            let resolver id = if id = ki.Id then Some replacement else byId id
                            let before = created.Count
                            let projected = cloneMap builder created resolver outer ko
                            if created.Count = before + 1 then
                                created.RemoveAt before
                                keep "consumer has no private inner closure"
                            else
                                record subject span Effects.Applied (evidence @ ["projection checked; seeds and repeated coordinates retained"])
                                Some (IRReduceCompute (projected, fold, seed))
                | _ -> None
            | _ -> None
          | _ -> None
        | _ -> None

    let rewrite subject strict e =
        let mutable changed = false
        let transform node =
            let result =
                match node with
                | IRReduceCompute (IRApplyCombinator info, k, seed) -> orbit subject strict info k seed
                | IRApplyCombinator a when a.AlgebraRequest.IsSome || (enabled && a.KernelOutputRank = 0) ->
                    simplify subject strict a
                | _ -> None
            match result with
            | None -> node
            | Some x -> changed <- true; x
        let relevant = function
            | IRApplyCombinator a -> enabled || a.AlgebraRequest.IsSome
            | IRReduceCompute _ -> true // the inner map may itself be marked
            | _ -> false
        if not enabled && existsIRExpr (function IRApplyCombinator a -> a.AlgebraRequest.IsNone | _ -> false) e then
            report (declSpanOf subject) subject ["automatic only"] "disabled by BLADE_ALGEBRA"
        if not (existsIRExpr relevant e) then e
        else
            let value = mapIRExpr transform e
            if changed then value else e
    let updated =
        m.Functions |> List.map (fun f ->
            let body = rewrite f.SourceName f.IsRepro f.Body
            if obj.ReferenceEquals(body, f.Body) then f else { f with Body = body })
    let bindings =
        m.Bindings |> List.map (fun b ->
            let v = rewrite b.Name false b.Value
            if obj.ReferenceEquals(v,b.Value) then b else { b with Value = v })
    let added = List.ofSeq created
    { m with Functions = updated @ added; Bindings = bindings }, added
