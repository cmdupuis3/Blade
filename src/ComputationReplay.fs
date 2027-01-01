// Project the old and new loops, independently of traversal selection.
// Theorems quantify over the common kernel, seed and stored cell function.
module Blade.ComputationReplay

open Blade.Types
open Blade.IR
open Blade.ProofObligations

let private axis (ix: IRIndexType) =
    match ix.Extent with
    | IRLit (IRLitInt size) when size >= 0L && ix.Rank = 1 && ix.IxKind = IxKPlain &&
                                  ix.Symmetry = SymNone && ix.Dependencies.IsEmpty ->
        Some { Key = ix.Id; Size = size }
    | _ -> None

let private domain (a: IRIndexType, b: IRIndexType) =
    match axis a, axis b with Some x, Some y -> Some (x, y) | _ -> None

let private direct = function
    | IRVar (id, ArrayElem a) when not a.IsVirtual ->
        match a.IndexTypes with
        | [ i; j ] -> domain (i, j) |> Option.map (fun d -> id, d, a)
        | _ -> None
    | _ -> None

let private flip (i, j) = j, i
let private transpose = function
    | IRTranspose (x, i, j) when min i j = 0 && max i j = 1 ->
        direct x |> Option.map (fun (id, d, at) -> x, id, d, at)
    | _ -> None

let private coordinate i j = function
    | IRIndex (IRVar (root, _), [ IRVar (a, _); IRVar (b, _) ], None) when i <> j ->
        if (a, b) = (i, j) then Some { Root = root; Swapped = false }
        elif (a, b) = (j, i) then Some { Root = root; Swapped = true }
        else None
    | _ -> None

/// Identify each original operand position even when a parameter occurs
/// several times. Only the scalar arithmetic fragment is inlined here.
let private pointReads (c: IRCallable) (lam: IRCallable) =
    match lam.Params with
    | [ pi; pj ] ->
        let found = System.Collections.Generic.Dictionary<IRId, Access>()
        let parameters = c.Params |> List.map _.VarId |> Set.ofList
        // WALKER: whitelist -- compare the two arithmetic kernels in lockstep.
        let rec compareBody left right =
            Blade.StackGuard.check "transpose replay" Blade.Ast.noSpan
            match left, right with
            | IRVar (id, _), rd when parameters.Contains id ->
                match coordinate pi.VarId pj.VarId rd with
                | Some a when found.TryAdd(id, a) || found[id] = a -> true
                | _ -> false
            | IRLit (IRLitFloat x), IRLit (IRLitFloat y) ->
                System.BitConverter.DoubleToInt64Bits x = System.BitConverter.DoubleToInt64Bits y
            | IRLit (IRLitInt x), IRLit (IRLitInt y) -> x = y
            | IRBinOp (m, op, a, b, _), IRBinOp (n, op', x, y, _) ->
                m = n && op = op' && compareBody a x && compareBody b y
            | _ -> false
        if compareBody c.Body lam.Body && found.Count = c.Params.Length then
            Some (c.Params |> List.map (fun p -> found[p.VarId]))
        else None
    | _ -> None

let private inlineFragment (c: IRCallable) =
    let mutable supported = true
    let mutable used = Set.empty
    iterIRExpr (function
        | IRVar (id, _) -> used <- Set.add id used
        | IRLit (IRLitFloat _ | IRLitInt _) | IRBinOp _ -> ()
        | _ -> supported <- false) c.Body
    supported && used = Set.ofList (c.Params |> List.map _.VarId)

let point (info: ApplyInfo) (c: IRCallable) (lam: IRCallable) candidate storage =
    let operand = function
        | IRTranspose _ as t -> transpose t |> Option.map (fun (_, id, d, a) -> d, a, { Root = id; Swapped = true })
        | x -> direct x |> Option.map (fun (id, d, a) -> d, a, { Root = id; Swapped = false })
    let inputs = List.choose operand info.Arrays
    match info.OutputType, info.Loop, candidate, pointReads c lam with
    | ArrayElem output, IRMethodFor before,
      IRApplyCombinator ({ Loop = IRMethodFor after; Arrays = [ IRRange ([ i; j ], None) ]
                           Kernel = IRVar (k, _) } as next), Some reads
        when inputs.Length = reads.Length && inputs.Length = info.Arrays.Length &&
             before.Arrays = info.Arrays && info.KernelInputRanks = List.replicate inputs.Length 0 &&
             not info.HasReynolds && info.KernelOutputRank = 0 && info.KernelTDims.IsEmpty ->
        match output.IndexTypes with
        | [ a; b ] when (domain (a, b)).IsSome ->
            // Range binders are fresh. Match their complete descriptors,
            // then express all accesses in the output's logical axis IDs.
            let dims = Option.get (domain (a, b))
            let align (d, (at: IRArrayType), access: Access) =
                let axes = if access.Swapped then List.rev at.IndexTypes else at.IndexTypes
                let oriented = if access.Swapped then flip d else d
                if (axes |> List.map _.Tag) <> [ a.Tag; b.Tag ] ||
                   (fst oriented).Size <> (fst dims).Size || (snd oriented).Size <> (snd dims).Size then None
                else Some ((if access.Swapped then flip dims else dims), access)
            let aligned = List.choose align inputs
            if aligned.Length <> inputs.Length then Unsupported "pointwise operand domains differ"
            elif { i with Id = a.Id } <> a || { j with Id = b.Id } <> b || i.Id = j.Id ||
                 k <> lam.Id || next.OutputType <> info.OutputType || c.RetType <> lam.RetType ||
                 next.Arrays <> after.Arrays || after.TotalSDims <> 2 || next.SDimsPerArray <> [ 2 ] ||
                 next.KernelOutputRank <> 0 || next.KernelInputRanks <> [ 0; 0 ] ||
                 next.HasReynolds || next.IsCoIteration || List.map snd aligned <> reads then
                Rejected "pointwise loop, kernel or operand positions changed"
            else
                Supported (Pointwise ({ Output = dims; Loops = dims; Inputs = aligned; Reads = reads }, storage))
        | _ -> Unsupported "pointwise output outside static rank two"
    | _, _, _, None when inlineFragment c -> Rejected "pointwise kernel or read changed during substitution"
    | _ -> Unsupported "pointwise kernel outside scalar arithmetic replay"

type Policy =
    { Stored: bool
      Writes: bool
      ForeignRead: bool
      Repro: bool
      Total: bool
      MapTotal: bool }

/// A source-level commutativity annotation is insufficient here. Require
/// the actual homogeneous two-argument builtin body at the use site.
let private builtin ty (c: IRCallable) =
    match c.Params, c.Body with
    | [ p; q ], IRBinOp (IRElementwise, op, IRVar (a, ta), IRVar (b, tb), _)
        when p.Type = ty && q.Type = ty && ta = ty && tb = ty && c.RetType = ty &&
             ((p.VarId, q.VarId) = (a, b) || (p.VarId, q.VarId) = (b, a)) -> Some op
    | _ -> None

let private fold (facts: Policy) mapped strict op ty walk =
    let operator =
        match op, ty with
        | Some IRAdd, IRTScalar ETInt64 -> AddI64
        | Some IRAdd, IRTScalar ETFloat64 -> AddF64
        | Some IRMul, IRTScalar ETFloat64 -> MulF64
        | _ -> Other
    if not facts.Stored || facts.Writes || facts.ForeignRead ||
       (not strict && (facts.Repro || not facts.Total || not facts.MapTotal)) then
        Rejected "fold storage, effects or reorder policy changed"
    elif not strict && (operator = Other || (mapped && operator = AddI64)) then
        Unsupported "no permutation theorem for this reducer"
    else
        let rule = if strict then Strict elif operator = AddI64 then WrapAdd else LicensedFloat
        Supported (FoldAbsorption
            { Walk = walk; Rule = rule; Op = operator; Stored = facts.Stored; Writes = facts.Writes
              ForeignRead = facts.ForeignRead; Repro = facts.Repro; Total = facts.Total
              Mapped = mapped; MapTotal = facts.MapTotal })

let private nest = function
    | IRLet (acc, seed,
        IRLet (_, IRForRange (i, IRLit (IRLitInt 0L), IRLit (IRLitInt ni),
            IRLet (_, IRForRange (j, IRLit (IRLitInt 0L), IRLit (IRLitInt nj),
                IRLet (_, IRAssign (IRVar (dst, ty), step), IRLit IRLitUnit)), IRLit IRLitUnit)),
            IRVar (result, rt))) when acc = dst && acc = result && ty = rt && i <> j ->
        Some (acc, ty, seed, i, j, (ni, nj), step)
    | _ -> None

let private reducer acc = function
    | IRBinOp (m, op, IRVar (a, ty), rd, _) when a = acc ->
        Some (Choice1Of2 (m, op, ty), rd)
    | IRApp (k, [ IRVar (a, ty); rd ], rt) when a = acc ->
        Some (Choice2Of2 (k, ty, rt), rd)
    | _ -> None

let foldNest facts strict resolve src tv body candidate =
    match transpose tv, nest body, nest candidate with
    | Some (x, root, (u, v), at), Some (a, ty, seed, i, j, bounds, step),
      Some (a', ty', seed', i', j', bounds', step') ->
        let loops = if strict then v, u else u, v
        match reducer a step, reducer a' step' with
        | Some (k, IndexOfNamed (temp, _, [ IRVar (p, t); IRVar (q, s) ], _)),
          Some (k', (IRIndex (baseExpr, [ IRVar (_, s'); IRVar (_, t') ], None) as rd)) ->
            match coordinate i' j' rd with
            | Some read when temp = src && (p, q) = (i, j) && k = k' && a = a' &&
                             ty = ty' && t = t' && s = s' && obj.ReferenceEquals(seed, seed') &&
                             obj.ReferenceEquals(x, baseExpr) && bounds = (v.Size, u.Size) &&
                             (i', j') = (if strict then i, j else j, i) &&
                             bounds' = ((fst loops).Size, (snd loops).Size) && read.Swapped = strict ->
                let op =
                    match k with
                    | Choice1Of2 (IRElementwise, op, t) when t = ty -> Some op
                    | Choice2Of2 (callee, t, rt) when t = ty && rt = ty -> resolve callee |> Option.bind (builtin ty)
                    | _ -> None
                if not strict && (at.ElemType <> ty || typeOf seed <> ty) then Unsupported "mixed fold types"
                else fold facts false strict op ty { BaseId = root; Base = u, v; Loops = loops; Read = read }
            | _ -> Rejected "fold bounds, binders, seed, reducer or coordinates changed"
        | _ -> Rejected "fold reducer structure changed"
    | None, _, _ | _, None, _ -> Unsupported "fold needs a stored variable and static rank-two bounds"
    | _ -> Rejected "fold replacement lost the accumulator nest"

let foldCompute facts resolve (mi: ApplyInfo) k seed candidate =
    match mi.Loop, mi.Arrays, candidate with
    | IRMethodFor old, [ tv ], IRReduceCompute (IRApplyCombinator next, k', seed') ->
        match transpose tv, next.Loop, next.Arrays, mi.OutputType, next.OutputType with
        | Some (x, root, dims, at), IRMethodFor after, [ baseExpr ], ArrayElem output, ArrayElem output' ->
            if not (obj.ReferenceEquals(x, baseExpr) && obj.ReferenceEquals(k, k') && obj.ReferenceEquals(seed, seed')) ||
               old.Arrays <> mi.Arrays || after.Arrays <> next.Arrays || after.ArrayTypes <> [ at ] ||
               next.ArrayTypes <> [ at ] || next.Kernel <> mi.Kernel || next.SDimsPerArray <> [ 2 ] ||
               after.TotalSDims <> 2 || output'.IndexTypes <> at.IndexTypes ||
               output.ElemType <> output'.ElemType || next.HasReynolds || next.IsCoIteration ||
               next.KernelInputRanks <> [ 0 ] || next.KernelOutputRank <> 0 then
                Rejected "fused fold map, seed, reducer or input changed"
            elif typeOf seed <> output.ElemType then Unsupported "mixed mapped fold types"
            else
                let op = resolve k |> Option.bind (builtin output.ElemType)
                fold facts true false op output.ElemType
                    { BaseId = root; Base = dims; Loops = dims; Read = { Root = root; Swapped = false } }
        | _ -> Unsupported "fused fold outside static rank two"
    | _ -> Rejected "fused fold structure changed"
