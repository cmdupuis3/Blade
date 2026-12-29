// Project whole pure arithmetic computations, including the optimized
// scalar bodies and the actual argument order of fused map lambdas.
// No emitted C++ is consulted to select the fragment or build the terms.
module internal Blade.KernelReplay

open System
open Blade.IR
open Blade.Types
open Blade.BackendProjection

let private limit = int64 Int32.MaxValue
let private layout = layoutUpTo limit
let private size l = List.fold (fun n d -> n * int64 d) 1L l.Dims
let private scalar k = { Kind = k; Dims = [] }

let private extent (ix: IRIndexType) =
    match ix.Extent with
    | IRLit (IRLitInt n) when IRStorage.isPlainDenseAxis ix && n > 0L && n <= limit -> Some (int n)
    | _ -> None

let private operator kind = function
    | IRAdd -> Some ".add"
    | IRSub -> Some ".sub"
    | IRMul -> Some ".mul"
    | IRDiv when kind = ETFloat32 || kind = ETFloat64 -> Some ".div"
    | _ -> None

let private wide cells =
    if cells >= 64L && Knobs.vectorWidthMode () = Knobs.WidthAuto then "true" else "false"

let private projectModule (m: IRModule) =
    let functions = m.Functions |> List.map (fun f -> f.Id, f) |> Map.ofList
    let mutable refs : Map<IRId, Layout> = Map.empty
    let mutable names = Set.empty
    let mutable count = 0L
    let mutable slots = 0
    let mutable nodes = 0
    let definitions = ResizeArray<string>()
    let statements = ResizeArray<string>()
    let atom kind init value =
        constant kind init value |> Option.map (fun token ->
            slots <- slots + 1
            $"⟨{slots},\"{token}\"⟩")
    let lookup id ty =
        refs.TryFind id |> Option.filter (fun l -> layout ty = Some l)

    // The vector-width hint is suppressed on a column-strided access.
    let mutable strided = false
    // WALKER: whitelist -- serialize only side-effect-free, first-order arithmetic.
    let rec expr (env: Map<IRId, ElemType * string>) axes dims depth value =
        Blade.StackGuard.check "kernel replay" Blade.Ast.noSpan
        nodes <- nodes + 1
        let child = expr env axes dims (depth + 1)
        let number t = atom t false value |> Option.map (fun a -> t, $"(.atom {a})")
        if depth > 48 || nodes > 384 then None
        else
            match value with
            | IRLit (IRLitInt _) -> number ETInt64
            | IRLit (IRLitFloat _) -> number ETFloat64
            | IRLit (IRLitFloat32 _) -> number ETFloat32
            | IRUnaryOp (IRCast (ETInt32, _), IRLit (IRLitInt _)) -> number ETInt32
            | IRVar (id, ty) ->
                match env.TryFind id with
                | Some p -> Some p
                | None ->
                    lookup id ty |> Option.bind (fun l ->
                        if l.Dims.IsEmpty then Some (l.Kind, $"(.scalar v{id})") else None)
            | IRIndex (IRVar (id, ty), indices, _) when env.IsEmpty ->
                lookup id ty |> Option.bind (fun l ->
                    index l.Dims indices |> Option.map (fun (i,j) -> l.Kind, $"(.fixed v{id} {i} {j})"))
            | IRIndex (IRVar (id, ty), indices, _) when not (List.isEmpty axes) ->
                let coords = indices |> List.choose (function IRVar (n, _) -> Some n | _ -> None)
                match lookup id ty with
                | Some src when coords.Length = indices.Length && coords = axes && src.Dims = dims ->
                    Some (src.Kind, $"(.indexed v{id} false)")
                | Some src when coords.Length = 2 && indices.Length = 2 && coords = List.rev axes &&
                                src.Dims = List.rev dims ->
                    strided <- true
                    Some (src.Kind, $"(.indexed v{id} true)")
                | _ -> None
            | IRUnaryOp (IRNeg, v) ->
                child v |> Option.map (fun (t, e) -> t, $"(.neg {e})")
            | IRUnaryOp (IRCast ((ETFloat32 | ETFloat64 | ETInt64 as dst), _), v) ->
                child v |> Option.bind (fun (src, e) ->
                    if dst = ETInt64 && src <> ETInt64 && src <> ETInt32 then None
                    else Some (dst, $"(.cast {kindName src} {e})"))
            | IRBinOp (IRElementwise, op, left, right, _) ->
                match child left, child right with
                | Some (t, a), Some (u, b) when t = u ->
                    operator t op |> Option.map (fun tag -> t, $"(.bin {tag} {a} {b})")
                | _ -> None
            | _ -> None

    let expression env axes dims kind value =
        strided <- false
        expr env axes dims 0 value |> Option.bind (fun (k, term) -> if k = kind then Some term else None)
    let body (f: IRCallable) grid args l =
        let ids = f.Params |> List.map _.VarId
        if ids.Length <> List.length args || List.distinct ids <> ids ||
           List.exists refs.ContainsKey ids || layout f.RetType <> Some (scalar l.Kind) ||
           f.IsCudaKernel || f.NativeBody.IsSome then None
        else expression (List.zip ids args |> Map.ofList) (if grid then ids else []) l.Dims l.Kind f.Body

    let projectApply (a: ApplyInfo) l =
        let rank = l.Dims.Length
        let matchesAxes axes = List.map extent axes = List.map Some l.Dims
        let input = function
            | IRVar (id, ty) ->
                lookup id ty |> Option.bind (fun src ->
                    if src.Dims = l.Dims then Some (id, src.Kind) else None)
            | _ -> None
        match a.Kernel with
        | IRVar (id, _) when functions.ContainsKey id && rank > 0 && layout a.OutputType = Some l &&
                             a.KernelOutputRank = 0 && a.KernelTDims.IsEmpty &&
                             a.KernelInputRanks = List.replicate functions[id].Params.Length 0 &&
                             a.SDimsPerArray = List.replicate a.Arrays.Length rank &&
                             not (List.contains true a.TriangularLevels || a.HasReynolds) &&
                             a.SpeedupFactor = 1L && a.ReynoldsSpeedup = 1L ->
            let f = functions[id]
            match a.Arrays with
            | [IRRange (axes, None)] when matchesAxes axes && f.Params.Length = rank ->
                let vars = f.Params |> List.map (fun p -> CodeGenState.sanitizeCppName p.Name)
                if vars |> List.exists (fun n -> not (simpleName n) || names.Contains n) ||
                   List.distinct vars <> vars then None
                else
                    let coords = if rank = 1 then [false] else [true; false]
                    let args = coords |> List.map (fun row -> ETInt64, if row then "(.coord true)" else "(.coord false)")
                    let r = if rank = 1 then "" else vars.Head
                    let c = List.last vars
                    body f true args l |> Option.map (fun e ->
                        let lanes = if strided then "false" else wide (int64 (List.last l.Dims))
                        false, lanes, $".grid \"{r}\" \"{c}\" {e}")
            | arrays when not arrays.IsEmpty &&
                          (if a.IsCoIteration then matchesAxes a.SharedIndexTypes else arrays.Length = 1) ->
                let xs = List.choose input arrays
                let paramsOk (p: IRParam) (_, k) = layout p.Type = Some (scalar k)
                if xs.Length <> arrays.Length || xs.Length <> f.Params.Length ||
                   not (List.forall2 paramsOk f.Params xs) then None
                else
                    let args = xs |> List.map (fun (n,k) -> k, $"(.point v{n})")
                    let sources = xs |> List.map (fun (n,_) -> $"v{n}") |> String.concat ","
                    body f false args l |> Option.map (fun e -> true, wide (size l), $".flat [{sources}] {e}")
            | _ -> None
        | _ -> None

    let operation (b: IRBinding) l =
        match b.Value with
        | IRArrayLit (data, _) when size l <= 128L ->
            cells l.Dims data |> Option.bind (fun values ->
                let atoms = List.choose (atom l.Kind true) values
                if atoms.Length <> values.Length then None
                else Some (false, "false", ".literal [" + String.concat "," atoms + "]"))
        | IRTranspose (IRVar (id, ty), i, j) when
              ((i = 0 && j = 1) || (i = 1 && j = 0)) && l.Dims.Length = 2 &&
              lookup id ty = Some { l with Dims = List.rev l.Dims } ->
            let direct = if l.Dims[1] >= 8 && OptimizeGates.directRowsEnabled () then "true" else "false"
            Some (false, "false", $".transpose v{id} {direct}")
        | IRCompute (IRApplyCombinator a) -> projectApply a l
        | value when l.Dims.IsEmpty ->
            expression Map.empty [] [] l.Kind value |> Option.map (fun e -> false, "false", $".scalar {e}")
        | _ -> None

    // The optimizer may delay a sibling sweep until its last allocation.
    // Treat this solely as a scheduling suggestion. Lean checks independence,
    // shape, readiness, the complete allocation sequence and every store.
    let mutable pending : Map<IRId, string * string> = Map.empty
    let schedule id flat lanes op =
        let step alloc jobs w =
            let text = String.concat "," jobs
            statements.Add $"⟨[{alloc}],[{text}],{w}⟩"
            true
        let dst = $"v{id}"
        let job = $"⟨{dst},{op}⟩"
        if not flat then step "" [job] lanes
        else
            match Optimize.SiblingMapTable.tryMember id with
            | None -> step dst [job] lanes
            | Some (g, j) when not g.Omp && List.tryItem j g.Members = Some id ->
                pending <- pending.Add (id, (job,lanes))
                if j + 1 < g.Members.Length then step dst [] "false"
                elif not (List.forall pending.ContainsKey g.Members) then false
                else
                    let jobs = g.Members |> List.map (fun n -> fst pending[n])
                    let width = snd pending[g.Members.Head]
                    for n in g.Members do pending <- pending.Remove n
                    step dst jobs width
            | _ -> false

    let projectBinding (b: IRBinding) =
        let name = CodeGenState.sanitizeCppName b.Name
        let generated = [name; name + "_extents"; name + "__init"]
        match layout b.Type with
        | Some l when size l <= limit && b.Id >= 0 && not (refs.ContainsKey b.Id) && simpleName name &&
                      not (List.exists names.Contains generated) && (name <> "cells" || l.Dims.IsEmpty) ->
            match operation b l with
            | Some (flat, lanes, op) when schedule b.Id flat lanes op ->
                definitions.Add (definition b name l)
                count <- count + size l
                refs <- refs.Add (b.Id, l)
                names <- Set.union names (Set.ofList generated)
                true
            | _ -> false
        | _ -> false
    if m.Bindings |> List.map _.Id |> List.pairwise |> List.exists (fun (a,b) -> a >= b) then
        Error "arithmetic bindings must be in definition order"
    elif List.forall projectBinding m.Bindings && pending.IsEmpty then
        Ok { Definitions = List.ofSeq definitions; Statements = List.ofSeq statements
             Cells = count; Fragment = Symbolic }
    else Error $"unsupported arithmetic operation, shape or schedule at statement {statements.Count + 1}"

let project (ir: IRProgram) =
    let indexType = function IRTDIndexType (_, ix) -> Option.isSome (extent ix) | _ -> false
    match ir.Modules with
    | _ when CodeGenState.splitTimingModeEnabled () || CodeGenState.mpiEmitModeEnabled () ||
             CodeGenState.cudaEmitModeEnabled () -> Error "requires the standard CPU C++ wrapper"
    | [m] when List.forall indexType m.Types && m.ProviderReads.IsEmpty && m.ProviderWrites.IsEmpty &&
               m.RandomInits.IsEmpty && m.CompoundInits.IsEmpty && m.SparseInits.IsEmpty &&
               m.DerivedFuncOrigins.IsEmpty && m.StaticTables.IsEmpty &&
               not m.Bindings.IsEmpty && m.Bindings.Length <= 24 -> projectModule m
    | _ -> Error "requires one closed dense module with 1 to 24 statements"
