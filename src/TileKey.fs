// THE TILE-CACHE TASK KEY (K10 finding F2, ledger G347): the exact text of one
// tiled task -- its kernel, every callable it reaches, the module constants it
// reads, its arity, co-iteration and output type -- from which
// CodeGenTiles.planTiles hashes the task part of every tile's key.
//
// The key used to be built from IRPrint.ppIRExpr, a printer for PEOPLE: it
// prints `<expr>` for whole families of nodes, floats with six decimals, a
// call by its callee's name only, a module binding by its name only. Two
// kernels differing in `x * 1.0000001` and `x * 1.0000002`, or in the value of
// a `scale` they read by name, shared a key, and a run with BLADE_TILE_CACHE
// loaded the values the other kernel had computed.
//
// THIS PRINTER IS EXACT OR IT REFUSES:
//   * one match per IR family (expressions, patterns, types, index types,
//     arrow slots, identities, literals, unary operators) listing EVERY case,
//     no wildcard: a case added to the IR fails the build until it is placed.
//     A case is printed in full (every child, every carried type, every flag)
//     or REFUSED by name -- the task is then not cached (the planner declines
//     it and says why);
//   * literals round-trip with their type (`f64:` "R", `f32:` "R", `i:`, ...);
//   * records are printed field by field, and `placedFields` lists every field
//     of them: a field added later is not in the list, which makes the task
//     unkeyable instead of silently leaving the field out of the key, and fails
//     the test that asks `unplacedFields` (gap G1018: a field added to IRParam
//     had switched the whole cache off, and only a slow test key saw it);
//   * callables are numbered `f0` (the kernel), `f1`, ... in first-reference
//     order, each printed once with its signature and body; binders (callable
//     parameters, lets, match-pattern variables) `v0`, `v1`, ... in
//     first-binding order; index-type ids `x0`, `x1`, ...: the key depends on
//     the task's structure only, never on what the process compiled before;
//     names and source locations are not in it;
//   * a module binding read by name is keyed by its VALUE only when it is a
//     `let static` (IRBinding.IsConst and not IsMutable: compile-time,
//     immutable everywhere -- the checker refuses an assignment to it) whose
//     value is a literal; any other read of a module binding by name refuses
//     (no shared "never assigned" proof for a plain `let` exists where the
//     planner runs, so a plain literal `let` is not keyed by value).
module Blade.TileKey

open System
open System.Collections.Generic
open Microsoft.FSharp.Reflection
open Blade.Types
open Blade.IR

/// A node or field the key cannot carry exactly: the task is not cached.
exception TileKeyRefused of string

/// Every record the key prints, with each of its fields: printed below, or left
/// out because it cannot change the values a tile holds (the names, the
/// positions, the licences and strategies the planner refuses in a kernel, and
/// the facts derived from the body).
let private placedFields : (Type * string list) list =
    [ typeof<IRIndexType>, [ "Id"; "Rank"; "Extent"; "Symmetry"; "Tag"; "Kind"; "IxKind"; "Dependencies" ]
      typeof<IRMatchCase>, [ "Pattern"; "Guard"; "Body" ]
      typeof<IRParam>, [ "Name"; "Type"; "Index"; "VarId"; "Stated" ]
      typeof<StatedLength>, [ "Path"; "Axis"; "Length" ]
      typeof<IRCallable>,
          [ "Id"; "Name"; "SourceName"; "Params"; "RetType"; "Body"; "IsStatic"; "IsCommutative"; "CommGroups"; "AntisymGroups"
            "FoldAssoc"; "Parallelism"; "IsOmpParallel"; "IsCudaKernel"; "CudaBlockSize"; "IsMpiParallel"; "IsArityPoly"
            "ArityParam"; "IsRepro"; "NativeBody"; "Captures"; "SignParities"; "Effects"; "HoistFrame" ] ]

/// The fields of the records above that nobody has placed, `Record.Field`: a
/// task is not keyed while there is one. Empty in a compiler whose tests pass.
let unplacedFields () : string list =
    placedFields |> List.collect (fun (t, placed) ->
        FSharpType.GetRecordFields(t, true) |> Array.toList
        |> List.map _.Name |> List.filter (fun n -> not (List.contains n placed))
        |> List.map (fun n -> $"{t.Name}.{n}"))

let private quote (s: string) = "\"" + s.Replace("\\", "\\\\").Replace("\"", "\\\"") + "\""

let private caseName (e: obj) (t: Type) =
    let (case, _) = FSharpValue.GetUnionFields(e, t, true)
    case.Name

/// The printing state of ONE task (no module-level state).
type private Printer(callables: IRId -> IRCallable option, bindingOf: IRId -> IRBinding option) =
    let sb = Text.StringBuilder()
    let binders = Dictionary<IRId, int>()
    let funcs = Dictionary<IRId, int>()
    let idxIds = Dictionary<IRId, int>()
    let pending = Queue<IRCallable>()
    member _.Out (s: string) = sb.Append(s) |> ignore
    member _.Text = sb.ToString()
    member _.Bind (id: IRId) : int =
        match binders.TryGetValue id with
        | true, n -> n
        | _ ->
            let n = binders.Count
            binders[id] <- n
            n
    member _.BoundNumber (id: IRId) : int option =
        match binders.TryGetValue id with
        | true, n -> Some n
        | _ -> None
    member _.IdxNumber (id: IRId) : int =
        match idxIds.TryGetValue id with
        | true, n -> n
        | _ ->
            let n = idxIds.Count
            idxIds[id] <- n
            n
    member _.FuncNumber (c: IRCallable) : int =
        match funcs.TryGetValue c.Id with
        | true, n -> n
        | _ ->
            let n = funcs.Count
            funcs[c.Id] <- n
            pending.Enqueue c
            n
    member _.NextPending () : IRCallable option = if pending.Count = 0 then None else Some (pending.Dequeue())
    member _.Resolve (id: IRId) = callables id
    member _.BindingOf (id: IRId) = bindingOf id

let private lit (p: Printer) (l: IRLit) =
    match l with
    | IRLitInt n -> p.Out ("i:" + n.ToString(Globalization.CultureInfo.InvariantCulture))
    | IRLitFloat f -> p.Out ("f64:" + f.ToString("R", Globalization.CultureInfo.InvariantCulture))
    | IRLitFloat32 f -> p.Out ("f32:" + f.ToString("R", Globalization.CultureInfo.InvariantCulture))
    | IRLitBool b -> p.Out (if b then "b:true" else "b:false")
    | IRLitString s -> p.Out ("s:" + quote s)
    | IRLitUnit -> p.Out "unit"

let private unaryOp (p: Printer) (op: IRUnaryOp) =
    match op with
    | IRNeg -> p.Out "neg"
    | IRNot -> p.Out "not"
    | IRConj -> p.Out "conj"
    | IRReal -> p.Out "real"
    | IRImag -> p.Out "imag"
    | IRArg -> p.Out "arg"
    | IRMath name -> p.Out ("math:" + quote name)
    // the cast's location is a panic's report position, not its meaning
    | IRCast (et, _) -> p.Out ("cast:" + Blade.StableKey.text et)
    | IRNanTest (site, _) -> p.Out ("nan-test:" + quote (nanSiteMessage site))
    | IRIsNan -> p.Out "isnan"

let rec private ty (p: Printer) (t: IRType) : unit =
    match t with
    | IRTScalar et -> p.Out ("S(" + Blade.StableKey.text et + ")")
    | IRTTuple ts -> p.Out "T("; ts |> List.iteri (fun i x -> (if i > 0 then p.Out ",") ; ty p x); p.Out ")"
    | IRTComputation inner -> p.Out "C("; ty p inner; p.Out ")"
    | IRTUnit -> p.Out "U"
    | IRTNat n -> p.Out ("N(" + (match n with Some k -> string k | None -> "?") + ")")
    | IRTIdxTagged (inner, tag) -> p.Out "X("; ty p inner; p.Out ";"; idxRef p tag; p.Out ")"
    | IRTNamed n -> p.Out ("Nm(" + quote n + ")")
    | IRTUnitAnnotated (inner, u) -> p.Out "Un("; ty p inner; p.Out (";" + Blade.StableKey.text u + ")")
    | IRTArrow (slots, res, ident) ->
        p.Out "A("
        slots |> List.iteri (fun i s -> (if i > 0 then p.Out ",") ; slot p s)
        p.Out "->"; ty p res; p.Out ";"
        (match ident with Some a -> identity p a | None -> p.Out "-")
        p.Out ")"
    | IRTLoop _ -> raise (TileKeyRefused "a loop-object type is not keyed")
    | IRTPoly _ -> raise (TileKeyRefused "an arity-polymorphic type is not keyed")
    | IRTDist _ -> raise (TileKeyRefused "a distribution type is not keyed")
    | IRTInfer _ -> raise (TileKeyRefused "an unresolved type variable is not keyed")
    | IRTGroupKeys _ -> raise (TileKeyRefused "a grouping type is not keyed")

and private idxRef (p: Printer) (r: IdxRef) : unit =
    match r with
    | IRefNamed n -> p.Out ("n:" + quote n)
    | IRefAnon (nid, ext) -> p.Out ("a:x" + string (p.IdxNumber nid) + ":"); expr p ext
    | IRefAny -> p.Out "any"

and private slot (p: Printer) (s: IRArrowSlot) : unit =
    match s with
    | SIdx ix -> p.Out "I"; indexType p ix
    | SIdxVirt ix -> p.Out "V"; indexType p ix
    | SVal t -> p.Out "v"; ty p t

and private indexType (p: Printer) (ix: IRIndexType) : unit =
    p.Out ("{x" + string (p.IdxNumber ix.Id) + ";r" + string ix.Rank + ";e")
    expr p ix.Extent
    p.Out (";" + Blade.StableKey.text ix.Symmetry + ";" + Blade.StableKey.text ix.Tag + ";" + Blade.StableKey.text ix.Kind
           + ";" + Blade.StableKey.text ix.IxKind + ";d[")
    ix.Dependencies |> List.iteri (fun i d -> p.Out ((if i > 0 then "," else "") + "x" + string (p.IdxNumber d)))
    p.Out "]}"

and private identity (p: Printer) (a: ArrayIdentity) : unit =
    match a with
    | AIDLiteral id -> p.Out ("lit:x" + string (p.IdxNumber id))
    | AIDVariable n -> p.Out ("var:" + quote n)
    | AIDParameter (n, i) -> p.Out ("par:" + quote n + ":" + string i)
    | AIDAlias (root, n) -> p.Out "alias("; identity p root; p.Out (":" + quote n + ")")
    | AIDRelated (anchor, self) -> p.Out "related("; identity p anchor; p.Out ";"; identity p self; p.Out ")"
    | AIDMirror (anchor, self) -> p.Out "mirror("; identity p anchor; p.Out ";"; identity p self; p.Out ")"
    | AIDMapped (root, perm, neg, conj) ->
        p.Out "mapped("; identity p root
        p.Out (":" + (perm |> List.map string |> String.concat ",") + (if neg then ":n" else ":") + (if conj then "c" else "") + ")")

and private pattern (p: Printer) (pat: IRPattern) : unit =
    match pat with
    | IRPatWild -> p.Out "_"
    | IRPatVar id -> p.Out ("v" + string (p.Bind id))
    | IRPatLit l -> lit p l
    | IRPatTuple ps -> p.Out "("; ps |> List.iteri (fun i x -> (if i > 0 then p.Out ",") ; pattern p x); p.Out ")"
    | IRPatCons (h, t) -> p.Out "cons("; pattern p h; p.Out ","; pattern p t; p.Out ")"
    | IRPatVariant (n, tag, inner, isEnum) ->
        p.Out ("variant(" + quote n + "," + string tag + "," + (if isEnum then "e" else "s") + ",")
        (match inner with Some x -> pattern p x | None -> p.Out "-")
        p.Out ")"
    | IRPatStruct (n, fields) ->
        p.Out ("struct(" + quote n)
        for (f, x) in fields do p.Out ("," + quote f + "="); pattern p x
        p.Out ")"

and private list (p: Printer) (es: IRExpr list) : unit =
    p.Out "["; es |> List.iteri (fun i x -> (if i > 0 then p.Out ",") ; expr p x); p.Out "]"

and private expr (p: Printer) (e: IRExpr) : unit =
    // TAILCALLS-OFF: grows with the depth of the kernel's IR; guarded by StackGuard (no span in IR: the driver reports the declaration).
    StackGuard.check "IR traversal" Blade.Ast.noSpan
    match e with
    | IRLit l -> lit p l
    | IRVar (id, t) ->
        (match p.BoundNumber id with
         | Some n -> p.Out ("v" + string n)
         | None ->
             match p.Resolve id with
             | Some c -> p.Out ("f" + string (p.FuncNumber c))
             | None ->
                 match p.BindingOf id with
                 | Some b when b.IsConst && not b.IsMutable ->
                     (match b.Value with
                      | IRLit _ | IRUnaryOp ((IRNeg | IRCast _), IRLit _) -> p.Out "const("; expr p b.Value; p.Out ")"
                      | _ -> raise (TileKeyRefused $"the kernel reads the `let static` binding `{b.Name}` by name and its value is not a literal"))
                 | Some b -> raise (TileKeyRefused $"the kernel reads the module binding `{b.Name}` by name (no proof that it is never assigned: its value is not in the key)")
                 | None -> raise (TileKeyRefused "the kernel reads a name that is neither bound in the task, a callable nor a module binding"))
        p.Out ":"; ty p t
    | IRParam (_, idx, t) -> p.Out ("param" + string idx + ":"); ty p t
    | IRBinOp (mode, op, l, r, _) ->
        p.Out ("bin(" + Blade.StableKey.text mode + "," + Blade.StableKey.text op + ",")
        expr p l; p.Out ","; expr p r; p.Out ")"
    | IRUnaryOp (op, x) -> p.Out "un("; unaryOp p op; p.Out ","; expr p x; p.Out ")"
    | IRAppAt (fn, args, rt, _) -> p.Out "app("; expr p fn; p.Out ","; list p args; p.Out ","; ty p rt; p.Out ")"
    | IRTuple es -> p.Out "tuple"; list p es
    | IRComplex (re, im) -> p.Out "complex("; expr p re; p.Out ","; expr p im; p.Out ")"
    | IRFma (a, b, c) -> p.Out "fma("; expr p a; p.Out ","; expr p b; p.Out ","; expr p c; p.Out ")"
    | IRRandAt (kind, args, weights) ->
        p.Out ("rand(" + quote kind + ","); list p args; p.Out ","
        (match weights with Some (w, n) -> p.Out "w("; expr p w; p.Out ("," + string n + ")") | None -> p.Out "-")
        p.Out ")"
    | IRTupleProj (x, i, flat) -> p.Out ("proj(" + string i + "," + (if flat then "flat" else "struct") + ","); expr p x; p.Out ")"
    | IRFieldAccess (o, f) -> p.Out ("field(" + quote f + ","); expr p o; p.Out ")"
    | IRStructLit (n, fields) ->
        p.Out ("structlit(" + quote n)
        for (f, x) in fields do p.Out ("," + quote f + "="); expr p x
        p.Out ")"
    | IRIf (c, t, f) -> p.Out "if("; expr p c; p.Out ","; expr p t; p.Out ","; expr p f; p.Out ")"
    | IRMatch (scrut, cases) ->
        p.Out "match("; expr p scrut
        for c in cases do
            p.Out "|"; pattern p c.Pattern; p.Out " when "
            (match c.Guard with Some g -> expr p g | None -> p.Out "-")
            p.Out " -> "; expr p c.Body
        p.Out ")"
    | IRLet (id, v, body) ->
        // the value first: a let's binder is not in scope in its own value
        p.Out "let("; expr p v
        p.Out (",v" + string (p.Bind id) + ","); expr p body; p.Out ")"
    | IRZero t -> p.Out "zero:"; ty p t
    | IRConstraintCheck (cond, code, msg, _) ->
        p.Out ("check(" + quote code + "," + quote msg + ","); expr p cond; p.Out ")"
    // Refused: array-producing, deferred, effectful, provider, pool, grouping,
    // linear-algebra and statement forms -- none is admitted into a pure scalar
    // tile kernel today; if one ever reaches here the task is not cached.
    | IRArrayLit _ | IRIndex _ | IRCurry _ | IRTupleCons _ | IRTupleDecons _
    | IRBeginPoolScope _ | IRReleasePools _ | IRMethodFor _ | IRObjectFor _ | IRApplyCombinator _
    | IRComposeApply _ | IRBind _ | IRParallel _ | IRFusion _ | IRChoice _ | IRFallback _ | IRArrayProduct _
    | IRComposeObj _ | IRComposeMeth _ | IRCompose _ | IRFunctorMap _ | IRPure _ | IRCompute _ | IRReynolds _
    | IRGuard _ | IRSequence _ | IRReplicate _ | IRMask _ | IRFiltered _ | IRIntersect _ | IRUnion _ | IRUnique _ | IRContains _
    | IRDisplayEmit _ | IRDisplayJson _ | IRDisplayNum _ | IRDisplayStr _ | IRGroupBy _ | IRGroupKeys _
    | IRGroupBucket _ | IRSegments _ | IRSegmentsGrid _ | IRUngroupGrid _ | IRUngroupRows _ | IRUngroup _
    | IRGroupSizes _ | IRSort _ | IRReduce _ | IRReduceCompute _ | IRProdSum _ | IRZip _ | IRAlign _ | IRStack _
    | IRTranspose _ | IRDecompact _ | IRGram _ | IRGramApply _ | IRMatmul _ | IREigh _ | IRSolve _ | IRLu _
    | IRLuSolve _ | IRArrayNegate _ | IRArrayConjugate _ | IRReverse _ | IRShift _ | IRDiag _ | IRJoin _ | IRSubset _
    | IRRange _ | IRVirtualReverse _ | IRHaloUnhash _ | IRArity _ | IRNth | IRUnseededSeed _ | IRNonEmptySeed _
    | IRUninit _ | IRRank _ | IRPolyIndex _ | IRPolyTail _ | IRExtent _ | IRRaggedLookup _ | IRCompoundMask _
    | IRCompoundProject _ | IRSparseKeys _ | IROrbitClass _ | IROpaqueExtent | IRAssignAt _ | IRForRange _
    | IRBreakIf _ | IRReplayRow _ ->
        raise (TileKeyRefused $"a `{caseName (Blade.Nullness.boxed e) typeof<IRExpr>}` node is not keyed")

let private callable (p: Printer) (n: int) (c: IRCallable) : unit =
    if not c.Captures.IsEmpty then raise (TileKeyRefused "a callable the task reaches captures values")
    p.Out ("\nf" + string n + "(")
    c.Params |> List.iteri (fun i prm ->
        p.Out ((if i > 0 then "," else "") + "v" + string (p.Bind prm.VarId) + "#" + string prm.Index + ":")
        ty p prm.Type
        // the lengths its written type states (a parameter without one prints as it always did)
        for s in prm.Stated do
            p.Out ("!" + (s.Path |> List.map string |> String.concat ".") + "/" + string s.Axis + "=" + string s.Length))
    p.Out ")"
    // `where repro` fixes the operations of the body: its bits may differ from the same body's without it
    if c.IsRepro then p.Out " repro"
    // a library kernel run from its native body agrees with its source to rounding only
    match c.NativeBody with
    | Some kernel when not c.IsRepro && Blade.CodeGenState.nativeBodiesEnabled () -> p.Out (" native " + kernel)
    | _ -> ()
    p.Out " -> "; ty p c.RetType; p.Out " = "; expr p c.Body

/// The exact text of a tiled task, or why it cannot be keyed exactly.
let taskText (callables: IRId -> IRCallable option) (bindingOf: IRId -> IRBinding option)
             (kernel: IRCallable) (arity: int) (coiter: bool) (outType: IRType) : Result<string, string> =
    match unplacedFields () with
    | (_ :: _) as fields -> Error $"""the key does not print {String.concat ", " fields}"""
    | [] ->
    let p = Printer(callables, bindingOf)
    try
        p.Out ("arity=" + string arity + ";coiter=" + (if coiter then "true" else "false") + ";out=")
        ty p outType
        ignore (p.FuncNumber kernel)
        let rec drain () =
            match p.NextPending () with
            | Some c ->
                callable p (p.FuncNumber c) c
                drain ()
            | None -> ()
        drain ()
        Ok p.Text
    with TileKeyRefused why -> Error why
