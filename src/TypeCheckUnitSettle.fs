// The unit conversions INSIDE a lambda, put in once its parameters are known (G769). A lambda's body is typed before
// the lambda meets its cells, so `x + h` over an unannotated `x` has no unit to convert and used to compute on raw
// numbers. This pass walks the zonked module, recomputes each lambda body's units bottom-up by the rules of
// `kernelBodyUnits`, and rebuilds the body: the right operand of `+`, `-` and a comparison is converted into the
// left one's scale, exactly as at scalar position (`convertScaleTo`), and an operand of another dimension is refused.
// The map's result type is already the one those rules give (buildApplyBodyUnits).
module Blade.TypeCheckUnitSettle

open Blade.Ast
open Blade.IR
open Blade.Types
open Blade.TypedAst
open Blade.Unify
open Blade.TypeEnv
open Blade.TypeCheckSupport
open Blade.TypeCheckInferUnits

type private Bound = Map<IRId, UnitSig option>

/// One pass over a module: its environment and the refusals found so far.
/// OpenParams holds the lambda parameters nothing ever decided (a let-bound lambda
/// spliced at its only use, a generic body's cells): zonk gave them a default
/// type, which says nothing about their unit (unitOpen).
/// Env also names what the blocks around the expression let-bind (passLet).
type private Settle = { Env: TypeEnv; Errors: ResizeArray<CompileError>; OpenParams: System.Collections.Generic.HashSet<IRId> }

let private refuse (s: Settle) (span: Span) (e: TypeError) : unit =
    s.Errors.Add { Error = e; Span = span; Context = []; Code = None }

let private elemUnits (s: Settle) (t: IRType) : UnitSig option =
    match s.Env.Shared.Subst.Resolve t with
    | ArrayElem at -> IR.getUnits at.ElemType
    | r -> IR.getUnits r

let private isNumber (s: Settle) (t: IRType) : bool =
    match IR.stripUnits (s.Env.Shared.Subst.Resolve t) with
    | IRTScalar et -> et <> ETBool && et <> ETString
    | _ -> false

/// `t`, whose computed unit is `have`, as a value in `want`'s scale. A refusal
/// is recorded and leaves the value as it is.
let private into (s: Settle) (context: string) (want: UnitSig) (have: UnitSig option) (t: TypedExpr) : TypedExpr =
    match have with
    | Some u when not (unitCompatible u want) ->
        refuse s t.Span (UnitMismatch (context, ppUnitSig want, ppUnitSig u))
        t
    | Some u when not (unitSameScale u want) ->
        let settled =
            if isNumber s t.Type then
                convertScaleTo s.Env context want
                    { t with Type = IRTUnitAnnotated (IR.stripUnits (s.Env.Shared.Subst.Resolve t.Type), u) }
            else requireSameScale context want u |> Result.map (fun () -> t)
        (match settled with
         | Ok converted -> { converted with Span = t.Span }
         | Error e -> refuse s t.Span e; t)
    | _ -> t

/// An operand that must be a PURE number, of the computed unit `have`: one that
/// carries a magnitude (a percentage) is converted to magnitude 1 (G773). The unit
/// left for the operation's own rule.
let private pureNumber (s: Settle) (context: string) (have: UnitSig option) (t: TypedExpr) : TypedExpr * UnitSig option =
    match have with
    | Some u when isScaledNumber u && isNumber s t.Type ->
        (match pureNumberOperand s.Env context have t with
         | Ok converted -> { converted with Span = t.Span }, None
         | Error e -> refuse s t.Span e; t, have)
    | _ -> t, have

/// The unit two values chosen between share, and the second one, `arm`. Two scales must already agree, as the branches
/// of an `if` must outside a lambda, unless one of `arms` has that of an unannotated parameter: the later value is
/// converted to the first then (decision G769).
let private joined (s: Settle) (bound: Bound) (span: Span) (context: string) (arms: TypedExpr list) (a: UnitSig option) (b: UnitSig option) (arm: TypedExpr) : UnitSig option * TypedExpr =
    match a, b with
    | Some ua, Some ub when unitCompatible ua ub && not (unitSameScale ua ub) && arms |> List.exists (scaleOfParam s.Env bound) ->
        a, into s context ua b arm
    | _ ->
    let units =
        match a, b with
        | Some ua, Some ub when not (unitCompatible ua ub) ->
            refuse s span (UnitMismatch (context, ppUnitSig ua, ppUnitSig ub))
            a
        | Some ua, Some ub ->
            (match requireSameScale context ua ub with
             | Ok () -> Some (unitJoin ua ub)
             | Error e -> refuse s span e; a)
        | Some u, None | None, Some u -> Some u
        | None, None -> None
    units, arm

let private operatorName (op: BinOp) : string =
    match op with
    | OpAdd -> "addition"
    | OpSub -> "subtraction"
    | OpMod -> "remainder"
    | OpMath2 name -> $"{name}()"
    | _ -> "comparison"

/// The unit of the cells of `arr`, whose walk gave `walked`: a computed array's
/// type may carry the unit of one operand only, and a kernel parameter that shares
/// its type variable with another may carry the other's (PinnedParamUnits, G945).
let private cellUnits (s: Settle) (arr: TypedExpr) (walked: UnitSig option) : UnitSig option =
    match arr.Kind with
    | TExprVar (_, id, _) when s.Env.Shared.PinnedParamUnits.ContainsKey id -> walked
    | _ -> walked |> Option.orElseWith (fun () -> elemUnits s arr.Type)

/// A lambda body's expression with its conversions, and its unit. None is "no
/// claim", as in kernelBodyUnits: nothing converts against it.
let rec private settle (s: Settle) (bound: Bound) (e: TypedExpr) : TypedExpr * UnitSig option =
    // TAILCALLS-OFF: grows with the depth of nested expressions; guarded by StackGuard.
    StackGuard.check "type checking" e.Span
    let whole = settle s bound
    let ruled (units: TypeResult<UnitSig option>) : UnitSig option =
        match units with
        | Ok u -> u
        | Error err -> refuse s e.Span err; None
    match e.Kind with
    // `(e : Float64<meter>)`, and a value checked into a written unit: that unit.
    | _ when e.IdentityBoundary && isNumber s e.Type ->
        let inner, units = whole (withoutAscription s.Env e)
        settleInto s "assignment" e.Type units inner
    // A factor inference inserted, over an operand whose own unit may now be another.
    | _ when (unitConversionOf e).IsSome ->
        let inner, dst = (unitConversionOf e).Value
        let inner', units = whole inner
        (match units with
         | _ when (units |> Option.forall _.Open) -> { e with Kind = (typedExprMapChildren (fun c -> if obj.ReferenceEquals (c, inner) then inner' else c) e).Kind }, Some dst
         | Some u when unitSameScale u dst -> { inner' with Type = e.Type }, Some dst
         | _ -> into s "assignment" dst units inner', Some dst)
    | TExprVar (_, id, _) ->
        e,
        (match Map.tryFind id bound with
         | Some u -> u
         | None ->
            match s.Env.Shared.PinnedParamUnits.TryGetValue id with
            | true, u -> u
            | _ -> elemUnits s e.Type)
    | TExprBinOp (mode, op, l, r) ->
        let l', lu = whole l
        let r', ru = whole r
        (match op, lu, ru with
         | (OpAdd | OpSub | OpMod | OpMinMax | OpMath2 "hypot" | OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe), Some a, Some b
                when unitCompatible a b && not (unitSameScale a b) ->
             let r' = into s (operatorName op) a ru r'
             let node = { e with Kind = TExprBinOp (mode, op, l', r') }
             (match op with
              | OpAdd | OpSub | OpMod | OpMinMax | OpMath2 "hypot" when isNumber s e.Type ->
                  { node with Type = IRTUnitAnnotated (IR.stripUnits (s.Env.Shared.Subst.Resolve e.Type), unitJoin a b) }, Some (unitJoin a b)
              | OpAdd | OpSub | OpMod | OpMinMax | OpMath2 "hypot" -> node, Some (unitJoin a b)
              | _ -> node, None)
         | _ ->
             // `^` and a two-operand transcendental read PURE NUMBERS: an exponent, a
             // base under a non-integer exponent, log_base's operands.
             let (l', lu), (r', ru) =
                 match op with
                 | OpCaret ->
                     (if (staticPowExponent r').IsSome then (l', lu) else pureNumber s "the base of ^" lu l'),
                     pureNumber s "the exponent of ^" ru r'
                 | OpMath2 name when not (Blade.GradCommon.readsOneMagnitude name) -> pureNumber s $"{name}()" lu l', pureNumber s $"{name}()" ru r'
                 | _ -> (l', lu), (r', ru)
             { e with Kind = TExprBinOp (mode, op, l', r') }, ruled (unitRulesForOpWith op lu ru (Some r)))
    | TExprUnaryOp (op, inner) ->
        let inner', u = whole inner
        let inner', u =
            match op with
            | OpMath name when name <> "sqrt" && name <> "abs" && name <> "sign" -> pureNumber s $"{name}()" u inner'
            | _ -> inner', u
        { e with Kind = TExprUnaryOp (op, inner') }, ruled (unitRulesForUnaryOp op u)
    | TExprFma (a, b, c) ->
        let a', ua = whole a
        let b', ub = whole b
        let c', uc = whole c
        (match fmaUnits ua ub uc with
         | Ok (Some u) -> { e with Kind = TExprFma (a', b', into s "fma(a, b, c)" u uc c') }, Some u
         | units -> { e with Kind = TExprFma (a', b', c') }, ruled units)
    | TExprComplexLit (re, im) ->
        let re', ru = whole re
        let im', iu = whole im
        (match ru with
         | Some u -> { e with Kind = TExprComplexLit (re', into s "the two parts of complex(re, im)" u iu im') }, Some u
         | None -> { e with Kind = TExprComplexLit (re', im') }, iu)
    | TExprIf (cond, a, b) ->
        let cond' = fst (whole cond)
        let a', ua = whole a
        let b', ub = whole b
        let units, b' = joined s bound b.Span "conditional branches" [ a; b ] ua ub b'
        { e with Kind = TExprIf (cond', a', b') }, units
    | TExprMatch (scrut, cases) ->
        let scrut' = fst (whole scrut)
        let bound = patternUnits s.Env bound scrut cases
        let cases', units =
            cases |> List.mapFold (fun sofar case ->
                let guard = case.Guard |> Option.map (settle s bound >> fst)
                let body, u = settle s bound case.Body
                let units, body = joined s bound case.Body.Span "the arms of this `match`" (cases |> List.map _.Body) sofar u body
                { case with Guard = guard; Body = body }, units) None
        { e with Kind = TExprMatch (scrut', cases') }, units
    | TExprLet (name, id, value, body) ->
        let value', vu = whole value
        let body', bu = settle { s with Env = passLet s.Env bound name id value } (Map.add id vu bound) body
        { e with Kind = TExprLet (name, id, value', body') }, bu
    | TExprBlock (stmts, final) ->
        let stmts', (after, inner) = settleStmts s bound stmts
        (match final with
         | Some f ->
             let f', u = settle after inner f
             { e with Kind = TExprBlock (stmts', Some f') }, u
         | None -> { e with Kind = TExprBlock (stmts', None) }, None)
    | TExprApp (f, args) ->
        let settledArgs = args |> List.map whole
        let argUnits () =
            List.map2 (fun (a: TypedExpr) (_, u) ->
                if (memberTypes s.Env a.Type).IsNone then UnitLeaf u
                else tupleUnits s.Env bound a |> Result.defaultValue None |> orWritten s.Env a.Type) args settledArgs
        let f', fu =
            match f.Kind with
            // (a lambda applied where it is written: its parameters have the units of these arguments, as in the unit walk,
            // which accepted two scales in its body for the conversion made here)
            | TExprLambda info when info.Params.Length = args.Length ->
                let given =
                    List.map2 (fun (p: TypedParam) (u: UnitTree) ->
                        if s.Env.Shared.UnwrittenUnitParams.Contains p.VarId then u else orWritten s.Env p.Type None) info.Params (argUnits ())
                let env, inner = enterParams s.Env bound info.Params given
                let body, units = settle { s with Env = env } inner info.Body
                { f with Kind = TExprLambda { info with Body = body } }, units
            | _ -> whole f
        let node = { e with Kind = TExprApp (f', List.map fst settledArgs) }
        (match s.Env.Shared.Subst.Resolve f.Type, f.Kind with
         // A read of an array's cells.
         | ArrayElem _, _ -> node, fu
         // A lambda applied where it is written: its body's unit is the call's.
         | _, TExprLambda _ -> { node with Type = withUnits s fu e.Type }, fu
         | FuncElem (_, ret), _ ->
             // The unit walk's claim, so that what it accepted for a conversion here is
             // converted: through a function that is passed one (`ap(dbl, x)`) too.
             node, ruled (callUnits s.Env bound f args (argUnits ())) |> Option.orElseWith (fun () -> elemUnits s ret)
         | _ -> node, None)
    | TExprIndex (arr, idxs, id) ->
        let arr', au = whole arr
        { e with Kind = TExprIndex (arr', idxs |> List.map (whole >> fst), id) },
        cellUnits s arr au
    | TExprReduce (arr, kernel, init) ->
        let arr', au = whole arr
        let kernel' = fst (whole kernel)
        { e with Kind = TExprReduce (arr', kernel', init |> Option.map (whole >> fst)) },
        cellUnits s arr au
    // A member of a tuple is what was put there, by the walk (its own visit reports what it refuses).
    | TExprTupleIndex _ ->
        typedExprMapChildren (whole >> fst) e, (match kernelBodyUnits s.Env bound e with Ok u -> u | Error _ -> None)
    | TExprField _ -> typedExprMapChildren (whole >> fst) e, projectionUnits s.Env e
    // A map inside a body: its kernel's parameters take the cells' units, which
    // the enclosing parameters decide.
    | TExprApply info ->
        let cells = info.Arrays |> List.map whole
        let cellUnits =
            match nestedKernelOperands s.Env info with
            | Some operands when operands.Length <> cells.Length -> operands |> List.map (whole >> snd)
            | _ -> List.map snd cells
        // (a cell that is a tuple has the units of its members)
        let cellTrees =
            match nestedKernelOperands s.Env info with
            | Some operands when operands.Length = cellUnits.Length ->
                List.map2 (fun a (u: UnitSig option) ->
                    match (if u.IsSome then Ok None else tupleUnits s.Env bound a) with
                    | Ok (Some (UnitNode _ as tree)) -> tree
                    | _ -> UnitLeaf u) operands cellUnits
            | _ -> List.map UnitLeaf cellUnits
        let kernel', units = settleKernel s bound cellTrees info.Kernel
        // (`exp <@> a` keeps its kernel in the loop too, over the same cells)
        let loop' =
            match info.Loop.Kind with
            | TExprObjectFor held -> { info.Loop with Kind = TExprObjectFor { held with Kernel = fst (settleKernel s bound cellTrees held.Kernel) } }
            | _ -> fst (whole info.Loop)
        { e with Kind = TExprApply { info with Loop = loop'; Kernel = kernel'; Arrays = List.map fst cells } }, units
    // The unit of a lambda is its result's.
    // A parameter nothing decided is open in its body, where only what does not
    // depend on it converts (`y * (w + h)`, w the kernel's).
    | TExprLambda info when info.Params |> List.exists (fun p -> s.OpenParams.Contains p.VarId) ->
        let inner = info.Params |> List.fold (fun (m: Bound) p -> if s.OpenParams.Contains p.VarId then Map.add p.VarId (Some unitOpen) m else m) bound
        { e with Kind = TExprLambda { info with Body = fst (settle s inner info.Body) } }, None
    | TExprLambda info ->
        let body, units = settle s bound info.Body
        { e with Kind = TExprLambda { info with Body = body } }, units
    | TExprCompute inner ->
        let inner', u = whole inner
        { e with Kind = TExprCompute inner' }, u
    | TExprArrayNegate _ | TExprArrayConjugate _ ->
        let mutable units = None
        let node = typedExprMapChildren (fun c -> let c', u = whole c in units <- u; c') e
        node, units
    // (any other form claims what the unit walk says of it)
    | _ -> typedExprMapChildren (whole >> fst) e, ruled (kernelBodyUnits s.Env bound e)

/// A value under a written type: converted into the written unit; a bare written
/// type drops the unit.
and private settleInto (s: Settle) (context: string) (written: IRType) (units: UnitSig option) (value: TypedExpr) : TypedExpr * UnitSig option =
    match elemUnits s written with
    | Some dst -> { into s context dst units value with Type = written }, Some dst
    | None -> { value with Type = written }, None

and private withUnits (s: Settle) (units: UnitSig option) (t: IRType) : IRType =
    match units with
    | Some u when isNumber s t && not u.Open -> IRTUnitAnnotated (IR.stripUnits (s.Env.Shared.Subst.Resolve t), u)
    | _ -> t

and private settleKernel (s: Settle) (bound: Bound) (cells: UnitTree list) (kernel: TypedExpr) : TypedExpr * UnitSig option =
    match kernel.Kind with
    | TExprLambda info when info.Params.Length = cells.Length ->
        let env, inner = enterParams s.Env bound info.Params cells
        let body, units = settle { s with Env = env } inner info.Body
        { kernel with Kind = TExprLambda { info with Body = body } }, units
    | TExprReynolds (inner, sign) ->
        let inner', units = settleKernel s bound cells inner
        { kernel with Kind = TExprReynolds (inner', sign) }, units
    | _ -> fst (settle s bound kernel), None

/// A block's statements, and what is known after them.
and private settleStmts (s: Settle) (bound: Bound) (stmts: TypedStmt list) : TypedStmt list * (Settle * Bound) =
    stmts |> List.mapFold (fun (s, bound) stmt ->
        let stmt', bound' = settleStmt s bound stmt
        stmt', ({ s with Env = nameStatement s.Env bound stmt }, bound')) (s, bound)

and private settleStmt (s: Settle) (bound: Bound) (stmt: TypedStmt) : TypedStmt * Bound =
    match stmt with
    | TStmtLet b ->
        let value, units = settle s bound b.Value
        let value, units =
            if b.Ascribed && isNumber s b.Type then settleInto s "assignment" b.Type units value else value, units
        // The names of `let (p, q) = ..`, each at its member's unit.
        let parts = destructuredUnits s.Env bound b |> Result.defaultValue []
        // (a lambda's own unit is its result's: no claim about the name)
        let units = if b.Value.Kind.IsTExprLambda then None else units
        TStmtLet { b with Value = value }, parts |> List.fold (fun m (id, u) -> Map.add id u m) (Map.add b.VarId units bound)
    | TStmtAssign (target, value) ->
        let target', tu = settle s bound target
        let value', vu = settle s bound value
        let value' = match tu with Some u -> into s "assignment" u vu value' | None -> value'
        TStmtAssign (target', value'), bound
    | TStmtExpr e -> TStmtExpr (fst (settle s bound e)), bound
    | TStmtForIn (name, id, lo, hi, body) ->
        let lo' = fst (settle s bound lo)
        let hi' = fst (settle s bound hi)
        TStmtForIn (name, id, lo', hi', settleStmts s bound body |> fst), bound

let rec private kernelParams (kernel: TypedExpr) : TypedParam list option =
    match kernel.Kind with
    | TExprLambda info -> Some info.Params
    | TExprReynolds (inner, _) -> kernelParams inner
    | _ -> None

/// Every OUTERMOST lambda of an expression, settled. Code outside a lambda was
/// converted as it was typed.
let rec private settleLambdas (s: Settle) (e: TypedExpr) : TypedExpr =
    // TAILCALLS-OFF: grows with the depth of nested expressions; guarded by StackGuard.
    StackGuard.check "type checking" e.Span
    match e.Kind with
    | TExprLambda _ -> fst (settle s Map.empty e)
    // A map's kernel, at the units of the cells THIS map hands it: one lambda may
    // be the kernel of several (a parameter's own type says it where it can).
    | TExprApply info ->
        let bound =
            match kernelParams info.Kernel with
            | Some parms when parms.Length = info.Arrays.Length ->
                List.zip parms info.Arrays |> List.fold (fun (m: Bound) (p, a) ->
                    match elemUnits s a.Type with
                    | Some u -> Map.add p.VarId (Some u) m
                    | None -> m) Map.empty
            | _ -> Map.empty
        let kernel = info.Kernel
        typedExprMapChildren (fun c -> if obj.ReferenceEquals (c, kernel) then fst (settle s bound c) else settleLambdas s c) e
    | _ -> typedExprMapChildren (settleLambdas s) e

/// The parameters of `e`'s lambdas that are still open in the UNZONKED tree.
let rec private collectOpenParams (s: Settle) (e: TypedExpr) : unit =
    // TAILCALLS-OFF: grows with the depth of nested expressions; guarded by StackGuard.
    StackGuard.check "type checking" e.Span
    (match e.Kind with
     | TExprLambda info ->
         for p in info.Params do
             match IR.stripUnits (s.Env.Shared.Subst.Resolve p.Type) with
             | IRTInfer _ -> s.OpenParams.Add p.VarId |> ignore
             | _ -> ()
     | _ -> ())
    typedExprChildren e |> List.iter (collectOpenParams s)

/// The unit a module's binding has to write (BL3041, decision G769): its value took the scale of an unannotated parameter
/// or that of the quantity the parameter met, and nothing on the way fixed which (TypeCheckInferUnits.scaleChoice). A
/// function is judged where it is called.
let private unwrittenResult (s: Settle) (b: TypedBinding) : unit =
    let writes = b.Ascribed && fixesScale s.Env Map.empty Map.empty [] (spelledTypeOf s.Env b.VarId b.Type) b.Value
    // (a function's name: what it is made of may hold an open value)
    if not writes then
        match scaleChoice s.Env Map.empty Map.empty [] b.Value with
        | Some choice ->
            let shown = if b.Name.StartsWith "_" then "this value" else $"'{b.Name}'"
            let at = if b.Value.Span.StartLine > 0 then b.Value.Span else choice.At
            refuse s at (ResultUnitUnwritten (ppUnitSig choice.Param, ppUnitSig choice.Other, shown))
        | _ -> ()
    // (what a written type holds is read for its inner refusals alone)
    else scaleChoice s.Env Map.empty Map.empty [] b.Value |> ignore

/// The module with every lambda body's unit conversions in place, and the
/// refusals. `unzonked` is the same module before zonk. A program that names no
/// unit is returned as it is.
let settleModuleUnits (env: TypeEnv) (unzonked: TypedModule) (modul: TypedModule) : TypedModule * CompileError list =
    if Map.isEmpty env.Units then modul, []
    else
        let s = { Env = env; Errors = ResizeArray (); OpenParams = System.Collections.Generic.HashSet<IRId> () }
        for decl in unzonked.Decls do
            match decl with
            | TDeclLet b | TDeclStatic b -> collectOpenParams s b.Value
            | TDeclFunction f -> collectOpenParams s f.Body
            | TDeclImpl impl -> for f in impl.Methods do collectOpenParams s f.Body
            | TDeclType _ | TDeclInterface _ | TDeclUnit _ | TDeclImport _ -> ()
        let go = settleLambdas s
        let binding (b: TypedBinding) =
            { b with Value = go b.Value; PostChecks = b.PostChecks |> List.map (fun (id, c) -> (id, go c)) }
        let func (f: TypedFunctionDecl) = { f with Body = go f.Body }
        // (the calls at another scale are those of their unit instances by now)
        env.Shared.UnitCallsSettled <- true
        let decls =
            modul.Decls |> List.map (fun decl ->
                match decl with
                | TDeclLet b -> TDeclLet (binding b)
                | TDeclStatic b -> TDeclStatic (binding b)
                | TDeclFunction f -> TDeclFunction (func f)
                | TDeclImpl impl -> TDeclImpl { impl with Methods = impl.Methods |> List.map func }
                | TDeclType _ | TDeclInterface _ | TDeclUnit _ | TDeclImport _ -> decl)
        if s.Errors.Count = 0 then
            let meetings = ResizeArray<struct (Span * UnitSig * UnitSig * string option)>()
            env.Shared.BareMeetings <- Some meetings
            try
                for decl in decls do
                    match decl with
                    | TDeclLet b | TDeclStatic b -> unwrittenResult s b
                    // (at the units its parameters write; a parameter that writes none is each call's)
                    | TDeclFunction f when f.Params |> List.forall (fun p -> not (env.Shared.UnwrittenUnitParams.Contains p.VarId)) ->
                        scaleChoice env Map.empty Map.empty [ f.FuncId ] f.Body |> ignore
                    | TDeclImpl impl ->
                        for f in impl.Methods do
                            if f.Params |> List.forall (fun p -> not (env.Shared.UnwrittenUnitParams.Contains p.VarId)) then
                                scaleChoice env Map.empty Map.empty [ f.FuncId ] f.Body |> ignore
                    | _ -> ()
            finally
                env.Shared.BareMeetings <- None
                env.Shared.JudgedScales.Clear ()
            for struct (at, param, other, place) in meetings do
                refuse s at (match place with
                             | Some place -> UnitlessPlace (ppUnitSig param, ppUnitSig other, place)
                             | None -> BareNumberUnscaled (ppUnitSig param, ppUnitSig other))
        env.Shared.UnitCallsSettled <- false
        { modul with Decls = decls }, s.Errors |> Seq.distinctBy (fun e -> (e.Span, e.Error)) |> List.ofSeq
