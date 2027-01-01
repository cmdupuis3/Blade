// Choices (`if`, `match`) in differentiated code.
//
// The sweeps work on statements. A choice inside an expression has no place for the statements its
// derivative needs, and a rule that keeps it there (`cotangent * (if c then 1 else 0)`) evaluates the
// partials of the arm that was not taken. So the pass below lifts every choice out of the expression it
// stands in, to a statement of its own:
//
//     2.0 * (if x > 0.0 then { let a = x * x; a + 1.0 } else x)
//   becomes
//     let __if1 = x > 0.0
//     let __br2 = if __if1 then { let a = x * x; a + 1.0 } else x
//     2.0 * __br2
//
// and the reverse sweep answers with the statement `if __if1 then { .. } else { .. }` that runs the
// adjoint of the arm taken and no other (GradSweeps.adjointOfStmt).
module Blade.GradBranches

open Blade.Ast
open Blade.GradCommon
open Blade.GradExpand

/// Every name written by an assignment in `ss`, arms and loops included.
let rec internal writtenIn (ss: Stmt list) : Set<string> =
    let rec root (target: Expr) =
        match target.Kind with
        | ExprKind.ExprVar n -> Set.singleton n
        | ExprKind.ExprApp (x, _) | ExprKind.ExprField (x, _) | ExprKind.ExprTupleIndex (x, _) | ExprKind.ExprTyped (x, _) -> root x
        | _ -> Set.empty
    ss |> List.fold (fun acc s ->
        let own =
            match unwrapStmt s with
            | StmtAssign (l, _, _) | StmtExpr { Kind = ExprKind.ExprAssign (l, _) } -> root l
            | _ -> Set.empty
        nestedStmts s |> List.fold (fun acc body -> Set.union acc (writtenIn body)) (Set.union acc own)) Set.empty

/// Does a block or a `let` stand somewhere in this value of literals?
let rec private holdsBlock (e: Expr) : bool =
    match e.Kind with
    | ExprKind.ExprBlock _ | ExprKind.ExprLet _ -> true
    | ExprKind.ExprIf (_, t, f) -> holdsBlock t || holdsBlock f
    | ExprKind.ExprMatch (_, cases) -> cases |> List.exists (fun c -> holdsBlock c.Body)
    | ExprKind.ExprBinOp (_, _, l, r) -> holdsBlock l || holdsBlock r
    | ExprKind.ExprUnaryOp (_, x) | ExprKind.ExprTyped (x, _) -> holdsBlock x
    | ExprKind.ExprApp (_, args) -> List.exists holdsBlock args
    | _ -> false

/// `let (a, b) = (x, y)`: a name for each component. All are evaluated before any
/// name is bound, so `let (a, b) = (b, a)` swaps.
let rec internal tupleLets (ctx: Ctx) (s: Stmt) : Stmt list =
    match s with
    | StmtSpanned (inner, sp) -> tupleLets ctx inner |> List.map (fun s -> StmtSpanned (s, sp))
    | StmtLet ({ Pattern = { Kind = PatternKind.PatTuple ps }; Value = { Kind = ExprKind.ExprTuple es }; Type = None } as b)
            when ps.Length = es.Length && ps |> List.forall (fun p -> p.Kind.IsPatVar || p.Kind.IsPatWildcard) ->
        let parts = es |> List.map (fun e -> (fresh ctx "__tp", e))
        (parts |> List.map (fun (n, e) -> StmtLet { Mutability = BindLet; Pattern = synPat (PatVar n); Type = None; Value = e }))
        @ (List.zip ps parts |> List.choose (fun (p, (n, e)) ->
            if p.Kind.IsPatVar then Some (StmtLet { b with Pattern = p; Value = inheritSpan e (ExprVar n) }) else None))
    | _ -> [ s ]

/// Lift the choices and nested blocks of a body to statements.
///
/// `taken` holds every name bound in the function so far. A name bound inside an arm or a block gets one of
/// its own when it is there already, because the sweeps keep their tables by name. `assigned` are the names
/// the body writes: a condition or a matched value that is one of them is copied, any other is named as it is.
/// `declared`: `ss` are the function's own statements, whose names are in `taken` and stay.
///
/// Only positions that are always evaluated are entered. A lambda, the right side of `&&`, the body of a
/// `guard` and a sort key keep what is in them.
let internal liftChoices (fname: string) (ctx: Ctx) (taken: System.Collections.Generic.HashSet<string>) (assigned: Set<string>)
                         (declared: bool) (ss: Stmt list) (fin: Expr option) : Result<Stmt list * Expr option, string> =
    let isCtor (n: string) = ctx.Ctors.Contains n || n.Contains "."
    let mutable refusal : string option = None
    let refuse (m: string) = if refusal.IsNone then refusal <- Some m
    let rename (ren: Map<string, string>) (e: Expr) : Expr =
        if ren.IsEmpty then e
        else
            match renameExpr ren e with
            | Ok e' -> e'
            | Error m -> refuse m; e
    let own (n: string) : string =
        if taken.Add n then n
        else
            let n' = fresh ctx $"{n}__rb"
            taken.Add n' |> ignore
            n'
    let named (prefix: string) (e: Expr) : Stmt list * Expr =
        let n = fresh ctx prefix
        taken.Add n |> ignore
        ([ StmtLet { Mutability = BindLet; Pattern = synPat (PatVar n); Type = None; Value = e } ], inheritSpan e (ExprVar n))
    /// A value read again later under a name: a name nothing writes is its own.
    let settled (prefix: string) (e: Expr) : Stmt list * Expr =
        match e.Kind with
        | ExprKind.ExprVar n when not (assigned.Contains n) -> ([], e)
        | _ -> named prefix e
    let flag (e: Expr) =
        match e.Kind with
        | ExprKind.ExprLit _ -> ([], e)
        | _ -> settled "__if" e
    let rec value (e: Expr) : Stmt list * Expr =
        let re k = inheritSpan e k
        let many mk es = (let (p, es') = operands es in (p, re (mk es')))
        let one mk x = (let (p, x') = value x in (p, re (mk x')))
        match e.Kind with
        | _ when literalDecides e && not (holdsBlock e) -> ([], e)
        | ExprKind.ExprBlock (_, Some _) | ExprKind.ExprLet _ ->
            (match block Map.empty e with
             | (ss, Some x) -> (ss, x)
             | (ss, None) -> (ss, e))
        | _ when (match e with ChoiceValue _ -> true | _ -> false) ->
            let (p, c) = choice e
            let (q, n) = named "__br" c
            (p @ q, n)
        | ExprKind.ExprBinOp (m, ((OpAnd | OpOr) as op), l, r) -> one (fun l' -> ExprBinOp (m, op, l', r)) l
        | ExprKind.ExprBinOp (m, ((LiftedOp | OpApply) as op), l, r) -> many (function [ l'; r' ] -> ExprBinOp (m, op, l', r') | _ -> e.Kind) [ l; r ]
        | ExprKind.ExprUnaryOp (op, x) -> one (fun x' -> ExprUnaryOp (op, x')) x
        | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar _ } as f, args) -> many (fun args' -> ExprApp (f, args')) args
        | ExprKind.ExprTyped (x, t) -> one (fun x' -> ExprTyped (x', t)) x
        | ExprKind.ExprCompute x -> one ExprCompute x
        | ExprKind.ExprPure x -> one ExprPure x
        | ExprKind.ExprExtents x -> one ExprExtents x
        | ExprKind.ExprArrayLit es -> many ExprArrayLit es
        | ExprKind.ExprTuple es -> many ExprTuple es
        | ExprKind.ExprMethodFor es -> many ExprMethodFor es
        | ExprKind.ExprZip es -> many ExprZip es
        | ExprKind.ExprStack es -> many ExprStack es
        | ExprKind.ExprSequence es -> many ExprSequence es
        | ExprKind.ExprJoin (es, d) -> many (fun es' -> ExprJoin (es', d)) es
        | ExprKind.ExprSubset (x, d, r) -> one (fun x' -> ExprSubset (x', d, r)) x
        | ExprKind.ExprTranspose (x, a, b) -> one (fun x' -> ExprTranspose (x', a, b)) x
        | ExprKind.ExprSort (x, k) -> one (fun x' -> ExprSort (x', k)) x
        | ExprKind.ExprGram (a, b) -> many (function [ a'; b' ] -> ExprGram (a', b') | _ -> e.Kind) [ a; b ]
        | ExprKind.ExprGramApply (a, b, x) -> many (function [ a'; b'; x' ] -> ExprGramApply (a', b', x') | _ -> e.Kind) [ a; b; x ]
        | ExprKind.ExprReduce (src, k, Some init, axes) ->
            many (function [ src'; init' ] -> ExprReduce (src', k, Some init', axes) | _ -> e.Kind) [ src; init ]
        | ExprKind.ExprReduce (src, k, None, axes) -> one (fun src' -> ExprReduce (src', k, None, axes)) src
        | _ -> ([], e)
    /// Operands in written order. One evaluated before a lifted statement that writes what it reads is
    /// bound ahead of that statement (gap G861).
    and operands (es: Expr list) : Stmt list * Expr list =
        List.foldBack (fun (own: Stmt list, x: Expr) (later: Stmt list, xs) ->
            let (pin, x') =
                if later.IsEmpty then ([], x)
                else
                    let (whole, any) = writtenByHoisted ctx [ NLet ("", false, syn (ExprBlock (later, None))) ]
                    let direct = writtenIn later
                    if readsWritten (Set.union whole direct, Set.union any direct) x then named "__hv" x else ([], x)
            (own @ pin @ later, x' :: xs)) (es |> List.map value) ([], [])
    /// The initializer of a `let`: a choice there needs no name of its own.
    and whole (e: Expr) : Stmt list * Expr =
        match e with
        | ChoiceValue _ -> choice e
        | { Kind = ExprKind.ExprBlock (_, Some _) | ExprKind.ExprLet _ } ->
            (match block Map.empty e with
             | (ss, Some x) -> (ss, x)
             | (ss, None) -> (ss, e))
        | _ -> value e
    /// What a choice tests, bound ahead of it, and the choice over its lifted arms.
    and choice (e: Expr) : Stmt list * Expr =
        match e with
        | ChoiceValue c ->
            let arm (ren: Map<string, string>) (body: Expr) =
                let (ss, fin) = block ren body
                armOfParts body (ss, Option.map c.Wrap fin)
            tested e c arm
        | _ -> value e
    and tested (at: Expr) (c: SurfaceChoice) (arm: Map<string, string> -> Expr -> Expr) : Stmt list * Expr =
        if not c.Matches then
            let (p, t) = value c.Tested
            let (q, t') = flag t
            (p @ q, choiceExpr at t' false (c.Cases |> List.map (fun k -> { k with Body = arm Map.empty k.Body })))
        else
            let isTuple, parts = match c.Tested.Kind with ExprKind.ExprTuple es -> true, es | _ -> false, [ c.Tested ]
            let (p, parts) = operands parts
            let bound = parts |> List.map (settled "__ms")
            let names = bound |> List.map snd
            let cases =
                c.Cases |> List.map (fun k ->
                    let mutable ren : Map<string, string> = Map.empty
                    /// A pattern over data taken apart: its names stay bound by it.
                    let rec inside (p: Pattern) : Pattern =
                        match p.Kind with
                        | PatternKind.PatWildcard | PatternKind.PatLit _ -> p
                        | PatternKind.PatVar n when isCtor n -> inheritPatSpan p (PatVariant (n, None))
                        | PatternKind.PatVar n ->
                            let n' = own n
                            if n' <> n then ren <- Map.add n n' ren
                            inheritPatSpan p (PatVar n')
                        | PatternKind.PatTuple ps -> inheritPatSpan p (PatTuple (List.map inside ps))
                        | PatternKind.PatCons (a, b) -> inheritPatSpan p (PatCons (inside a, inside b))
                        | PatternKind.PatStruct (n, fields) -> inheritPatSpan p (PatStruct (n, fields |> List.map (fun (f, q) -> (f, inside q))))
                        | PatternKind.PatVariant (n, sub) -> inheritPatSpan p (PatVariant (n, Option.map inside sub))
                        | PatternKind.PatTyped (q, t) -> inheritPatSpan p (PatTyped (inside q, t))
                        | PatternKind.PatGuarded _ ->
                            refuse "a condition inside a pattern is not supported in differentiated code; write it as the arm's guard"
                            p
                    /// A pattern over a value that has a name: a variable is that name.
                    let rec over (name: Expr) (p: Pattern) : Pattern =
                        match p.Kind, name.Kind with
                        | PatternKind.PatVar n, ExprKind.ExprVar x when not (isCtor n) ->
                            if n <> x then ren <- Map.add n x ren
                            inheritPatSpan p PatWildcard
                        | PatternKind.PatTyped (q, t), _ ->
                            (match over name q with
                             | { Kind = PatternKind.PatWildcard } as q' -> q'
                             | q' -> inheritPatSpan p (PatTyped (q', t)))
                        | _ -> inside p
                    let pattern =
                        match k.Pattern.Kind, names with
                        | _, [ one ] when not isTuple -> over one k.Pattern
                        | PatternKind.PatTuple ps, _ when ps.Length = names.Length -> inheritPatSpan k.Pattern (PatTuple (List.map2 over names ps))
                        | PatternKind.PatWildcard, _ -> k.Pattern
                        | _ ->
                            refuse "a `match` on a tuple written in place needs a tuple pattern or `_` in each arm to be differentiated (v1)"
                            k.Pattern
                    { k with Pattern = pattern; Guard = k.Guard |> Option.map (rename ren); Body = arm ren k.Body })
            let scrutinee = if isTuple then inheritSpan c.Tested (ExprTuple names) else List.head names
            (p @ List.collect fst bound, choiceExpr at scrutinee true cases)
    /// A block, an arm or a bare value: its statements, and its value.
    and block (ren: Map<string, string>) (e: Expr) : Stmt list * Expr option =
        match e.Kind with
        | ExprKind.ExprBlock (ss, fin) -> statements false ren ss fin
        | ExprKind.ExprLet (b, body) -> statements false ren [ StmtLet b ] (Some body)
        | _ -> (let (p, x) = value (rename ren e) in (p, Some x))
    and statements (declared: bool) (ren: Map<string, string>) (ss: Stmt list) (fin: Expr option) : Stmt list * Expr option =
        let mutable ren = ren
        let rec stmt (s: Stmt) : Stmt list =
            match s with
            | StmtSpanned (inner, sp) ->
                (match List.rev (stmt inner) with
                 | last :: before -> List.rev (StmtSpanned (last, sp) :: before)
                 | [] -> [])
            | StmtLet ({ Pattern = { Kind = PatternKind.PatVar n } } as b) ->
                let n' = if declared then n else own n
                let after = if n' = n then Map.remove n ren else Map.add n n' ren
                let isRec = match b.Value.Kind with ExprKind.ExprRecArray _ -> true | _ -> false
                let (p, x) = whole (rename (if isRec then after else ren) b.Value)
                ren <- after
                p @ [ StmtLet { b with Pattern = inheritPatSpan b.Pattern (PatVar n'); Value = x } ]
            | StmtLet b ->
                let (p, x) = value (rename ren b.Value)
                ren <- shadowNames (patternBoundNames b.Pattern) ren
                p @ [ StmtLet { b with Value = x } ]
            | StmtExpr ({ Kind = ExprKind.ExprAssign (l, r) } as e) ->
                let (p, l', r') = write (rename ren l) (rename ren r)
                p @ [ StmtExpr (inheritSpan e (ExprAssign (l', r'))) ]
            | StmtAssign (l, op, r) ->
                let (p, l', r') = write (rename ren l) (rename ren r)
                p @ [ StmtAssign (l', op, r') ]
            | StmtExpr ({ Kind = ExprKind.ExprIf _ | ExprKind.ExprMatch _ } as e) ->
                let e = rename ren e
                let c =
                    match e.Kind with
                    | ExprKind.ExprMatch (m, cases) -> { Tested = m; Matches = true; Cases = cases; Wrap = id }
                    | ExprKind.ExprIf (c, t, f) ->
                        let case body : MatchCase = { Pattern = synPat PatWildcard; Guard = None; Body = body }
                        { Tested = c; Matches = false; Cases = [ case t; case f ]; Wrap = id }
                    | _ -> { Tested = e; Matches = false; Cases = []; Wrap = id }
                // the arms are statements to the end: a last write is one too
                let arm (ren: Map<string, string>) (body: Expr) =
                    let ss, last = match body.Kind with ExprKind.ExprBlock (ss, last) -> ss, last | _ -> [], Some body
                    let (ss', _) = statements false ren (ss @ (last |> Option.map StmtExpr |> Option.toList)) None
                    inheritSpan body (ExprBlock (ss', None))
                let (p, e') = tested e c arm
                p @ [ StmtExpr e' ]
            | StmtExpr e -> [ StmtExpr (rename ren e) ]
            | StmtForIn (i, range, body) ->
                let (body', _) = statements declared (Map.remove i ren) body None
                [ StmtForIn (i, rename ren range, body') ]
        let ss' = ss |> List.collect (tupleLets ctx) |> List.collect stmt
        match fin with
        | None -> (ss', None)
        | Some e -> (let (p, x) = value (rename ren e) in (ss' @ p, Some x))
    /// The subscripts of a store are evaluated before its value.
    and write (l: Expr) (r: Expr) : Stmt list * Expr * Expr =
        match l.Kind with
        | ExprKind.ExprApp (a, subs) ->
            (match operands (subs @ [ r ]) with
             | (p, parts) ->
                 let subs', r' = List.splitAt subs.Length parts
                 (p, inheritSpan l (ExprApp (a, subs')), List.head r'))
        | _ -> (let (p, r') = value r in (p, l, r'))
    let result = statements declared Map.empty ss fin
    match refusal with
    | Some m -> err fname m
    | None -> Ok result

/// A fold over an array that exists for it alone, inside a loop:
///
///     let mut b = zeros;  for j { ..; b(j) = e };  let mut s = c;  for k { s = s + b(k) }
///   is
///     let mut s = c;  for j { ..; s = s + e }
///
/// This is `reduce(method_for(..) <@> .., (+))` in the kernel of a map, a matrix times a vector written as
/// loops: without it every row would build an array, in the value and again in the sweep. The sum is taken in
/// the same order. A fold of the function's own statements keeps its array, which GradFolds folds.
let internal foldInPlace (stmts: NStmt list) : NStmt list =
    let sameBounds (a: Expr) (b: Expr) = match a.Kind, b.Kind with ExprKind.ExprLit (LitInt m), ExprKind.ExprLit (LitInt n) -> m = n | _ -> false
    let mentions (n: string) (ss: NStmt list) =
        let rec go (ss: NStmt list) =
            ss |> List.exists (function
                | NLet (m, _, e) -> m = n || mentionsVar n e
                | NAssign (l, r) -> mentionsVar n l || mentionsVar n r
                | NFor (_, lo, hi, body) -> mentionsVar n lo || mentionsVar n hi || go body
                | NIf b -> branchExprs b |> List.exists (mentionsVar n) || b.Arms |> List.exists (fun a -> go a.Body))
        go ss
    let rec inLoop (ss: NStmt list) : NStmt list =
        match ss with
        | NLet (b, true, _) :: NFor (j, lo, hi, body) :: (NLet (s, true, init) as total) :: NFor (k, lo', hi', [ NAssign ({ Kind = ExprKind.ExprVar s1 }, sum) ]) :: rest
            when s1 = s && sameBounds lo lo' && sameBounds hi hi' && not body.IsEmpty && not (mentionsVar b init) && not (mentions b rest) ->
            (match List.last body, sum.Kind with
             | NAssign ({ Kind = ExprKind.ExprApp ({ Kind = ExprKind.ExprVar b1 }, [ { Kind = ExprKind.ExprVar j1 } ]) }, e),
               ExprKind.ExprBinOp (m, OpAdd, ({ Kind = ExprKind.ExprVar s2 } as acc), { Kind = ExprKind.ExprApp ({ Kind = ExprKind.ExprVar b2 }, [ { Kind = ExprKind.ExprVar k1 } ]) })
                 when b1 = b && b2 = b && s2 = s && j1 = j && k1 = k && not (mentionsVar b e) && not (mentions b (List.take (body.Length - 1) body)) ->
                 let step = NAssign (inheritSpan sum (ExprVar s), inheritSpan sum (ExprBinOp (m, OpAdd, acc, e)))
                 total :: NFor (j, lo, hi, inLoop (List.take (body.Length - 1) body @ [ step ])) :: inLoop rest
             | _ -> deeper ss.Head :: inLoop ss.Tail)
        | s :: rest -> deeper s :: inLoop rest
        | [] -> []
    and deeper (s: NStmt) : NStmt =
        match s with
        | NFor (i, lo, hi, body) -> NFor (i, lo, hi, inLoop body)
        | NIf b -> NIf (mapBranch id (List.map deeper) b)
        | NLet _ | NAssign _ -> s
    stmts |> List.map deeper

// ---------------------------------------------------------------------------
// Which arm ran, kept where the sweep would decide it again
//
// The reverse sweep repeats the body of a loop, and the locals of an arm, instead of storing them. A
// condition computed there a second time stands in another loop, and floating-point arithmetic may come
// out differently in it: the C++ compiler contracts `a * b + c` to one rounding in one place and not in
// the other, and reads `exp` from its vector library in one of them. For a value within rounding of the
// threshold the sweep would then take the other arm, and the gradient would be that of a value the
// function did not return. So a choice that depends on such a value writes the arm it takes into a
// cell, 1 or 0 for an `if` and the arm's number for a `match`, and the sweep reads the cell.
//
// The cell is an Int64 for an `if` too. A Bool beside a call of exp under the same condition in a loop of
// two to eight passes is a shape g++ 14 stops on (gap G1483).
//
// A condition over loop variables, literals, stored cells and values already decided is the same each time
// and is not kept.
// ---------------------------------------------------------------------------

/// The number an arm has in the cell of its choice; an `if` writes 1 or 0.
let internal armNumber (k: int) : Expr = syn (ExprTyped (iLit (int64 k), TyInt64))

/// Is `e` the same however often it is computed? `drifts` are the names whose values are not.
let rec private sameAgain (ctx: Ctx) (drifts: Set<string>) (ints: Set<string>) (e: Expr) : bool =
    let go = sameAgain ctx drifts ints
    let rec whole (e: Expr) =
        match e.Kind with
        | ExprKind.ExprLit (LitInt _) -> true
        | ExprKind.ExprVar n -> ints.Contains n
        | ExprKind.ExprTyped (x, _) -> whole x
        | ExprKind.ExprBinOp (_, (OpAdd | OpSub | OpMul | OpDiv | OpMod), l, r) -> whole l && whole r
        | _ -> false
    match e.Kind with
    | _ when whole e -> true
    | ExprKind.ExprLit _ -> true
    | ExprKind.ExprVar n -> not (drifts.Contains n)
    | ExprKind.ExprTyped (x, _) | ExprKind.ExprCompute x | ExprKind.ExprPure x | ExprKind.ExprExtents x
    | ExprKind.ExprUnaryOp ((OpNeg | OpNot), x) -> go x
    | ExprKind.ExprTuple es -> List.forall go es
    | ExprKind.ExprIf (c, t, f) -> go c && go t && go f
    | ExprKind.ExprBinOp (_, (OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe | OpAnd | OpOr), l, r) -> go l && go r
    // (rounded once, or not at all: no two operations to contract)
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar f }, args) when not (ctx.Decls.ContainsKey f) ->
        (match f with
         | "abs" | "min" | "max" | "floor" | "ceil" | "round" | "trunc" | "sign" -> true
         | _ when (Blade.Types.castTargetOf f).IsSome -> true
         | _ -> not (isMathIntrinsic f || isBinaryMathIntrinsic f || isTernaryMathIntrinsic f) && not (drifts.Contains f))
        && List.forall go args
    | _ -> false

/// The statements with a cell for each choice the sweep would have to decide again from a value that may
/// come out differently, and the declarations of the cells. `numbers`: the whole numbers among the parameters.
/// `trajectory`: the array a loop is the recurrence of. Its step reads what the step before stored, and the
/// sweep reads the same stored values.
let internal recordChoices (fname: string) (ctx: Ctx) (numbers: Set<string>) (trajectory: NStmt -> string option) (stmts: NStmt list)
    : Result<NStmt list * NStmt list, string> =
    let cells = ResizeArray<NStmt>()
    let mutable refusal : string option = None
    let rootOf (target: Expr) =
        match target.Kind with
        | ExprKind.ExprVar n | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar n }, _) -> Some n
        | _ -> None
    // a cell of its own for each pass of the loops around the choice
    let cell (loops: (string * Expr * Expr) list) : Expr =
        let name = fresh ctx "__ifs"
        let zero = armNumber 0
        let axis (lo: Expr, hi: Expr) =
            match lo.Kind, hi.Kind with
            | ExprKind.ExprTyped (_, (TyNamed _ as t)), _ -> t
            | _, ExprKind.ExprLit (LitInt _) -> TyIdx hi
            | _ ->
                refusal <- Some "a choice inside a loop whose length is not a literal is not differentiable in reverse mode (v1)"
                TyIdx hi
        if loops.IsEmpty then
            cells.Add (NLet (name, true, zero))
            v name
        else
            let slots = loops |> List.map (fun (_, lo, hi) -> axis (lo, hi))
            let ps : LambdaParam list = slots |> List.map (fun _ -> { Name = fresh ctx "__zf"; Type = None; Default = None; NameSpan = noSpan })
            cells.Add (NLet (name, true, syn (ExprCompute (syn (ExprBinOp (Elementwise, OpApply,
                                                                          syn (ExprMethodFor [ syn (ExprRange slots) ]),
                                                                          syn (ExprLambda (ps, None, zero))))))))
            syn (ExprApp (v name, loops |> List.map (fun (i, _, _) -> v i)))
    /// `again`: the sweep computes these statements a second time.
    let rec go (again: bool) (loops: (string * Expr * Expr) list) (ints: Set<string>) (drifts: Set<string>) (ss: NStmt list) : NStmt list * Set<string> =
        let mutable drifts = drifts
        let same e = sameAgain ctx drifts ints e
        let ss' =
            ss |> List.map (fun s ->
                match s with
                // a condition: the flag itself is read from the cell
                | NLet (n, m, e) when again && isFlagLet n && not (same e) ->
                    let truth b = ([], Some (syn (ExprLit (LitBool b))))
                    (match ifBranch (Some (n, m)) e (truth true) (truth false) with
                     | NIf b -> NIf { b with Recorded = Some (cell loops) }
                     | s -> s)
                | NLet (n, _, e) ->
                    if again && not (same e) then drifts <- drifts.Add n
                    s
                | NAssign (l, r) ->
                    if again && not (same r) then rootOf l |> Option.iter (fun n -> drifts <- drifts.Add n)
                    s
                | NFor (i, lo, hi, body) ->
                    let stored = trajectory s
                    let before = drifts
                    let loops' = loops @ [ (i, lo, hi) ]
                    // what a later pass leaves for an earlier statement of the next
                    let settledDrifts =
                        let keepCells = List.ofSeq cells
                        let (_, once) = go true loops' (ints.Add i) drifts body
                        cells.Clear ()
                        cells.AddRange keepCells
                        match stored with
                        | Some buf when not (before.Contains buf) -> once.Remove buf
                        | _ -> once
                    let (body', after) = go true loops' (ints.Add i) settledDrifts body
                    drifts <- after
                    NFor (i, lo, hi, body')
                | NIf b ->
                    let stable = same b.Test
                    let guarded = b.Arms |> List.exists (fun a -> a.Guard.IsSome)
                    let takesApart = b.Arms |> List.exists (fun a -> not (patternBoundNames a.Pattern).IsEmpty)
                    if takesApart && again && not stable then
                        refusal <- Some "a `match` whose pattern takes apart a value computed inside the same loop or arm is not differentiable in reverse mode (v1); match on a value bound outside it"
                    let recorded = if (again && not stable) || guarded then Some (cell loops) else None
                    let before = drifts
                    let arms =
                        b.Arms |> List.map (fun a ->
                            let (body, inArm) = go true loops ints before a.Body
                            drifts <- Set.union drifts inArm
                            (match b.Bind, a.Value with
                             | Some (n, _), Some x when not (sameAgain ctx inArm ints x) -> drifts <- drifts.Add n
                             | _ -> ())
                            { a with Body = body })
                    NIf { b with Arms = arms; Recorded = recorded })
        (ss', drifts)
    let (stmts', _) = go false [] numbers Set.empty stmts
    match refusal with
    | Some m -> err fname m
    | None -> Ok (List.ofSeq cells, stmts')

/// The choice read from the cell that says which arm it takes, where there is one: how the reverse sweep
/// decides it, and the value itself once the cell is written (GradSweeps.toStmts).
let internal decidedAgain (b: NBranch) : NBranch =
    match b.Recorded with
    | None -> b
    | Some cell when not b.IsMatch -> { b with Test = syn (ExprBinOp (Elementwise, OpEq, cell, armNumber 1)); Recorded = None }
    | Some cell ->
        let takesApart = b.Arms |> List.exists (fun a -> not (patternBoundNames a.Pattern).IsEmpty)
        if takesApart then
            { b with Recorded = None
                     Arms = b.Arms |> List.mapi (fun k a -> { a with Guard = a.Guard |> Option.map (fun _ -> syn (ExprBinOp (Elementwise, OpEq, cell, armNumber k))) }) }
        else
            { b with Recorded = None; Test = cell
                     Arms = b.Arms |> List.mapi (fun k a ->
                         { a with Guard = None
                                  Pattern = synPat (if k = b.Arms.Length - 1 then PatWildcard else PatLit (LitInt (int64 k))) }) }

/// Statements repeated by the reverse sweep: every recorded choice in them reads its cell.
let rec internal repeated (ss: NStmt list) : NStmt list =
    ss |> List.map (fun s ->
        match s with
        | NLet _ | NAssign _ -> s
        | NFor (i, lo, hi, body) -> NFor (i, lo, hi, repeated body)
        | NIf b -> NIf (mapBranch id repeated (decidedAgain b)))
