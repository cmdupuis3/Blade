// `blade test ring-prover`: a property test of the two symmetry-claim tools (lane s, decisions round
// 2026-11-30). The RING NORMAL FORM (Deduce.ringPairLaws) proves a swap law by expanding body(x, y) and
// body(y, x) as polynomials; the COUNTEREXAMPLE EVALUATOR (Deduce.checkSwapLaw) refutes one by printing a
// point where the two sides differ. Both are checked here against an independent exact evaluation, on
// random polynomial bodies (fixed seed) in two and three Int64 variables:
//   - SOUNDNESS of the normal form: a body it proves commutative (anticommutative) has body(x, y) =
//     body(y, x) (= -body(y, x)) at 200 random points, in wrapping Int64;
//   - COMPLETENESS on the fragment: every body symmetric (antisymmetric) BY CONSTRUCTION, and not zero,
//     is proved;
//   - the evaluator's REFUTATION is real: the point it prints evaluates to two different values, the ones
//     it prints;
//   - the CASE SPLIT on the order of the parameters against exact evaluation on random piecewise bodies
//     (equal parameters included), the canonical READS of SymIdx / AntisymIdx tables against random
//     tables of that kind, and the TRANSPOSED law through the whole checker against its evaluator.
// Breaking the expander (a dropped sign) fails the first two checks within the first bodies.
module Blade.Tests.RingProverTests

open Blade
open Blade.Ast
open Blade.Types
open Blade.IR
open Blade.TypedAst
open Blade.Tests.TestHarness

/// A random polynomial expression over variables 0..nv-1.
type private P =
    | V of int
    | C of int64
    | Add of P * P
    | Sub of P * P
    | Mul of P * P
    | Neg of P
    | Pow of P * int

/// A piecewise body: a polynomial, or `if x_a OP x_b then .. else ..`.
type private W =
    | WP of P
    | WIf of int * int * int * W * W

/// A body reading a symmetric table T and an antisymmetric table A.
type private Rd =
    | RP of P
    | RT of int * int
    | RA of int * int
    | RAdd of Rd * Rd
    | RMul of Rd * Rd

let rec private gen (rng: System.Random) (nv: int) (depth: int) : P =
    if depth = 0 || rng.Next 4 = 0 then
        if rng.Next 3 = 0 then C (int64 (rng.Next 7) - 3L) else V (rng.Next nv)
    else
        match rng.Next 9 with
        | 0 | 1 | 2 -> Add (gen rng nv (depth - 1), gen rng nv (depth - 1))
        | 3 | 4 -> Sub (gen rng nv (depth - 1), gen rng nv (depth - 1))
        | 5 | 6 -> Mul (gen rng nv (depth - 1), gen rng nv (depth - 1))
        | 7 -> Neg (gen rng nv (depth - 1))
        | _ -> Pow (gen rng nv (depth - 2 |> max 0), 1 + rng.Next 3)

let rec private usesV (k: int) (p: P) : bool =
    match p with
    | V j -> j = k
    | C _ -> false
    | Add (a, b) | Sub (a, b) | Mul (a, b) -> usesV k a || usesV k b
    | Neg a | Pow (a, _) -> usesV k a

/// The same polynomial with variables 0 and 1 exchanged.
let rec private swap01 (p: P) : P =
    match p with
    | V 0 -> V 1
    | V 1 -> V 0
    | V k -> V k
    | C c -> C c
    | Add (a, b) -> Add (swap01 a, swap01 b)
    | Sub (a, b) -> Sub (swap01 a, swap01 b)
    | Mul (a, b) -> Mul (swap01 a, swap01 b)
    | Neg a -> Neg (swap01 a)
    | Pow (a, k) -> Pow (swap01 a, k)

/// Exact wrapping Int64 evaluation (formalism 2.4).
let rec private eval (env: int64[]) (p: P) : int64 =
    match p with
    | V k -> env[k]
    | C c -> c
    | Add (a, b) -> eval env a + eval env b
    | Sub (a, b) -> eval env a - eval env b
    | Mul (a, b) -> eval env a * eval env b
    | Neg a -> 0L - eval env a
    | Pow (a, k) ->
        let x = eval env a
        let mutable r = 1L
        for _ in 1 .. k do r <- r * x
        r

let private i64 = IRTScalar ETInt64
let private ids = [| 1_900_000_001; 1_900_000_002; 1_900_000_003 |]
let private ex (k: TypedExprKind) : TypedExpr = { Kind = k; Type = i64; Span = noSpan; IdentityBoundary = false; UnitLeft = false }

/// The typed body of a polynomial (variable k is binder ids[k]).
let rec private typed (p: P) : TypedExpr =
    match p with
    | V k -> ex (TExprVar ($"x{k}", ids[k], None))
    | C c -> ex (TExprLit (LitInt c))
    | Add (a, b) -> ex (TExprBinOp (Elementwise, OpAdd, typed a, typed b))
    | Sub (a, b) -> ex (TExprBinOp (Elementwise, OpSub, typed a, typed b))
    | Mul (a, b) -> ex (TExprBinOp (Elementwise, OpMul, typed a, typed b))
    | Neg a -> ex (TExprUnaryOp (OpNeg, typed a))
    | Pow (a, k) -> ex (TExprBinOp (Elementwise, OpCaret, typed a, ex (TExprLit (LitInt (int64 k)))))

let runRingProverTests () : BlockResult =
    let blockName = "Ring Prover"
    printHeader "Symmetry-claim tools: the ring normal form against exact evaluation, the evaluator's counterexamples re-checked"
    let mutable passed = 0
    let mutable failed = 0
    let mutable names = []
    let record (ok: bool) (name: string) (detail: string) =
        if ok then passed <- passed + 1; resultLine Pass name detail
        else failed <- failed + 1; names <- names @ [ name ]; resultLine Fail name detail
    let rng = System.Random 20261130
    let points (nv: int) = Array.init 200 (fun _ -> Array.init nv (fun _ -> int64 (rng.Next 2001) - 1000L))
    let noInline (_: IRId) : (IRId list * TypedExpr) option = None
    // Counters, then one line per property.
    let mutable unsound = []
    let mutable incomplete = []
    let mutable proofs = 0
    let mutable bodies = 0
    let mutable refutations = 0
    let mutable falseRefutations = []
    for trial in 0 .. 599 do
        let nv = if trial % 3 = 0 then 3 else 2
        let p0 = gen rng nv 4
        // A third symmetric by construction, a third antisymmetric, a third random.
        let body, kind =
            match trial % 3 with
            | 0 -> Add (p0, swap01 p0), "sym"
            | 1 -> Sub (p0, swap01 p0), "anti"
            | _ -> p0, "any"
        bodies <- bodies + 1
        let pts = points nv
        let isZero = pts |> Array.forall (fun e -> eval e body = 0L)
        let symHolds = pts |> Array.forall (fun e -> eval e body = eval (Array.init nv (fun k -> if k = 0 then e[1] elif k = 1 then e[0] else e[k])) body)
        let antiHolds = pts |> Array.forall (fun e -> eval e body = 0L - eval (Array.init nv (fun k -> if k = 0 then e[1] elif k = 1 then e[0] else e[k])) body)
        let law = Deduce.ringPairLaws noInline [ (ids[0], ids[1]) ] (typed body) |> List.head
        match law with
        | Some Deduce.PInv ->
            proofs <- proofs + 1
            if not symHolds then unsound <- unsound @ [ $"{kind} #{trial} proved commutative, exact evaluation disagrees" ]
        | Some Deduce.PNeg ->
            proofs <- proofs + 1
            if not antiHolds then unsound <- unsound @ [ $"{kind} #{trial} proved anticommutative, exact evaluation disagrees" ]
        | _ ->
            if not isZero && usesV 0 body && usesV 1 body && ((kind = "sym") || (kind = "anti")) then
                incomplete <- incomplete @ [ $"{kind} #{trial} not proved" ]
        // The evaluator on the bodies exact evaluation shows asymmetric.
        if not symHolds then
            let others = if nv = 3 then [ ids[2] ] else []
            match Deduce.checkSwapLaw noInline (fun _ v -> v) (fun _ -> Deduce.SampleScalar) id ids[0] ids[1] others false true (fun _ -> false) (typed body) with
            | Deduce.LawRefuted w ->
                refutations <- refutations + 1
                match w.Failure with
                | Deduce.SwapLawFails (a, b, u, v, _) ->
                    let fixedZ =
                        w.Fixed |> List.tryPick (fun (fid, c) -> if nv = 3 && fid = ids[2] then Some (int64 c) else None)
                        |> Option.defaultValue 0L
                    let at (x: int64) (y: int64) = eval (if nv = 3 then [| x; y; fixedZ |] else [| x; y |]) body
                    let (xa, xb) = (int64 a, int64 b)
                    let ok = at xa xb <> at xb xa && string (at xa xb) = u && string (at xb xa) = v
                    if not ok then falseRefutations <- falseRefutations @ [ $"#{trial} at ({a}, {b}): printed {u} / {v}, exact {at xa xb} / {at xb xa}" ]
                | Deduce.DiagonalNonzero _ -> ()
            | _ -> ()
    record (List.isEmpty unsound)
        $"ring normal form: every proof holds at 200 exact points ({proofs} proofs over {bodies} random bodies)"
        (String.concat "; " (List.truncate 5 unsound))
    record (List.isEmpty incomplete)
        "ring normal form: every non-zero body symmetric or antisymmetric by construction is proved"
        (String.concat "; " (List.truncate 5 incomplete))
    record (List.isEmpty falseRefutations && refutations > 0)
        $"counterexample evaluator: every refutation it prints is a real one ({refutations} re-checked)"
        (String.concat "; " (List.truncate 5 falseRefutations))
    // The cap: an expansion past it abstains instead of running away. (The
    // base is symmetric only once it is expanded, `x - (-y)`: were the two orders
    // one computation as written, the exact structural key would prove them.)
    let big = Pow (Add (Sub (V 0, Neg (V 1)), Add (C 2L, Mul (V 0, V 1))), 8)
    let capped = Mul (big, Mul (big, big))
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let capLaw = Deduce.ringPairLaws noInline [ (ids[0], ids[1]) ] (typed capped) |> List.head
    record (capLaw.IsNone && sw.ElapsedMilliseconds < 5000L)
        $"ring normal form: an expansion past the cap ({Deduce.ringTermCap} terms) abstains, quickly"
        $"{sw.ElapsedMilliseconds} ms"

    // (i) THE CASE SPLIT against exact evaluation, on random piecewise bodies
    // (points in [-4, 4], so equal parameters occur).
    let cmpEval (op: int) (a: int64) (b: int64) =
        match op with
        | 0 -> a < b
        | 1 -> a <= b
        | 2 -> a > b
        | 3 -> a >= b
        | 4 -> a = b
        | _ -> a <> b
    let cmpOp (op: int) =
        match op with
        | 0 -> OpLt
        | 1 -> OpLe
        | 2 -> OpGt
        | 3 -> OpGe
        | 4 -> OpEq
        | _ -> OpNeq
    let rec wEval (env: int64[]) (w: W) : int64 =
        match w with
        | WP p -> eval env p
        | WIf (a, b, op, t, f) -> if cmpEval op env[a] env[b] then wEval env t else wEval env f
    let rec wSwap (w: W) : W =
        let s k = if k = 0 then 1 elif k = 1 then 0 else k
        match w with
        | WP p -> WP (swap01 p)
        | WIf (a, b, op, t, f) -> WIf (s a, s b, op, wSwap t, wSwap f)
    let rec wTyped (w: W) : TypedExpr =
        match w with
        | WP p -> typed p
        | WIf (a, b, op, t, f) ->
            let c = { Kind = TExprBinOp (Elementwise, cmpOp op, typed (V a), typed (V b)); Type = IRTScalar ETBool; Span = noSpan; IdentityBoundary = false; UnitLeft = false }
            ex (TExprIf (c, wTyped t, wTyped f))
    let mutable caseProofs = 0
    let mutable caseUnsound = []
    let mutable caseIncomplete = []
    for trial in 0 .. 299 do
        let nv = if trial % 4 = 0 then 3 else 2
        let p = gen rng nv 3
        let q = gen rng nv 3
        let w, kind =
            match trial % 3 with
            | 0 -> WIf (0, 1, rng.Next 4, WP p, WP (swap01 p)), "sym"
            | 1 -> WIf (0, 1, 0, WP q, WIf (1, 0, 0, WP (Neg (swap01 q)), WP (C 0L))), "anti"
            | _ -> WIf (rng.Next nv, (rng.Next (nv - 1) + 1) % nv, rng.Next 6, WP p, WP q), "any"
        let pts = Array.init 200 (fun _ -> Array.init nv (fun _ -> int64 (rng.Next 9) - 4L))
        let sw (e: int64[]) = Array.init nv (fun k -> if k = 0 then e[1] elif k = 1 then e[0] else e[k])
        let symHolds = pts |> Array.forall (fun e -> wEval e w = wEval (sw e) w)
        let antiHolds = pts |> Array.forall (fun e -> wEval e w = 0L - wEval (sw e) w)
        let isZero = pts |> Array.forall (fun e -> wEval e w = 0L)
        let scalars = ids |> Array.take nv |> List.ofArray
        let provedSym = Deduce.caseSplitLaw noInline (fun _ v -> v) id scalars ids[0] ids[1] false (wTyped w)
        let provedAnti = Deduce.caseSplitLaw noInline (fun _ v -> v) id scalars ids[0] ids[1] true (wTyped w)
        if provedSym then
            caseProofs <- caseProofs + 1
            if not symHolds then caseUnsound <- caseUnsound @ [ $"{kind} #{trial} proved commutative by cases, exact evaluation disagrees" ]
        if provedAnti then
            caseProofs <- caseProofs + 1
            if not antiHolds then caseUnsound <- caseUnsound @ [ $"{kind} #{trial} proved anticommutative by cases, exact evaluation disagrees" ]
        if not isZero && ((kind = "sym" && not provedSym) || (kind = "anti" && not provedAnti)) then
            caseIncomplete <- caseIncomplete @ [ $"{kind} #{trial} not proved by cases" ]
    record (List.isEmpty caseUnsound)
        $"case split: every proof holds at 200 exact points, equal parameters included ({caseProofs} proofs over 300 piecewise bodies)"
        (String.concat "; " (List.truncate 5 caseUnsound))
    record (List.isEmpty caseIncomplete)
        "case split: every piecewise body symmetric or antisymmetric by construction is proved"
        (String.concat "; " (List.truncate 5 caseIncomplete))

    // (ii) READS OF COMPACT ARRAYS: a SymIdx<2, 4> table is symmetric in its two
    // subscripts and an AntisymIdx<2, 4> one antisymmetric; the normal form
    // canonicalizes the reads, checked against random tables of that kind.
    let n = 4
    let slot (sym: SymmetryClass) : IRIndexType =
        { Id = 0; Rank = 2; Extent = IRLit (IRLitInt (int64 n)); Symmetry = sym; Tag = None
          Kind = SDimension; IxKind = IxKPlain; Dependencies = [] }
    let tId, aId = 1_900_000_011, 1_900_000_012
    let arrT = IRTArrow ([ SIdx (slot SymSymmetric) ], i64, None)
    let arrA = IRTArrow ([ SIdx (slot SymAntisymmetric) ], i64, None)
    let rec rTyped (r: Rd) : TypedExpr =
        match r with
        | RP p -> typed p
        | RT (a, b) -> ex (TExprIndex ({ Kind = TExprVar ("T", tId, None); Type = arrT; Span = noSpan; IdentityBoundary = false; UnitLeft = false }, [ typed (V a); typed (V b) ], None))
        | RA (a, b) -> ex (TExprIndex ({ Kind = TExprVar ("A", aId, None); Type = arrA; Span = noSpan; IdentityBoundary = false; UnitLeft = false }, [ typed (V a); typed (V b) ], None))
        | RAdd (x, y) -> ex (TExprBinOp (Elementwise, OpAdd, rTyped x, rTyped y))
        | RMul (x, y) -> ex (TExprBinOp (Elementwise, OpMul, rTyped x, rTyped y))
    let rec rSwap (r: Rd) : Rd =
        let s k = if k = 0 then 1 elif k = 1 then 0 else k
        match r with
        | RP p -> RP (swap01 p)
        | RT (a, b) -> RT (s a, s b)
        | RA (a, b) -> RA (s a, s b)
        | RAdd (x, y) -> RAdd (rSwap x, rSwap y)
        | RMul (x, y) -> RMul (rSwap x, rSwap y)
    let rec rEval (t: int64[,]) (a: int64[,]) (env: int64[]) (r: Rd) : int64 =
        match r with
        | RP p -> eval env p
        | RT (i, j) -> t[int env[i], int env[j]]
        | RA (i, j) -> a[int env[i], int env[j]]
        | RAdd (x, y) -> rEval t a env x + rEval t a env y
        | RMul (x, y) -> rEval t a env x * rEval t a env y
    let rec rGen (depth: int) : Rd =
        if depth = 0 || rng.Next 3 = 0 then
            match rng.Next 4 with
            | 0 -> RT (rng.Next 2, rng.Next 2)
            | 1 -> RA (rng.Next 2, rng.Next 2)
            | _ -> RP (gen rng 2 1)
        else
            if rng.Next 2 = 0 then RAdd (rGen (depth - 1), rGen (depth - 1)) else RMul (rGen (depth - 1), rGen (depth - 1))
    let tables =
        List.init 5 (fun _ ->
            let t = Array2D.zeroCreate n n
            let a = Array2D.zeroCreate n n
            for i in 0 .. n - 1 do
                for j in i .. n - 1 do
                    let v = int64 (rng.Next 21) - 10L
                    t[i, j] <- v
                    t[j, i] <- v
                    if i <> j then
                        let w = int64 (rng.Next 21) - 10L
                        a[i, j] <- w
                        a[j, i] <- 0L - w
            (t, a))
    let mutable readProofs = 0
    let mutable readUnsound = []
    let mutable readIncomplete = []
    for trial in 0 .. 199 do
        let r0 = rGen 3
        let body, kind = if trial % 2 = 0 then RAdd (r0, rSwap r0), "sym" else r0, "any"
        let holds =
            tables |> List.forall (fun (t, a) ->
                Seq.forall (fun (x, y) -> rEval t a [| x; y |] body = rEval t a [| y; x |] body)
                    [ for x in 0L .. int64 (n - 1) do for y in 0L .. int64 (n - 1) do yield (x, y) ])
        let isZero =
            tables |> List.forall (fun (t, a) ->
                Seq.forall (fun (x, y) -> rEval t a [| x; y |] body = 0L)
                    [ for x in 0L .. int64 (n - 1) do for y in 0L .. int64 (n - 1) do yield (x, y) ])
        match Deduce.ringPairLaws noInline [ (ids[0], ids[1]) ] (rTyped body) |> List.head with
        | Some Deduce.PInv ->
            readProofs <- readProofs + 1
            if not holds then readUnsound <- readUnsound @ [ $"{kind} #{trial} proved, a table disagrees" ]
        | _ ->
            let rec rUses (k: int) (r: Rd) =
                match r with
                | RP q -> usesV k q
                | RT (a, b) | RA (a, b) -> a = k || b = k
                | RAdd (x, y) | RMul (x, y) -> rUses k x || rUses k y
            if kind = "sym" && not isZero && rUses 0 body && rUses 1 body then readIncomplete <- readIncomplete @ [ $"#{trial} not proved" ]
    record (List.isEmpty readUnsound)
        $"compact reads: every proof holds on random symmetric / antisymmetric tables ({readProofs} proofs over 200 bodies)"
        (String.concat "; " (List.truncate 5 readUnsound))
    record (List.isEmpty readIncomplete)
        "compact reads: every body symmetric by construction is proved"
        (String.concat "; " (List.truncate 5 readIncomplete))

    // (ii b) COMPARISONS BY VALUE AND QUOTIENTS, over floats: random bodies with
    // conditions on differences, magnitudes and constants, and with divisions;
    // every law the case split or the rational form proves is checked at a grid
    // of points (equal, opposite, both zeros) wherever both sides are finite.
    let f64 = IRTScalar ETFloat64
    let fx (k: TypedExprKind) : TypedExpr = { Kind = k; Type = f64; Span = noSpan; IdentityBoundary = false; UnitLeft = false }
    let fv (k: int) = fx (TExprVar ($"x{k}", ids[k], None))
    let flit (c: float) = fx (TExprLit (LitFloat c))
    let fbin (op: BinOp) (a: TypedExpr) (b: TypedExpr) = fx (TExprBinOp (Elementwise, op, a, b))
    let fun1 (name: string) (a: TypedExpr) = fx (TExprUnaryOp (OpMath name, a))
    let rec feval (x: float) (y: float) (e: TypedExpr) : float =
        let go = feval x y
        match e.Kind with
        | TExprVar (_, id, _) -> if id = ids[0] then x else y
        | TExprLit (LitFloat c) -> c
        | TExprUnaryOp (OpMath "abs", a) -> abs (go a)
        | TExprUnaryOp (OpNeg, a) -> -(go a)
        | TExprBinOp (_, op, a, b) ->
            let p = go a
            let q = go b
            let truth (b: bool) = if b then 1.0 else 0.0
            (match op with
             | OpAdd -> p + q
             | OpSub -> p - q
             | OpMul -> p * q
             | OpDiv -> p / q
             | OpLt -> truth (p < q)
             | OpLe -> truth (p <= q)
             | OpGt -> truth (p > q)
             | OpGe -> truth (p >= q)
             | OpEq -> truth (p = q)
             | _ -> truth (p <> q))
        | TExprIf (c, a, b) -> if go c <> 0.0 then go a else go b
        | _ -> nan
    let rec fswap (e: TypedExpr) : TypedExpr =
        match e.Kind with
        | TExprVar (_, id, _) -> if id = ids[0] then fv 1 else fv 0
        | TExprUnaryOp (op, a) -> { e with Kind = TExprUnaryOp (op, fswap a) }
        | TExprBinOp (m, op, a, b) -> { e with Kind = TExprBinOp (m, op, fswap a, fswap b) }
        | TExprIf (c, a, b) -> { e with Kind = TExprIf (fswap c, fswap a, fswap b) }
        | _ -> e
    let rec fgen (depth: int) (div: bool) : TypedExpr =
        if depth = 0 || rng.Next 4 = 0 then (if rng.Next 4 = 0 then flit (float (rng.Next 7 - 3) * 0.5) else fv (rng.Next 2))
        else
            match rng.Next (if div then 8 else 6) with
            | 0 | 1 -> fbin OpAdd (fgen (depth - 1) div) (fgen (depth - 1) div)
            | 2 -> fbin OpSub (fgen (depth - 1) div) (fgen (depth - 1) div)
            | 3 | 4 -> fbin OpMul (fgen (depth - 1) div) (fgen (depth - 1) div)
            | 5 -> fun1 "abs" (fgen (depth - 1) div)
            | _ -> fbin OpDiv (fgen (depth - 1) div) (fgen (depth - 1) div)
    let fcond () : TypedExpr =
        let op = cmpOp (rng.Next 6)
        let pair a b = { Kind = TExprBinOp (Elementwise, op, a, b); Type = IRTScalar ETBool; Span = noSpan; IdentityBoundary = false; UnitLeft = false }
        let c = flit (float (rng.Next 5 - 2) * 0.5)
        match rng.Next 7 with
        | 0 -> pair (fv 0) (fv 1)
        | 1 -> pair (fbin OpSub (fv 0) (fv 1)) c
        | 2 -> pair (fbin OpSub (fv 1) (fv 0)) c
        | 3 -> pair (fun1 "abs" (fv 0)) (fun1 "abs" (fv 1))
        | 4 -> pair (fv (rng.Next 2)) c
        | 5 -> pair (fbin OpMul (flit 2.0) (fv 0)) (fbin OpMul (flit 2.0) (fv 1))
        | _ -> pair (fun1 "abs" (fbin OpSub (fv 0) (fv 1))) c
    let grid = [ -2.0; -1.5; -1.0; -0.5; -0.0; 0.0; 0.5; 1.0; 1.5; 2.0; 3.25 ]
    let mutable valueProofs = 0
    let mutable valueUnsound = []
    for trial in 0 .. 799 do
        let div = trial % 2 = 0
        let p = fgen 2 div
        let body =
            match trial % 5 with
            // The two orders written as the two arms: often a law.
            | 0 -> fx (TExprIf (fcond (), p, fswap p))
            | 1 -> (let c = fcond () in fx (TExprIf (c, p, fx (TExprIf (fswap c, fswap p, fbin OpAdd p (fswap p))))))
            | 2 -> (let c = fcond () in fx (TExprIf (c, p, fx (TExprIf (fswap c, fx (TExprUnaryOp (OpNeg, fswap p)), flit 0.0)))))
            | 3 -> fbin (if rng.Next 2 = 0 then OpAdd else OpSub) (fbin OpDiv p (fgen 1 false)) (fbin OpDiv (fswap p) (fgen 1 false))
            | _ -> fx (TExprIf (fcond (), p, fgen 2 div))
        let check (negate: bool) =
            let proved =
                Deduce.caseSplitLaw noInline (fun _ v -> v) id [ ids[0]; ids[1] ] ids[0] ids[1] negate body
                || Deduce.rationalPairLaw (fun _ -> []) noInline (fun _ v -> v) id ids[0] ids[1] negate body
            if proved then
                valueProofs <- valueProofs + 1
                for x in grid do
                    for y in grid do
                        let u = feval x y body
                        let v = feval y x body
                        let w = if negate then -u else u
                        if System.Double.IsFinite u && System.Double.IsFinite v && abs (w - v) > 1e-9 * (max 1.0 (max (abs u) (abs v))) && valueUnsound.Length < 5 then
                            valueUnsound <- valueUnsound @ [ $"#{trial} (negate {negate}) at x = {x}, y = {y}: {u} against {v}" ]
        check false
        check true
    record (List.isEmpty valueUnsound && valueProofs > 60)
        $"comparisons by value and quotients: every proof holds at {grid.Length * grid.Length} points where both sides are finite ({valueProofs} proofs over 800 float bodies)"
        (String.concat "; " valueUnsound)

    // (iii) THE TRANSPOSED LAW through the whole checker: a function whose
    // result is an outer product of its two parameters under a random kernel.
    // A kernel symmetric by construction must be PROVED as the transposed law
    // with no disagreement from the evaluator; a kernel whose swap differs
    // at a sample must never be PROVED.
    let rec poly2 (p: P) : string =
        match p with
        | V 0 -> "u"
        | V _ -> "w"
        | C c -> $"{c}"
        | Add (a, b) -> $"({poly2 a} + {poly2 b})"
        | Sub (a, b) -> $"({poly2 a} - {poly2 b})"
        | Mul (a, b) -> $"({poly2 a} * {poly2 b})"
        | Neg a -> $"(0 - {poly2 a})"
        | Pow (a, k) -> $"({poly2 a} ^ {k})"
    let mutable transposedProved = 0
    let mutable transposedBad = []
    for trial in 0 .. 29 do
        let p = gen rng 2 3
        let kernel, kind = if trial % 2 = 0 then Add (p, swap01 p), "sym" else p, "any"
        let symAt = points 2 |> Array.forall (fun e -> eval e kernel = eval [| e[1]; e[0] |] kernel)
        let src =
            "type I = Idx<3>\n"
            + "let A: Array<Int64 like I> = [1, 2, 3]\n"
            + $"function f(x: T^1, y: T^1) where comm(x, y) = method_for(x, y) <@> lambda(u, w) -> {poly2 kernel} |> compute\n"
            + "let F = f(A, A)\n"
        let (json, _) = Ide.ideCheckSource (System.IO.Path.Combine(System.IO.Path.GetTempPath(), "ring_transposed.blade")) src
        let provedTransposed = json.Contains "\"verdict\":\"PROVED\"" && json.Contains "the transposed law"
        let disagrees = json.Contains "deduction had claimed a proof"
        if provedTransposed then transposedProved <- transposedProved + 1
        if disagrees then transposedBad <- transposedBad @ [ $"#{trial}: the evaluator disagrees with a proof" ]
        elif kind = "sym" && not provedTransposed && not (json.Contains "\"verdict\":\"PROVED\"") then
            transposedBad <- transposedBad @ [ $"#{trial}: symmetric kernel {poly2 kernel} not proved" ]
        elif not symAt && json.Contains "\"verdict\":\"PROVED\"" then
            transposedBad <- transposedBad @ [ $"#{trial}: asymmetric kernel {poly2 kernel} proved" ]
    record (List.isEmpty transposedBad && transposedProved > 0)
        $"transposed law: proved from the kernel exactly when the kernel is symmetric, never against the evaluator ({transposedProved} proofs over 30 functions)"
        (String.concat "; " (List.truncate 5 transposedBad))
    // INT32: a body of ONE integer width is exact in Z / 2^32 as well, so the
    // normal form admits it; checked with 32-bit wrapping evaluation at points
    // near Int32.MaxValue / MinValue.
    let i32t = IRTScalar ETInt32
    let rec typed32 (p: P) : TypedExpr =
        let e32 (k: TypedExprKind) : TypedExpr = { Kind = k; Type = i32t; Span = noSpan; IdentityBoundary = false; UnitLeft = false }
        match p with
        | V k -> e32 (TExprVar ($"x{k}", ids[k], None))
        | C c -> e32 (TExprLit (LitInt c))
        | Add (a, b) -> e32 (TExprBinOp (Elementwise, OpAdd, typed32 a, typed32 b))
        | Sub (a, b) -> e32 (TExprBinOp (Elementwise, OpSub, typed32 a, typed32 b))
        | Mul (a, b) -> e32 (TExprBinOp (Elementwise, OpMul, typed32 a, typed32 b))
        | Neg a -> e32 (TExprUnaryOp (OpNeg, typed32 a))
        | Pow (a, k) -> e32 (TExprBinOp (Elementwise, OpCaret, typed32 a, e32 (TExprLit (LitInt (int64 k)))))
    let rec eval32 (env: int32[]) (p: P) : int32 =
        match p with
        | V k -> env[k]
        | C c -> int32 c
        | Add (a, b) -> eval32 env a + eval32 env b
        | Sub (a, b) -> eval32 env a - eval32 env b
        | Mul (a, b) -> eval32 env a * eval32 env b
        | Neg a -> 0 - eval32 env a
        | Pow (a, k) ->
            let x = eval32 env a
            let mutable r = 1
            for _ in 1 .. k do r <- r * x
            r
    let mutable proofs32 = 0
    let mutable unsound32 = []
    let mutable incomplete32 = []
    for trial in 0 .. 299 do
        let p0 = gen rng 2 4
        let body, kind = if trial % 2 = 0 then Add (p0, swap01 p0), "sym" else p0, "any"
        let pts =
            Array.init 200 (fun k ->
                let near (_: int) = if k % 2 = 0 then System.Int32.MaxValue - rng.Next 1000 else System.Int32.MinValue + rng.Next 1000
                [| (if k % 3 = 0 then near 0 else rng.Next 2001 - 1000); (if k % 5 = 0 then near 1 else rng.Next 2001 - 1000) |])
        let holds = pts |> Array.forall (fun e -> eval32 e body = eval32 [| e[1]; e[0] |] body)
        let isZero = pts |> Array.forall (fun e -> eval32 e body = 0)
        match Deduce.ringPairLaws noInline [ (ids[0], ids[1]) ] (typed32 body) |> List.head with
        | Some Deduce.PInv ->
            proofs32 <- proofs32 + 1
            if not holds then unsound32 <- unsound32 @ [ $"{kind} #{trial} proved, 32-bit evaluation disagrees" ]
        | _ ->
            if kind = "sym" && not isZero && usesV 0 body && usesV 1 body then incomplete32 <- incomplete32 @ [ $"#{trial} not proved" ]
    record (List.isEmpty unsound32 && List.isEmpty incomplete32 && proofs32 > 0)
        $"ring normal form over Int32: every proof holds under 32-bit wrapping near the limits, every symmetric body is proved ({proofs32} proofs)"
        (String.concat "; " (List.truncate 5 (unsound32 @ incomplete32)))
    // A body mixing Int32 and Int64 (a widening cast inside) abstains.
    let mixed =
        ex (TExprBinOp (Elementwise, OpMul,
                        ex (TExprUnaryOp (OpCast "Int64", { Kind = TExprVar ("x0", ids[0], None); Type = i32t; Span = noSpan; IdentityBoundary = false; UnitLeft = false })),
                        ex (TExprUnaryOp (OpCast "Int64", { Kind = TExprVar ("x1", ids[1], None); Type = i32t; Span = noSpan; IdentityBoundary = false; UnitLeft = false }))))
    record (Deduce.ringPairLaws noInline [ (ids[0], ids[1]) ] mixed |> List.head = Some Deduce.PInv)
        "ring normal form: a product of two widened Int32 values is commutative (each cast an atom)" ""
    // ... and no ring law crosses the cast: Int64(x - y) is not -Int64(y - x)
    // where the Int32 difference wraps to its minimum.
    let widened =
        ex (TExprUnaryOp (OpCast "Int64", { Kind = TExprBinOp (Elementwise, OpSub, { Kind = TExprVar ("x0", ids[0], None); Type = i32t; Span = noSpan; IdentityBoundary = false; UnitLeft = false },
                                                                 { Kind = TExprVar ("x1", ids[1], None); Type = i32t; Span = noSpan; IdentityBoundary = false; UnitLeft = false }); Type = i32t; Span = noSpan; IdentityBoundary = false; UnitLeft = false }))
    record ((Deduce.ringPairLaws noInline [ (ids[0], ids[1]) ] widened |> List.head).IsNone)
        "ring normal form: a widened Int32 difference is not proved anticommutative" ""
    // THE OUTSIDE REVIEW'S SIX (lane s batch 4), through the whole checker.
    let checkSrc (src: string) =
        let sw = System.Diagnostics.Stopwatch.StartNew()
        let (json, _) = Ide.ideCheckSource (System.IO.Path.Combine(System.IO.Path.GetTempPath(), "ring_review.blade")) src
        (json, sw.ElapsedMilliseconds)
    let provedIn (json: string) = json.Contains "\"verdict\":\"PROVED\""
    let refusedIn (json: string) = json.Contains "BL4013"
    // 1. No sample completes at the small scale (sqrt of a negative): never
    //    PROVED from a count; the second-scale samples refute it.
    let (j1, _) = checkSrc "function f(a: Float64, b: Float64) where comm(a, b) =\n    sqrt(a - 10.0) + b\nlet r = f(11.0, 14.0)\n"
    record (not (provedIn j1) && (refusedIn j1 || j1.Contains "UNEVALUATED"))
        "review 1: a body no small sample completes is refused or UNEVALUATED, never PROVED" (if refusedIn j1 then "refused" else "unevaluated")
    // 2. A pack proved only at the unrolled arities is not PROVED (arity 5 differs).
    let (j2, _) = checkSrc "function f(xs: Poly<Int64>) where comm(xs) =\n    match arity(xs) with\n    | 1 -> xs[0]\n    | 5 -> xs[0]\n    | _ -> { let h :: t = xs\n             h + f(t) }\nlet r = f(1, 2, 3, 4, 5)\n"
    record (not (provedIn j2) && j2.Contains "other arities are not checked") "review 2: a pack checked at arities 2, 3, 4 only is not PROVED" ""
    // 3. A transposed anticomm proof still evaluates the diagonal: 1 / (a - b) panics there.
    let (j3, _) = checkSrc "type I = Idx<2>\nfunction f(x: Array<Int64 like I>, y: Array<Int64 like I>) where anticomm(x, y) =\n    method_for(x, y) <@> lambda(a, b) -> 1 / (a - b) |> compute\nlet A: Array<Int64 like I> = [2, -1]\nlet F = f(A, A)\n"
    record (refusedIn j3 && j3.Contains "DIAGONAL") "review 3: a transposed anticomm whose diagonal panics is refused (BL4013 on the diagonal)" ""
    // 4. A static shape is sampled at that shape: extents(a) == 9 holds there.
    let (j4, _) = checkSrc "function f(a: Array<Float64 like Idx<9>>, b: Array<Float64 like Idx<9>>) where comm(a, b) =\n    if extents(a) == 9 then reduce(a, (+)) + reduce(b, (+)) else reduce(a, (+))\n"
    record (not (refusedIn j4)) "review 4: a claim true at the declared shape is not refused at a shape the type excludes" ""
    // 5. Int32 arithmetic wraps: -(Int32.MinValue) is itself.
    let (j5, _) = checkSrc "function f(a: Int32, b: Int32) where anticomm(a, b) =\n    match a with\n    | _ -> (a - b) * 1073741824\nlet r = f(1, 3)\n"
    record (not (refusedIn j5)) "review 5: an Int32 anticomm true under 32-bit wrapping is not refused" ""
    // 6. High-rank rows: the sample budget is checked before allocation.
    let (j6, ms6) = checkSrc "function f(a: T^18, b: T^18) where comm(a, b) = a + b\n"
    record (ms6 < 10000L && provedIn j6)"review 6: rank-18 rows stay within the sampling budget (the proof stands, the check returns)" $"{ms6} ms"
    // 7 (the lead's read of batch 4). A kernel whose parameters are spelled with
    //    a leading `__` has no declaration behind it: its anticomm diagonal is
    //    still evaluated, proved sign law or not.
    let (j7, _) = checkSrc "type I = Idx<3>\nlet A: Array<Int64 like I> = [2, -1, 5]\nlet R = method_for(A, A) <@> lambda(__a, __b) where anticomm(__a, __b) -> 1 / (__a - __b) |> compute\n"
    record (refusedIn j7 && j7.Contains "DIAGONAL") "review 7: an anticomm kernel with `__` parameter names keeps its diagonal check" ""
    // 8. A declared extent of any size is never sampled at lengths 1, 2, 3:
    //    past the budget the claim is settled by proof at the declared shape
    //    (`extents(a)` is the declared 2000000, the branch decided), and one
    //    no prover reads warns (BL4023), never sampled at [2] / [1].
    let (j8, ms8) = checkSrc "type I = Idx<2000000>\nfunction f(a: Array<Float64 like I>, b: Array<Float64 like I>) where comm(a, b) =\n    if extents(a) == 2000000 then reduce(a, (+)) + reduce(b, (+)) else reduce(a, (+))\n"
    record (not (refusedIn j8) && provedIn j8 && ms8 < 10000L)
        "review 8: a claim on a declared extent past the budget is proved at that shape (never sampled at a shape the type excludes)" $"{ms8} ms"
    let (j8b, _) = checkSrc "type I = Idx<2000000>\nfunction f(a: Array<Float64 like I>, b: Array<Float64 like I>) where comm(a, b) =\n    2.0 * reduce(a, (+)) + reduce(b, (+))\n"
    record (not (refusedIn j8b) && j8b.Contains "BL4023" && j8b.Contains "past the sampling budget")
        "review 8b: a claim past the budget that no prover reads warns (BL4023), naming the budget" ""
    // 9. THE ALL-ARITY PACK PROOFS: the fold template over an empty-pack base
    //    (`| 0 -> c`), and the wrapper over a fold deduced symmetric (declared
    //    or not). A wrapper over a fold that is NOT symmetric is never PROVED.
    let meanSrc = "function mean(row: T^1) -> T^0 = reduce(row, (+)) / Float64(extents(row))\n"
    let foldSrc (op: string) =
        "function prod(a: Poly<T^1>) -> T^1 = {\n    match arity(a) with\n    | 0 -> 1.0\n    | _ -> { let head :: tail = a\n             (head - mean(head)) " + op + " prod(tail) }\n}\n"
    let wrapSrc = "function co(a: Poly<T^1>) where comm(a) -> T^0 = mean(prod(a))\n"
    let dataSrc = "let x: Array<Float64 like Idx<3>> = [1.0, 2.0, 4.0]\nlet y: Array<Float64 like Idx<3>> = [2.0, 5.0, 6.0]\nlet r = co(x, y)\n"
    let (j9a, _) = checkSrc (meanSrc + "function prod(a: Poly<T^1>) where comm(a) -> T^1 = {\n    match arity(a) with\n    | 0 -> 1.0\n    | _ -> { let head :: tail = a\n             (head - mean(head)) * prod(tail) }\n}\nlet x: Array<Float64 like Idx<3>> = [1.0, 2.0, 4.0]\nlet r = prod(x, x)\n")
    record (provedIn j9a && j9a.Contains "all-arity pack-fold template") "review 9a: a pack fold over an empty-pack base is PROVED at every arity" ""
    let (j9b, _) = checkSrc (meanSrc + foldSrc "*" + wrapSrc + dataSrc)
    record (provedIn j9b && j9b.Contains "through the wrapper") "review 9b: a wrapper over a fold deduced symmetric is PROVED at every arity" ""
    let (j9c, _) = checkSrc (meanSrc + foldSrc "/" + wrapSrc + dataSrc)
    record (not (provedIn j9c)) "review 9c: a wrapper over a fold that is not symmetric is never PROVED" (if refusedIn j9c then "refused" else "not proved")
    // 10. EVERY PROVER AGAINST THE EVALUATOR, on random kernels over rows:
    //     folds over ranges, windows and outer products, sorts, folds with a
    //     kernel, cells under conditions, passed-in functions. The evaluator runs
    //     on a proved claim too, and its counterexample says so in these words.
    let term () =
        let cell = [| "a(i)"; "b(i)"; "a(j)"; "b(j)"; "Float64(i)"; "Float64(j)"; "Float64(i * j)"; "Float64(i - j)" |]
        let one () = String.concat " * " (List.init (1 + rng.Next 3) (fun _ -> cell[rng.Next cell.Length]))
        String.concat (if rng.Next 3 = 0 then " - " else " + ") (List.init (1 + rng.Next 2) (fun _ -> one ()))
    let exchange (s: string) = s.Replace("a(", "#(").Replace("b(", "a(").Replace("#(", "b(")
    let big' = "lambda(p, q) -> if p > q then p else q"
    let row () =
        match rng.Next 9 with
        | 0 | 1 | 2 ->
            let t = term ()
            let t = if rng.Next 2 = 0 then $"({t}) + ({exchange t})" else t
            $"reduce(method_for(range<C>, range<C>) <@> lambda(i, j) -> {t}, (+), axes = 2)"
        | 3 ->
            let w = [| "a(w(0)) * b(w(1))"; "a(w(1)) * b(w(0))"; "a(w(0)) * b(w(0))"; "a(w(1)) + b(w(1))" |]
            $"reduce(method_for(halo<C, [0, 1]>) <@> lambda(w) -> {w[rng.Next 4]} + {w[rng.Next 4]}, (+))"
        | 4 ->
            let k = [| "x * y"; "x * y * y"; "abs(x - y)"; "x - y"; "if x > y then x - y else y - x"; "if x > y then x else y" |]
            let over = if rng.Next 2 = 0 then "a, b" else "zip(a, b)"
            let axes = if over = "a, b" then ", axes = 2" else ""
            $"reduce(method_for({over}) <@> lambda(x, y) -> {k[rng.Next k.Length]}, (+){axes})"
        | 5 -> (if rng.Next 2 = 0 then "prodsum(sort(a, lambda(v) -> v), sort(b, lambda(v) -> v))" else "prodsum(sort(a, lambda(v) -> v), b)")
        | 6 -> $"(reduce(a, {big'}) + {(if rng.Next 2 = 0 then 1.0 else 2.0):F1} * reduce(b, {big'}))"
        | 7 -> (if rng.Next 2 = 0 then "both(lambda(t) -> t * t, reduce(a, (+)), reduce(b, (+)))" else "first(lambda(t) -> t * t, reduce(a, (+)), reduce(b, (+)))")
        | _ -> "reduce(a * b, (+)) / (reduce(a * a, (+)) * reduce(b * b, (+)) + 1.0)"
    let head =
        "type C = Idx<3>\nfunction both(g: Float64 -> Float64, x: Float64, y: Float64) -> Float64 = g(x) + g(y)\n"
        + "function first(g: Float64 -> Float64, x: Float64, y: Float64) -> Float64 = g(x) + y\n"
    let mutable fuzzProved = 0
    let mutable fuzzRefused = 0
    let mutable fuzzDisagree = []
    for trial in 0 .. 139 do
        let body = if rng.Next 3 = 0 then $"{row ()} * {row ()}" else row ()
        let clause = if trial % 4 = 0 then "anticomm" else "comm"
        let (j, _) = checkSrc (head + $"function f(a: Array<Float64 like C>, b: Array<Float64 like C>) where {clause}(a, b) -> Float64 =\n    {body}\n")
        if provedIn j then fuzzProved <- fuzzProved + 1
        if refusedIn j then fuzzRefused <- fuzzRefused + 1
        if j.Contains "deduction had claimed a proof" then fuzzDisagree <- fuzzDisagree @ [ $"{clause}: {body}" ]
    record (List.isEmpty fuzzDisagree && fuzzProved > 20 && fuzzRefused > 20)
        $"random row kernels: no proof is contradicted by the evaluator ({fuzzProved} proved, {fuzzRefused} refused of 140)"
        (String.concat " ;; " (List.truncate 4 fuzzDisagree))
    // 11. THE OUTSIDE REVIEW OF THE VALUE SPLIT AND THE INDEXED FOLDS
    //     (2026-12-16, two passes): the false claims it found PROVED, where the
    //     evaluator cannot help (a range past its budget, a -0.0, a wrapping
    //     minimum, an overflow, a nested loop, a Float32 literal), and the
    //     lead's tie of two rounded sums. None may be PROVED.
    let notProved (name: string) (src: string) =
        let (j, _) = checkSrc src
        record (not (provedIn j) && (refusedIn j || j.Contains "\"verdict\":")) $"review 11: {name} is not PROVED" (if refusedIn j then "refused" else "not proved")
    notProved "a zip of two ranges that start apart"
        ("let A: Array<Float64 like Idx<3>> = [1.0, 2.0, 4.0]\nlet M = method_for(A, A) <@> lambda(x, y) where comm(x, y) ->\n"
         + "    x * reduce(method_for(zip(2..200002, 0..200000)) <@> lambda(a, b) -> Float64(a), (+)) + y * reduce(method_for(zip(2..200002, 0..200000)) <@> lambda(a, b) -> Float64(b), (+)) |> compute\n")
    let deep = "h(" |> List.replicate 70 |> String.concat ""
    let close = ")" |> List.replicate 70 |> String.concat ""
    notProved "a selection of a function that tells +0 from -0, behind the inlining budget"
        ("function h(x: Float64) -> Float64 = x\nfunction z(x: Float64) -> Float64 = " + deep + "x" + close + "\nfunction g(x: Float64) -> Float64 = atan2(x, -1.0)\n"
         + "let A: Array<Float64 like Idx<3>> = [0.0, -0.0, 1.0]\nlet M = method_for(A, A) <@> lambda(a, b) where comm(a, b) -> 0.0 * z(a) + (if a < b then g(a) else g(b)) |> compute\n")
    notProved "an integer magnitude below zero (the wrapped minimum)"
        "let A: Array<Int64 like Idx<3>> = [4, 1, 2]\nlet M = method_for(A, A) <@> lambda(x, y) where comm(x, y) -> if abs(x) < 0 then x - y else x + y |> compute\n"
    notProved "an extent that follows the pair's values"
        "let A: Array<Int64 like Idx<3>> = [1, 2, 3]\nlet M = method_for(A, A) <@> lambda(x, y) where comm(x, y) -> extents(0..(x * 100)) + 0 * y |> compute\n"
    notProved "a comparison of two products that may overflow"
        "let A: Array<Float64 like Idx<3>> = [1.0e308, 1.5e308, 2.0]\nlet M = method_for(A, A) <@> lambda(a, b) where comm(a, b) -> if 2.0 * a > 2.0 * b then a else b |> compute\n"
    notProved "a tie of two sums that absorbed their small terms"
        "let A: Array<Float64 like Idx<2>> = [1.0e-20, 2.0e-20]\nlet M = method_for(A, A) <@> lambda(a, b) where comm(a, b) -> if a + 1.0 > b + 1.0 then log(abs(a)) else log(abs(b)) |> compute\n"
    notProved "a row-raising map read as its own transpose"
        ("type C = Idx<3>\nlet X: Array<Float64 like C> = [10.0, 20.0, 30.0]\nlet A: Array<Float64 like Idx<2>> = [1.0, 2.0]\nlet K = method_for(A, A) <@> lambda(p, q) where comm(p, q) -> {\n"
         + "    let e1 = method_for(X) <@> lambda(c) -> (method_for(range<C>) <@> lambda(i) -> c + Float64(i))\n    let e2 = method_for(range<C>) <@> lambda(i) -> X + Float64(i)\n    p * e1(0, 1) + q * e2(0, 1)\n} |> compute\n")
    let narrow (arms: string) =
        "let A: Array<Float64 like Idx<3>> = [1.0, 2.0, 4.0]\nlet M = method_for(A, A) <@> lambda(x, y) where comm(x, y) -> if 16777217.0 == 16777216.0 then " + arms + " |> compute\n"
    notProved "a comparison of two Float32 literals that round together" (narrow "x - y else x + y")
    let (j11, _) = checkSrc (narrow "x + y else x - y")
    record (not (refusedIn j11)) "review 11: a claim true because two Float32 literals round together is not refused" ""
    notProved "two Strings joined"
        "let A: Array<String like Idx<2>> = [\"a\", \"b\"]\nlet M = method_for(A, A) <@> lambda(a, b) where comm(a, b) -> a + b |> compute\n"
    // THE CLAIM RESIDUE (deep review 2, decision 2; the twelve claims the
    // decisions round left CONSISTENT or UNEVALUATED), one rule at a time,
    // each with the false twin that must still be refused or left unproved.
    let arr3 = "let I: Array<Int64 like Idx<3>> = [0, 2, 5]\nlet mut W: Int64 = 0\n"
    let writing (value: string) = arr3 + "let m = method_for(I, I) <@> lambda(a, b) where comm(a, b) -> {\n    W = W + 1\n    " + value + "\n} |> compute\n"
    // A. A write the value does not read is set aside; the verdict names it.
    let (ja1, _) = checkSrc (writing "a + b")
    record (provedIn ja1 && ja1.Contains "judged on the value, which does not read what the body writes (`W`)")
        "residue A1: a kernel that counts its calls is PROVED on its value, the write named" ""
    let (ja2, _) = checkSrc (writing "a - b")
    record (refusedIn ja2) "residue A2: a false claim behind a write is refused" ""
    // A3. A value that reads what the body writes is judged with the writes
    //     followed in order (decision 2): W + 1 is the same on both sides.
    let (ja3, _) = checkSrc (writing "a + b + W")
    // A3. A value that reads W as earlier calls left it (W = W + 1 reads it
    //     before writing it) depends on the call history, which compact
    //     storage changes (G447): refused with two calls in a row.
    record (not (provedIn ja3) && refusedIn ja3 && ja3.Contains "reads what earlier calls left")
        "residue A3: a value that reads state earlier calls left is refused (BL4013, two calls in a row)" ""
    // A4. Written before it is read, on every path: the writes are followed.
    let fresh (value: string) = arr3 + "let m = method_for(I, I) <@> lambda(a, b) where comm(a, b) -> {\n    W = 0\n    W = W + a\n    " + value + "\n} |> compute\n"
    let (ja4, _) = checkSrc (fresh "W + b")
    record (provedIn ja4 && ja4.Contains "are followed in order") "residue A4: a value that reads what the body wrote first is judged with the writes followed" ""
    let (ja5, _) = checkSrc (fresh "W * 2 + b")
    record (refusedIn ja5) "residue A5: a false claim whose value reads what the body wrote first is refused" ""    // B. An irrefutable guarded `match` is read as its `if` chain.
    let (jb1, _) = checkSrc "function pick(x, y) where anticomm(x, y) = match x + y with\n    | s if x > y -> x - y\n    | _ -> -(y - x)\nlet r = pick(Float64(5.0), Float64(2.0))\n"
    record (provedIn jb1 && jb1.Contains "by cases") "residue B1: a claim behind a match guard on the pair is PROVED by cases" ""
    let (jb2, _) = checkSrc "function pick(x, y) where anticomm(x, y) = match x + y with\n    | s if x > y -> x * y\n    | _ -> x * y + 1.0\nlet r = pick(Float64(5.0), Float64(2.0))\n"
    record (refusedIn jb2) "residue B2: a false claim behind a match guard is refused" ""
    // C. A proved sign law decides the diagonal of a polynomial body (complex
    //    elements, which the evaluator does not run); a division keeps it open.
    let cx = "let A: Array<Complex128 like Idx<2>> = [complex(1.0, 2.0), complex(3.0, 4.0)]\n"
    let (jc1, _) = checkSrc (cx + "let h = method_for(A, A) <@> lambda(x, y) where anticomm(x, y) -> imag(x * conj(y)) |> compute\n")
    record (provedIn jc1 && jc1.Contains "the diagonal is zero by that law") "residue C1: a complex anticomm polynomial kernel is PROVED, diagonal by the sign law" ""
    let (jc2, _) = checkSrc (cx + "let h = method_for(A, A) <@> lambda(x, y) where anticomm(x, y) -> imag(x * conj(y)) / (1.0 + real(x) * real(y)) |> compute\n")
    record (not (provedIn jc2)) "residue C2: a complex anticomm kernel with a division is not PROVED by the sign law alone" ""
    // D. The all-arity pack rule: a maximum / minimum fold (a selection by one
    //    comparison), a fold whose term is read by the ring normal form (an
    //    inline reduce, implicit lifting), and a wrapper that reads only the
    //    shape of the head.
    let selSrc (name: string) (step: string) =
        "function " + name + "(a: Poly<T^0>) where comm(a) -> T^0 = {\n    match arity(a) with\n    | 1 -> { let head :: tail = a\n             head }\n    | _ -> { let head :: tail = a\n             " + step + " }\n}\nlet A = Float64([1.0, 5.0, 3.0])\nlet r = object_for(" + name + ") <@> (A, A) |> compute\n"
    let (jd1, _) = checkSrc (selSrc "pmax" "if head > pmax(tail) then head else pmax(tail)")
    record (provedIn jd1 && jd1.Contains "all-arity pack-fold template") "residue D1: a maximum fold is PROVED at every arity" ""
    let (jd2, _) = checkSrc (selSrc "pmin" "if pmin(tail) <= head then pmin(tail) else head")
    record (provedIn jd2 && jd2.Contains "all-arity pack-fold template") "residue D2: a minimum fold, the other spelling, is PROVED at every arity" ""
    let (jd3, _) = checkSrc (selSrc "psel" "if head > psel(tail) then head - psel(tail) else psel(tail)")
    record (not (provedIn jd3)) "residue D3: a selection whose arms are not the two compared values is never PROVED" (if refusedIn jd3 then "refused" else "not proved")
    let cprodSrc =
        "function cprod(a: Poly<T^1>) -> T^1 = {\n    match arity(a) with\n    | 1 -> { let h :: t = a\n             h - reduce(h, (+)) / Float64(extents(h)) }\n    | _ -> { let h :: t = a\n             (h - reduce(h, (+)) / Float64(extents(h))) * cprod(t) }\n}\n"
    let (jd4, _) = checkSrc (cprodSrc + "function comoment(a: Poly<T^1>) where comm(a) -> T^0 = {\n    let h :: t = a\n    reduce(cprod(a), (+)) / Float64(extents(h))\n}\n" + dataSrc.Replace("co(x, y)", "comoment(x, y)"))
    record (provedIn jd4 && jd4.Contains "through the wrapper") "residue D4: a comoment with an inline centring that reads the head's shape is PROVED at every arity" ""
    let (jd5, _) = checkSrc (cprodSrc + "function lop(a: Poly<T^1>) where comm(a) -> T^0 = {\n    let h :: t = a\n    reduce(cprod(a), (+)) / reduce(h, (+))\n}\n" + dataSrc.Replace("co(x, y)", "lop(x, y)"))
    record (not (provedIn jd5)) "residue D5: a wrapper that reads the head's cells is never PROVED" (if refusedIn jd5 then "refused" else "not proved")
    // E. A SymIdx / AntisymIdx parameter is sampled as the dense array its
    //    type denotes, the group's law built in.
    let symHead = "type K = Idx<3>\nlet v: Array<Float64 like K> = [1.0, 2.0, 3.0]\n"
    let (je1, _) = checkSrc (symHead + "let S = method_for(v, v) <@> lambda(a, b) where comm(a, b) -> a * b |> compute\nfunction g(x: Array<Float64 like SymIdx<2, K>>, y: Array<Float64 like SymIdx<2, K>>) where comm(x, y) = {\n    let P = method_for(x, y) <@> lambda(a, b) where comm(a, b) -> a * b |> compute\n    P((2 : K), (1 : K), (0 : K), (1 : K))\n}\nlet GS = g(S, S)\n")
    record (refusedIn je1) "residue E1: a false claim on two SymIdx parameters is refused with two symmetric arrays" ""
    let (je2, _) = checkSrc (symHead + "let A = method_for(v, v) <@> lambda(a, b) where anticomm(a, b) -> a - b |> compute\nfunction h(x: Array<Float64 like AntisymIdx<2, K>>, y: Array<Float64 like AntisymIdx<2, K>>) where anticomm(x, y) = x((0 : K), (1 : K)) * y((1 : K), (2 : K)) - y((0 : K), (1 : K)) * x((1 : K), (2 : K))\nlet r = h(A, A)\n")
    record (not (refusedIn je2) && je2.Contains "\"owner\":\"h\",\"claim\":\"anticomm(x, y)\",\"verdict\":\"PROVED\"")
        "residue E2: a true anticomm claim on two AntisymIdx parameters is PROVED, its diagonal evaluated on antisymmetric samples" ""
    // Int32 antisymmetric bodies at the wrap boundary, straight to the evaluator
    // (true under 32-bit wrapping; a 64-bit step anywhere would refute the first).
    let v32 (k: int) : TypedExpr = { Kind = TExprVar ($"x{k}", ids[k], None); Type = i32t; Span = noSpan; IdentityBoundary = false; UnitLeft = false }
    let e32 (k: TypedExprKind) : TypedExpr = { Kind = k; Type = i32t; Span = noSpan; IdentityBoundary = false; UnitLeft = false }
    let lit32 (c: int64) = e32 (TExprLit (LitInt c))
    let diff32 = e32 (TExprBinOp (Elementwise, OpSub, v32 0, v32 1))
    let boundary =
        [ e32 (TExprBinOp (Elementwise, OpMul, diff32, lit32 1073741824L))
          e32 (TExprBinOp (Elementwise, OpMul, diff32, lit32 2147483647L))
          e32 (TExprUnaryOp (OpNeg, e32 (TExprBinOp (Elementwise, OpMul, e32 (TExprBinOp (Elementwise, OpSub, v32 1, v32 0)), lit32 1073741824L))))
          e32 (TExprBinOp (Elementwise, OpSub, e32 (TExprBinOp (Elementwise, OpMul, v32 0, lit32 65536L)), e32 (TExprBinOp (Elementwise, OpMul, v32 1, lit32 65536L)))) ]
        |> List.map (fun body ->
            match Deduce.checkSwapLaw noInline (fun _ v -> v) (fun _ -> Deduce.SampleScalar) id ids[0] ids[1] [] true true (fun _ -> false) body with
            | Deduce.LawRefuted _ -> false
            | _ -> true)
    record (boundary |> List.forall id) "evaluator: Int32 antisymmetric bodies at the wrap boundary are not refused"
        (boundary |> List.map string |> String.concat ", ")
    printFooter blockName [ $"{passed} passed"; $"{failed} failed" ]
    { Block = blockName; Passed = passed; Failed = failed; Skipped = 0; FailedNames = names }
