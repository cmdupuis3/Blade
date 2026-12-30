// The AD transform's shared substrate: traversal plumbing, the math-
// intrinsics whitelists, tiny expression builders, derivative rules, the
// NStmt/Ctx normalization types, error reporting (errMode: grad vs jvp),
// kernel substitution, and statement conversion. Everything later in the
// Grad* chain builds on this file.
module Blade.GradCommon

open Blade.Ast

let internal traverseR (f: 'a -> Result<'b, string>) (xs: 'a list) : Result<'b list, string> =
    let rec go acc rest =
        match rest with
        | [] -> Ok (List.rev acc)
        | x :: tl ->
            match f x with
            | Ok y -> go (y :: acc) tl
            | Error e -> Error e
    go [] xs

/// `traverseR` for effects only: run `f` over every element in order,
/// stopping at the first `Error`.
let internal iterR (f: 'a -> Result<unit, string>) (xs: 'a list) : Result<unit, string> =
    let rec go rest =
        match rest with
        | [] -> Ok ()
        | x :: tl ->
            match f x with
            | Ok _ -> go tl
            | Error e -> Error e
    go xs

/// The Option twin: any element's `None` DECLINES the whole list (the
/// decline discipline `substKern` and the loop-key readers are built on).
let internal traverseO (f: 'a -> 'b option) (xs: 'a list) : 'b list option =
    let rec go acc rest =
        match rest with
        | [] -> Some (List.rev acc)
        | x :: tl ->
            match f x with
            | Some y -> go (y :: acc) tl
            | None -> None
    go [] xs

// Math intrinsics -- the single source of truth (TypeCheck reads these too)

/// Scalar math intrinsics recognized as plain calls (`exp(x)`) when the name
/// is not user-bound. Unary, real-valued, rendered as std::<name> in C++ --
/// except `lgamma` and `digamma`, which render as `blade_rt::<name>`
/// (CodeGen.unaryOpToCpp) because they have no bit-exact interpreter twin in
/// any shared library; see src/cpp/blade_runtime.hpp.
/// Keep in sync with StaticEval.evalBuiltin and derivRule below.
let mathIntrinsics : Set<string> =
    Set.ofList [
        "exp"; "log"; "log10"; "log2"; "log1p"; "expm1"; "sqrt"
        "sin"; "cos"; "tan"
        "sinh"; "cosh"; "tanh"
        "asin"; "acos"; "atan"
        "floor"; "ceil"; "round"; "trunc"; "sign"
        "erf"; "lgamma"; "digamma"
    ]

let isMathIntrinsic (name: string) : bool = Set.contains name mathIntrinsics

/// The intrinsics whose value is a whole number: an integer cast around one is licensed, `Int64(round(x))`.
let roundingIntrinsics : Set<string> = Set.ofList [ "floor"; "ceil"; "round"; "trunc" ]
let isRoundingIntrinsic (name: string) : bool = Set.contains name roundingIntrinsics

/// BINARY math intrinsics -- plain two-argument calls (`atan2(y, x)`) that
/// TypeCheck rewrites to `TExprBinOp (Elementwise, OpMath2 name, ...)` when the
/// name is not user-bound. Deliberately a SEPARATE set from `mathIntrinsics`:
/// that one is documented unary and `TypeCheck.isUnaryIntrinsic` /
/// `etaExpandFunctionKernel` read it for an arity they cannot otherwise
/// recover, so widening it would eta-expand `atan2` to one parameter.
/// Real-only (none has a std::complex overload). The units are
/// TypeCheck.unitRulesForOp's OpMath2 arms: atan2 and log_base answer a number,
/// hypot, min and max a value in their operands' unit. `min` and `max` are the two
/// that integers keep their type through (Ast.OpMinMax).
/// Keep in sync with StaticEval.evalBuiltin, `adjointOf`'s binary-intrinsic
/// arm below, and CodeGen's IRMath2 rendering.
let binaryMathIntrinsics : Set<string> =
    Set.ofList [ "atan2"; "log_base"; "hypot"; "min"; "max" ]

let isBinaryMathIntrinsic (name: string) : bool = Set.contains name binaryMathIntrinsics

/// The two-argument intrinsics that read two values of ONE unit; the others read pure numbers.
let readsOneMagnitude (name: string) : bool = name <> "log_base"

/// TERNARY math intrinsics: `fma(a, b, c)` = a*b + c rounded once. TypeCheck
/// types it as its own TExprFma node (never a binop chain, so no pass can
/// split the fusion). For AD it is exactly a*b + c: d/da = b, d/db = a,
/// d/dc = 1 -- the sweeps below differentiate it through those partials,
/// and the derivative code is ordinary (unfused) arithmetic, which is the
/// right call: a gradient does not need the single rounding, the forward
/// value does. Keep in sync with StaticEval.evalBuiltin's fma arm and the
/// ide `surface` census.
let ternaryMathIntrinsics : Set<string> =
    Set.ofList [ "fma" ]

let isTernaryMathIntrinsic (name: string) : bool = Set.contains name ternaryMathIntrinsics

/// Subset of the intrinsics that have std::complex overloads in <complex>
/// and so are permitted on complex operands (result is complex, same
/// width). exp/log/sqrt and the trig/hyperbolic families qualify; floor/
/// ceil do not (no complex overload, stay real-only and reject complex).
/// Differentiation of complex intrinsics is out of scope.
let complexMathIntrinsics : Set<string> =
    Set.ofList [
        "exp"; "log"; "sqrt"
        "sin"; "cos"; "tan"
        "sinh"; "cosh"; "tanh"
        "asin"; "acos"; "atan"
    ]

let isComplexMathIntrinsic (name: string) : bool = Set.contains name complexMathIntrinsics

// Expression construction helpers. Span-free derivative-synthesis builders:
// `syn` stamps each node with the ambient `synthSpan` (set to the
// differentiated decl's span in expand).
let internal fLit (v: float) = syn (ExprLit (LitFloat v))
/// THE WIDTH A DERIVATIVE IS COMPUTED AT (the owner's decision D4, G480): the
/// width of the differentiated function's own parameters and result --
/// Float64, or Float32 with its cotangents, tangents, seeds, zero buffers and
/// rule coefficients all Float32. One value per
/// synthesis request (`Ctx.Width`), threaded to every generator site; the
/// Float64 record spells exactly what the transform always emitted.
type internal AdWidth =
    { /// The real element type every synthesized float is ascribed.
      Ty: TypeExpr
      /// Its cast spelling, `Float64(e)` / `Float32(e)`.
      Name: string }

let internal adW64 : AdWidth = { Ty = TyFloat64; Name = "Float64" }
let internal adW32 : AdWidth = { Ty = TyFloat32; Name = "Float32" }

/// A float literal ascribed the working width (a zero buffer, a seed): there
/// is no typed operand from which literal-width inference could learn it.
/// Keep ordinary fLit flexible for the scalar derivative simplifiers.
let internal wLit (w: AdWidth) (value: float) = syn (ExprTyped (fLit value, w.Ty))
let internal iLit (n: int64) = syn (ExprLit (LitInt n))
let internal v (name: string) = syn (ExprVar name)
let internal add a b = syn (ExprBinOp (Elementwise, OpAdd, a, b))
let internal sub a b = syn (ExprBinOp (Elementwise, OpSub, a, b))
let internal mul a b = syn (ExprBinOp (Elementwise, OpMul, a, b))
let internal div a b = syn (ExprBinOp (Elementwise, OpDiv, a, b))
let internal pow a b = syn (ExprBinOp (Elementwise, OpCaret, a, b))
let internal neg a = syn (ExprUnaryOp (OpNeg, a))
/// The whole number `l % r` took away, trunc(l / r), as (l - l % r) / r: beside a
/// jump the rounded quotient l / r can lie on the other side of it, and this one
/// belongs to the remainder that was computed. Its unit is l's over r's.
let internal wholeQuotient l r = div (sub l (syn (ExprBinOp (Elementwise, OpMod, l, r)))) r
/// `Float64(e)` (at the working width, `Float32(e)` under a Float32 function) -- the explicit conversion the mixing rule (formalism 2.4)
/// requires where a rule's coefficient may be an integer: the power rule's
/// `e * b^(e - 1)` over an Int exponent `k` is `Float64(k) * b^(Float64(k) - 1.0)`.
/// The identity on a Float64 value; AD differentiates a float-target cast as
/// the identity map (GradSweeps' cast arm). A float literal needs no cast.
let internal asW (w: AdWidth) (e: Expr) =
    match e.Kind with
    | ExprKind.ExprLit (LitFloat _) -> e
    | _ -> syn (ExprApp (syn (ExprVar w.Name), [e]))
let internal call name args = syn (ExprApp (v name, args))

/// The real float width a value is NAMED at by a cast on its arithmetic spine
/// (`Float64(x) * Float64(x)` is Float64), or None when nothing names one
/// (the value is then at the function's own width, every float of the
/// signature being one width). The cast rule of the reverse sweep reads it
/// (G481), and so does the refusal of a local at another width.
let rec internal castWidthOf (e: Expr) : string option =
    match e.Kind with
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar ("Float32" | "Float64" as n) }, [ _ ]) -> Some n
    | ExprKind.ExprBinOp (_, (OpAdd | OpSub | OpMul | OpDiv), l, r) ->
        (match castWidthOf l with
         | Some w -> Some w
         | None -> castWidthOf r)
    | ExprKind.ExprBinOp (_, OpCaret, b, _) -> castWidthOf b
    | ExprKind.ExprUnaryOp (OpNeg, x) | ExprKind.ExprPure x | ExprKind.ExprCompute x -> castWidthOf x
    // An ascription names its width (`let y: Float64 = ...`).
    | ExprKind.ExprTyped (_, (TyFloat64 | TyNamed ("Float64", _))) -> Some "Float64"
    | ExprKind.ExprTyped (_, (TyFloat32 | TyNamed ("Float32", _))) -> Some "Float32"
    | ExprKind.ExprTyped (x, _) -> castWidthOf x
    // An intrinsic computes at its operands' width (`fma`, `atan2`, `sqrt`).
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar f }, args)
        when isMathIntrinsic f || isBinaryMathIntrinsic f || isTernaryMathIntrinsic f ->
        args |> List.tryPick castWidthOf
    | _ -> None

/// The width record a cast name spells, for a rule coefficient built beside
/// a value of that width (the power rule's `Float64(k)` under `Float64(x) ^ k`).
let internal widthNamed (fallback: AdWidth) (name: string option) : AdWidth =
    match name with
    | Some "Float64" -> adW64
    | Some "Float32" -> adW32
    | _ -> fallback
/// `e - 1` in the exponent's OWN numeric type: the power rule's base term
/// `e * b^(e - 1)` must raise `b` by the same ALGORITHM the primal used, and
/// `^` is polymorphic in its exponent (formalism 2.4): Float^Int is the
/// squaring algorithm (`blade_arith::fpowi`), Float^Float is libm pow. The
/// transform sees UNTYPED syntax, so it cannot pick `k - 1` or `e - 1.0`
/// itself -- spelling `Float64(k) - 1.0` for an Int `k` (the old rule) sent
/// every Int-exponent derivative through pow while its primal squared. `e ^ 0`
/// is the one of e's type -- Int^Int is exact (1), Float^Int is fpowi(e, 0) =
/// 1.0 for every e -- so `e - e ^ 0` IS `k - 1` (Int) or `e - 1.0` (Float),
/// decided by the type checker that does know the type. A float literal
/// keeps the plain `- 1.0` (its type is the spelling). Constant: `^` by the
/// literal 0 differentiates to nothing, so a re-differentiation adds no term.
let internal predOf (e: Expr) =
    match e.Kind with
    | ExprKind.ExprLit (LitFloat _) -> sub e (fLit 1.0)
    | _ -> sub e (pow e (iLit 0L))

/// d(b^e)/de = b^e * log(b), with the b = 0 case at its limit 0 (for e > 0;
/// 0^e * log 0 is 0 * -inf = NaN otherwise): guard(b != 0, b^e * log(b)).
/// `guard` rather than if/else so the emitted derivative stays inside both
/// sweeps (ad.jvp(ad.grad(f)) re-differentiates it); a ternary in both
/// lanes, so the untaken b^e * log(b) is never evaluated. The guard sits
/// OUTSIDE the product so the base only ever meets the literal 0.0 -- an
/// active (float) exponent has a float base, since an integer base beneath a
/// float exponent is refused by the mixing rule (BL3020, formalism 2.4)
/// before AD runs. A NaN base is != 0 and stays NaN. A nonzero literal base needs no
/// guard.
let internal powExpPartial (b: Expr) (e: Expr) : Expr =
    let partial = mul (pow b e) (call "log" [b])
    match b.Kind with
    | ExprKind.ExprLit (LitFloat x) when x <> 0.0 -> partial
    | _ -> syn (ExprGuard (syn (ExprBinOp (Elementwise, OpNeq, b, fLit 0.0)), partial))

/// Intrinsics whose derivative is IDENTICALLY ZERO (a.e.), so `derivRule`
/// returning None for them means "contributes nothing", not "unknown". Split
/// out from derivRule's None because those two readings must not be confused:
/// an intrinsic with no rule that is silently treated as zero-derivative
/// yields a WRONG gradient with no diagnostic, which is worse than a refusal.
/// adjointOf refuses anything outside this set that derivRule cannot handle.
let internal zeroDerivIntrinsics : Set<string> = Set.ofList [ "floor"; "ceil"; "round"; "trunc"; "sign" ]

/// d/du of intrinsic(u), as a function of the FORWARD expression u.
/// Returns None for the zero-derivative intrinsics above AND for any
/// intrinsic with no rule yet (`digamma`: its derivative is the trigamma
/// function, which the language does not have) -- adjointOf tells the two
/// apart via zeroDerivIntrinsics and refuses the latter.
let internal derivRule (name: string) (u: Expr) : Expr option =
    match name with
    | "exp" -> Some (call "exp" [u])
    | "log" -> Some (div (fLit 1.0) u)
    // d/du log10(u) = 1/(u ln 10). `log(10.0)` is left symbolic rather than
    // spelled as a decimal so the emitted derivative carries the same rounding
    // as the forward pass's std::log10 base; both back ends constant-fold it.
    | "log10" -> Some (div (fLit 1.0) (mul u (call "log" [fLit 10.0])))
    | "log2" -> Some (div (fLit 1.0) (mul u (call "log" [fLit 2.0])))
    | "log1p" -> Some (div (fLit 1.0) (add (fLit 1.0) u))
    | "expm1" -> Some (call "exp" [u])
    // d/du erf(u) = 2 / sqrt(pi) exp(-u^2)
    | "erf" -> Some (mul (fLit 1.1283791670955126) (call "exp" [neg (mul u u)]))
    | "sqrt" -> Some (div (fLit 1.0) (mul (fLit 2.0) (call "sqrt" [u])))
    | "sin" -> Some (call "cos" [u])
    | "cos" -> Some (neg (call "sin" [u]))
    | "tan" -> Some (div (fLit 1.0) (mul (call "cos" [u]) (call "cos" [u])))
    | "sinh" -> Some (call "cosh" [u])
    | "cosh" -> Some (call "sinh" [u])
    | "tanh" -> Some (sub (fLit 1.0) (mul (call "tanh" [u]) (call "tanh" [u])))
    | "asin" -> Some (div (fLit 1.0) (call "sqrt" [sub (fLit 1.0) (mul u u)]))
    | "acos" -> Some (neg (div (fLit 1.0) (call "sqrt" [sub (fLit 1.0) (mul u u)])))
    | "atan" -> Some (div (fLit 1.0) (add (fLit 1.0) (mul u u)))
    // d/dx log Gamma(x) = psi(x). The chain rule closes here because digamma
    // is itself an intrinsic (blade_rt::digamma), so the emitted adjoint is
    // an ordinary Blade expression the rest of the pipeline already handles.
    // This is what makes gamma / beta / poisson log-likelihoods -- whose
    // normalizers are all lgamma -- differentiable, and so HMC-able.
    | "lgamma" -> Some (call "digamma" [u])
    | _ when Set.contains name zeroDerivIntrinsics -> None
    // digamma is now the frontier: d/dx psi(x) = psi'(x) is trigamma, which
    // the language does not have, so it is REFUSED below rather than silently
    // differentiated to zero. Adding trigamma would move this line, not
    // change the shape of the rule.
    | _ -> None

// Normalized statement model

/// The statement fragment the transform reasons over, after unwrapping
/// spans and desugaring. Assignments keep their surface Expr lhs (a plain
/// var or an element application).
type internal NStmt =
    | NLet of name: string * isMut: bool * value: Expr
    | NAssign of lhs: Expr * rhs: Expr
    | NFor of var: string * lo: Expr * hi: Expr * body: NStmt list
    /// An `if` or a `match`, always a statement of its own (GradBranches lifts
    /// it out of the expression it stands in).
    | NIf of NBranch

/// A choice between arms. Exactly one arm runs, in the primal and in either
/// sweep: a derivative never evaluates a partial of an arm that was not taken
/// (`if x > 0.0 then sqrt(x) else 0.0` at 0 would be 0 * inf).
and internal NBranch =
    { /// The name that holds the taken arm's value, and whether it is `let mut`;
      /// None for a choice between writes.
      Bind: (string * bool) option
      /// The condition of an `if` (a flag's name, once lifted), or the matched value.
      Test: Expr
      IsMatch: bool
      /// An `if` has two: `true` and `_`.
      Arms: NArm list
      /// Reverse mode: the cell this statement writes the arm it takes into, for the
      /// sweep to read instead of deciding again (GradBranches.recordChoices).
      Recorded: Expr option }

and internal NArm =
    { Pattern: Pattern
      Guard: Expr option
      /// Statements of the arm. What they bind is seen in this arm only.
      Body: NStmt list
      Value: Expr option }

/// What a choice tests: the components of a tuple written in place, or one value.
let internal testedParts (b: NBranch) : Expr list =
    match b.Test.Kind with
    | ExprKind.ExprTuple es -> es
    | _ -> [ b.Test ]

/// The expressions of a choice outside its arms' statements.
let internal branchExprs (b: NBranch) : Expr list =
    testedParts b @ (b.Arms |> List.collect (fun a -> Option.toList a.Guard @ Option.toList a.Value))

let internal ifBranch (bind: (string * bool) option) (test: Expr) (yes: NStmt list * Expr option) (no: NStmt list * Expr option) : NStmt =
    let arm p (body, value) = { Pattern = synPat p; Guard = None; Body = body; Value = value }
    NIf { Bind = bind; Test = test; IsMatch = false; Recorded = None
          Arms = [ arm (PatLit (LitBool true)) yes; arm PatWildcard no ] }

/// A choice with its expressions and its arms' statements rewritten; the first refusal ends it.
let internal rebuildBranchR (expr: Expr -> Result<Expr, string>) (stmts: NStmt list -> Result<NStmt list, string>) (b: NBranch) : Result<NBranch, string> =
    let opt o = match o with None -> Ok None | Some e -> expr e |> Result.map Some
    expr b.Test |> Result.bind (fun test ->
    b.Arms
    |> traverseR (fun a ->
        opt a.Guard |> Result.bind (fun g ->
        stmts a.Body |> Result.bind (fun body ->
        opt a.Value |> Result.map (fun value -> { a with Guard = g; Body = body; Value = value }))))
    |> Result.map (fun arms -> { b with Test = test; Arms = arms }))

/// The Option twin of `rebuildBranchR`.
let internal rebuildBranchO (expr: Expr -> Expr option) (stmts: NStmt list -> NStmt list option) (b: NBranch) : NBranch option =
    let lift f x = match f x with Some y -> Ok y | None -> Error ""
    match rebuildBranchR (lift expr) (lift stmts) b with
    | Ok b' -> Some b'
    | Error _ -> None

let internal mapBranch (expr: Expr -> Expr) (stmts: NStmt list -> NStmt list) (b: NBranch) : NBranch =
    { b with
        Test = expr b.Test
        Arms = b.Arms |> List.map (fun a -> { a with Guard = Option.map expr a.Guard; Body = stmts a.Body; Value = Option.map expr a.Value }) }

/// One module-level single-name binding, as the differentiator reads it.
///
/// The VALUE is what pipeline fusion resolves through: `let dbl =
/// object_for(...)` at module level has to be visible when a function body
/// writes `(dbl >>@ inc)`, and a module-level `let calibrate = lambda(x) ->
/// ...` has to be visible as a stage KERNEL (it is neither a `function` nor
/// an intrinsic, so `asKernelLambda` cannot see it any other way).
///
/// The ANNOTATION, where the binding carries one, is what the grouped-peel
/// lowering reads to decide whether a key space is positional (empty groups
/// possible) or dynamically discovered (never empty) -- guessing from an int
/// literal would misread an annotated `Array<Idx<N> like R>` table as
/// dynamic, the one direction that silently NaNs an empty mean.
///
/// One record rather than two parallel maps: they are two projections of the
/// same binding, and building them by two folds is how the position-aware
/// snapshot below and the whole-module map drifted apart on what a rebind
/// does to a stale annotation.
type internal ModuleLet = {
    Value: Expr
    Ty: TypeExpr option
}

type internal Ctx = {
    /// Same-module user function declarations by name.
    Decls: Map<string, FunctionDecl>
    /// Same-module transparent type aliases (unparameterized `type X = T` and
    /// mutual-group members), so `type Speed = Float<mps>` classifies as the
    /// unit-carrying Float it is instead of silently falling to NonDiff.
    TypeAliases: Map<string, TypeExpr>
    /// Module-level value binding names (DeclLet / DeclStatic): reads of these
    /// inside a differentiated body are constant data, not unknown calls.
    ModuleVals: Set<string>
    /// The module-level `let mut` names: the only module bindings a caller
    /// may pass as a `mut` gradient buffer (a plain `let` is BL4005 there),
    /// so the only module storage the reverse sweep can write under a read.
    ModuleMuts: Set<string>
    /// Module-level single-name bindings visible to the body being
    /// differentiated -- a PREFIX snapshot taken at that body's declaration,
    /// so nothing resolves through a `let` declared below it.
    ModuleLets: Map<string, ModuleLet>
    /// The constructors of the program's sum types: in a pattern `Clear` is
    /// written like a variable, and the checker alone could tell them apart.
    Ctors: Set<string>
    /// Fresh-suffix counter, shared across one expand run. A `ref` CELL, not a
    /// `mutable` field: the synthesis loop derives per-request contexts with
    /// `{ ctx with Decls = available }`, and a record copy would duplicate a
    /// mutable field by VALUE -- restarting the numbering each round, so two
    /// synthesis rounds over one module could mint the same `__ck1`/`__gt2`.
    /// The cell is shared by every copy, which is what "shared" has to mean.
    Fresh: int ref
    /// Per-synthesis memo of `normalizeBody`, keyed (callee name, depth).
    /// UNLIKE `Fresh` this is deliberately NOT shared across requests:
    /// `ctxFor` gives each one an empty table, because the normalization of a
    /// callee depends on `Decls` -- and two requests see different prefix
    /// snapshots. Within one request `Decls`, the top-level name, and the
    /// mode are all fixed, which is what makes the key sufficient.
    NormMemo: System.Collections.Generic.Dictionary<string * int, NStmt list * Expr * Map<string, TypeExpr>>
    /// Per-synthesis memo of the arity-poly pack unroller, keyed
    /// (kernel name, arity), holding the SHAPE over canonical slot names.
    /// Same request-scoping rationale as `NormMemo`.
    PackMemo: System.Collections.Generic.Dictionary<string * int, Expr>
    /// The width this request differentiates at (G480): set per request from
    /// the function's declared types (Grad.synthesize*), Float64 otherwise.
    Width: AdWidth
}

/// Every identifier the program being synthesized spells (references and
/// binders, all modules -- NOT the names `fresh` mints: the counters restart per module, so recording them would renumber a second module that spells nothing (Codex 5a8b7b7d)): installed
/// per program, per flow, by `Grad.fuseProgram` and `Grad.expand`
/// (`Grad.programIdentifiers`; null = no program installed, the old
/// numbering). A minted name must never equal one of them, or a
/// synthesized binding would capture a user binding of the same spelling --
/// `let __ck4: A = [2.0]` read by a differentiated step was shadowed by the
/// checkpoint buffer `__ck4` (round 4 wave 9 class-closure review, Codex
/// continuation 5a8b7b7d: value 15131 full tape, 677 checkpointed).
/// LAZY: computed on the first `fresh` of the program, so a program that
/// mints nothing pays nothing.
let internal mintedTaken : System.Threading.AsyncLocal<Lazy<System.Collections.Generic.HashSet<string>> | null> =
    new System.Threading.AsyncLocal<Lazy<System.Collections.Generic.HashSet<string>> | null>()

/// A fresh synthesized name: `prefix` plus the next counter value, skipping
/// every value whose spelling the program already uses (hygiene: a name the
/// user wrote is never minted, so no synthesized binder shadows a user one
/// and no user binder shadows a synthesized one). A program that uses no
/// such spelling gets exactly the names it got before (the counter sees the same values).
let internal fresh (ctx: Ctx) (prefix: string) : string =
    let taken : System.Collections.Generic.HashSet<string> | null = match mintedTaken.Value with null -> null | l -> l.Force ()
    ctx.Fresh.Value <- ctx.Fresh.Value + 1
    match taken with
    | null -> $"{prefix}{ctx.Fresh.Value}"
    | taken ->
        while taken.Contains $"{prefix}{ctx.Fresh.Value}" do
            ctx.Fresh.Value <- ctx.Fresh.Value + 1
        let n = $"{prefix}{ctx.Fresh.Value}"
        n

/// A fresh TAG that later names extend with `_<suffix>` (the inliner's
/// `__in<N>_<local>`): like `fresh`, and also skipping every value some
/// spelled name already extends (`__in5_spare` written by the user keeps the
/// tag `__in5` from being minted).
let internal freshTag (ctx: Ctx) (prefix: string) : string =
    let taken : System.Collections.Generic.HashSet<string> | null = match mintedTaken.Value with null -> null | l -> l.Force ()
    match taken with
    | null -> fresh ctx prefix
    | taken ->
        let clashes (t: string) = taken.Contains t || taken |> Seq.exists (fun n -> n.StartsWith (t + "_"))
        ctx.Fresh.Value <- ctx.Fresh.Value + 1
        while clashes $"{prefix}{ctx.Fresh.Value}" do
            ctx.Fresh.Value <- ctx.Fresh.Value + 1
        let n = $"{prefix}{ctx.Fresh.Value}"
        n

/// The VALUES of the visible module bindings (pipeline fusion's environment).
let internal moduleLetValues (ctx: Ctx) : Map<string, Expr> =
    ctx.ModuleLets |> Map.map (fun _ ml -> ml.Value)

/// The ANNOTATIONS of the visible module bindings that carry one.
let internal moduleLetTys (ctx: Ctx) : Map<string, TypeExpr> =
    ctx.ModuleLets
    |> Map.toSeq
    |> Seq.choose (fun (n, ml) -> ml.Ty |> Option.map (fun t -> (n, t)))
    |> Map.ofSeq

/// PER-PROGRAM synthesis state (gap G193): one value per asynchronous flow,
/// so two programs synthesized concurrently (a host compiling in parallel,
/// `BLADE_TEST_FSHARP_PARALLEL`) never read each other's state. A flow that
/// has not installed one gets a FRESH value of its own on first use (the
/// `declSpansCell` lesson: a default instance shared by every flow would be
/// the old process global again); `expand` installs fresh state per program
/// (installProgramState).
type internal FlowCell<'T when 'T : not struct and 'T : not null>(make: unit -> 'T) =
    let cell = new System.Threading.AsyncLocal<'T | null>()
    member _.Value
        with get () =
            match cell.Value with
            | null ->
                let v = make ()
                cell.Value <- v
                v
            | v -> v
        and set (v: 'T) = cell.Value <- withNull v
    member _.Reset () = cell.Value <- make ()

/// Which transform is currently synthesizing ("grad" | "jvp") -- prefixes
/// every internal error and selects the diagnostic code at the `expand`
/// boundary. Per program (FlowCell, gap G193).
let internal errMode = FlowCell<string>(fun () -> "grad")

/// Is a REVERSE sweep being synthesized (`ad.grad` or `ad.vjp`)? The two share
/// every lowering; only the seed differs.
let internal reverseMode () : bool = errMode.Value <> "jvp"

let internal err (fname: string) (msg: string) : Result<'a, string> =
    Error $"{errMode.Value}({fname}): {msg}"

/// Route selector for the reverse-mode halo stencil rule (docs/plans/
/// structural/02, section 3.3). ON (the default): the map is KEPT and its
/// adjoint is the gather -- one guarded loop per (array, offset) the kernel
/// reads. OFF: the map lowers into the construction loop like any other
/// eager map and its adjoint scatters. The two are the same function; the
/// harness (tests/AccessTests.fs) runs both and compares the outputs
/// byte-for-byte. Read per call, never cached, so that toggle works.
let internal haloGatherEnabled () : bool =
    match Blade.Toolchain.envSwitch Blade.Knobs.adHaloGather with
    | Blade.Toolchain.SwitchOff -> false
    | _ -> true

/// DESTINATION ACCUMULATION in one pass (PM38, round 4 wave 4 B4; rule
/// `ad-gather-fuse v1`). The halo gather above runs ONE loop per (array,
/// offset), each a full read-modify-write pass over the caller's gradient
/// buffer. ON (the default): the taps of one stencil are ONE loop over the
/// input ordinal, each cell taking its taps in the same descending-offset
/// order -- the same parenthesized sum per cell, `((g + a_K1) + a_K0) + ...`,
/// incoming gradient first, so the value is unchanged; one pass instead of K.
/// OFF: the K passes. Read per call; an optimizer gate (opt-diff compares).
let internal adGatherFuseEnabled () : bool =
    match Blade.Toolchain.envSwitch Blade.Knobs.adGatherFuse with
    | Blade.Toolchain.SwitchOff -> false
    | _ -> true

/// Whole sums of a gradient stay folds (GradFolds, rule `ad-fold v1`). OFF:
/// the loops and buffers the sweeps write. Read per call; an optimizer gate.
let internal adFoldEnabled () : bool =
    match Blade.Toolchain.envSwitch Blade.Knobs.adFold with
    | Blade.Toolchain.SwitchOff -> false
    | _ -> true

/// CHECKPOINTED recurrence reverse sweep (PM40, round 4 wave 4 J1; rule
/// `ad-checkpoint v1`, GradSweeps.checkpointCarries). OPT-IN since wave 5
/// (the stop rule: the second review of the replay-input class found three
/// more members, each now declined). `1`/`on`/`auto` = on: a differentiated
/// rank-1 `let rec` whose tape exceeds 4096 cells keeps K = ceil(sqrt(T - 1))
/// -spaced checkpoints and replays each segment from its checkpoint in the
/// descending sweep. Unset/`0`/`off` (or any other text) = the full T-cell
/// tape. An integer k >= 2 = checkpoints every k steps for any tape longer
/// than k + 1 cells (the A/B and witness arm). Read per call; an optimizer
/// gate with the mirror `3`.
type internal AdCheckpointMode =
    | AdCkUnset
    | AdCkOff
    | AdCkAuto
    | AdCkEvery of int

let internal adCheckpointMode () : AdCheckpointMode =
    match Blade.Toolchain.envSwitch Blade.Knobs.adCheckpoint with
    | Blade.Toolchain.SwitchOff -> AdCkOff
    | Blade.Toolchain.SwitchOn -> AdCkAuto
    | Blade.Toolchain.SwitchUnset -> AdCkUnset
    | Blade.Toolchain.SwitchOther t ->
        (match System.Int32.TryParse (t.Trim()) with
         | true, k when k >= 2 -> AdCkEvery k
         | _ when t.Trim().ToLowerInvariant() = "auto" -> AdCkAuto
         | _ -> AdCkOff)

/// DEAD-REPLAY PRUNING in the reverse sweep (PM59, round 4 wave 5 A4; rule
/// `ad-replay-prune v1`). The generic `NFor` adjoint REPLAYS the whole loop
/// body before the body adjoints of each iteration; a replayed statement
/// whose target is a loop-local let or a FRESH function local (a scalar, or
/// an array built by a literal, a fill or a `compute`) that no kept replayed
/// statement, cotangent declaration or adjoint of the iteration reads -- a
/// FIXPOINT over the iterations, so a read in a later iteration's replay
/// keeps it -- is dead work. OPT-IN (the stop rule: the second review of the
/// replay-liveness class found three more members, each now kept): only `1`
/// / `on` prunes; unset / `0` / `off` replays the whole body. Read per call;
/// an optimizer gate with the mirror `1` (opt-diff compares).
type internal AdReplayPruneMode = ArpUnset | ArpOff | ArpOn
let internal adReplayPruneMode () : AdReplayPruneMode =
    match Blade.Toolchain.envSwitch Blade.Knobs.adReplayPrune with
    | Blade.Toolchain.SwitchOn -> ArpOn
    | Blade.Toolchain.SwitchUnset -> ArpUnset
    | _ -> ArpOff

// Kernel-shape refusal wording, spoken by more than one site.
//
// `asKernelLambda` (further down) decides what counts as a kernel and
// returns a `KernelShape` for what it rejected; the WORDING lives here
// because the validation walk answers the same two rejections before that
// function is even in scope. Both strings are pinned by corpus
// `ERROR-CONTAINS` tests, so they are one definition rather than two copies
// that a reworded message could quietly split.

/// A named kernel whose body is a block -- a v1 restriction with a fix.
let internal kernBlockBodyMsg (f: string) : string =
    $"kernel '{f}' has a block body; only expression-bodied named functions are differentiable as kernels (v1)"

/// Anything else in the kernel position of a `<@>`.
let internal kernUnsupportedMsg =
    "differentiating `<@>` supports lambda, reynolds(lambda), named-function, and intrinsic kernels (v1)"

/// Resolve same-module transparent type aliases, depth-capped (an alias
/// cycle is a type error elsewhere; the cap just keeps this total). Defined
/// this early because extent reading, parameter classification, and the map
/// rule all need to see through `type I = Idx<3>`.
let internal resolveTy (ctx: Ctx) (t: TypeExpr) : TypeExpr =
    let rec go d t =
        if d > 8 then t
        else
            match t with
            | TyNamed (n, []) ->
                (match Map.tryFind n ctx.TypeAliases with
                 | Some body -> go (d + 1) body
                 | None -> t)
            | _ -> t
    go 0 t

/// `arrayLiteralExtents` after alias resolution on the element and index
/// slots, so `Array<Float like I>` with `type I = Idx<3>` reads as extent 3.
let internal resolveArrayTy (ctx: Ctx) (t: TypeExpr) : TypeExpr =
    match resolveTy ctx t with
    | TyArray (elem, idxs) -> TyArray (resolveTy ctx elem, idxs |> List.map (resolveTy ctx))
    | other -> other

/// Does any of `names` occur anywhere in `e`? EXHAUSTIVE over the grammar,
/// on purpose: `mentionsAnyOf` answers TRUE for every node it has no arm for,
/// which would make the residual check below refuse any body that so much as
/// contains a `group_keys` call. Shadowing is ignored -- the names asked
/// about are the peel's own bindings, so a false positive costs a refusal
/// while a missed use would leave a name dangling, which typecheck says
/// loudly. Anything genuinely leaf-shaped answers false, listed by name so a
/// new grammar node shows up as an incomplete-match warning instead of
/// silently defaulting either way.
let rec internal mentionsDeep (names: Set<string>) (e: Expr) : bool =
    let m = mentionsDeep names
    let any = List.exists m
    let opt o = match o with Some x -> m x | None -> false
    match e.Kind with
    | ExprKind.ExprVar n -> Set.contains n names
    | ExprKind.ExprBinOp (_, _, l, r) -> m l || m r
    | ExprKind.ExprUnaryOp (_, i) -> m i
    | ExprKind.ExprApp (f, args) -> m f || any args
    | ExprKind.ExprTupleIndex (t, i) -> m t || m i
    | ExprKind.ExprField (t, _) -> m t
    | ExprKind.ExprLambda (ps, _, b) -> (ps |> List.exists (fun p -> opt p.Default)) || m b
    | ExprKind.ExprLet (bnd, b) -> m bnd.Value || m b
    | ExprKind.ExprMatch (s, cases) ->
        m s || (cases |> List.exists (fun c -> opt c.Guard || m c.Body))
    | ExprKind.ExprIf (c, t, f) -> m c || m t || m f
    | ExprKind.ExprTuple es | ExprKind.ExprArrayLit es | ExprKind.ExprStack es
    | ExprKind.ExprSequence es | ExprKind.ExprZip es | ExprKind.ExprMethodFor es
    | ExprKind.ExprGroupKeys es -> any es
    | ExprKind.ExprAlign (es, _) | ExprKind.ExprJoin (es, _) -> any es
    | ExprKind.ExprBlock (ss, fe) -> (ss |> List.exists (stmtMentionsDeep names)) || opt fe
    | ExprKind.ExprObjectFor k -> m k
    | ExprKind.ExprDotDot (l, h) | ExprKind.ExprSubset (l, _, h) -> m l || m h
    | ExprKind.ExprHalo (_, o) -> m o
    | ExprKind.ExprPure i | ExprKind.ExprCompute i | ExprKind.ExprRead i
    | ExprKind.ExprRank i | ExprKind.ExprUnique i | ExprKind.ExprGroupBucket i
    | ExprKind.ExprExtents i | ExprKind.ExprStatic i | ExprKind.ExprTyped (i, _)
    | ExprKind.ExprTranspose (i, _, _) | ExprKind.ExprDecompact (i, _)
    | ExprKind.ExprPartialApp (_, i, _) | ExprKind.ExprReynolds (i, _) -> m i
    | ExprKind.ExprGuard (l, r) | ExprKind.ExprReplicate (l, r) | ExprKind.ExprMask (l, r)
    | ExprKind.ExprCompound (l, r) | ExprKind.ExprSparse (l, r)
    | ExprKind.ExprIntersect (l, r) | ExprKind.ExprUnion (l, r)
    | ExprKind.ExprContains (l, r) | ExprKind.ExprGroupBy (l, r)
    | ExprKind.ExprSort (l, r) | ExprKind.ExprGram (l, r)
    | ExprKind.ExprAssign (l, r) -> m l || m r
    | ExprKind.ExprGramApply (a, b, x) -> m a || m b || m x
    | ExprKind.ExprReduce (a, k, i, ax) -> m a || m k || opt i || opt ax
    | ExprKind.ExprStruct (_, fields, spread) ->
        (fields |> List.exists (fun (_, fe) -> m fe)) || opt spread
    | ExprKind.ExprFor (src, _, k) ->
        (match src with
         | ForArrays (es, inc) -> any es || opt inc
         | ForKernel k2 -> m k2)
        || opt k
    | ExprKind.ExprRecArray d ->
        m d.SliceExpr || (match d.SeedArm with Some (_, se) -> m se | None -> false)
        || (match d.Guard with Some g -> m g | None -> false)
    | ExprKind.ExprLit _ | ExprKind.ExprWildcard | ExprKind.ExprQualified _
    | ExprKind.ExprRange _ | ExprKind.ExprReverse _ | ExprKind.ExprArity _
    | ExprKind.ExprNth | ExprKind.ExprZero | ExprKind.ExprSection _ -> false

and internal stmtMentionsDeep (names: Set<string>) (s: Stmt) : bool =
    match s with
    | StmtSpanned (inner, _) -> stmtMentionsDeep names inner
    | StmtLet b -> mentionsDeep names b.Value
    | StmtExpr ex -> mentionsDeep names ex
    | StmtAssign (l, _, r) -> mentionsDeep names l || mentionsDeep names r
    | StmtForIn (_, r, body) ->
        mentionsDeep names r || (body |> List.exists (stmtMentionsDeep names))

/// EVERY variable name occurring anywhere in `e`. `mentionsDeep`'s dual: same
/// exhaustive coverage, same deliberate blindness to inner binders. Callers
/// that need the FREE names subtract their own binders; a name an inner lambda
/// rebinds is still reported, which over-reports and therefore over-taints --
/// the direction that costs a refusal rather than a silent zero.
let rec internal allVarsDeep (e: Expr) : Set<string> =
    let any (es: Expr list) = es |> List.fold (fun acc x -> Set.union acc (allVarsDeep x)) Set.empty
    let opt o = match o with Some x -> allVarsDeep x | None -> Set.empty
    match e.Kind with
    | ExprKind.ExprVar n -> Set.singleton n
    | ExprKind.ExprBinOp (_, _, l, r) -> any [l; r]
    | ExprKind.ExprUnaryOp (_, i) -> allVarsDeep i
    | ExprKind.ExprApp (f, args) -> Set.union (allVarsDeep f) (any args)
    | ExprKind.ExprTupleIndex (t, i) -> any [t; i]
    | ExprKind.ExprField (t, _) -> allVarsDeep t
    | ExprKind.ExprLambda (ps, _, b) ->
        Set.union (ps |> List.fold (fun acc p -> Set.union acc (opt p.Default)) Set.empty) (allVarsDeep b)
    | ExprKind.ExprLet (bnd, b) -> any [bnd.Value; b]
    | ExprKind.ExprMatch (s, cases) ->
        cases |> List.fold (fun acc c -> Set.union acc (Set.union (opt c.Guard) (allVarsDeep c.Body)))
                           (allVarsDeep s)
    | ExprKind.ExprIf (c, t, f) -> any [c; t; f]
    | ExprKind.ExprTuple es | ExprKind.ExprArrayLit es | ExprKind.ExprStack es
    | ExprKind.ExprSequence es | ExprKind.ExprZip es | ExprKind.ExprMethodFor es
    | ExprKind.ExprGroupKeys es -> any es
    | ExprKind.ExprAlign (es, _) | ExprKind.ExprJoin (es, _) -> any es
    | ExprKind.ExprBlock (ss, fe) ->
        ss |> List.fold (fun acc s -> Set.union acc (stmtAllVarsDeep s)) (opt fe)
    | ExprKind.ExprObjectFor k -> allVarsDeep k
    | ExprKind.ExprDotDot (l, h) | ExprKind.ExprSubset (l, _, h) -> any [l; h]
    | ExprKind.ExprHalo (_, o) -> allVarsDeep o
    | ExprKind.ExprPure i | ExprKind.ExprCompute i | ExprKind.ExprRead i
    | ExprKind.ExprRank i | ExprKind.ExprUnique i | ExprKind.ExprGroupBucket i
    | ExprKind.ExprExtents i | ExprKind.ExprStatic i | ExprKind.ExprTyped (i, _)
    | ExprKind.ExprTranspose (i, _, _) | ExprKind.ExprDecompact (i, _)
    | ExprKind.ExprPartialApp (_, i, _) | ExprKind.ExprReynolds (i, _) -> allVarsDeep i
    | ExprKind.ExprGuard (l, r) | ExprKind.ExprReplicate (l, r) | ExprKind.ExprMask (l, r)
    | ExprKind.ExprCompound (l, r) | ExprKind.ExprSparse (l, r)
    | ExprKind.ExprIntersect (l, r) | ExprKind.ExprUnion (l, r)
    | ExprKind.ExprContains (l, r) | ExprKind.ExprGroupBy (l, r)
    | ExprKind.ExprSort (l, r) | ExprKind.ExprGram (l, r)
    | ExprKind.ExprAssign (l, r) -> any [l; r]
    | ExprKind.ExprGramApply (a, b, x) -> any [a; b; x]
    | ExprKind.ExprReduce (a, k, i, ax) -> Set.union (any [a; k]) (Set.union (opt i) (opt ax))
    | ExprKind.ExprStruct (_, fields, spread) ->
        fields |> List.fold (fun acc (_, fe) -> Set.union acc (allVarsDeep fe)) (opt spread)
    | ExprKind.ExprFor (src, _, k) ->
        Set.union
            (match src with
             | ForArrays (es, inc) -> Set.union (any es) (opt inc)
             | ForKernel k2 -> allVarsDeep k2)
            (opt k)
    | ExprKind.ExprRecArray d ->
        Set.unionMany
            [ allVarsDeep d.SliceExpr
              (match d.SeedArm with Some (_, se) -> allVarsDeep se | None -> Set.empty)
              (match d.Guard with Some g -> allVarsDeep g | None -> Set.empty) ]
    | ExprKind.ExprLit _ | ExprKind.ExprWildcard | ExprKind.ExprQualified _
    | ExprKind.ExprRange _ | ExprKind.ExprReverse _ | ExprKind.ExprArity _
    | ExprKind.ExprNth | ExprKind.ExprZero | ExprKind.ExprSection _ -> Set.empty

and internal stmtAllVarsDeep (s: Stmt) : Set<string> =
    match s with
    | StmtSpanned (inner, _) -> stmtAllVarsDeep inner
    | StmtLet b -> allVarsDeep b.Value
    | StmtExpr ex -> allVarsDeep ex
    | StmtAssign (l, _, r) -> Set.union (allVarsDeep l) (allVarsDeep r)
    | StmtForIn (_, r, body) ->
        body |> List.fold (fun acc s2 -> Set.union acc (stmtAllVarsDeep s2)) (allVarsDeep r)

/// Capture-avoiding substitution: `name := repl`, over kernel bodies
/// (fusion, the map rule, kernel-body calls) and over the recursive-array
/// lowering's slices and seed arms.
///
/// This is the file's ONLY substitution walker, and its catch-all is
/// `None` -- DECLINE, never "return the node unchanged". A form it does not
/// might contain a live occurrence of `name`, and quietly leaving that
/// occurrence behind is how a fusion turns into a wrong answer (or, more
/// often, a baffling BL2001 far from here). Forms that BIND names
/// (`ExprLambda` that does not shadow, `let`, blocks, matches, `for`,
/// recursive arrays) also decline: `repl` is a whole kernel body carrying
/// free captures, and proving those survive a binder is not worth it for
/// shapes no kernel actually uses.
let rec internal substKernMany (subs: Map<string, Expr>) (e: Expr) : Expr option =
    let s = substKernMany subs
    let re k = Some (inheritSpan e k)
    let s1 mk a = s a |> Option.bind (fun a' -> re (mk a'))
    let s2 mk a b =
        match s a, s b with
        | Some a', Some b' -> re (mk a' b')
        | _ -> None
    let sList (xs: Expr list) = traverseO s xs
    let sOpt (x: Expr option) =
        match x with
        | None -> Some None
        | Some a -> s a |> Option.map Some
    match e.Kind with
    | ExprKind.ExprVar n when Map.containsKey n subs -> Some subs[n]
    // leaves: nothing to rewrite, nothing to miss
    | ExprKind.ExprVar _ | ExprKind.ExprLit _ | ExprKind.ExprWildcard
    | ExprKind.ExprQualified _ | ExprKind.ExprRange _ | ExprKind.ExprReverse _
    | ExprKind.ExprNth | ExprKind.ExprZero | ExprKind.ExprSection _
    | ExprKind.ExprArity _ -> Some e
    | ExprKind.ExprBinOp (m, op, l, r) -> s2 (fun a b -> ExprBinOp (m, op, a, b)) l r
    | ExprKind.ExprUnaryOp (op, i) -> s1 (fun a -> ExprUnaryOp (op, a)) i
    | ExprKind.ExprApp (f, args) ->
        match s f, sList args with
        | Some f', Some args' -> re (ExprApp (f', args'))
        | _ -> None
    | ExprKind.ExprTupleIndex (t, i) -> s2 (fun a b -> ExprTupleIndex (a, b)) t i
    | ExprKind.ExprField (x, f) -> s1 (fun a -> ExprField (a, f)) x
    | ExprKind.ExprIf (c, t, f) ->
        match s c, s t, s f with
        | Some c', Some t', Some f' -> re (ExprIf (c', t', f'))
        | _ -> None
    | ExprKind.ExprTuple es -> sList es |> Option.bind (fun es' -> re (ExprTuple es'))
    | ExprKind.ExprArrayLit es -> sList es |> Option.bind (fun es' -> re (ExprArrayLit es'))
    | ExprKind.ExprMethodFor ops -> sList ops |> Option.bind (fun o -> re (ExprMethodFor o))
    | ExprKind.ExprObjectFor k -> s1 (fun a -> ExprObjectFor a) k
    | ExprKind.ExprDotDot (l, h) -> s2 (fun a b -> ExprDotDot (a, b)) l h
    | ExprKind.ExprHalo (t, offs) -> s1 (fun a -> ExprHalo (t, a)) offs
    | ExprKind.ExprZip es -> sList es |> Option.bind (fun es' -> re (ExprZip es'))
    | ExprKind.ExprAlign (es, spec) -> sList es |> Option.bind (fun es' -> re (ExprAlign (es', spec)))
    | ExprKind.ExprStack es -> sList es |> Option.bind (fun es' -> re (ExprStack es'))
    | ExprKind.ExprJoin (es, d) -> sList es |> Option.bind (fun es' -> re (ExprJoin (es', d)))
    | ExprKind.ExprSubset (a, d, rng) -> s2 (fun x y -> ExprSubset (x, d, y)) a rng
    | ExprKind.ExprSequence es -> sList es |> Option.bind (fun es' -> re (ExprSequence es'))
    | ExprKind.ExprGroupKeys es -> sList es |> Option.bind (fun es' -> re (ExprGroupKeys es'))
    | ExprKind.ExprPure i -> s1 (fun a -> ExprPure a) i
    | ExprKind.ExprCompute i -> s1 (fun a -> ExprCompute a) i
    | ExprKind.ExprRead i -> s1 (fun a -> ExprRead a) i
    | ExprKind.ExprGuard (c, b) -> s2 (fun a b2 -> ExprGuard (a, b2)) c b
    | ExprKind.ExprReplicate (c, b) -> s2 (fun a b2 -> ExprReplicate (a, b2)) c b
    | ExprKind.ExprReynolds (k, anti) -> s1 (fun a -> ExprReynolds (a, anti)) k
    | ExprKind.ExprTyped (i, t) -> s1 (fun a -> ExprTyped (a, t)) i
    | ExprKind.ExprRank i -> s1 (fun a -> ExprRank a) i
    | ExprKind.ExprMask (a, p) -> s2 (fun x y -> ExprMask (x, y)) a p
    | ExprKind.ExprCompound (d, m) -> s2 (fun x y -> ExprCompound (x, y)) d m
    | ExprKind.ExprSparse (vs, ks) -> s2 (fun x y -> ExprSparse (x, y)) vs ks
    | ExprKind.ExprIntersect (a, b) -> s2 (fun x y -> ExprIntersect (x, y)) a b
    | ExprKind.ExprUnion (a, b) -> s2 (fun x y -> ExprUnion (x, y)) a b
    | ExprKind.ExprUnique a -> s1 (fun x -> ExprUnique x) a
    | ExprKind.ExprContains (a, x) -> s2 (fun p q -> ExprContains (p, q)) a x
    | ExprKind.ExprGroupBy (vs, g) -> s2 (fun x y -> ExprGroupBy (x, y)) vs g
    | ExprKind.ExprGroupBucket g -> s1 (fun x -> ExprGroupBucket x) g
    | ExprKind.ExprSort (a, k) -> s2 (fun x y -> ExprSort (x, y)) a k
    | ExprKind.ExprReduce (a, k, init, axes) ->
        match s a, s k, sOpt init, sOpt axes with
        | Some a', Some k', Some i', Some x' -> re (ExprReduce (a', k', i', x'))
        | _ -> None
    | ExprKind.ExprTranspose (a, d1, d2) -> s1 (fun x -> ExprTranspose (x, d1, d2)) a
    | ExprKind.ExprDecompact (a, d) -> s1 (fun x -> ExprDecompact (x, d)) a
    | ExprKind.ExprGram (l, r) -> s2 (fun x y -> ExprGram (x, y)) l r
    | ExprKind.ExprGramApply (l, r, x) ->
        (match s l, s r, s x with
         | Some l', Some r', Some x' -> re (ExprGramApply (l', r', x'))
         | _ -> None)
    | ExprKind.ExprExtents a -> s1 (fun x -> ExprExtents x) a
    | ExprKind.ExprPartialApp (op, x, isLeft) -> s1 (fun a -> ExprPartialApp (op, a, isLeft)) x
    | ExprKind.ExprAssign (l, r) -> s2 (fun x y -> ExprAssign (x, y)) l r
    | ExprKind.ExprStatic i -> s1 (fun a -> ExprStatic a) i
    | ExprKind.ExprStruct (n, fields, spread) ->
        let fs = fields |> traverseO (fun (fn, fv) -> s fv |> Option.map (fun y -> (fn, y)))
        match fs, sOpt spread with
        | Some fs', Some sp' -> re (ExprStruct (n, fs', sp'))
        | _ -> None
    // A lambda that SHADOWS the names is already correct as written. It must
    // shadow ALL of them: a lambda hiding one substitution but not another is
    // exactly what one-at-a-time substitution declines at, on the pass for
    // the name it does not hide, so the multi-name walk has to decline too.
    | ExprKind.ExprLambda (ps, _, _) when
        subs |> Map.forall (fun n _ -> ps |> List.exists (fun p -> p.Name = n)) -> Some e
    // everything else -- binders, blocks, matches, loop forms, and anything
    // added to the grammar after this was written -- declines.
    | _ -> None

/// The one-name spelling, which is what most callers want.
let internal substKern (name: string) (repl: Expr) (e: Expr) : Expr option =
    substKernMany (Map.ofList [(name, repl)]) e

/// Substitute `pname := repl` into a KERNEL-SHAPED body -- either a kernel
/// parameter meeting its indexed read (the map rule) or a callee parameter
/// meeting its argument (the kernel-body call rule) -- refusing rather than
/// half-substituting.
///
/// `substKern` is the substitution: its catch-all DECLINES, so it never
/// leaves a live occurrence behind and never crosses a binder it cannot
/// prove safe, which is exactly the alpha-safety both callers need. A
/// decline is only interesting when the name actually occurs, though, and
/// `mentionsDeep` (exhaustive over the grammar, shadowing ignored) decides
/// that: a body that never mentions the parameter passes through untouched,
/// so a kernel whose body merely CONTAINS an unrelated inner lambda is not
/// refused for it.
///
/// The predecessor here was a fragment walker whose catch-all silently
/// returned the node unchanged -- which meant a parameter used inside a
/// `reduce`, an `extents`, or any other form it lacked an arm for was left
/// dangling in the emitted tangent lambda, surfacing as an unbound-name type
/// error far from the cause. Refusing by name is the whole improvement.
let internal substParam (fname: string) (pname: string) (repl: Expr) (body: Expr) : Result<Expr, string> =
    if not (mentionsDeep (Set.singleton pname) body) then Ok body
    else
        match substKern pname repl body with
        | Some b -> Ok b
        | None ->
            err fname $"cannot substitute '{pname}' into the kernel body: a binder or an unsupported form stands between the parameter and its use, so the substitution cannot be proved capture-free"

/// The same substitution for a whole batch, in ONE walk instead of one walk
/// per name. The pack unroller peels a `head :: tail` one element at a time
/// and used to substitute each peeled head separately, which is a walk per
/// element over a body that grows with the arity.
///
/// Simultaneous and sequential agree here because no replacement mentions
/// another batch member's name: the unroller's replacements are the pack's
/// own expanded parameters (compiler-fresh) and the apply site's arguments
/// (written before those names existed).
///
/// The `occurring` filter is `substParam`'s "not mentioned, nothing to do"
/// skip, computed once for the batch rather than per name -- and it is what
/// makes the two agree on DECLINES too, since both then act on exactly the
/// mentioned names. On a decline the one-at-a-time fold runs after all, for
/// its message alone: `substKern`'s refusal is structural and cannot say
/// which name it gave up on.
let internal substParamMany (fname: string) (subs: (string * Expr) list) (body: Expr)
    : Result<Expr, string> =
    let occurring = allVarsDeep body
    let live = subs |> List.filter (fun (n, _) -> Set.contains n occurring)
    if List.isEmpty live then Ok body
    else
        match substKernMany (Map.ofList live) body with
        | Some b -> Ok b
        | None ->
            subs |> List.fold (fun acc (nm, repl) -> acc |> Result.bind (substParam fname nm repl))
                              (Ok body)

// Body -> NStmt conversion

/// The ARRAY annotations of the user lets of the function being
/// differentiated (gap G187, round 4 wave 6): `NStmt` has no annotation
/// field, so `let sin: A = [10, 20, 30]` reached the synthesized derivative
/// as an ANONYMOUS array -- and a computed read of a NAMED index slot lost
/// its formalism 3.10 guard (BL8006) in `f__grad` while the primal kept it.
/// Keyed by the binding NAME (normalization rebuilds the value expressions,
/// so their identity is no key) and by the differentiated function, so a
/// nested synthesis neither clears nor feeds this one. `normalizeBody` hands
/// back the annotations of the body it converted, an inlined callee's under
/// the names the splice gave them (G269); a name let twice in one body is
/// ambiguous and has none. The driver installs them (`setLetAnnotations`) and
/// names the owner before it emits.
/// Per program, like errMode (FlowCell, gap G193): it was a process global
/// keyed by function NAME, so two concurrent syntheses of same-named
/// functions could read each other's annotations.
let internal letAnnotations =
    FlowCell<System.Collections.Generic.Dictionary<string * string, TypeExpr>>(fun () ->
        System.Collections.Generic.Dictionary<string * string, TypeExpr>())
let internal letAnnotationOwner = FlowCell<string>(fun () -> "")
let internal resetLetAnnotations (fname: string) =
    let d = letAnnotations.Value
    for k in List.ofSeq d.Keys do
        if fst k = fname then d.Remove k |> ignore
let internal setLetAnnotations (fname: string) (annotations: Map<string, TypeExpr>) =
    for KeyValue (name, ty) in annotations do letAnnotations.Value[(fname, name)] <- ty
/// The array type the let `name` of the function being synthesized was given.
let internal letArrayAnnotation (ctx: Ctx) (fname: string) (name: string) : TypeExpr option =
    match letAnnotations.Value.TryGetValue ((fname, name)) with
    | true, ty when (match resolveTy ctx ty with TyArray _ -> true | _ -> false) -> Some ty
    | _ -> None
let internal restoredLetAnnotation (name: string) : TypeExpr option =
    match letAnnotations.Value.TryGetValue ((letAnnotationOwner.Value, name)) with
    | true, ty -> Some ty
    | _ -> None
/// Fresh per-program synthesis state for the current flow (`expand`).
let internal installProgramState () =
    errMode.Reset ()
    letAnnotations.Reset ()
    letAnnotationOwner.Reset ()

/// Do literals alone decide the numeric type of `e`? (`0.5`, `-1.0 / 3.0`,
/// `sqrt(2.0)`, an `if` or `match` whose every arm is one.) A name, an array
/// read, a cast, an ascription and a user call carry a type of their own.
let rec internal literalDecides (e: Expr) : bool =
    match e.Kind with
    | ExprKind.ExprLit (LitInt _ | LitFloat _) -> true
    | ExprKind.ExprUnaryOp (OpNeg, x) -> literalDecides x
    | ExprKind.ExprBinOp (_, (OpAdd | OpSub | OpMul | OpDiv | OpMod | OpCaret), l, r) -> literalDecides l && literalDecides r
    | ExprKind.ExprIf (_, t, f) -> literalDecides t && literalDecides f
    | ExprKind.ExprMatch (_, cases) -> not cases.IsEmpty && cases |> List.forall (fun c -> literalDecides c.Body)
    | ExprKind.ExprBlock (_, Some final) -> literalDecides final
    | ExprKind.ExprLet (_, body) -> literalDecides body
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar f }, args)
        when isMathIntrinsic f || isBinaryMathIntrinsic f || isTernaryMathIntrinsic f ->
        not args.IsEmpty && List.forall literalDecides args
    | _ -> false

/// The flag of an `if`, bound ahead of it (GradBranches): `__if4`, or `__in2___if4`
/// in an inlined body.
let internal isFlagLet (name: string) : bool =
    name.StartsWith "__if" || (name.StartsWith "__in" && name.Contains "___if")

/// An `if` or a `match` as written: what it tests, whether it is a `match`, its
/// arms, and what an ascription or a `compute` around it makes of each arm's value.
type internal SurfaceChoice =
    { Tested: Expr
      Matches: bool
      Cases: MatchCase list
      Wrap: Expr -> Expr }

/// The choice `e` is. One that literals alone decide the type of
/// (`if c then 1.0 else 2.0`) is not taken apart: it has no derivative, and a name
/// for it would lose the width its surroundings give it.
let rec internal (|ChoiceValue|_|) (e: Expr) : SurfaceChoice option =
    let arm p (body: Expr) : MatchCase = { Pattern = inheritPatSpan (synPat PatWildcard) p; Guard = None; Body = body }
    match e.Kind with
    | _ when literalDecides e -> None
    | ExprKind.ExprIf (c, t, f) ->
        Some { Tested = c; Matches = false; Cases = [ arm (PatLit (LitBool true)) t; arm PatWildcard f ]; Wrap = id }
    | ExprKind.ExprMatch (scrutinee, cases) when not cases.IsEmpty ->
        Some { Tested = scrutinee; Matches = true; Cases = cases; Wrap = id }
    | ExprKind.ExprTyped (ChoiceValue c, t) -> Some { c with Wrap = fun x -> inheritSpan e (ExprTyped (c.Wrap x, t)) }
    | ExprKind.ExprCompute (ChoiceValue c) -> Some { c with Wrap = fun x -> inheritSpan e (ExprCompute (c.Wrap x)) }
    | _ -> None

/// The statements of an arm and its value.
let internal armParts (e: Expr) : Stmt list * Expr option =
    match e.Kind with
    | ExprKind.ExprBlock (ss, fin) -> (ss, fin)
    | _ -> ([], Some e)

let internal armOfParts (at: Expr) (ss: Stmt list, fin: Expr option) : Expr =
    match ss, fin with
    | [], Some e -> e
    | _ -> inheritSpan at (ExprBlock (ss, fin))

let internal choiceExpr (at: Expr) (tested: Expr) (matches: bool) (cases: MatchCase list) : Expr =
    match matches, cases with
    | false, [ t; f ] -> inheritSpan at (ExprIf (tested, t.Body, f.Body))
    | _ -> inheritSpan at (ExprMatch (tested, cases))

/// A statement whose arms hold statements: a `let` of a choice, or a choice between
/// writes. Its arms, and the statement with other arms in their place.
let internal (|ChoiceStmt|_|) (s: Stmt) : ((Stmt list * Expr option) list * ((Stmt list * Expr option) list -> Stmt)) option =
    let parts (c: SurfaceChoice) =
        c.Cases |> List.map (fun k -> (let (ss, fin) = armParts k.Body in (ss, Option.map c.Wrap fin)))
    let rebuilt (at: Expr) (c: SurfaceChoice) arms =
        choiceExpr at c.Tested c.Matches (List.map2 (fun (k: MatchCase) a -> { k with Body = armOfParts k.Body a }) c.Cases arms)
    let writes (e: Expr) (c: SurfaceChoice) = Some (parts c, fun arms -> StmtExpr (rebuilt e c arms))
    match s with
    | StmtLet ({ Value = ChoiceValue c } as b) -> Some (parts c, fun arms -> StmtLet { b with Value = rebuilt b.Value c arms })
    | StmtExpr ({ Kind = ExprKind.ExprMatch (m, cases) } as e) -> writes e { Tested = m; Matches = true; Cases = cases; Wrap = id }
    | StmtExpr ({ Kind = ExprKind.ExprIf (c, t, f) } as e) ->
        let arm body : MatchCase = { Pattern = synPat PatWildcard; Guard = None; Body = body }
        writes e { Tested = c; Matches = false; Cases = [ arm t; arm f ]; Wrap = id }
    | _ -> None

/// The statement lists nested in `s`: a loop's body, a choice's arms.
let internal nestedStmts (s: Stmt) : Stmt list list =
    match unwrapStmt s with
    | StmtForIn (_, _, body) -> [ body ]
    // (an arm that ends in a write carries it as its last expression)
    | ChoiceStmt (arms, _) -> arms |> List.map (fun (ss, fin) -> ss @ (fin |> Option.map StmtExpr |> Option.toList))
    | _ -> []

/// `note`: told every let bound, with the annotation `toStmts` is to restore.
let rec internal convertStmts (fname: string) (note: string -> TypeExpr option -> unit) (stmts: Stmt list) : Result<NStmt list, string> =
    let one stmt : Result<NStmt list, string> =
        match unwrapStmt stmt with
        | StmtSpanned _ -> err fname "internal: unwrapStmt left a span"
        | StmtLet { Pattern = { Kind = PatternKind.PatVar _ }; Value = ChoiceValue _ } as s -> convertChoice fname note s
        | StmtLet binding ->
            match binding.Pattern.Kind with
            | PatternKind.PatVar name ->
                let isMut = (binding.Mutability = BindMut)
                // NStmt has no annotation field. Keep scalar width context
                // on the value so replaying an explicitly wide literal does
                // not silently make the primal narrow under smaller defaults.
                let value =
                    match binding.Type with
                    | Some ((TyFloat32 | TyFloat64 | TyInt32 | TyInt64 | TyComplex64 | TyComplex128) as ty)
                    | Some (TyNamed (("Float32" | "Float64" | "Int32" | "Int64" | "Nat" | "Nat32" | "Nat64" | "Complex64" | "Complex128"), []) as ty) ->
                        inheritSpan binding.Value (ExprTyped (binding.Value, ty))
                    | _ -> binding.Value
                // an ARRAY annotation (written or through a type alias) is
                // restored on the emitted let by `toStmts` (G187); scalar
                // ones ride the value above, and a literal's is restored too
                // (the let then declares it, whatever name it is given)
                note name (match binding.Type with
                           | Some (TyArray _ as ty) -> Some ty
                           | Some (TyFloat32 | TyFloat64 | TyInt32 | TyInt64 | TyNamed (("Float32" | "Float64" | "Int32" | "Int64" | "Nat" | "Nat32" | "Nat64"), _) as ty)
                               when literalDecides binding.Value -> Some ty
                           | Some (TyNamed (_, []) as ty) when (match value.Kind with ExprKind.ExprTyped _ -> false | _ -> true) -> Some ty
                           | _ -> None)
                Ok [ NLet (name, isMut, value) ]
            | _ -> err fname "tuple/struct patterns in let are not differentiable (v1), but for a tuple written in place, `let (a, b) = (x, y)`; bind names individually"
        | StmtExpr { Kind = ExprKind.ExprAssign (lhs, rhs) } ->
            Ok [ NAssign (lhs, rhs) ]
        | StmtAssign (lhs, op, rhs) ->
            // Defensive: the parser emits ExprAssign, but normalize
            // StmtAssign if one arrives.
            let rhs' =
                match op with
                | AssignEq -> rhs
                | AssignAdd -> add lhs rhs
                | AssignSub -> sub lhs rhs
                | AssignMul -> mul lhs rhs
                | AssignDiv -> div lhs rhs
            Ok [ NAssign (lhs, rhs') ]
        | ChoiceStmt _ as s -> convertChoice fname note s
        | StmtExpr _ ->
            err fname "bare expression statements are not supported in differentiated code"
        | StmtForIn (var, { Kind = ExprKind.ExprDotDot (lo, hi) }, body) ->
            convertStmts fname note body |> Result.map (fun nbody -> [ NFor (var, lo, hi, nbody) ])
        | StmtForIn _ ->
            err fname "for-in ranges must use the a..b form in differentiated code"
    stmts |> traverseR one |> Result.map List.concat

/// `let y = if c then .. else ..`, `let y = match ..`, and either as a statement.
and private convertChoice (fname: string) (note: string -> TypeExpr option -> unit) (s: Stmt) : Result<NStmt list, string> =
    let choice (bind: (string * bool) option) (typed: Expr -> Expr) (c: SurfaceChoice) =
        c.Cases
        |> traverseR (fun k ->
            // (a block that ends in a write or in another choice carries it as its last expression)
            let ss, fin =
                match bind, armParts k.Body with
                | None, (ss, Some last) -> (ss @ [ StmtExpr last ], None)
                | _, parts -> parts
            match bind, fin with
            | Some _, None -> err fname "an arm of this choice has no value"
            | _ ->
                convertStmts fname note ss |> Result.map (fun body ->
                    { Pattern = k.Pattern; Guard = k.Guard; Body = body; Value = fin |> Option.map (c.Wrap >> typed) }))
        |> Result.map (fun arms -> [ NIf { Bind = bind; Test = c.Tested; IsMatch = c.Matches; Arms = arms; Recorded = None } ])
    match s with
    | StmtLet ({ Pattern = { Kind = PatternKind.PatVar name }; Value = ChoiceValue c } as b) ->
        let scalar =
            match b.Type with
            | Some ((TyFloat32 | TyFloat64 | TyInt32 | TyInt64 | TyComplex64 | TyComplex128) as ty)
            | Some (TyNamed (("Float32" | "Float64" | "Int32" | "Int64" | "Nat" | "Nat32" | "Nat64" | "Complex64" | "Complex128"), []) as ty) -> Some ty
            | _ -> None
        note name (match scalar with Some _ -> None | None -> b.Type)
        choice (Some (name, (b.Mutability = BindMut))) (fun e -> match scalar with Some ty -> inheritSpan e (ExprTyped (e, ty)) | None -> e) c
    | StmtExpr { Kind = ExprKind.ExprMatch (m, cases) } -> choice None id { Tested = m; Matches = true; Cases = cases; Wrap = id }
    | StmtExpr { Kind = ExprKind.ExprIf (c, t, f) } ->
        let arm p body : MatchCase = { Pattern = synPat p; Guard = None; Body = body }
        choice None id { Tested = c; Matches = false; Cases = [ arm (PatLit (LitBool true)) t; arm PatWildcard f ]; Wrap = id }
    | _ -> err fname "internal: not a choice"

/// A function body is either a block or a bare expression.
let internal convertBody (fname: string) (note: string -> TypeExpr option -> unit) (body: Expr) : Result<NStmt list * Expr, string> =
    match body.Kind with
    | ExprKind.ExprBlock (stmts, Some finalE) ->
        convertStmts fname note stmts |> Result.map (fun ns -> (ns, finalE))
    | ExprKind.ExprBlock (_, None) ->
        err fname "function body has no final expression (must return a Float)"
    | _ -> Ok ([], body)

// Expression validation + variable collection over the AD-able fragment

/// The constant-fill array constructor `replicate(N, pure(lit)) |> compute`,
/// the idiomatic replacement for hand-written N-element zero literals.
/// Combinators are otherwise rejected in differentiated code (v1), but a
/// literal fill computes nothing and reads nothing, so it is admitted as
/// an array-literal equivalent wherever ExprArrayLit initializers are.
/// Captures (count expr, fill literal).
let internal (|ConstFill|_|) (e: Expr) =
    match e.Kind with
    | ExprKind.ExprCompute { Kind = ExprKind.ExprReplicate (cnt, { Kind = ExprKind.ExprPure { Kind = ExprKind.ExprLit lit } }) }
    | ExprKind.ExprCompute { Kind = ExprKind.ExprReplicate (cnt, { Kind = ExprKind.ExprPure { Kind = ExprKind.ExprTyped ({ Kind = ExprKind.ExprLit lit }, (TyFloat64 | TyFloat32)) } }) } -> Some (cnt, lit)
    | _ -> None

/// A ConstFill of the same count with the fill value zeroed.
let internal zeroFill (w: AdWidth) (cnt: Expr) : Expr =
    let re k = inheritSpan cnt k
    re (ExprCompute (re (ExprReplicate (cnt, re (ExprPure (wLit w 0.0))))))

/// The constant zero fill the pipeline synthesizes (`zeroFill`, or the tape
/// start of a recursive array, gap G118), spelled as the zero FORMER
/// `method_for(range<Idx<n>>) <@> lambda(_) -> 0.0 |> compute` when it is
/// emitted as a let past 4096 cells. Inside the pipeline the fill stays a
/// ConstFill (admitted wherever an array literal is; its cotangent and
/// tangent are `zeroFill` of the same count), but `replicate(n, pure(c))`
/// LOWERS to an n-element IR array literal, typed and lowered cell by cell:
/// a 100,001-step recurrence tape and cotangent took minutes to `check`.
/// The former is O(1) AST, lowered as a dense fill loop -- the spelling
/// TypeCheckInfer `zerosOver` and `zeroFillOfDims` (G68) already use.
/// Same values: +0.0 in every cell. Only the pipeline zero (`wLit w 0.0`,
/// an ascribed literal at either width) is matched; a user fill is untouched.
let internal (|LargeZeroFill|_|) (e: Expr) : (int64 * TypeExpr) option =
    match e with
    | { Kind = ExprKind.ExprCompute { Kind = ExprKind.ExprReplicate ({ Kind = ExprKind.ExprLit (LitInt n) },
                                                                       { Kind = ExprKind.ExprPure { Kind = ExprKind.ExprTyped ({ Kind = ExprKind.ExprLit (LitFloat z) }, ((TyFloat64 | TyFloat32) as ty)) } }) } }
        when n > 4096L && z = 0.0 && not (System.Double.IsNegative z) -> Some (n, ty)
    | _ -> None

let internal zeroFormerOfCount (n: int64) (ty: TypeExpr) : Expr =
    let ps : LambdaParam list = [ { Name = "__zfill"; Type = None; Default = None; NameSpan = noSpan } ]
    syn (ExprCompute (syn (ExprBinOp (Elementwise, OpApply,
                                      syn (ExprMethodFor [ syn (ExprRange [ TyIdx (syn (ExprLit (LitInt n))) ]) ]),
                                      syn (ExprLambda (ps, None, syn (ExprTyped (syn (ExprLit (LitFloat 0.0)), ty))))))))

/// A zero buffer of rank 2 and more, as `GradExpand.zeroFillOfDims` spells it, and its
/// extents. It reads nothing, and nothing flows back into it.
let internal (|ZeroFormer|_|) (e: Expr) : int list option =
    match e.Kind with
    | ExprKind.ExprCompute { Kind = ExprKind.ExprBinOp (_, OpApply,
                                                        { Kind = ExprKind.ExprMethodFor [ { Kind = ExprKind.ExprRange slots } ] },
                                                        { Kind = ExprKind.ExprLambda (_, None, { Kind = ExprKind.ExprTyped ({ Kind = ExprKind.ExprLit (LitFloat 0.0) }, _) }) }) } ->
        slots |> traverseO (function TyIdx { Kind = ExprKind.ExprLit (LitInt n) } -> Some (int n) | _ -> None)
    | _ -> None

/// The bounds of a `subset`'s range: lo, and hi unless it runs to the end of the axis. None when one is not a
/// literal here (SubsetForms has already written every bound over module statics as its value).
let internal subsetBounds (range: Expr) : (int * int option) option =
    match range.Kind with
    | ExprKind.ExprDotDot ({ Kind = ExprKind.ExprLit (LitInt lo) }, { Kind = ExprKind.ExprLit (LitInt hi) }) when 0L <= lo && lo < hi -> Some (int lo, Some (int hi))
    | ExprKind.ExprDotDot ({ Kind = ExprKind.ExprLit (LitInt lo) }, { Kind = ExprKind.ExprWildcard }) when 0L <= lo -> Some (int lo, None)
    | _ -> None

/// The length of an axis of `extent` positions under `subset`; None for bounds the checker will refuse.
let internal subsetLength (range: Expr) (extent: int) : int option =
    match subsetBounds range with
    | Some (lo, hi) ->
        let hi = defaultArg hi extent
        if lo < hi && hi <= extent then Some (hi - lo) else None
    | None -> None

/// The C1 LINEAR CLOSURE: combinator forms that only REINDEX or WRAP, so
/// their tangent is the same form applied to the tangents of their
/// differentiable operands, with non-differentiable operands (masks,
/// grouping keys, counts, conditions, axis indices) reused verbatim. No
/// derivative rules and no kernel synthesis are involved -- this is
/// plumbing, and it is what lets a tangent travel through a pipeline of
/// structural operations. Returns (differentiable operands, rebuild).
///
/// `guard` belongs here because zeroing is linear: d(c ? e : 0) = c ? ė : 0.
/// `<|:>` belongs here because its selector is ALLOCATION, not value --
/// storage branching is linear in both legs (unlike `<|>`, which branches
/// on a VALUE test and is discontinuous, so it stays refused).
let internal (|LinearForm|_|) (e: Expr) : (Expr list * (Expr list -> Expr)) option =
    let re k = inheritSpan e k
    match e.Kind with
    | ExprKind.ExprPure inner -> Some ([inner], fun ts -> re (ExprPure (List.head ts)))
    | ExprKind.ExprCompute inner -> Some ([inner], fun ts -> re (ExprCompute (List.head ts)))
    | ExprKind.ExprGuard (c, body) -> Some ([body], fun ts -> re (ExprGuard (c, List.head ts)))
    | ExprKind.ExprStack es -> Some (es, fun ts -> re (ExprStack ts))
    | ExprKind.ExprSequence es -> Some (es, fun ts -> re (ExprSequence ts))
    | ExprKind.ExprJoin (es, d) -> Some (es, fun ts -> re (ExprJoin (ts, d)))
    | ExprKind.ExprSubset (a, d, rng) -> Some ([a], fun ts -> re (ExprSubset (List.head ts, d, rng)))
    | ExprKind.ExprReplicate (cnt, body) -> Some ([body], fun ts -> re (ExprReplicate (cnt, List.head ts)))
    | ExprKind.ExprTranspose (a, d1, d2) -> Some ([a], fun ts -> re (ExprTranspose (List.head ts, d1, d2)))
    | ExprKind.ExprDecompact (a, d) -> Some ([a], fun ts -> re (ExprDecompact (List.head ts, d)))
    | ExprKind.ExprCompound (dense, mask) -> Some ([dense], fun ts -> re (ExprCompound (List.head ts, mask)))
    | ExprKind.ExprGroupBy (vals, gk) -> Some ([vals], fun ts -> re (ExprGroupBy (List.head ts, gk)))
    | ExprKind.ExprBinOp (m, OpFallback, l, r) ->
        Some ([l; r], fun ts -> re (ExprBinOp (m, OpFallback, ts[0], ts[1])))
    | _ -> None

/// The scalar operators that lift elementwise over array operands.
[<return: Struct>]
let internal (|LiftedOp|_|) (op: BinOp) : unit voption =
    match op with
    | OpAdd | OpSub | OpMul | OpDiv | OpMod | OpCaret
    | OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe | OpAnd | OpOr -> ValueSome ()
    | _ -> ValueNone

// The LU derivative actions (plan-fortran-killer-2 section 6.3). A body
// that factors once (`let f = m.lu(A)`, elaborated `__math_lu(A)`) and
// applies the factors (`m.lu_solve(f, b)` -> `__math_lu_solve(f[0], f[1], b)`)
// differentiates by MORE SOLVES against the same factors, never by
// differentiating the factorization: forward, `A dx = db - dA x`; reverse,
// `bbar += A^{-T} xbar` and `Abar += -(A^{-T} xbar) x^T` (roles swapped for
// the transposed solve). The factor binding is STRUCTURAL -- no tangent, no
// cotangent -- and the solve arms find the matrix through this map.
let internal isLuSolveName (n: string) = n = "__math_lu_solve" || n = "__math_lu_solve_t"
let internal luTransposedOf (n: string) = if n = "__math_lu_solve" then "__math_lu_solve_t" else "__math_lu_solve"
/// factor name -> matrix name, for every `let f = __math_lu(A)` in a body
/// (loop bodies included; a factor taken from a non-name is not recorded and
/// the solve arms refuse it).
let rec internal luFactorsOf (stmts: NStmt list) : Map<string, string> =
    stmts |> List.fold (fun acc s ->
        match s with
        | NLet (f, _, { Kind = ExprKind.ExprApp ({ Kind = ExprKind.ExprVar "__math_lu" }, [ { Kind = ExprKind.ExprVar a } ]) }) ->
            Map.add f a acc
        | NFor (_, _, _, body) -> Map.fold (fun m k v -> Map.add k v m) acc (luFactorsOf body)
        | NIf b -> b.Arms |> List.fold (fun acc a -> Map.fold (fun m k v -> Map.add k v m) acc (luFactorsOf a.Body)) acc
        | _ -> acc) Map.empty
/// The matrix behind a solve's factor operand: `f[0]` with `f` a recorded
/// factor. Anything else (the two-halves spelling, a factor from outside the
/// body) is not traceable and the arms refuse with `luFactorMsg`.
let internal luFactorMatrix (luOf: Map<string, string>) (luE: Expr) : string option =
    match luE.Kind with
    | ExprKind.ExprTupleIndex ({ Kind = ExprKind.ExprVar f }, { Kind = ExprKind.ExprLit (LitInt 0L) }) -> Map.tryFind f luOf
    | _ -> None
let internal luFactorMsg =
    "differentiating lu_solve needs the factor as a let-bound `let f = m.lu(A)` in the same body applied as `m.lu_solve(f, b)` (v1); the two-halves spelling `m.lu_solve(LU, piv, b)` and a factor taken outside the function are not traceable to their matrix"

/// A call that lifts elementwise over its array arguments: the unary and
/// binary math intrinsics, `abs`, and the numeric casts, unless the module
/// declares a function of that name.
let internal liftsOverArrays (ctx: Ctx) (name: string) : bool =
    (isMathIntrinsic name || isBinaryMathIntrinsic name || name = "abs"
     || (Blade.Types.castTargetOf name).IsSome)
    && not (Map.containsKey name ctx.Decls)

/// Does the type spell an array of rank >= 1?
let internal isArrayTy (ctx: Ctx) (t: TypeExpr) : bool =
    match resolveTy ctx t with
    | TyArray _ -> true
    | TyVar (_, Some r) -> r > 0
    | TyAbstractArray (_, { Kind = ExprKind.ExprLit (LitInt r) }, _) -> r > 0L
    | TyAbstractArray _ -> true
    | _ -> false

/// Is the value of `e` an array? `arrays` are the names bound to one, `dims`
/// the extents known for some of them (an application of a name to fewer
/// indices than it has axes is a row, so it answers true). The taint pass
/// tracks a local by this answer; both sweeps refuse to read by element a
/// name that carries differentiable data and is not tracked, so a form
/// missing here is a refusal, not a dropped term.
let rec internal producesArray (ctx: Ctx) (dims: Map<string, int list>) (arrays: Set<string>) (e: Expr) : bool =
    let go = producesArray ctx dims arrays
    // `extents(A)` is one number for a rank-1 array, so it makes the
    // arithmetic around it an array only when A is known to have more axes.
    let operand (x: Expr) =
        match x.Kind with
        | ExprKind.ExprExtents { Kind = ExprKind.ExprVar a } ->
            (match Map.tryFind a dims with Some ds -> ds.Length > 1 | None -> false)
        | ExprKind.ExprExtents _ -> false
        | _ -> go x
    match e.Kind with
    | ExprKind.ExprArrayLit _ -> true
    // a solve against LU factors is a vector shaped like its right-hand side
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar n }, _) when isLuSolveName n -> true
    | ExprKind.ExprVar n -> Set.contains n arrays
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar n }, ixs) when Set.contains n arrays ->
        (match Map.tryFind n dims with Some ds -> ixs.Length < ds.Length | None -> false) || List.exists go ixs
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar n }, args) when liftsOverArrays ctx n -> List.exists operand args
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar n }, _) ->
        (match Map.tryFind n ctx.Decls |> Option.bind _.ReturnType with
         | Some t -> isArrayTy ctx t
         | None -> false)
    | ExprKind.ExprStack _ | ExprKind.ExprSequence _ | ExprKind.ExprJoin _ | ExprKind.ExprSubset _
    | ExprKind.ExprReplicate _ | ExprKind.ExprTranspose _ | ExprKind.ExprDecompact _
    | ExprKind.ExprCompound _ | ExprKind.ExprGroupBy _ | ExprKind.ExprMask _
    | ExprKind.ExprSort _ | ExprKind.ExprUnique _
    | ExprKind.ExprIntersect _ | ExprKind.ExprUnion _ -> true
    | ExprKind.ExprTyped (_, t) when isArrayTy ctx t -> true
    | ExprKind.ExprIf (_, t, f) -> go t || go f
    | ExprKind.ExprMatch (_, cases) -> cases |> List.exists (fun c -> go c.Body)
    | ExprKind.ExprBlock (_, Some fin) -> go fin
    | ExprKind.ExprPure inner | ExprKind.ExprCompute inner
    | ExprKind.ExprGuard (_, inner) | ExprKind.ExprTyped (inner, _) -> go inner
    | ExprKind.ExprUnaryOp (_, inner) -> operand inner
    // a map application (C2) always yields an array-shaped result
    | ExprKind.ExprBinOp (_, OpApply, _, _) -> true
    // `<|:>`, and arithmetic or a comparison, which lifts over an array operand
    | ExprKind.ExprBinOp (_, OpFallback, l, r) -> go l || go r
    | ExprKind.ExprBinOp (_, LiftedOp, l, r) -> operand l || operand r
    // grouping-derived data arrays (2.17a): the row->bucket map and
    // per-group sizes are Int arrays read by index
    | ExprKind.ExprGroupBucket _ | ExprKind.ExprExtents _ -> true
    | ExprKind.ExprGram _ | ExprKind.ExprGramApply _ -> true
    // a fold of fewer axes than its source has
    | ExprKind.ExprReduce ({ Kind = ExprKind.ExprVar a }, _, _, axes) when Map.containsKey a dims ->
        (match axes with
         | None -> dims[a].Length > 1
         | Some { Kind = ExprKind.ExprLit (LitInt k) } -> int64 dims[a].Length > k
         | Some _ -> false)
    | _ -> false
