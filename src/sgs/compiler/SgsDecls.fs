/// sgs-module decl builders: the field formers of the subgrid-closure arc
/// (central-difference gradient, box filter, exact subgrid stress)
/// synthesized as plain Blade source.
///
/// Field convention (component-first, space-last -- the spatial axes are the
/// sample axes of the stress comoment):
///   U : Array<Float64 like Idx<3>, Idx<n>, Idx<n>, Idx<n>>   (cubic, periodic), or its Float32 twin: every builder takes
///   the width's Prec (D4) and spells its types, zeros and constants at that width
///
/// House style follows Blade.Math.Decls (whose AST helpers this module
/// reuses): flat rank-1 `mut` work arrays with static strides, for-in
/// nests, rank-N outputs assembled as nested literals of runtime reads.
/// Every generated body MIRRORS the sgs/ oracle (Oracle.fs /
/// TrainingOracle.fs) term for term and in accumulation order, so corpus
/// pins agree to the ulp. The symmetric pack order is the ONE definition in
/// Blade.ML.CartesianBridge.packPairs.
module Blade.Sgs.Decls

open Blade.Ast
open Blade.Math.Decls

let private modE a b = syn (ExprBinOp (Elementwise, OpMod, a, b))
let private idxN (arr: string) (args: Expr list) = syn (ExprApp (v arr, args))

let private packPairs = Blade.ML.CartesianBridge.packPairs |> List.toArray

/// sgs.grad for a fixed cubic extent n: G(c, d, i, j, k) = d_d u_c at
/// (i, j, k) -- 2nd-order central differences, periodic wrap, spacing dx:
///   (u(c, i+1, j, k) - u(c, i-1, j, k)) / (2 dx)   (axis d = 0; etc.)
/// Mirrors the sgs/ oracle's fdGrad expression exactly.
let gradDecl (p: Prec) (name: string) (n: int) : FunctionDecl =
    let uAt (cE: Expr) (iE: Expr) (jE: Expr) (kE: Expr) = idxN "u" [ cE; iE; jE; kE ]
    let twoDx = mul (fLitP p 2.0) (v "dx")
    // THE DECLARATIVE FORM (P3-24): G is a map over its own five ranges (c, d, i, j, k); the cell picks its axis by
    // d. Each cell is the expression the loop nest it replaces stored (the same wrap, difference and division), now
    // written straight into the rank-5 result -- no flat 9 n^3 work array, no reshape copy.
    let wrapUp (e: Expr) = modE (add e (iLit 1)) (iLit n)
    let wrapDn (e: Expr) = modE (add e (iLit (n - 1))) (iLit n)
    let cv, iv, jv, kv = v "c", v "i", v "j", v "k"
    let diffAlong (d: int) =
        match d with
        | 0 -> divE (sub (uAt cv (wrapUp iv) jv kv) (uAt cv (wrapDn iv) jv kv)) twoDx
        | 1 -> divE (sub (uAt cv iv (wrapUp jv) kv) (uAt cv iv (wrapDn jv) kv)) twoDx
        | _ -> divE (sub (uAt cv iv jv (wrapUp kv)) (uAt cv iv jv (wrapDn kv))) twoDx
    let cell =
        ifE (cmp OpEq (v "d") (iLit 0), diffAlong 0,
             ifE (cmp OpEq (v "d") (iLit 1), diffAlong 1, diffAlong 2))
    mkFunc name
        [ ("u", tyArrP p [ 3; n; n; n ]); ("dx", p.Ty) ]
        (tyArrP p [ 3; 3; n; n; n ])
        (blockE ([], Some (mapRanges [ 3; 3; n; n; n ] [ "c"; "d"; "i"; "j"; "k" ] cell)))

/// sgs.box_filter for fixed (n, w), m = n/w: per-component tile means.
/// Accumulate then divide into a SEPARATE buffer (norms' grad-safe shape:
/// no read-then-rewrite). In-tile accumulation order (di, dj, dk) ascending
/// mirrors the oracle's sample order t = di*w^2 + dj*w + dk.
let boxFilterDecl (p: Prec) (name: string) (n: int) (w: int) : FunctionDecl =
    let m = n / w
    let m3 = m * m * m
    let mm = m * m
    let cell (cE: Expr) =
        add (mul cE (iLit m3))
            (add (mul (v "ti") (iLit mm)) (add (mul (v "tj") (iLit m)) (v "tk")))
    let fine (tE: Expr) (dE: Expr) = add (mul tE (iLit w)) dE
    let body =
        blockE (
            [ sLetMut "acc" (zerosLitP p (3 * m3))
              sLetMut "out" (zerosLitP p (3 * m3))
              sFor "c" 0 3
                [ sFor "ti" 0 m
                    [ sFor "tj" 0 m
                        [ sFor "tk" 0 m
                            [ sFor "di" 0 w
                                [ sFor "dj" 0 w
                                    [ sFor "dk" 0 w
                                        [ sAccum (idx "acc" (cell (v "c")))
                                                 (idxN "u" [ v "c";
                                                             fine (v "ti") (v "di");
                                                             fine (v "tj") (v "dj");
                                                             fine (v "tk") (v "dk") ]) ] ] ] ] ] ] ]
              sFor "p" 0 (3 * m3)
                [ sAssign (idx "out" (v "p")) (divE (idx "acc" (v "p")) (fLitP p (float (w * w * w)))) ] ],
            Some (nestedFromFlatN "out" [ 3; m; m; m ] 0))
    mkFunc name [ ("u", tyArrP p [ 3; n; n; n ]) ] (tyArrP p [ 3; m; m; m ]) body

/// sgs.stress for fixed (n, w), m = n/w, T = w^3: the EXACT subgrid stress
/// per coarse cell -- the second central comoment of velocity under the
/// filter-cell measure, packed in CartesianBridge.packPairs order:
///   tau_p(cell) = (1/T) Sum_t y_a(t) y_b(t) - (s_a/T)(s_b/T),
///   y_c(t) = u_c(t) - mu_c(cell),  mu_c = (1/T) Sum_t u_c(t),  s_c = Sum_t y_c(t)
/// TWO PASSES over each tile: the tile means first, then the centered
/// products (s_c is the rounding residue of the mean, ~0, kept so the formula
/// is exact algebra). The one-pass raw form prodsum/T - mu_a*mu_b it replaces
/// cancels catastrophically when the mean flow dwarfs the fluctuation -- the
/// regime a subgrid stress lives in -- and made the stress's Galilean
/// invariance hold only to the rounding of the raw moments; centered, a boost
/// moves tau only through the rounding of the centered values themselves.
/// The sgs/ oracle computes the same quantity exactly (oracles/sgs/Exact.fs).
let stressDecl (prec: Prec) (name: string) (n: int) (w: int) : FunctionDecl =
    let m = n / w
    let m3 = m * m * m
    let mm = m * m
    let tF = float (w * w * w)
    let cellBase = add (mul (v "ti") (iLit mm)) (add (mul (v "tj") (iLit m)) (v "tk"))
    let fine (tE: Expr) (dE: Expr) = add (mul tE (iLit w)) dE
    let uc (c: int) =
        idxN "u" [ iLit c; fine (v "ti") (v "di"); fine (v "tj") (v "dj"); fine (v "tk") (v "dk") ]
    let meanSweep =
        [ for c in 0 .. 2 -> sAccum (idx "sm" (add (iLit (c * m3)) cellBase)) (uc c) ]
    let centeredSweep =
        [ yield sLet "x0" (sub (uc 0) (idx "mu" (add (iLit 0) cellBase)))
          yield sLet "x1" (sub (uc 1) (idx "mu" (add (iLit m3) cellBase)))
          yield sLet "x2" (sub (uc 2) (idx "mu" (add (iLit (2 * m3)) cellBase)))
          yield sAccum (idx "s1" (add (iLit 0) cellBase)) (v "x0")
          yield sAccum (idx "s1" (add (iLit m3) cellBase)) (v "x1")
          yield sAccum (idx "s1" (add (iLit (2 * m3)) cellBase)) (v "x2")
          yield! (packPairs |> Array.toList |> List.mapi (fun p (a, b) ->
                      sAccum (idx "pp" (add (iLit (p * m3)) cellBase))
                             (mul (v $"x{a}") (v $"x{b}")))) ]
    let assemble =
        packPairs |> Array.toList |> List.mapi (fun p (a, b) ->
            sAssign (idx "out" (add (iLit (p * m3)) cellBase))
                    (sub (divE (idx "pp" (add (iLit (p * m3)) cellBase)) (fLitP prec tF))
                         (mul (divE (idx "s1" (add (iLit (a * m3)) cellBase)) (fLitP prec tF))
                              (divE (idx "s1" (add (iLit (b * m3)) cellBase)) (fLitP prec tF)))))
    let tileLoops (body: Stmt list) =
        sFor "ti" 0 m
            [ sFor "tj" 0 m
                [ sFor "tk" 0 m
                    [ sFor "di" 0 w
                        [ sFor "dj" 0 w
                            [ sFor "dk" 0 w body ] ] ] ] ]
    let body =
        blockE (
            [ sLetMut "sm" (zerosLitP prec (3 * m3))
              sLetMut "mu" (zerosLitP prec (3 * m3))
              sLetMut "s1" (zerosLitP prec (3 * m3))
              sLetMut "pp" (zerosLitP prec (6 * m3))
              sLetMut "out" (zerosLitP prec (6 * m3))
              tileLoops meanSweep
              // the tile means into a SEPARATE buffer (accumulate-then-divide,
              // no read-then-rewrite -- the box filter's grad-safe shape)
              sFor "p" 0 (3 * m3) [ sAssign (idx "mu" (v "p")) (divE (idx "sm" (v "p")) (fLitP prec tF)) ]
              tileLoops centeredSweep
              sFor "ti" 0 m
                [ sFor "tj" 0 m
                    [ sFor "tk" 0 m assemble ] ] ],
            Some (nestedFromFlatN "out" [ 6; m; m; m ] 0))
    mkFunc name [ ("u", tyArrP prec [ 3; n; n; n ]) ] (tyArrP prec [ 6; m; m; m ]) body
