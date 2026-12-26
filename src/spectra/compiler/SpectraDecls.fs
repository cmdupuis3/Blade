/// Spectra-module decl builders: FFT and arity-polymorphic polyspectra synthesized as plain Blade source (the MathDecls mold).
///
/// Order polymorphism lives HERE: polyspecDecl is ONE order-generic F# function that emits a fixed-order Blade FunctionDecl
/// per requested polyspectrum order (the call-site arity).
///
/// House style (MathDecls): mut work arrays, for-in nests, no statement control flow. Complex values are native Complex128
/// scalars built with the complex(re, im) constructor call (typecheck intrinsic).
///
/// THE ULP CONTRACT (shared with spectra/Fft.fs, spectra/Polyspec.fs, the standalone .NET oracle): every trig value in
/// generated code is an F# System.Math.Cos/Sin literal baked at elaboration time (no runtime trig, so libm never enters the
/// picture), and the oracle performs the SAME arithmetic in the SAME order on the SAME tables. isPow2/fftStages/bitrev and
/// each kernel's loop structure MUST stay textually parallel with the oracle. Complex multiply is the naive component
/// formula on both sides (finite values: std::complex agrees bit-for-bit). No complex division anywhere (libstdc++'s
/// scaled division would diverge from any mirror).
module Blade.Spectra.Decls

open Blade.Ast
open Blade.Math.Decls

/// The complex element at the routine's width: Complex64 beside Float32, Complex128 beside Float64.
let cplxTy (p: Prec) = match p.Width with Blade.ElabShapes.W32 -> TyComplex64 | Blade.ElabShapes.W64 -> TyComplex128

// Complex AST helpers (Float64 pair -> native Complex128)

/// complex(re, im) from arbitrary Float64 exprs -- the surface constructor call (typecheck intrinsic, infers Complex128).
/// Generated decls never shadow the name, so the intrinsic always resolves.
let cplx (re: Expr) (im: Expr) = syn (ExprApp (v "complex", [re; im]))
let cplxLit (p: Prec) (re: float) (im: float) = cplx (fLitP p re) (fLitP p im)
/// A zero-initialized flat complex work array in O(1) text: the complex twin of MathDecls.zerosLit.
let cplxZerosLit (p: Prec) (n: int) =
    let ps : LambdaParam list = [ { Name = "__zi"; Type = None; Default = None; NameSpan = noSpan } ]
    syn (ExprCompute (syn (ExprBinOp (Elementwise, OpApply,
                                      syn (ExprMethodFor [ syn (ExprRange [ TyIdx (iLit n) ]) ]),
                                      syn (ExprLambda (ps, None, cplxLit p 0.0 0.0))))))
let cplxArrLit (p: Prec) (pairs: (float * float) list) =
    syn (ExprArrayLit (pairs |> List.map (fun (re, im) -> cplxLit p re im)))
let intArrLit (xs: int list) = syn (ExprArrayLit (xs |> List.map iLit))
let conjE e = syn (ExprUnaryOp (OpConj, e))
let realE e = syn (ExprApp (v "real", [e]))
let imagE e = syn (ExprApp (v "imag", [e]))
let modE a b = syn (ExprBinOp (Elementwise, OpMod, a, b))
let tyCplxArr (p: Prec) (n: int) = TyArray ((cplxTy p), [ TyIdx (iLit n) ])
/// Rank-N dense complex tensor type.
let tyCplxTensor (p: Prec) (dims: int list) =
    TyArray ((cplxTy p), dims |> List.map (fun d -> TyIdx (iLit d)))

// FFT structure helpers -- MUST match spectra/Fft.fs (oracle) exactly
let isPow2 (n: int) = n > 0 && (n &&& (n - 1)) = 0

/// log2 n by integer doubling (n a power of two).
let fftStages (n: int) =
    let mutable s = 0
    let mutable l = 1
    while l < n do
        l <- l * 2
        s <- s + 1
    s

/// Reverse the low `bits` bits of x.
let bitrev (bits: int) (x: int) =
    let mutable r = 0
    let mutable xx = x
    for _ in 1 .. bits do
        r <- (r <<< 1) ||| (xx &&& 1)
        xx <- xx >>> 1
    r

/// The bit reversal of the low `bits` bits of the Int expression `iE`, as INDEX ARITHMETIC in the generated code:
/// Sum_b ((i / 2^b) % 2) * 2^(bits-1-b) (Blade's Int `/` and `%` truncate; i >= 0). It replaces an n-entry baked
/// permutation literal -- O(bits) terms of text instead of O(n), the same integers, so no value can change. `bitrev`
/// above stays the oracle-side statement of the same map.
let bitrevE (bits: int) (iE: Expr) : Expr =
    [ for b in 0 .. bits - 1 ->
        mul (modE (divE iE (iLit (1 <<< b))) (iLit 2)) (iLit (1 <<< (bits - 1 - b))) ]
    |> List.reduce add

/// Forward twiddle table entries j = 0 .. m-1: e^(-2*pi*i*j/n).
let fwdTwiddles (n: int) (m: int) : (float * float) list =
    [ for j in 0 .. m - 1 ->
        (cos (-2.0 * System.Math.PI * float j / float n),
         sin (-2.0 * System.Math.PI * float j / float n)) ]

/// cos(2*pi*k/n) for k = 0 .. n/4 (n divisible by 4): the QUARTER-WAVE table every radix-2 twiddle is read from.
/// The k = n/4 entry is cos(pi/2) = 0 EXACTLY (System.Math.Cos gives 6.1e-17 there), so tw(0) = 1 and tw(n/4) = -/+i
/// come out exact rather than carrying a spurious 1e-16 component into every stage's j = 0 butterfly.
let quarterCos (n: int) : float list =
    [ for k in 0 .. n / 4 -> if k = n / 4 then 0.0 else cos (2.0 * System.Math.PI * float k / float n) ]

/// The half-period radix-2 twiddle table e^(sgn*2*pi*i*j/n), j = 0 .. n/2-1, BUILT IN THE GENERATED CODE from the
/// n/4+1-entry quarter-wave cosine table `qn` (bound once, baked like every other trig value) by the exact
/// symmetries cos(2pi j/n) = -cos(2pi (n/2-j)/n), sin(2pi j/n) = cos(2pi (n/4-j)/n) = cos(2pi (j-n/4)/n) -- reads and
/// negations only, so no runtime trig and no rounding. It replaces an n/2-entry complex literal (the bulk of a large
/// fft's emitted C++). `sgn` = -1.0 forward, +1.0 inverse. The oracle's `pow2Twiddles` performs the same selection.
/// Needs n >= 4 (n/4 >= 1); n = 2 keeps the literal table.
let pow2TwiddleStmts (p: Prec) (tabName: string) (qName: string) (n: int) (sgn: float) : Stmt list =
    let q4 = n / 4
    let jv = v "j"
    let le = cmp OpLe jv (iLit q4)
    let neg e = syn (ExprUnaryOp (OpNeg, e))
    let re = ifE (le, idx qName jv, neg (idx qName (sub (iLit (n / 2)) jv)))
    let s0 = ifE (le, idx qName (sub (iLit q4) jv), idx qName (sub jv (iLit q4)))
    [ sLet qName (syn (ExprArrayLit (quarterCos n |> List.map (fLitP p))))
      sLetMut tabName (cplxZerosLit p (n / 2))
      sFor "j" 0 (n / 2) [ sAssign (idx tabName jv) (cplx re (if sgn < 0.0 then neg s0 else s0)) ] ]

/// Inverse-synthesis twiddle table entries j = 0 .. m-1: e^(+2*pi*i*j/n).
let invTwiddles (n: int) (m: int) : (float * float) list =
    [ for j in 0 .. m - 1 ->
        (cos (2.0 * System.Math.PI * float j / float n),
         sin (2.0 * System.Math.PI * float j / float n)) ]

// Bluestein (chirp-z) DFT -- the O(m log m) path for every n that is not a power of two (F6)
//
// X_k = Sum_j x_j e^(sgn*2*pi*i*jk/n) with jk = (j^2 + k^2 - (k-j)^2)/2 is the chirp-weighted CONVOLUTION
//   X_k = c_k * Sum_j (x_j c_j) * conj(c_(k-j)),   c_j = e^(sgn*pi*i*(j^2 mod 2n)/n),
// evaluated as a circular convolution of length m = the smallest power of two >= 2n-1 through two radix-2 FFTs of
// length m and a pointwise product with the baked kernel spectrum B = FFT_m(b) / m (b_j = conj(c_j) at j and at m-j;
// the 1/m is exact, m a power of two). It replaced the O(n^2) table DFT; its rounding is O(log m) ulps, checked
// against the exact DFT by spectra/063 (both lanes) -- the ulp contract with the oracle is unchanged in kind: the
// chirp and kernel tables are baked F# values, and the generated arithmetic is mirrored step for step by
// spectra/Fft.fs's `bluestein`.

/// The smallest power of two >= m.
let nextPow2 (m: int) =
    let mutable p = 1
    while p < m do
        p <- p * 2
    p

/// The chirp c_j = e^(sgn*pi*i*(j^2 mod 2n)/n), j = 0 .. n-1 (the angle reduced exactly in Int64 first, so a large
/// j^2 never costs precision).
let bluesteinChirp (n: int) (sgn: float) : (float * float) list =
    [ for j in 0 .. n - 1 ->
        let r = (int64 j * int64 j) % (2L * int64 n)
        let a = sgn * System.Math.PI * float r / float n
        (cos a, sin a) ]

/// The baked kernel spectrum: FFT_m of b (b_j = conj(c_j) for j < n, b_(m-j) = conj(c_j) for 0 < j < n, else 0),
/// scaled by 1/m. Computed HERE, at elaboration, by the same radix-2 butterfly the generated code runs (the same
/// quarter-wave twiddles, the same operation order); spectra/Fft.fs's `bluesteinKernel` is the oracle's copy.
let bluesteinKernel (n: int) (m: int) (sgn: float) : (float * float) list =
    let c = bluesteinChirp n sgn |> Array.ofList
    let b = Array.create m (0.0, 0.0)
    for j in 0 .. n - 1 do
        let (re, im) = c[j]
        b[j] <- (re, -im)
        if j > 0 then b[m - j] <- (re, -im)
    let stages = fftStages m
    let q4 = m / 4
    let qc = quarterCos m |> Array.ofList
    let tw =
        [| for j in 0 .. m / 2 - 1 ->
             let re = if j <= q4 then qc[j] else -qc[m / 2 - j]
             let s0 = if j <= q4 then qc[q4 - j] else qc[j - q4]
             (re, -s0) |]
    let sx = [| for i in 0 .. m - 1 -> b[bitrev stages i] |]
    let cmulP (ar, ai) (br, bi) = (ar * br - ai * bi, ar * bi + ai * br)
    for st in 1 .. stages do
        let len = 1 <<< st
        let half = len / 2
        let tstr = m / len
        for u in 0 .. m / len - 1 do
            for j in 0 .. half - 1 do
                let p = u * len + j
                let q = p + half
                let (tr, ti) = cmulP tw[j * tstr] sx[q]
                let (pr, pi) = sx[p]
                sx[p] <- (pr + tr, pi + ti)
                sx[q] <- (pr - tr, pi - ti)
    let inv = 1.0 / float m
    [ for (re, im) in sx -> (re * inv, im * inv) ]

/// The radix-2 butterflies, in place on `buf` (`batches` contiguous runs of length m, already bit-reversed), with the
/// twiddle table `tw` (the same loop nest as the pow2 fft, one more loop over the batch). Stages statically unrolled.
let private batchedButterflies (buf: string) (tw: string) (m: int) (batches: int) : Stmt list =
    [ for st in 1 .. fftStages m do
        let len = 1 <<< st
        let half = len / 2
        let tstr = m / len
        yield sFor "g" 0 batches
          [ sFor "u" 0 (m / len)
              [ sFor "j" 0 half
                  [ sLet "p" (add (add (mul (v "g") (iLit m)) (mul (v "u") (iLit len))) (v "j"))
                    sLet "q" (add (v "p") (iLit half))
                    sLet "t" (mul (idx tw (mul (v "j") (iLit tstr))) (idx buf (v "q")))
                    sLet "p0" (idx buf (v "p"))
                    sAssign (idx buf (v "p")) (add (v "p0") (v "t"))
                    sAssign (idx buf (v "q")) (sub (v "p0") (v "t")) ] ] ] ]

/// A batched Bluestein DFT of length n (n >= 3, any n) with sign `sgn` (-1 forward, +1 inverse synthesis, both
/// unnormalized). `batches` independent vectors: `readIn g j` is element j of vector g (a complex Expr), and
/// `writeOut g k value` stores the k-th output of vector g. `pre` prefixes every binding so two passes in one body do
/// not collide. Work buffers are flat (`batches` runs of length m).
let bluesteinStmts (p: Prec) (pre: string) (n: int) (batches: int) (sgn: float)
                   (readIn: Expr -> Expr -> Expr) (writeOut: Expr -> Expr -> Expr -> Stmt) : Stmt list =
    let m = nextPow2 (2 * n - 1)
    let stages = fftStages m
    let nm name = pre + name
    let at (buf: string) (g: Expr) (i: Expr) = idx (nm buf) (add (mul g (iLit m)) i)
    [ sLet (nm "c") (cplxArrLit p (bluesteinChirp n sgn))
      sLet (nm "bh") (cplxArrLit p (bluesteinKernel n m sgn)) ]
    @ pow2TwiddleStmts p (nm "twf") (nm "qf") m (-1.0)
    @ pow2TwiddleStmts p (nm "twi") (nm "qi") m 1.0
    @ [ // Chirp-weighted input, zero-padded to m.
        sLetMut (nm "z") (cplxZerosLit p (batches * m))
        sFor "g" 0 batches
          [ sFor "j" 0 n
              [ sAssign (at "z" (v "g") (v "j")) (mul (readIn (v "g") (v "j")) (idx (nm "c") (v "j"))) ] ]
        // Forward FFT_m: gather through the bit-reversal permutation, then the butterflies.
        sLetMut (nm "a") (cplxZerosLit p (batches * m))
        sFor "g" 0 batches
          [ sFor "i" 0 m
              [ sAssign (at "a" (v "g") (v "i")) (at "z" (v "g") (bitrevE stages (v "i"))) ] ] ]
    @ batchedButterflies (nm "a") (nm "twf") m batches
    @ [ // The convolution in frequency space (the kernel spectrum carries the 1/m).
        sFor "g" 0 batches
          [ sFor "k" 0 m
              [ sAssign (at "a" (v "g") (v "k")) (mul (at "a" (v "g") (v "k")) (idx (nm "bh") (v "k"))) ] ]
        // Inverse FFT_m (unnormalized: inverse twiddles), gather then butterflies.
        sLetMut (nm "d") (cplxZerosLit p (batches * m))
        sFor "g" 0 batches
          [ sFor "i" 0 m
              [ sAssign (at "d" (v "g") (v "i")) (at "a" (v "g") (bitrevE stages (v "i"))) ] ] ]
    @ batchedButterflies (nm "d") (nm "twi") m batches
    @ [ // Chirp-weighted output, the first n of each run.
        sFor "g" 0 batches
          [ sFor "k" 0 n
              [ writeOut (v "g") (v "k") (mul (at "d" (v "g") (v "k")) (idx (nm "c") (v "k"))) ] ] ]

// fft -- unnormalized forward DFT of a real signal, complex output

/// Radix-2 iterative Cooley-Tukey for power-of-2 n; Bluestein (above) for every other n >= 3; n = 1 is the identity
/// (the one-term table DFT). Stages are statically
/// unrolled in F#: a runtime stage loop would need the multiplicative loop-carried scalar `len = len*2`, which Grad's
/// loop discipline rejects (spectra elaborates BEFORE Grad) -- do not "simplify" this back into a loop.
let fftDecl (p: Prec) (name: string) (n: int) : FunctionDecl =
    let body =
        if isPow2 n && n >= 2 then
            let stages = fftStages n
            let twStmts =
                if n >= 4 then pow2TwiddleStmts p "tw" "qc" n (-1.0)
                else [ sLet "tw" (cplxArrLit p (fwdTwiddles n (n / 2))) ]
            let stmts =
                twStmts
                @ [ sLetMut "sx" (cplxZerosLit p n)
                    // Gather copy-in through the bit-reversal permutation (gather, not scatter -- the oracle mirrors this).
                    sFor "i" 0 n
                      [ sAssign (idx "sx" (v "i")) (cplx (idx "x" (bitrevE stages (v "i"))) (fLitP p 0.0)) ] ]
                @ [ for st in 1 .. stages do
                      let len = 1 <<< st
                      let half = len / 2
                      let tstr = n / len
                      yield sFor "b" 0 (n / len)
                        [ sFor "j" 0 half
                            [ sLet "p" (add (mul (v "b") (iLit len)) (v "j"))
                              sLet "q" (add (v "p") (iLit half))
                              sLet "t" (mul (idx "tw" (mul (v "j") (iLit tstr))) (idx "sx" (v "q")))
                              sLet "p0" (idx "sx" (v "p"))
                              sAssign (idx "sx" (v "p")) (add (v "p0") (v "t"))
                              sAssign (idx "sx" (v "q")) (sub (v "p0") (v "t")) ] ] ]
            blockE (stmts, Some (v "sx"))
        elif n >= 3 then
            let stmts =
                [ sLetMut "sx" (cplxZerosLit p n) ]
                @ bluesteinStmts p "bf_" n 1 (-1.0)
                    (fun _ j -> cplx (idx "x" j) (fLitP p 0.0))
                    (fun _ k value -> sAssign (idx "sx" k) value)
            blockE (stmts, Some (v "sx"))
        else
            // n = 1: the one-term table DFT, X(0) = x(0).
            let stmts =
                [ sLet "tw" (cplxArrLit p (fwdTwiddles n n))
                  sLetMut "sx" (cplxZerosLit p n)
                  sFor "k" 0 n
                    [ sFor "i" 0 n
                        [ sLet "t" (modE (mul (v "k") (v "i")) (iLit n))
                          sAccum (idx "sx" (v "k"))
                                 (mul (cplx (idx "x" (v "i")) (fLitP p 0.0)) (idx "tw" (v "t"))) ] ] ]
            blockE (stmts, Some (v "sx"))
    mkNativeFunc "fft" name [ ("x", tyArrP p [ n ]) ] (tyCplxArr p n) body

// ifft -- real inverse synthesis (carries the 1/n), any n
//
// Power-of-2 n (>= 2) runs the SAME radix-2 butterfly as `fft` on the complex spectrum with the inverse twiddles
// (e^(+2*pi*i*j/n)), then keeps the real part and scales by 1/n: O(n log n), where it used to take the naive O(n^2)
// synthesis at every n. Other n >= 3 take Bluestein with the inverse chirp (real part / n); n = 1 the one-term table.
let ifftDecl (p: Prec) (name: string) (n: int) : FunctionDecl =
    let stmts =
        if isPow2 n && n >= 2 then
            let stages = fftStages n
            (if n >= 4 then pow2TwiddleStmts p "tw" "qc" n 1.0
             else [ sLet "tw" (cplxArrLit p (invTwiddles n (n / 2))) ])
            @ [ sLetMut "sx" (cplxZerosLit p n)
                sFor "i" 0 n
                  [ sAssign (idx "sx" (v "i")) (idx "xs" (bitrevE stages (v "i"))) ] ]
            @ [ for st in 1 .. stages do
                  let len = 1 <<< st
                  let half = len / 2
                  let tstr = n / len
                  yield sFor "b" 0 (n / len)
                    [ sFor "j" 0 half
                        [ sLet "p" (add (mul (v "b") (iLit len)) (v "j"))
                          sLet "q" (add (v "p") (iLit half))
                          sLet "t" (mul (idx "tw" (mul (v "j") (iLit tstr))) (idx "sx" (v "q")))
                          sLet "p0" (idx "sx" (v "p"))
                          sAssign (idx "sx" (v "p")) (add (v "p0") (v "t"))
                          sAssign (idx "sx" (v "q")) (sub (v "p0") (v "t")) ] ] ]
            @ [ sLetMut "xo" (zerosLitP p n)
                sFor "i" 0 n
                  [ sAssign (idx "xo" (v "i")) (divE (realE (idx "sx" (v "i"))) (fLitP p (float n))) ] ]
        elif n >= 3 then
            [ sLetMut "xo" (zerosLitP p n) ]
            @ bluesteinStmts p "bi_" n 1 1.0
                (fun _ j -> idx "xs" j)
                (fun _ k value -> sAssign (idx "xo" k) (divE (realE value) (fLitP p (float n))))
        else
            [ sLet "tw" (cplxArrLit p (invTwiddles n n))
              sLetMut "xo" (zerosLitP p n)
              sFor "i" 0 n
                [ sFor "k" 0 n
                    [ sLet "t" (modE (mul (v "k") (v "i")) (iLit n))
                      sAccum (idx "xo" (v "i")) (realE (mul (idx "xs" (v "k")) (idx "tw" (v "t")))) ]
                  // Post-loop rescale: non-additive ARRAY-cell write (Grad-legal; only scalars carry the additive restriction).
                  sAssign (idx "xo" (v "i")) (divE (idx "xo" (v "i")) (fLitP p (float n))) ] ]
    mkNativeFunc "ifft" name [ ("xs", tyCplxArr p n) ] (tyArrP p [ n ]) (blockE (stmts, Some (v "xo")))

// power -- |FFT(x)|^2 per bin (real)
//
// DECLARATIVE (P3-24): a map over the bins of the transform, each cell re^2 + im^2 of its bin in the order the loop it
// replaced computed it -- written straight into the result, no zero-filled work array.
let powerDecl (p: Prec) (name: string) (n: int) (fftName: string) : FunctionDecl =
    let xk = idx "sx" (v "k")
    let stmts = [ sLet "sx" (syn (ExprApp (v fftName, [ v "x" ]))) ]
    let cell = add (mul (realE xk) (realE xk)) (mul (imagE xk) (imagE xk))
    mkFunc name [ ("x", tyArrP p [ n ]) ] (tyArrP p [ n ]) (blockE (stmts, Some (mapRanges [ n ] [ "k" ] cell)))

// polyspec -- order-k cross-polyspectrum (order = call-site arity)

/// P(f_0..f_{k-2}) = X_1(f_0) *** X_{k-1}(f_{k-2}) * conj(X_k((Sum f) mod n)), a rank-(k-1) complex array. The order lives
/// entirely in this F# generator: k fft calls and a statically-unrolled complex product chain. DECLARATIVE (P3-24): the
/// result is a map over its (k-1) frequency ranges, each cell the same left-associated product chain the loop nest
/// stored (((X_1 * X_2) * ...) * conj(X_k)), written straight into the rank-(k-1) result -- no flat work array, no reshape.
let polyspecDecl (p: Prec) (name: string) (n: int) (k: int) (fftName: string) : FunctionDecl =
    let outDims = List.replicate (k - 1) n
    let fvars = [ for j in 0 .. k - 2 -> $"f{j}" ]
    let ffts =
        [ for i in 1 .. k -> sLet $"s{i}" (syn (ExprApp (v fftName, [ v $"x{i}" ]))) ]
    let chain =
        [ 2 .. k - 1 ] |> List.fold (fun acc j -> mul acc (idx $"s{j}" (v $"f{j - 1}"))) (idx "s1" (v "f0"))
    let sm = modE (fvars |> List.map v |> List.reduce add) (iLit n)
    let cell = mul chain (conjE (idx $"s{k}" sm))
    let ps = [ for i in 1 .. k -> ($"x{i}", tyArrP p [ n ]) ]
    mkFunc name ps (tyCplxTensor p outDims) (blockE (ffts, Some (mapRanges outDims fvars cell)))

// fft2 / ifft2 -- separable 2-D DFT over a rank-2 field
//
// Both transforms are built from ONE batched kernel, `batchDft`: B independent complex DFTs of length n held SPLIT (a
// Float64 re array and a Float64 im array) in BATCH-INNERMOST layout, element k of vector b at cell k*B + b. Every
// butterfly is an inner loop over the B vectors with its twiddle (and the gather's bit-reversed index) computed once
// outside it: no complex temporaries, no per-cell index arithmetic, unit-stride inner loops the C++ compiler vectorizes.
//
// The real side of each transform is used, not discarded:
//   fft2  -- rows 2p and 2p+1 travel as the real and imaginary parts of ONE complex row transform, separated afterwards
//            by X1(k) = (Z(k) + conj Z(-k))/2, X2(k) = (Z(k) - conj Z(-k))/2i. Only the half spectrum k = 0 .. c/2 is
//            kept, so the column pass runs on c/2+1 columns; the output fills the others from X(i, l) = conj X(-i, -l).
//   ifft2 -- real(IDFT2(X)) = IDFT2(H) with H(k, l) = (X(k, l) + conj X(-k, -l))/2 (exact by linearity: the inverse of
//            the conjugate mirror is the conjugate of the inverse). H is Hermitian, so the column pass runs on its c/2+1
//            columns (the others are their mirror), every resulting row is Hermitian, and two rows are synthesized by
//            ONE complex row transform (row 2p the real part, row 2p+1 the imaginary part).
// Each axis takes radix-2 when its extent is a power of two, Bluestein (over a power-of-two length) otherwise, and the
// identity at extent 1 -- the per-axis contract of the 1-D fft. The trig values are the same baked quarter-wave, chirp
// and kernel tables (no runtime trig). The packing changed the operation order relative to the earlier full-complex
// row/column transform, so values moved at rounding level only; spectra/Fft.fs mirrors THIS structure step for step
// (the ulp contract), and both Blade lanes run this same IR.

let private negE e = syn (ExprUnaryOp (OpNeg, e))
let private floatArrLit (p: Prec) (xs: float list) = syn (ExprArrayLit (xs |> List.map (fLitP p)))

/// A zero-filled rank-2 r x c array with cells `cell`, in O(1) source text (the rank-2 twin of zerosLit): the transform
/// writes its result straight into it, cell by cell, so no flat work buffer has to outlive a reshape kernel.
let private zeros2 (r: int) (c: int) (cell: Expr) =
    let ps : LambdaParam list =
        [ for nm in [ "__z0"; "__z1" ] -> { Name = nm; Type = None; Default = None; NameSpan = noSpan } ]
    syn (ExprCompute (syn (ExprBinOp (Elementwise, OpApply,
                                      syn (ExprMethodFor [ syn (ExprRange [ TyIdx (iLit r) ]); syn (ExprRange [ TyIdx (iLit c) ]) ]),
                                      syn (ExprLambda (ps, None, cell))))))

/// The split radix-2 twiddle tables `{pre}wr` / `{pre}wi` = e^(sgn*2*pi*i*j/n), j = 0 .. n/2-1, read from the
/// quarter-wave cosine literal by pow2TwiddleStmts' exact symmetries (the same values, as two Float64 arrays). n >= 4.
let private splitTwiddleStmts (p: Prec) (pre: string) (n: int) (sgn: float) : Stmt list =
    let q4 = n / 4
    let qn = pre + "qc"
    let jn = pre + "tj"
    let jv = v jn
    let le = cmp OpLe jv (iLit q4)
    let re = ifE (le, idx qn jv, negE (idx qn (sub (iLit (n / 2)) jv)))
    let s0 = ifE (le, idx qn (sub (iLit q4) jv), idx qn (sub jv (iLit q4)))
    [ sLet qn (floatArrLit p (quarterCos n))
      sLetMut (pre + "wr") (zerosLitP p (n / 2))
      sLetMut (pre + "wi") (zerosLitP p (n / 2))
      sFor jn 0 (n / 2)
        [ sAssign (idx (pre + "wr") jv) re
          sAssign (idx (pre + "wi") jv) (if sgn < 0.0 then negE s0 else s0) ] ]

/// One radix-2 butterfly on cells p = `pE` and q = p + `halfB` of the split buffers (inside the batch loop). `tw` is
/// the twiddle (re, im) applied to the q cell; None is the unit twiddle of j = 0, whose multiply is skipped (1*x - 0*y
/// is x for a finite cell). The product is the naive component formula, in std::complex's order.
let private butterflyStmts (pre: string) (rN: string) (iN: string) (pE: Expr) (halfB: int) (tw: (Expr * Expr) option) : Stmt list =
    let nm s = pre + s
    let p, q = nm "p", nm "q"
    let qr, qi = v (nm "qr"), v (nm "qi")
    let tr, ti =
        match tw with
        | None -> qr, qi
        | Some (wr, wi) -> sub (mul wr qr) (mul wi qi), add (mul wr qi) (mul wi qr)
    [ sLet p pE
      sLet q (add (v p) (iLit halfB))
      sLet (nm "qr") (idx rN (v q))
      sLet (nm "qi") (idx iN (v q))
      sLet (nm "tr") tr
      sLet (nm "ti") ti
      sLet (nm "pr") (idx rN (v p))
      sLet (nm "pi") (idx iN (v p))
      sAssign (idx rN (v p)) (add (v (nm "pr")) (v (nm "tr")))
      sAssign (idx iN (v p)) (add (v (nm "pi")) (v (nm "ti")))
      sAssign (idx rN (v q)) (sub (v (nm "pr")) (v (nm "tr")))
      sAssign (idx iN (v q)) (sub (v (nm "pi")) (v (nm "ti"))) ]

/// The radix-2 stages (statically unrolled, as in fftDecl) over the bit-reversed split buffers: per stage, per block u,
/// the unit-twiddle butterfly and then each twiddled one, every butterfly an inner loop over the bN vectors.
let private pow2Stages (pre: string) (n: int) (bN: int) (rN: string) (iN: string) : Stmt list =
    let un, tn, bn = pre + "u", pre + "t", pre + "b"
    [ for st in 1 .. fftStages n do
        let len = 1 <<< st
        let half = len / 2
        let tstr = n / len
        let unit = sFor bn 0 bN (butterflyStmts pre rN iN (add (mul (v un) (iLit (len * bN))) (v bn)) (half * bN) None)
        let twiddled =
            if half < 2 then []
            else
                [ sFor tn 1 half
                    [ sLet (pre + "cw") (idx (pre + "wr") (mul (v tn) (iLit tstr)))
                      sLet (pre + "sw") (idx (pre + "wi") (mul (v tn) (iLit tstr)))
                      sFor bn 0 bN
                        (butterflyStmts pre rN iN
                            (add (mul (add (mul (v un) (iLit len)) (v tn)) (iLit bN)) (v bn))
                            (half * bN) (Some (v (pre + "cw"), v (pre + "sw")))) ] ]
        yield sFor un 0 (n / len) (unit :: twiddled) ]

/// bN independent complex DFTs of length n (unnormalized, sign `sgn`: -1 forward, +1 inverse synthesis), split and
/// batch-innermost. `load k b` is element k of vector b as (re, im) expressions; it may be called with k in any order
/// (the radix-2 path gathers through the bit-reversal), so it must be a pure read of in-range cells for every
/// 0 <= k < n. Returns the statements and the names of the result buffers (re, im): element k of vector b at k*bN + b,
/// natural order. `pre` prefixes every binding, so several transforms coexist in one body.
let rec private batchDft (p: Prec) (pre: string) (n: int) (bN: int) (sgn: float) (load: Expr -> Expr -> Expr * Expr)
    : Stmt list * string * string =
    let rN, iN = pre + "re", pre + "im"
    let kn, bn = pre + "k", pre + "b"
    let at (k: Expr) (b: Expr) = add (mul k (iLit bN)) b
    let alloc size = [ sLetMut rN (zerosLitP p size); sLetMut iN (zerosLitP p size) ]
    let cmulInto (dst: Expr) (a0: Expr) (a1: Expr) (c0: Expr) (c1: Expr) =
        [ sAssign (idx rN dst) (sub (mul a0 c0) (mul a1 c1))
          sAssign (idx iN dst) (add (mul a0 c1) (mul a1 c0)) ]
    if n = 1 then
        let re, im = load (iLit 0) (v bn)
        alloc bN @ [ sFor bn 0 bN [ sAssign (idx rN (v bn)) re; sAssign (idx iN (v bn)) im ] ], rN, iN
    elif isPow2 n then
        let krn = pre + "kr"
        let re, im = load (v krn) (v bn)
        let stmts =
            (if n >= 4 then splitTwiddleStmts p pre n sgn else [])
            @ alloc (n * bN)
            @ [ sFor kn 0 n
                  [ sLet krn (bitrevE (fftStages n) (v kn))
                    sFor bn 0 bN
                      [ sAssign (idx rN (at (v kn) (v bn))) re
                        sAssign (idx iN (at (v kn) (v bn))) im ] ] ]
            @ pow2Stages pre n bN rN iN
        stmts, rN, iN
    else
        // Bluestein: chirp-weighted input, FFT_m, the baked kernel spectrum (carrying 1/m), IFFT_m, chirp-weighted
        // output -- bluesteinStmts' steps and products, split and batch-innermost.
        let m = nextPow2 (2 * n - 1)
        let chirp = bluesteinChirp n sgn
        let kern = bluesteinKernel n m sgn
        let nm s = pre + s
        let cr, ci, hr, hi, zr, zi = nm "cr", nm "ci", nm "hr", nm "hi", nm "zr", nm "zi"
        let jn = nm "j"
        let xr, xi = load (v jn) (v bn)
        let weigh =
            [ sLet cr (floatArrLit p (List.map fst chirp))
              sLet ci (floatArrLit p (List.map snd chirp))
              sLet hr (floatArrLit p (List.map fst kern))
              sLet hi (floatArrLit p (List.map snd kern))
              sLetMut zr (zerosLitP p (n * bN))
              sLetMut zi (zerosLitP p (n * bN))
              sFor jn 0 n
                [ sLet (nm "c0") (idx cr (v jn))
                  sLet (nm "c1") (idx ci (v jn))
                  sFor bn 0 bN
                    [ sLet (nm "x0") xr
                      sLet (nm "x1") xi
                      sAssign (idx zr (at (v jn) (v bn)))
                              (sub (mul (v (nm "x0")) (v (nm "c0"))) (mul (v (nm "x1")) (v (nm "c1"))))
                      sAssign (idx zi (at (v jn) (v bn)))
                              (add (mul (v (nm "x0")) (v (nm "c1"))) (mul (v (nm "x1")) (v (nm "c0")))) ] ] ]
        let fS, ar, ai =
            batchDft p (nm "f_") m bN (-1.0) (fun k b ->
                let inside = cmp OpLt k (iLit n)
                ifE (inside, idx zr (at k b), fLitP p 0.0), ifE (inside, idx zi (at k b), fLitP p 0.0))
        let conv =
            [ sFor kn 0 m
                [ sLet (nm "h0") (idx hr (v kn))
                  sLet (nm "h1") (idx hi (v kn))
                  sFor bn 0 bN
                    [ sLet (nm "a0") (idx ar (at (v kn) (v bn)))
                      sLet (nm "a1") (idx ai (at (v kn) (v bn)))
                      sAssign (idx ar (at (v kn) (v bn)))
                              (sub (mul (v (nm "a0")) (v (nm "h0"))) (mul (v (nm "a1")) (v (nm "h1"))))
                      sAssign (idx ai (at (v kn) (v bn)))
                              (add (mul (v (nm "a0")) (v (nm "h1"))) (mul (v (nm "a1")) (v (nm "h0")))) ] ] ]
        let iS, dr, di = batchDft p (nm "v_") m bN 1.0 (fun k b -> idx ar (at k b), idx ai (at k b))
        let out =
            alloc (n * bN)
            @ [ sFor kn 0 n
                  [ sLet (nm "c0") (idx cr (v kn))
                    sLet (nm "c1") (idx ci (v kn))
                    sFor bn 0 bN
                      ([ sLet (nm "d0") (idx dr (at (v kn) (v bn)))
                         sLet (nm "d1") (idx di (at (v kn) (v bn))) ]
                       @ cmulInto (at (v kn) (v bn)) (v (nm "d0")) (v (nm "d1")) (v (nm "c0")) (v (nm "c1"))) ] ]
        weigh @ fS @ conv @ iS @ out, rN, iN

/// fft2 -- unnormalized forward 2-D DFT of a real r x c field, complex output.
let fft2Decl (p: Prec) (name: string) (r: int) (c: int) : FunctionDecl =
    let w = c / 2 + 1
    let pN = (r + 1) / 2
    // Row pass: pair b carries row 2b (real part) and row 2b+1 (imaginary part; zero past the last row when r is odd).
    let rowLoad (k: Expr) (b: Expr) =
        let i0 = mul b (iLit 2)
        let i1 = add i0 (iLit 1)
        let odd = if r % 2 = 1 then ifE (cmp OpLt i1 (iLit r), idx2 "x" i1 k, fLitP p 0.0) else idx2 "x" i1 k
        idx2 "x" i0 k, odd
    let rowS, zr, zi = batchDft p "fr_" c pN (-1.0) rowLoad
    // Separation into the half spectrum H (r x w, row-major): X1 for the even row of the pair, X2 for the odd one.
    let zAt (k: Expr) = add (mul k (iLit pN)) (v "pb")
    let hAt (i: Expr) (k: Expr) = add (mul i (iLit w)) k
    let half x = mul (fLitP p 0.5) x
    let z0, z1, m0, m1 = v "z0", v "z1", v "m0", v "m1"
    let sep =
        [ sLetMut "hr" (zerosLitP p (r * w))
          sLetMut "hi" (zerosLitP p (r * w))
          sFor "i" 0 r
            [ sLet "pb" (divE (v "i") (iLit 2))
              sLet "ev" (cmp OpEq (modE (v "i") (iLit 2)) (iLit 0))
              sFor "k" 0 w
                [ sLet "km" (ifE (cmp OpEq (v "k") (iLit 0), iLit 0, sub (iLit c) (v "k")))
                  sLet "z0" (idx zr (zAt (v "k")))
                  sLet "z1" (idx zi (zAt (v "k")))
                  sLet "m0" (idx zr (zAt (v "km")))
                  sLet "m1" (idx zi (zAt (v "km")))
                  sAssign (idx "hr" (hAt (v "i") (v "k"))) (ifE (v "ev", half (add z0 m0), half (add z1 m1)))
                  sAssign (idx "hi" (hAt (v "i") (v "k"))) (ifE (v "ev", half (sub z1 m1), half (sub m0 z0))) ] ] ]
    // Column pass over the w kept columns.
    let colS, cr, ci = batchDft p "fc_" r w (-1.0) (fun i j -> idx "hr" (hAt i j), idx "hi" (hAt i j))
    // Output: the kept columns directly, the rest from the conjugate mirror X(i, l) = conj X((r-i) mod r, c-l).
    let out =
        [ sLetMut "po" (zeros2 r c (cplxLit p 0.0 0.0))
          sFor "i" 0 r
            ([ sLet "ii" (ifE (cmp OpEq (v "i") (iLit 0), iLit 0, sub (iLit r) (v "i")))
               sFor "l" 0 w
                 [ sAssign (idx2 "po" (v "i") (v "l")) (cplx (idx cr (hAt (v "i") (v "l"))) (idx ci (hAt (v "i") (v "l")))) ] ]
             @ (if w < c then
                    [ sFor "l" w c
                        [ sLet "ll" (sub (iLit c) (v "l"))
                          sAssign (idx2 "po" (v "i") (v "l"))
                                  (cplx (idx cr (hAt (v "ii") (v "ll"))) (negE (idx ci (hAt (v "ii") (v "ll"))))) ] ]
                else [])) ]
    mkNativeFunc "fft2" name [ ("x", tyArrP p [ r; c ]) ] (tyCplxTensor p [ r; c ]) (blockE (rowS @ sep @ colS @ out, Some (v "po")))

/// ifft2 -- real inverse synthesis of an r x c complex spectrum (carries the 1/(r*c), applied once at copy-out).
let ifft2Decl (p: Prec) (name: string) (r: int) (c: int) : FunctionDecl =
    let w = c / 2 + 1
    let pN = (r + 1) / 2
    let mirror (n: int) (e: Expr) = ifE (cmp OpEq e (iLit 0), iLit 0, sub (iLit n) e)
    let half x = mul (fLitP p 0.5) x
    // Column pass over the w kept columns of the Hermitian part H.
    let colLoad (i: Expr) (j: Expr) =
        let a = idx2 "xs" i j
        let b = idx2 "xs" (mirror r i) (mirror c j)
        half (add (realE a) (realE b)), half (sub (imagE a) (imagE b))
    let colS, yr, yi = batchDft p "ic_" r w 1.0 colLoad
    // Row pass: pair b is Y(2b) + i*Y(2b+1), each row's missing half read from its conjugate mirror.
    let yAt (i: Expr) (k: Expr) = add (mul i (iLit w)) k
    let rowLoad (k: Expr) (b: Expr) =
        let i0 = mul b (iLit 2)
        let i1 = add i0 (iLit 1)
        let guard e = if r % 2 = 1 then ifE (cmp OpLt i1 (iLit r), e, fLitP p 0.0) else e
        let y0r kk = idx yr (yAt i0 kk)
        let y0i kk = idx yi (yAt i0 kk)
        let y1r kk = guard (idx yr (yAt i1 kk))
        let y1i kk = guard (idx yi (yAt i1 kk))
        let lo = cmp OpLt k (iLit w)
        let kk = sub (iLit c) k
        ifE (lo, sub (y0r k) (y1i k), add (y0r kk) (y1i kk)),
        ifE (lo, add (y0i k) (y1r k), sub (y1r kk) (y0i kk))
    let rowS, zr, zi = batchDft p "ir_" c pN 1.0 rowLoad
    let scale = fLitP p (1.0 / float (r * c))
    let zAt (j: Expr) = add (mul j (iLit pN)) (v "pb")
    let out =
        [ sLetMut "po" (zeros2 r c (fLitP p 0.0))
          sFor "i" 0 r
            [ sLet "pb" (divE (v "i") (iLit 2))
              sLet "ev" (cmp OpEq (modE (v "i") (iLit 2)) (iLit 0))
              sFor "j" 0 c
                [ sAssign (idx2 "po" (v "i") (v "j")) (mul (ifE (v "ev", idx zr (zAt (v "j")), idx zi (zAt (v "j")))) scale) ] ] ]
    mkNativeFunc "ifft2" name [ ("xs", tyCplxTensor p [ r; c ]) ] (tyArrP p [ r; c ]) (blockE (colS @ rowS @ out, Some (v "po")))
