/// Reference implementations for the math-module Jacobi kernels -- the
/// VALUE ORACLE for the generated Blade code (math/compiler/MathDecls.fs).
/// Same sweep schedule (cyclic p<q, fixed budget), same convergence and
/// zero guards, same sort and sign conventions, so values agree to the ulp.
/// This project is a SEPARATE fsproj; the compiler never builds it.
module BladeMath.Jacobi

/// The order svd / eigh / eig return their values in: STABLE descending --
/// equal keys keep their extraction order (R26). perm.[k] = the extracted
/// position output position k takes. An insertion sort of the index array
/// (adjacent compare-swaps; an equal key never swaps), the generated
/// `MathDecls.stableDescPerm` step for step.
let stableDescPerm (keys: float[]) : int[] =
    let n = keys.Length
    let perm = Array.init n id
    for kk in 1 .. n - 1 do
        for j in kk - 1 .. -1 .. 0 do
            let a = perm[j]
            let b = perm[j + 1]
            if keys[b] > keys[a] then
                perm[j] <- b
                perm[j + 1] <- a
    perm

/// The sign convention of a singular / eigen vector (the generated
/// `MathDecls.leadingSignFlip`): the factor, 1 or -1, that makes the LEADING
/// component -- the first whose magnitude is at least 1/e of the largest --
/// positive. Never "the largest component": several components of one
/// magnitude would leave the sign to rounding.
let leadingSignFlip (x: float[]) : float =
    let lead = 0.36787944117144233 * (x |> Array.fold (fun acc e -> max acc (abs e)) 0.0)
    match x |> Array.tryFind (fun e -> abs e >= lead) with
    | Some e when e < 0.0 -> -1.0
    | _ -> 1.0

/// Thin SVD, m >= n: returns (U mxn, S length-n descending, V nxn) with
/// A ~= U*diag(S)*V^T, i.e. A[i,j] = Sigma_k U[i,k]*S[k]*V[j,k].
let svd (sweeps: int) (a: float[,]) : float[,] * float[] * float[,] =
    let m = Array2D.length1 a
    let n = Array2D.length2 a
    if m < n then failwith $"svd oracle: m < n ({m}x{n})"
    let w = Array2D.init m n (fun i j -> a[i, j])
    let vv = Array2D.init n n (fun i j -> if i = j then 1.0 else 0.0)
    for _sweep in 1 .. sweeps do
        for p in 0 .. n - 2 do
            for q in p + 1 .. n - 1 do
                let mutable aa = 0.0
                let mutable bb = 0.0
                let mutable cc = 0.0
                for i in 0 .. m - 1 do
                    let wp = w[i, p]
                    let wq = w[i, q]
                    aa <- aa + wp * wp
                    bb <- bb + wq * wq
                    cc <- cc + wp * wq
                let conv = abs cc <= 1.0e-15 * (sqrt aa * sqrt bb)
                let zeta = (bb - aa) / (if conv then 1.0 else 2.0 * cc)
                let tt = (if zeta >= 0.0 then 1.0 else -1.0) / (abs zeta + sqrt (1.0 + zeta * zeta))
                let cs = if conv then 1.0 else 1.0 / sqrt (1.0 + tt * tt)
                let sn = if conv then 0.0 else cs * tt
                for i in 0 .. m - 1 do
                    let tp = w[i, p]
                    let tq = w[i, q]
                    w[i, p] <- cs * tp - sn * tq
                    w[i, q] <- sn * tp + cs * tq
                for i in 0 .. n - 1 do
                    let tp = vv[i, p]
                    let tq = vv[i, q]
                    vv[i, p] <- cs * tp - sn * tq
                    vv[i, q] <- sn * tp + cs * tq
    // singular values = column norms, in extraction (column) order
    let sraw = Array.init n (fun j ->
        let mutable acc = 0.0
        for i in 0 .. m - 1 do acc <- acc + w[i, j] * w[i, j]
        sqrt acc)
    // stable descending order, one gather per output
    let perm = stableDescPerm sraw
    let s = Array.init n (fun k -> sraw[perm[k]])
    let w = Array2D.init m n (fun i j -> w[i, perm[j]])
    let vv = Array2D.init n n (fun i j -> vv[i, perm[j]])
    // U = normalized columns (zero sigma -> zero column)
    let u = Array2D.zeroCreate m n
    for j in 0 .. n - 1 do
        let inv = if s[j] > 1.0e-300 then 1.0 / s[j] else 0.0
        for i in 0 .. m - 1 do u[i, j] <- w[i, j] * inv
    // sign fix: the V column decides (U's is noise for a null direction), U and V flip together
    for j in 0 .. n - 1 do
        let flip = leadingSignFlip (Array.init n (fun i -> vv[i, j]))
        for i in 0 .. m - 1 do u[i, j] <- u[i, j] * flip
        for i in 0 .. n - 1 do vv[i, j] <- vv[i, j] * flip
    (u, s, vv)

/// Symmetric eigendecomposition via cyclic two-sided Jacobi: returns
/// (Q nxn, LAM length-n descending) with S ~= Q*diag(LAM)*Q^T. Same
/// conventions as the generated eigh (phase 2).
let eigh (sweeps: int) (s0: float[,]) : float[,] * float[] =
    let n = Array2D.length1 s0
    let aw = Array2D.init n n (fun i j -> s0[i, j])
    let q = Array2D.init n n (fun i j -> if i = j then 1.0 else 0.0)
    for _sweep in 1 .. sweeps do
        for p in 0 .. n - 2 do
            for r in p + 1 .. n - 1 do
                let apq = aw[p, r]
                let app = aw[p, p]
                let aqq = aw[r, r]
                let conv = abs apq <= 1.0e-15 * (sqrt (abs app) * sqrt (abs aqq) + 1.0e-150)
                let theta = (aqq - app) / (if conv then 1.0 else 2.0 * apq)
                let tt = (if theta >= 0.0 then 1.0 else -1.0) / (abs theta + sqrt (1.0 + theta * theta))
                let cs = if conv then 1.0 else 1.0 / sqrt (1.0 + tt * tt)
                let sn = if conv then 0.0 else cs * tt
                // A <- R^T A R on the (p, r) plane, columns transform like V
                for i in 0 .. n - 1 do
                    let tp = aw[i, p]
                    let tq = aw[i, r]
                    aw[i, p] <- cs * tp - sn * tq
                    aw[i, r] <- sn * tp + cs * tq
                for i in 0 .. n - 1 do
                    let tp = aw[p, i]
                    let tq = aw[r, i]
                    aw[p, i] <- cs * tp - sn * tq
                    aw[r, i] <- sn * tp + cs * tq
                for i in 0 .. n - 1 do
                    let tp = q[i, p]
                    let tq = q[i, r]
                    q[i, p] <- cs * tp - sn * tq
                    q[i, r] <- sn * tp + cs * tq
    let ld = Array.init n (fun j -> aw[j, j])
    // stable descending order (ties keep diagonal order), one gather per output
    let perm = stableDescPerm ld
    let lam = Array.init n (fun k -> ld[perm[k]])
    let q = Array2D.init n n (fun i j -> q[i, perm[j]])
    // sign fix: each column's leading component made positive
    for j in 0 .. n - 1 do
        let flip = leadingSignFlip (Array.init n (fun i -> q[i, j]))
        for i in 0 .. n - 1 do q[i, j] <- q[i, j] * flip
    (q, lam)
