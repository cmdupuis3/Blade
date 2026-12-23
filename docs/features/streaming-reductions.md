# Reductions without the intermediate

Status: built, all lanes. Many computations look as if they need a large intermediate array and do
not. This page gives the spellings that never build it.

## Normalized pairwise sums

A kernel-weighted mean, a softmax row: each output is a ratio of two sums over pairs. Write one kernel
per row, name the pairwise values without `|> compute`, and fold them with a reduction join:

```blade
let xs = 0.5 * Float64(0..6)
let ys = Float64(1..7)
let smoothed = (method_for(xs) <@> lambda(x) -> {
    let w = method_for(xs) <@> lambda(b) -> exp(-(x - b) * (x - b))
    let z, u = object_for(<&!>) <@> (reduce(w, (+)), prodsum(w, ys))
    u / z
}) |> compute
let inside = reduce(smoothed, lambda(a, b) -> if a > b then a else b) < 6.0
// EXPECT: inside = true
```

`w` is never stored. Naming it is what declares the sharing: both sums read it in one pass, and each
weight is computed once. The rows are independent, so `where omp(x: 1)` on the row kernel threads them.

At 3061 x 3449 this peaks at 5 MB where the version that stores the weights needs 166 MB, and it is
1.6x faster on one thread (2026-09-06).

When the weights can overflow, subtract the row's maximum first. That takes either two passes (the
faster form) or one pass with a tuple as the running state. Both, and the version with matrix-valued
output, are in [examples/10](../../examples/10_pairwise_normalized_sums.blade) and
`tests/corpus/loops/200` and `201`.

## The fold the compiler rewrites

A partial fold over an outer product that has no name is turned into the per-row form for you:

```blade
let a = 0.1 * Float64(0..7)
let b = 0.2 * Float64(0..11)
let z = reduce(method_for(a, b) <@> lambda(p, q) -> exp(-(p - q) * (p - q)), (+))
```

No 7 x 11 array exists. It applies to two named rank-1 sources, a map kernel with no `where` clause,
and a fold that is `(+)`, `(*)` or has a seed. A product bound to a name, or of three or more arrays,
is stored first. Tests: `tests/corpus/loops/206`; the rule is in
[sql.md](sql.md) under partial folds.

## Applying a Gram matrix

`gram_apply(A, B, x)` is `A (Bᴴ x)`: the action of `gram(A, B)` on a vector, without the matrix.

```blade
type N = Idx<5>
type D = Idx<3>
let A: Array<Float64 like N, D> = [[1.0, 2.0, 3.0], [4.0, 5.0, 6.0], [7.0, 8.0, 9.0], [2.0, 0.0, 1.0], [1.0, 1.0, 1.0]]
let v: Array<Float64 like N> = [1.0, 2.0, 3.0, 4.0, 5.0]
let y = gram_apply(A, A, v)
// EXPECT: y = [278.0, 683.0, 1088.0, 137.0, 135.0]
```

For A of N rows and D columns it takes O(ND) work and two vectors, against O(N²D) work and an N x N
matrix. At N = 2401, D = 97 the whole program ran 1.8x faster, 3.5x without threads (2026-09-07). Units multiply through, complex `B` is
conjugated as in `gram`, and with BLAS on it becomes two `gemv` calls. It is differentiable in both
modes, and the reverse rule is itself a `gram_apply`, so no N x N array appears there either. Tests:
`tests/corpus/math/077-082`, `tests/corpus/ad-jvp-comb/109`.

**The compiler does not do this for you.** `gram(A, A)` applied to a vector and `gram_apply(A, A, v)`
differ in the last digits, about 1e-14 relative, so replacing one by the other would change printed
results. `blade plan` points out the opportunity (`gram-apply-advisory`) and leaves the program alone.

To solve against one matrix many times, factor it once: `m.lu(A)`, then `m.lu_solve(f, b)`.

## Not built

- **A declared mergeable summary**, from which the compiler would derive tiles. The per-row join
  already gives the memory result, and what remains is at most a factor of two in arithmetic. Worth
  reopening if a real workload runs 1.5x slower than a hand-tiled reference, if a GPU lane makes memory
  traffic the cost, or for the symmetric case in the next point.
- **Per-particle sums over a symmetric pair kernel** in half the work without the pair array:
  [plan-compact-sym-folds](../plans/plan-compact-sym-folds.md) §5.6.
- **A running state that is a vector** without an allocation per step.
- **An operator as a value** (`Gram`, `Diag`, `Kron`, their sums and compositions). An operator answers
  "apply", not "read a cell", so it needs its own rules for what forces the matrix and what it prints.
  `m.lu` is the one operator value today.
