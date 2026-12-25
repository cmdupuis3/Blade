# Linear algebra

Status: built. Products, solves and factorizations, and how the compiler runs them. Semantics are in
[formalism.md](../formalism.md) §6.4; precision and accuracy are in [features.md](../features.md) §15.
Tests: `tests/corpus/math/`, `blade test linalg`, `blade test lapack`, `blade test syrk-tile`.

## The operations

| Write | For |
|---|---|
| `gram(A, B)` | all inner products of the rows of A and B. `gram(A, A)` is stored as a triangle |
| `gram_apply(A, B, x)` | the matrix `gram(A, B)` times a vector, without building the matrix |
| `m.matmul(A, B)` | a matrix product |
| `m.solve(A, b)` | one linear system |
| `m.lu(A)`, `m.lu_solve(f, b)`, `m.lu_solve_t(f, b)` | several systems with one matrix, also with its transpose |
| `m.det(A)`, `m.inv(A)` | the determinant (0 for a singular matrix) and the inverse |
| `m.cholesky(A)` | the lower-triangular `L` with `A = L Lᵀ`, for a symmetric positive definite `A` |
| `m.qr(A)` | `(Q, R)` with `A = Q R`, for a matrix of any shape |
| `m.eigh`, `m.eig`, `m.svd` | decompositions |

The names with `m.` need `import math as m`.

The matrix size must be known when the program is compiled, except for `m.eigh`: inside a function that
takes arrays of any size, give the operand a type with the length read from the array.

```blade
import math as m
function largest(s: T^2) = {
    let d = extents(s)[0]
    let S: Array<Float64 like Idx<d>, Idx<d>> = s
    let (Q, l) = m.eigh(S)
    l(0)
}
let A: Array<Float64 like Idx<2>, Idx<2>> = [[2.0, 1.0], [1.0, 2.0]]
let top = largest(A)
// EXPECT: top = 3.0
```

A matrix that turns out not to be square stops the program (BL8001). Such a call always runs Blade's own
routine, also when LAPACK is installed.

## Factor once, solve many times

```blade
import math as m
let A: Array<Float64 like Idx<2>, Idx<2>> = [[2.0, 1.0], [1.0, 3.0]]
let b: Array<Float64 like Idx<2>> = [3.0, 5.0]
let c: Array<Float64 like Idx<2>> = [1.0, 0.0]
let f = m.lu(A)
let x = m.lu_solve(f, b)
let y = m.lu_solve_t(f, c)
// EXPECT: x = [0.8, 1.4]
// EXPECT: y = [0.6, -0.2]
```

`f` is an ordinary tuple: the factors and the row order. It holds a copy, so changing `A` later does not
affect it. `m.lu_solve(m.lu(A), b)` gives the same bits as `m.solve(A, b)`. A singular matrix stops the
program at `m.lu` (BL8007).

Derivatives go through the solves and use the same factors again. Bind the factors to a name inside the
differentiated function ([automatic-differentiation.md](automatic-differentiation.md)).

`gram_apply` is for the same purpose on the product side: it needs two vectors of storage, where the
matrix would need all pairs of rows.

## Determinant, inverse, Cholesky, QR

```blade
import math as m
let A: Array<Float64 like Idx<2>, Idx<2>> = [[4.0, 2.0], [2.0, 5.0]]
let d = m.det(A)
let V = m.inv(A)
let L = m.cholesky(A)
let W: Array<Float64 like Idx<2>, Idx<3>> = [[0.0, 2.0, 1.0], [3.0, 4.0, 5.0]]
let (Q, R) = m.qr(W)
// EXPECT: d = 16.0
// EXPECT: V = [[0.3125, -0.125], [-0.125, 0.25]]
// EXPECT: L = [[2.0, 0.0], [1.0, 2.0]]
// EXPECT: Q = [[0.0, 1.0], [1.0, 0.0]]
// EXPECT: R = [[3.0, 4.0, 5.0], [0.0, 2.0, 1.0]]
```

- To solve a system, use `m.solve` or `m.lu`, not `m.inv`: it is less work and more accurate. `m.inv` factors
  once and stops the program on a singular matrix (BL8007).
- `m.cholesky` reads only the lower triangle and assumes that the matrix is symmetric. If it is not positive
  definite the program stops (BL8008).
- `m.qr` of an m x n matrix gives `Q` m x r and `R` r x n, where r is the smaller of m and n. The diagonal of
  `R` is never negative, so a matrix of full rank has one answer.
- Like the decompositions, they need a shape known at compile time, they work at the width of the matrix, and
  they ignore units. They have no derivatives yet: write the solve with `m.lu` inside a differentiated function.

## How they run

You never call a library yourself. The compiler picks, and `blade plan` says what it picked:

- **Blade's own tiles** compute several cells of the result at once, each still added first to last. They
  are used for `gram(A, A)`, `gram(A, B)` and `matmul`, and for `method_for(X, X)` with a `comm` kernel
  that is a row product, all in Float64 and Float32. They need no permission to reorder. On a CPU with
  AVX-512 they use its wide vectors. Small sizes, and a `comm` nest over a few long rows, run a plainer
  loop, because it is faster there. The LLVM back end has the tile for the Float64 `comm` nest only.
  Current numbers are in `bench/results/stats.csv`.
- **OpenBLAS or MKL** does the rest of `gram` and `matmul`, when it is installed.
- **LAPACK** does solves and symmetric eigenvalues, when it is installed.

`BLADE_BLAS=0` turns the libraries off. With a library on, `gram(A, A)` and the `comm` nest still use the
tiles; `--blas-prefer library` gives them to the library for one command, and `BLADE_BLAS_PREFER=library`
for good. Large sizes can be a little faster that way, depending on the CPU.
Results from a library agree to rounding, not to the bit.

## Not built

- Least squares in one call; solvers chosen from the type of a symmetric matrix; `m.cholesky` of a packed matrix.
- Derivatives of `det`, `inv`, `cholesky`, `qr` and of the decompositions.
- Several right-hand sides in one call.
- A solve that also returns the size of its error, or an estimate of how sensitive the system is.
- A linear operator as a value, for iterative solvers. `ad.jvp` and `ad.vjp` give its two actions.
