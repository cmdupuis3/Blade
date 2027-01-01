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

The names with `m.` need `import math as m`. A product may stand anywhere an array may: `f(gram(A, B), B)`.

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

- A refusal names the line of the call, also when several calls have one size. For that, each line that calls
  `inv`, `cholesky`, `eigh`, `svd`, `eig` or `hosvd` has its own copy of the routine in the generated program.
  `solve` and `lu` stand at each call as a whole; they name the line of the declaration around it.

## The order of the eigenvalues of `m.eig`

```blade
import math as m
let A: Array<Float64 like Idx<4>, Idx<4>> = [[0.3, -0.4, 0.0, 0.0], [0.4, 0.3, 0.0, 0.0], [0.0, 0.0, -0.5, 0.0], [0.0, 0.0, 0.0, 0.5]]
let (re, im) = m.eig(A)
// EXPECT: re = [0.5, 0.3, 0.3, -0.5]
// EXPECT: im = [0.0, 0.4, -0.4, 0.0]
```

The largest modulus comes first. Here all four have the modulus 0.5, and rounding must not decide. So moduli
that agree within a tolerance are a tie: the larger real part comes first, then the larger imaginary part.
So two eigenvalues whose moduli differ by less than the tolerance are ordered by their real parts, not by
their moduli.

- The tolerance is `4 n ε` times the largest modulus of the n x n matrix. ε is 1e-12 for Float64 and 1e-6 for
  Float32, the size of the cells that the iteration drops.
- The tolerance belongs to the whole matrix. Among eigenvalues smaller than it the order says nothing about the
  moduli: a diagonal matrix of 1.0, -3e-12 and 1e-12 answers 1.0, 1e-12, -3e-12.
- When the moduli stand in a row, each within the tolerance of the next, the whole row is one tie.
- Two moduli that differ by about the tolerance are still ordered by rounding. So are the eigenvalues of an
  ill-conditioned matrix, because their errors are larger than the tolerance.

`m.svd` and `m.eigh` have no such rule. They return real values in descending order, and equal ones are equal.

## How they run

You never call a library yourself. The compiler picks, and `blade plan` says what it picked:

- **Blade's own tiles** compute several cells of the result at once, each still added first to last. They
  are used for `gram(A, A)`, `gram(A, B)`, `matmul` and `m.mode_product`, for `method_for(X, X)` with a
  `comm` kernel that is a row product, and for a product you write as a map, all in Float64 and Float32.
  They need no permission to reorder. On a CPU with AVX-512 they use its wide vectors. The smallest sizes,
  and a `comm` nest over a few long rows, run a plainer loop, because it is faster there. The LLVM back end
  has the tile for the Float64 `comm` nest only. Current numbers are in `bench/results/stats.csv`.
- **OpenBLAS or MKL** does the rest of `gram` and `matmul`, when it is installed.
- **LAPACK** does solves and symmetric eigenvalues, when it is installed.
- **Without LAPACK**, solves, `det`, `inv`, `cholesky` and `qr` run in C++ kernels of the runtime
  (`src/cpp/blade_dense.hpp`): the matrix is factored 48 columns at a time and the rest updated by one
  matrix product, and a size of 8 or less is straight code. They may add in another order than the Blade
  source that defines each operation. A build with `BLADE_FP_REPRO=1`, the interpreter and the LLVM back
  end run that source, which is slower. So do `lu`, `lu_solve` and `solve` written inside a `where repro`
  function; `inv`, `det`, `cholesky` and `qr` are functions it calls, and `where repro` does not reach
  those. `BLADE_NATIVE_BODIES=0` runs the source everywhere.

`BLADE_BLAS=0` turns the libraries off. With a library on, `gram(A, A)` and the `comm` nest still use the
tiles; `--blas-prefer library` gives them to the library for one command, and `BLADE_BLAS_PREFER=library`
for good. Large sizes can be a little faster that way, depending on the CPU.
Results from a library agree to rounding, not to the bit.

### A product written as a map

A sum of products over one index is recognised by its subscripts, not by its spelling, and runs on the same
tile as `matmul`:

```blade
type I = Idx<19>
type T = Idx<23>
type J = Idx<31>
type G = Idx<5>
let a: Array<Float64 like G, I, T> = method_for(range<G, I, T>) <@> lambda(g, i, t) -> Float64(i + t) |> compute
let b: Array<Float64 like T, J> = method_for(range<T, J>) <@> lambda(t, j) -> Float64(t - j) |> compute
let c = method_for(range<G, I, J>) <@> lambda(g, i, j) ->
    reduce(method_for(range<T>) <@> lambda(t) -> a(g, i, t) * b(t, j), (+), 0.0) |> compute
let one = c(0, 1, 2)
// EXPECT: one = 3496.0
```

The other spellings are `prodsum(a(i), b(j))` over a range or over the rows of two arrays, and
`reduce(a(i) * b(j), (+))`. The operands may be transposed, may have more axes, and one factor may stand
behind the sum (`/ n`). The two axes that are summed over together must have one name, or one of them none: two
names are BL3027 in `prodsum`, `gram` and `gram_apply`, as in `a * b`. `blade plan` lists each one under `contraction v1`. It stays a loop when an axis is
read by anything but a whole index (`b(t + 1, j)`), when a length is not known at compile time, when the
fold starts from a number other than zero, when both operands have the innermost output axis, and when one
operand is a vector. Threads come from `where omp` on the map's kernel, as for any map.

## Not built

- Least squares in one call; solvers chosen from the type of a symmetric matrix; `m.cholesky` of a packed matrix.
- Derivatives of `det`, `inv`, `cholesky`, `qr` and of the decompositions.
- Several right-hand sides in one call.
- A solve that also returns the size of its error, or an estimate of how sensitive the system is.
- A linear operator as a value, for iterative solvers. `ad.jvp` and `ad.vjp` give its two actions.
