# What Blade lacks beside Fortran

Status: OPEN, shortened 2026-12-23. Two audits (2026-08-29 and 2026-09-05) asked what, apart from
symmetry, keeps Fortran users away. Most of what they asked for is built, and has pages. This plan keeps
the rest. Section numbers are those of the first audit, because other plans cite them.

| Built | Page |
|---|---|
| Joining elementwise steps, reusing memory, one effect summary per function | [intermediate-arrays.md](../features/intermediate-arrays.md) |
| Iterating to convergence, storing only the rows needed | [recursive-array-storage.md](../features/recursive-array-storage.md) |
| Derivatives through recurrences and solves, units on gradients | [automatic-differentiation.md](../features/automatic-differentiation.md) |
| Factor once, solve many times | [linear-algebra.md](../features/linear-algebra.md) |
| Random samples with addresses | [random-numbers.md](../features/random-numbers.md) |
| Input lists and run records | [input-records.md](../features/input-records.md) |
| Reproducible folds, per function | [fast-folds.md](../features/fast-folds.md) |

## 0. The finding that outlasted the audit

Most defects were places where Blade broke its own rule: the same computation in two spellings, three
times apart in speed, or a permission dropped without a word. Tests that compare two spellings of one
program are proposed in [plan-fastest-way-principles.md](plan-fastest-way-principles.md).

## 3. Calling other languages, and being called

Nothing is built. Blade cannot call a C or Fortran library that is not wired into the compiler, and a
Blade program cannot be a part of someone else's model. This is the largest gap.

- **Calling out.** A `foreign` block declares a function with its units and index types, and every call is
  checked against them. A storage clause says how arrays are laid out, and the compiler converts. The
  derivative and interpreter lanes refuse a foreign function unless the declaration says how to handle it.
- **Being called.** `blade compile --lib` turns an `export function` into a C function that takes a plain
  block of memory and its sizes, with a header. The CUDA route already flattens arrays this way. It needs
  a start and a stop call for module state.
- **More of LAPACK**, chosen by the type of the matrix: packed Cholesky for a symmetric one, several
  right-hand sides, QR, least squares.

## 4. Memory that grows with the number of machines

`--mpi` splits the work, but every process holds every array in full. Folds, scalar results and `halo`
stencils do not run under it. The design is [plan-distributed-memory.md](plan-distributed-memory.md).
One smaller idea is not in it: the two sides of `<&>` over different index spaces could run as two
threads.

## 5. Data as it comes

- **Compressed Zarr stores.** None can be read, which rules out most published climate data. The place in
  the code for a decoder is prepared, and the Icechunk reader already contains one for zstd.
- **Units from files.** NetCDF files state the units of their variables; nothing reads them. Blade could
  check them against the declared type. A variable stored with a scale factor is refused rather than
  misread.
- **Paths at run time.** A store's path is text in the program, so each input file needs its own
  executable. The shape would stay fixed at compile time, and the check for it exists for NetCDF (BL8012).
- **Packages.** `BLADE_STDLIB` adds a folder of modules; there is no way to fetch one.

## 6. Derivatives of a converged solution

A recurrence can be differentiated by running it backwards. A solution found by iterating does not need
its history: one more linear solve gives the derivative. The `while` guard marks where that could apply.
It should be offered only for an equation the user states, never guessed from a stopping test. The same
work would give a linear operator as a value, and Newton's method without a stored Jacobian.

Also open, from the second audit: a solve that reports its error and how sensitive the system is, and
saving a long recursion to resume it later.

## 7. Defects from the audit still open

Seen again on 2026-12-23. Of the other 15 on its list, some were not checked again, among them a
dropped `omp` on nested symmetric outputs and memory alignment in the C++ back end.

- A second `nc.write` to the same path replaces the file and loses the first array, without a message.
- Under `BLADE_LLVM=1`, `where cuda` on a lambda is ignored without a message.
- An array literal in an arm of `if` (`if p then [x, x] else [0.0, 0.0]`) passes `blade check` and is
  refused when compiled (BL7001). Bind each array first.

## 8. Small things

`--mpi` on `emit`, so that the split program can be read. Axis labels of plots that show units.

## 9. Not recommended

- Extending the CUDA generator. It handles one expression per kernel; a GPU route would be
  [plan-mlir-backend.md](plan-mlir-backend.md).
- A scheduler that builds a graph of tasks at run time. The graph is known when compiling.
- Threads inside threads.
