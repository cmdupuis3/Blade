# The LLVM back end

Status: experimental, off by default. With `BLADE_LLVM=1`, `blade run`, `compile` and `emit` write LLVM
IR and hand it to clang instead of writing C++ for g++. Tests: `blade test llvm`.

```powershell
$env:BLADE_LLVM = "1"
blade run prog.blade
```

The whole program goes through LLVM or none of it. When something is not supported, one line names it and
the program is compiled through C++ as usual:

```
[blade] llvm lane refused: ... ; falling back to C++
```

It needs clang: the one on `PATH`, on Windows also `C:\msys64\clang64\bin\clang.exe`, or `BLADE_LLVM_CLANG`.
A clang older than 19 is run with `-fno-slp-vectorize`: clang 18's SLP vectorizer gives wrong values for some
short folds on AVX-512 (gap G802). `blade doctor` says when the flag is on.

## What it is for

Compile time. Six programs reached an executable 4.5 times faster than through g++ (2026-08-18), because
clang reads no C++ headers. Run time was level on large inputs, and this is expected: Blade's speed comes
from which loops it writes, and it can write those in either language. Current timings per kernel are in
`bench/results/stats.csv`, and a comparison of the two back ends in `bench/notes/perf-review/c2.md`.

It is also a second compiler to check the first against.

## What it covers

Numbers, booleans and strings; dense arrays of fixed size; symmetric and antisymmetric packed arrays of
any rank; ragged rows and `group_by`; arrays made by a map over a length known only when the program runs
(`method_for(0..n) <@> f |> compute`), also passed to and returned from named functions, and the pair map
over one (`comm` or `anticomm`); `let rec`, with `while`; folds; `match`; functions and recursion.
In the last count (2026-10-17) it compiled 513 of 788 comparable test programs, 65%.

It declines, among others:

- complex numbers, structs, functions passed to named functions;
- files (NetCDF, Zarr, CSV, Icechunk), plots, CUDA and MPI;
- a fold over one axis of a matrix (`reduce(A, (+))` at rank 2 or more);
- `group_by` on text keys or on several keys;
- an array whose size is known only when the program runs, when each cell of a map would be such an array,
  when three or more of its axes commute, when a function takes or returns the packed triangle over it, or
  when a map that is not stored walks two such arrays together (`zip`).

`where omp` is accepted but starts no threads: a fold is vectorized instead, and the build says so.

## How it is built

- `src/EmitLlvm.fs` writes the IR as text, and clang compiles it in one step at `-O3`. Local variables are
  stack slots; LLVM turns them into registers.
- An array is one block of memory with its sizes written into the code. Ragged rows are one block plus a
  table of row starts, so a read is one lookup. When the row lengths are known the table is a constant.
- `src/cpp/blade_llvm_shim.c` allocates, prints and reports errors, with the same output as a C++ build,
  byte for byte.
- Memory allocated in a function or a loop step is freed when it ends, unless it is returned. A function
  that returns a row of an array it made returns a copy. The caller frees what a function
  returns, however often the returned name was assigned, when the call made every value it held.
- Arithmetic follows the same contract as the other back ends ([formalism.md](../formalism.md) §2.4),
  and folds the same rules ([fast-folds.md](fast-folds.md)).

| To check | Run |
|---|---|
| the emitted text, no compiler needed | `blade test llvm goldens` |
| one folder of `tests/corpus` in both back ends | `blade test llvm <folder>` |
| the ordinary suite through LLVM | `blade test --llvm-backend` |
| compile and run times against C++ | `blade test llvm-bench` |

`BLADE_LLVM_FACTS=off` leaves out what the compiler tells LLVM about the program, which helps to find a
wrong one. `BLADE_LLVM_FACTS=<class>:off` leaves out one class:

| Class | What it says |
|---|---|
| `fnattrs` | functions end, do not recurse, do not free |
| `paramattrs` | an array nobody writes is read-only |
| `fmf` | which sums may be reordered, which products fused |
| `libm` | `sqrt`, `floor`, `ceil` and `abs` are LLVM's own operations; other math functions have no side effects |
| `arith` | the checks of integer division and of a conversion to an integer are part of the loop, not a call |
| `inline` | the runtime calls made once per cell (a group's number, a membership test) are part of the loop, not a call |
| `sums` | a sum that may be reordered, over 16 or more cells, is vectorized along its row and not unrolled |
| `flatten` | a loop nest over a whole array is one loop, because the array is one block |
| `independent` | the cells of a recurrence's front do not depend on each other |

A loop that calls `exp`, `log`, `log10`, `^`, `sin`, `cos`, `tanh`, `sinh`, `cosh`, `atan` or `atan2` is vectorized with
the C++ back end's vector functions, which give the bits of the scalar ones (`BLADE_VECTOR_MATH`).

A loop whose cells can stop the program (a conversion to an integer, an index nothing bounds) runs first as a
copy that only notes a failure, which can be vectorized. If a cell failed, the loop runs again as written, and
stops the program with the same message. `BLADE_CHECK_REPLAY=off` turns this off.

`BLADE_VECTOR_WIDTH` sets the width of the vectors: 512 bits for the whole program on a CPU with AVX512-BF16
(`auto`, the default), `256`, or `512`.

With `blade run --memcheck` the program prints how many blocks it allocated and
freed, and a freed block is filled with a pattern, so a read after the free shows in the values.

**Two measured dead ends.** Splitting a symmetric map into square tiles cost about 7% and won nothing, so
it is off (`BLADE_LLVM_BRICKS` turns it on). Unrolling the loop over ragged rows helps only below about 8
rows.

## Not built

- Threads.
- Ragged arrays returned from functions; two ragged arrays walked together; row starts padded to full
  vector width.
- Compiling at run time, for sizes read from a file. This is the one thing LLVM offers that C++ output
  cannot.
