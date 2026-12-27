# Proposal: dense arrays without a row table (C++ lane)

Status: PROPOSED, for the owner. Nothing here is built. Written by lane c1, with evidence from a3, b2, c2.

## The question

The C++ lane stores a rank-2 array as one pool of cells plus a table with one pointer per row (`T**`). A cell is read
as `A[i][j]`: load the row pointer, then the cell. The LLVM lane has no table (`src/EmitLlvm.fs`, "STORAGE MODEL").
Does a dense rectangular array need the table?

For reads it does not. `allocate<>` puts every cell in one pool in row-major order, so the row is at
`base + i * stride`.

## What the table costs

Reserved core, one thread, g++ 14.2 with Blade's flags, in-program timer. Hand edits of the emitted C++.

| program | table | without | ratio | what changed |
|---|---|---|---|---|
| pm50_stride, 6,000,011 rows of 1 cell | 100.7 ms | 60.3 | 0.60 | the table is not built or read |
| the same, only the reads changed | 100.7 | 91.1 | 0.90 | the table is still built (48 MB) |
| pairkernel, 2503 rows of 3 cells | 35.1 | 33.3 | 0.95 | flat reads, scalar exp |
| pairkernel with a vector exp (a3) | 37.1 | 13.7 | 0.37 | the loop over rows becomes a vector loop |
| pair kernel without library calls (a3, built) | 13.7 | 8.4 | 0.61 | the same; two separate jobs |
| tensorop, 256-bit vectors | 188.5 | 198.8 | 1.05 | flat is SLOWER |
| tensorop, 512-bit vectors | 330.1 | 188.5 | 0.57 | with the table g++ gathers across rows |
| stencil, rows of 2003 | 16.8 | 16.8 | 1.00 | nothing to gain on long rows |

The cost appears in three places:

1. a vector loop that runs over a table axis: g++ sees a pointer load per step, knows no stride, and stays scalar or gathers;
2. arrays with many short rows: 8 bytes per row, built and read;
3. small matrices: the cells and the table are two blocks (gap G687).

How common is 1? A text scan of 152 emitted programs (32 bench kernels and a systematic sample of examples and corpus)
found 2398 innermost loops. 119 of them (5%), in 27 programs, index a row table with their own loop variable: 88 row
views, 18 subscripts `X[i][j]`, 13 walks inside intrinsics. The count is static. It says nothing about how hot a loop is.

`docs/plans/plan-static-array-erasure.md` measured the same change as worth nothing and is right about what it
measured: long rows, where the pointer is loaded once per row. It did not measure loops over the table axis.

One loss that looks like the table is not: in a fold, a row pointer that is fixed in the loop was loaded inside it
(matvec, 73.3 -> 26.5 ms when hoisted). That needs no change of storage. It is with b2.

## What would change

A type for dense arrays whose `data` is a small value in place of `T**`:

```cpp
template<class T> struct Rows { T* base; size_t stride; T* operator[](size_t i) const { return base + i * stride; } };
```

`A[i][j]` and `A.data[i]` keep their spelling, so loops do not change. The prototype did exactly this
(`bench/perf-review/c1/flat.py`, `flat3.py` for three axes) and all printed values stayed the same, except the last digits
of pm50_stride's reordered sum.

**What decides.** The index types: every axis `isPlainDenseAxis` (a3, `src/IRStorage.fs`), meaning kind plain, rank 1, no
symmetry, no dependence on another axis, no halo window.

**What keeps the table:**

| kind | why | built at |
|---|---|---|
| packed symmetric and antisymmetric | rows of different length | `build_skeleton`, `build_skeleton_strict` |
| orbit (wreath) | irregular rows | `orbit_wreath_utilities.hpp` |
| ragged | rows of different length | `CodeGenExpr.fs` 4286, 5691; `CodeGenLoopNest.fs` 10686, 10718; `CodeGenCuda.fs` 2900; `nested_array_types.hpp` 595 |
| grouped (`group_by`) | rows point into a pool in group order, or into the SOURCE's own cells | `CodeGenBinding.fs` 6306, 6358, 6400, 6437, 6542, 11798; `CodeGenCuda.fs` 2809 |
| window of a streamed source | only the window's rows are set, the rest are null (a3) | `CodeGenCuda.fs` 4161 |

The last one is dense by its type but not in memory. It needs a base moved back by the window's start, or its own type.
Until then the type alone cannot decide, and that is the main open point of the design.

**Sites.** Lines that spell the type (`Array<{`), its pointer type (`promote<{`) or read `.data[`, counted by text in
master 2750139 plus lane c1's edits:

| generator | Array | promote | .data[ | allocate | deallocate | pool_base |
|---|---|---|---|---|---|---|
| CodeGenBinding.fs | 29 | 14 | 10 | 14 | 24 | 44 |
| CodeGenExpr.fs | 22 | 24 | 9 | 19 | 25 | 10 |
| CodeGenLoopNest.fs | 8 | 9 | 15 | 27 | 46 | 18 |
| CodeGenCuda.fs | 14 | 7 | 1 | 17 | 12 | 16 |
| CodeGenState.fs | 1 | 9 | 0 | 14 | 12 | 2 |
| CodeGenSmallStorage.fs | 6 | 1 | 0 | 5 | 5 | 1 |
| CodeGen.fs | 3 | 1 | 3 | 3 | 4 | 5 |
| CodeGenFusion.fs | 3 | 2 | 2 | 4 | 0 | 6 |
| CodeGenExprSupport.fs | 1 | 0 | 4 | 5 | 4 | 5 |

The numbers include comments. Most sites would keep their text if one function named the type.

**Runtime (`src/cpp`).** `allocate`, `deallocate`, `pool_base` need a dense form without a skeleton. `blade_lapack.hpp`,
`blade_linalg.hpp`, `blade_linalg_views.hpp`, `blade_linalg_cuda.hpp` and the tiles take row tables as arguments; they
need a flat overload, which most of them would rather have (`row_major_base` exists to undo the table).

**LLVM lane.** Nothing for storage: it is flat already. Whatever C code both lanes share with a row-table argument needs
its flat overload called.

## Risks

- **A producer I have not found.** I listed the tables by searching for `new T*[..]`, `alloc_rows` and row assignments. I read
  the sites, I did not run them. A whole-row store (`G(0) = b`) copies cells since gap G512, so it is no obstacle.
- **Views.** `let row = G(0)` and `Array<T, 1>{ A.data[i], A.extents + 1 }` work unchanged. A rank-2 view of a rank-3
  array must carry its strides.
- **Extents behind a pointer.** The stride is read through `extents`. Where g++ cannot see that table it stays a load.
  The proxy holds the stride by value for this reason, at the price of a third word per array.
- **It can lose.** tensorop was 5% slower at 256 bits. The cause is not known.
- **Emitted-text tests.** Many harness tests pin the text of loops and declarations. How many, I have not counted.
- **CUDA** is untested here: there is no device in this container.

## Relation to other work

- **a3's direct rows** (`BLADE_DIRECT_ROWS`) give loops over row views the flat address now, without changing storage. It takes
  the largest group of sites. After it, what the representation still buys is points 2 and 3 above, and the subscript sites.
- **G687 and c4's small arrays**: without a table a small matrix is one block. G687 was not recommended because one block
  for cells AND table breaks `blade_pool`'s bookkeeping. Here the block stays a plain `new T[n]`.

## Stages

Each stage can land alone.

1. One function in the generators that names an array's C++ type from its index types. No change of output.
2. Flat overloads in the runtime headers, unused.
3. The dense type for locals that never leave their function, behind a switch.
4. Parameters, results and struct fields.
5. The streamed window; then drop the skeleton for dense arrays.

## Recommendation

Land a3's direct rows and b2's hoisting first and measure again. They take the measured losses in loops at little risk.
Decide on the representation for its memory (many short rows) and for small matrices, not for loop speed. If those
matter to the owner, do stages 1 and 2 first: they cost little and commit to nothing.
