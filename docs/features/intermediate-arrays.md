# Fewer intermediate arrays

Status: built. Write arithmetic on whole arrays, and name what you like. The compiler removes the arrays
that nobody needs. `blade plan` lists what it did; [knob-notes.md](../reference/knob-notes.md) has the
rules of every pass. Tests: `blade test optimize`, `tests/corpus/memfree/`.

```blade
let a: Array<Float64 like Idx<4>> = [1.0, 2.0, 3.0, 4.0]
let b: Array<Float64 like Idx<4>> = [2.0, 2.0, 2.0, 2.0]
let c = a + b * a - b |> compute      // one loop, no arrays for the steps
// EXPECT: c = [1.0, 4.0, 7.0, 10.0]
```

| What the compiler does | Rule in `blade plan` | Switch |
|---|---|---|
| Joins a chain of elementwise steps into one loop | `elementwise-fusion` | `BLADE_FUSION` |
| Computes a repeated expression once | `cse` | `BLADE_CSE` |
| Reuses the memory of a finished array for the next one of its size | `pool-reuse` | `BLADE_POOL_REUSE` |
| Hands a dense array to a file writer without a copy | | |
| Skips an array that is only read once | `compute-elision` | `BLADE_COMPUTE_ELIDE` |
| Folds a map without storing it, a halo map too | `fold-form` | |
| Drops range checks that index sets, loop bounds and conditions prove | `range-proof` | `BLADE_RANGE_PROOF` |
| Keeps a small array of fixed shape in the frame, not on the heap | `stack-cells` | `BLADE_STACK_CELLS` |
| Stores a dense array without a table of row pointers (C++ back end, off unless you set the switch to `1`) | `flat-rows` | `BLADE_FLAT_ROWS` |
| Reads the rows a kernel takes straight from the array's cells, without the row table | `direct-rows` | `BLADE_DIRECT_ROWS` |
| Makes `let b = a` in a function a second name, where nobody writes either and nothing keeps b (off unless you set the switch to `1`) | `copy-elision` | `BLADE_COPY_ELIDE` |
| Lets a recursion's step write its row itself | `row-dest` | `BLADE_ROW_DEST` |
| Keeps two or three rows of a guarded recursion that is read at its end | `guard-ring` | `BLADE_REC_WINDOW` |

Set a switch to `0` to compare. None of these changes which values a program computes, apart from
rounding: joined steps let `a * b + c` be rounded once ([fast-folds.md](fast-folds.md)), and so may folds over an
array without a row table.

## Small arrays

A 3 x 3 matrix on the heap is two blocks of memory: its cells and its row table. An array of at most 64
cells whose lengths are known at compile time is kept in the function's frame instead, when the function
that makes it also drops it. A call writes its result straight into the caller's frame.

```blade
type R = Idx<3>
type M = Array<Float64 like R, R>
function product(a: M, b: M) -> M = (range<R, R> <@> lambda(i, j) -> prodsum(a(i), b(j))) |> compute
function trace(a: M) -> Float64 = {
    let square = product(a, a)          // no heap block: `product` writes into this frame
    square(0, 0) + square(1, 1) + square(2, 2)
}
let m: M = [[1.0, 2.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 3.0]]
let t = trace(m)
// EXPECT: t = 15.0
```

The small arrays of a tuple or a struct that a call returns go to the caller's frame too, each on its own, and so
does the array that the arms of an `if` return. Both compiled back ends do it (the LLVM one takes no struct
parameters). Larger arrays stay on the heap, and so do the arrays of a function that calls itself and of the functions
it calls: their frames stay small, so the recursion can go as deep as before.

An array that something may still name when its block is over stays on the heap: a returned one, one that a closure,
a tuple, a struct or a waiting map keeps, one whose name is given another array. `blade plan` gives the reason under
`stack-cells`.

## When it does not

A step is moved, repeated or skipped only if the compiler can show that nothing would notice. So a
function that writes to an array, draws a chart or may fail stays where you wrote it, and `blade plan`
gives the reason. The facts come from one summary per function (`src/Effects.fs`): what it reads, what it
writes, whether it can fail.

This was learned from a real bug. A recursion whose test had a side effect was once cut short, and gave a
different answer. Since then a test may only call functions that are shown to have none.

A user never has to declare a function pure. If the compiler cannot tell, it keeps the program as written.

## When memory is freed

A function frees every array it made, except the ones it returns. Those belong to its caller, which frees
them in turn: one array, each array of a tuple or a struct (a tuple inside a tuple too), or the one that a
returned `if` or `match` picks.

```blade
type J = Idx<4>
type A = Array<Float64 like J>
function second_row(k: Int64) -> A = {
    let table = method_for(range<J>, range<J>) <@> lambda(i, j) -> Float64(i * 4 + j + k) |> compute
    let row = table(1)
    row                               // a copy of the row leaves, the table is freed
}
let r = second_row(1)
// EXPECT: r = [5.0, 6.0, 7.0, 8.0]
```

A `mut` parameter that a function hands back, or a row of one, stays the caller's own array: nothing is
copied and nothing is freed twice.

## Where an array lies

On Linux an array of 4 KB or more starts on a cache line, and one of 4 MB or more asks the system for huge
pages. Both save time when the array is first written. `BLADE_POOL_ALIGN` and `BLADE_POOL_HUGE` change the
limits, and `blade plan` prints them as `pool placement`.

## Not built

- Reusing memory from one call of a function to the next.
- Reuse between arrays of different sizes.
