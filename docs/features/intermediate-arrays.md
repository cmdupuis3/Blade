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
| Folds a map without storing it | `fold-form` | |

Set a switch to `0` to compare. None of these changes which values a program computes, apart from
rounding: joined steps let `a * b + c` be rounded once ([fast-folds.md](fast-folds.md)).

## When it does not

A step is moved, repeated or skipped only if the compiler can show that nothing would notice. So a
function that writes to an array, draws a chart or may fail stays where you wrote it, and `blade plan`
gives the reason. The facts come from one summary per function (`src/Effects.fs`): what it reads, what it
writes, whether it can fail.

This was learned from a real bug. A recursion whose test had a side effect was once cut short, and gave a
different answer. Since then a test may only call functions that are shown to have none.

A user never has to declare a function pure. If the compiler cannot tell, it keeps the program as written.

## Not built

- Reusing memory from one call of a function to the next.
- Reuse between arrays of different sizes.
