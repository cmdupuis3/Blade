# Recursive arrays: stopping early and storing less

Status: built. The meaning of `let rec` over arrays is in [formalism.md](../formalism.md) §7.5; this
page covers what it costs: when the loop stops before its extent, and how much of the array is kept.
Tests: `tests/corpus/recursive-arrays/`, `blade test optimize`. Recursion over product keys has its
own plan, [plan-scheduled-recurrences](../plans/plan-scheduled-recurrences.md).

## Iterating to convergence

```blade
type Budget = Idx<30>
let rec x: Array<Float64 like Budget> =
    match x with
    | zero -> zero
    | zero :: s -> zero :: 1.0
    | prefix :: n while abs(prefix(n - 1) * prefix(n - 1) - 2.0) > 0.000000001 -> prefix :: (prefix(n - 1) + 2.0 / prefix(n - 1)) * 0.5
let root = x(29)
// EXPECT: root = 1.41421356237469
```

With a `while` guard the extent is a budget, not a number of steps. The loop runs until the guard is
false. The last row then repeats to the end of the array, so reading the final row always gives the
converged value. If the guard is still true when the budget runs out, the program stops with BL8010
and names the array: a solve that did not converge cannot pass for one that did.

If you want to take whatever the budget gives, write the test inside the step:
`prefix :: (if <not done> then <step> else prefix(n - 1))`. The compiler recognizes this form and also
stops early, but never aborts. It does so only when the guard reads nothing but the previous row, since
then a false guard stays false. `BLADE_FREEZE_IDIOM=0` turns the recognition off; the values do not
change.

- The guard goes on the inductive arm only. On the seed arm it is BL1003, and so is `if` in its place.
- **A fold over a guarded array counts the repeated rows.** `reduce(x, (+))` above is 42.1, not the sum
  of the iterates. Read the last row instead.
- A guarded array cannot be differentiated ([automatic-differentiation.md](automatic-differentiation.md)).

## Storing less than the whole array

A recursive array that is only read at a few rows, or only folded, does not have to be stored.

```blade
type Step = Idx<10000>
type X = Idx<64>
function decay(u0: Array<Float64 like X>) -> Array<Float64 like X> = {
    let rec u: Array<Float64 like Step, X> =
        match u with
        | zero -> zero
        | zero :: s -> zero :: u0
        | prefix :: n -> prefix :: prefix(n - 1) * 0.999
    u(9999)
}
let last = decay(Float64(0..64))
```

`blade plan` reports `rec-window: applied`: this keeps 3 rows instead of 10,000. Two rows form a ring
that the steps reuse, and the third holds row 9999.

| The array is | Kept | Plan rule | Turn off |
|---|---|---|---|
| in a function or block, later read only at fixed rows, `u(9999)` | a ring of K + 1 rows, plus one row for each row read | `rec-window` | `BLADE_REC_WINDOW=0` |
| in a function or block, later only folded, with or without a few fixed rows | the ring, with each fold advanced as its row is written | `rec-fold-ring` | `BLADE_REC_FOLD=0` |
| in a function or block, with a `while` guard or its hand-written form, later read only at its last rows, `x(29)`, and read by no kernel or nested function | the ring; the repeated row is copied into the ring alone | `guard-ring` | `BLADE_REC_WINDOW=0` |
| at the top level, where its value is printed | the ring; the loop runs a second time to print | `rec-print-replay` | `BLADE_REC_REPLAY=0` |

K is the largest lag: 1 for `prefix(n - 1)`, 3 for `prefix(n - 3)`. None of this changes a value. Reads
before the start still give zero, even though the slot has been reused.

The whole array is kept, and `blade plan` says why, when:

- a step reads the prefix at anything but a constant lag, or uses it whole, as in
  `reduce(prefix, (+))`;
- the array is used whole later: returned, passed on, given another name, or read at a computed row;
- the array has a `while` guard and is read at an earlier row, or has no seed row;
- the ring would save little. It must need at most max(8, N/4) rows;
- the array is differentiated in reverse, which reads the stored values;
- a slice axis has a length only the run knows: the kept rows are sized when the program is compiled.

To get the saving, end the block with the rows or folds you need rather than with the array.

Measured on the recurrence benchmark in November 2026: a fold with the ring peaked at 6.4 MB instead of
51.8 MB, and took 13 ms instead of 25 ms. `examples/09` went from 1.07 GB of trajectories to 2.75 MB.

The full conditions are in [knob-notes.md](../reference/knob-notes.md), under each setting.

## Why it is this way

- **`while`, not `if`, as the guard.** In a `match`, `if` means "otherwise try the next arm". Here the
  next arm would be the seed, which makes no sense in the middle of a recursion.
- **Two forms with two meanings.** `while` promises convergence and aborts without it. The form inside
  the step makes no such promise, and the compiler may only make it cheaper.
- **The name disappears.** When the ring applies, later reads of `u` are rewritten to the kept rows and
  `u` itself is no longer bound. If the analysis ever missed a use, the result would be a compile
  error, not a wrong value.
- **Printing runs the loop twice.** Printing during the first run would change what a failing program
  prints. Both runs are the same machine code, so the printed digits are the computed ones.

## Not built

- A length known only at run time for the axis that recurs (BL3030). Give a static budget and a `while`
  guard instead. (An axis of a slice may have one, `Array<Float64 like Step, Idx<n>>`, and a row of another
  length stops the program, BL8011; the ring for such an
  array is not built.)
- `converged_at(x)`, the step at which the guard became false, and a warning on folds that count the
  repeated rows.
- The ring for a guarded array that is read at an earlier row than its last ones.
- An elementwise result over the whole array computed as the rows are produced, `traj * 2.0 |> compute`.
- Writing each row to a file as it is produced, so that a trajectory larger than memory can be saved.
- The top-level form in the LLVM lane and the interpreter. They keep the whole array.
