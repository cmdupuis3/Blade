# NaN as poison

Status: phases 0 to 3 built 2026-12-28, behind `BLADE_NAN_POISON`, which is OFF by default. Phases 4 to 6 are not
built; section 11 says what is missing. The owner chose the direction on 2026-12-24 ("Let's plan the poison
strategy") and ruled the seven points of section 12 on 2026-12-27 (decision G848).

**Read** means read in the source at `25cb4e7`. **Measured** means run on 2026-12-24 in a Linux container (Intel Xeon
2.1 GHz with AVX-512, 4 cores, g++ 14.2.0, clang 18.1.3), with the default flags unless the text says otherwise.
Timings are medians of 31 alternating runs, load average 2 to 4. Treat 5% as noise.

## 1. The rule

A float operation may make a NaN or pass one on. The program stops where a NaN would become observable.

The sentence for formalism 2.4:

> **A NaN is not a value a Blade program holds.** A float operation may produce or carry one, but a NaN that would be
> stored, shown, or used to decide anything stops the program (BL8018).

- `inf` stays a value. `1.0 / 0.0` is `inf` and may be stored and printed.
- A complex number counts as NaN when either part is NaN.
- The symmetry section (formalism, line 2515) already has the first sentence. This plan makes it true.

### 1.1 What the failure contract must add

Two sentences go under "Which failure a failing statement reports":

1. The statement that fails is the one whose store, or whose decision, would have used the NaN. The operation that
   made the NaN may stand in an earlier statement.
2. **A licence covers the NaN too.** Where a build may reassociate a fold or fuse `a * b + c`, it may meet a NaN that
   the written order does not, or miss one that the written order does.

The second sentence is needed because the default build already does both (section 4.1). Clause (a), "a program that
completes under the reference reading completes", would otherwise need a replay.

## 2. Where the tests go

### 2.1 Stores

The list follows the program text. It must not depend on what the optimizer keeps in memory: the interpreter has to
stop on the same programs.

| Place | Store? |
|---|---|
| The value of a module-level `let`: scalar, each tuple member, each struct field | yes |
| A cell that `\|> compute` fills, at module level or in a function body | yes |
| A deferred map, where a forcing use runs it (formalism 10.2). An array argument is such a use | yes |
| An array literal's cell; a `let rec` cell; `a(i) = v` and `a(i) += v`; an assignment to a module-level `let mut` | yes |
| An expression on its own line, which is printed | yes |
| `display.*`, a plot, a provider write (BL8015 today, which refuses `inf` too) | yes |
| A deferred map's own `let` | no: it is a value waiting to be used |
| A scalar `let`, a scalar argument, a scalar result, inside a function, a kernel or a block | no: names for a value in flight (question 1) |
| A fold's result as such | no: it is tested where it is stored |

The last row corrects the first outline: a row mean inside a map would be tested once per row and again in the cell it
goes into, and the second test sees everything the first one does.

An operand that a map or a fold reads in place is in flight too, also when it is written `|> compute` inside the
call: it has no name to be stored under. The map or fold that reads it is tested.

Copies need no test, because their source was tested: `sort`, `transpose`, `stack`, `join`, `decompact`, mask
compaction, gathers.

**One consequence carries most of the design: every stored array is clean.** Provider reads refuse NaN (read: BL8015),
there is no `nan` literal (measured: BL2001), and stores are tested. So a NaN can only be a value computed since the
last store.

### 2.2 Laundering points

A laundering point turns a NaN into a value that is not a NaN. The list comes from `IRBinOp` and `IRUnaryOp`
(`src/IR.fs`), the names of `blade ide surface`, and the runtime headers. Entries marked M were run in the compiled
lane with a NaN made by `0.0 / 0.0`.

| Point | Today | Launders? |
|---|---|---|
| `<` `<=` `>` `>=` `==` `!=`, and through them every `if`, `&&`, `\|\|`, guard, struct `where` and mask predicate | false; `!=` is true (M) | yes |
| `while` guard of a `let rec` | the comparison is false, so the recursion counts as converged. `x` prints `[1.0, nan, nan, ...]` with exit 0 (M) | yes; the worst case found |
| Running max or min, `if a > b then a else b` | `[1.0, nan, 2.0]` gives 2.0 (M) | yes |
| `x ^ y` | `nan ^ 0.0`, `1.0 ^ nan` and `nan ^ k` with an Int `k = 0` are all 1.0 (M) | yes, unless the exponent is a nonzero literal |
| Sort keys | every NaN orders first (read: `blade_runtime.hpp:364`, `blade_external_sort.hpp:46`) | yes |
| `unique`, `intersect`, `union`, `group_keys` | all NaNs are one value (read: `blade_runtime.hpp:374-381`; `group_keys` M) | yes |
| `contains(a, v)` | scalar `==`: false for a NaN `v` | yes |
| Complex `*` | `(inf, nan) * (1, 1)` is `(inf, inf)` (M): the C99 recovery in `__muldc3` | yes |
| Complex `/` | `(1, 1) / (inf, nan)` is `(0, 0)` (M) | yes |
| Complex `abs`, `sqrt`, `tanh`, `exp` | `(inf, nan)` gives `inf`; `(nan, inf)` gives `(inf, inf)`; `(inf, nan)` gives `(1, 0)`; `(-inf, nan)` gives `(0, 0)` (M) | yes; treat every complex intrinsic so |
| Float to integer casts (BL8014); `lgamma`, `digamma` (BL8008); bounded types and random-draw parameters (BL8001) | stop on a NaN (M) | no: already a stop |
| `real(z)`, `imag(z)` | drop the other part, which decides nothing | no |
| `+ - * / %`, unary `-`, `abs`, `fma`, `floor`, `ceil`, float to float casts, `atan2`, real `sqrt exp log sin ...` | NaN in, NaN out (`%`, `floor`, `atan2` M; the rest IEEE and libm) | no |
| `min`, `max` | give the NaN back (M; since Dec 2026 names of the language, before only in `let static`) | no |
| `hypot` | `hypot(inf, nan)` is `inf` (M, C99) | yes; this row was missing from the first version |
| scalar `a <\|> b` | a NaN `a` is not zero, so it is picked and passed on | no |

Three more places are not operators:

- **Structural zeros.** `AntisymIdx` stores no diagonal, and formalism 3.9 lets the 0 stand in for a NaN there. It
  stays, and the formalism should name it as the one exception.
- **Solvers.** Their inputs are arrays, so they are clean. Inside, a NaN from overflow meets the pivot comparison
  (`m > big`). `m.solve` and `gram` on a NaN matrix gave NaN results (M). Testing the outputs is enough. A reference
  BLAS that skips zero factors can turn `inf * 0` into 0 (known, not measured).
- **Compiler-written code that uses NaN on purpose.** `MathDecls.finiteAndP` asks `x - x == 0.0`, a comparison with a
  NaN when `x` is `inf`. svd and eigh would stop with BL8018 instead of their own BL8008. Such code needs an internal
  finiteness predicate; `src/*/compiler/` must be searched for it.

A user's `x != x` is the same idiom (`loops/606` uses it). It would be false on a stored value and stop on a computed
one. See question 5.

### 2.3 The invariant to protect

A new intrinsic missing from the table is a silent wrong answer. So the classification is one exhaustive function over
`IRBinOp`, `IRUnaryOp` and the array operations, with no catch-all arm, like `irNodeMayAbort`: a new case does not
build until someone decides.

## 3. Why this and not a stop at the operation

| Kernel | Test every operation (OR) | Test the stored result |
|---|---:|---:|
| `a - b` | 0.96 to 1.12 | 0.93 to 1.07 |
| 10 operations per cell | 1.02 to 1.37 | 0.98 to 1.02 |
| guarded division | 0.98 to 1.32 | 0.98 to 1.25 |
| fold of `a / b` | 1.07 to 1.55 | 0.97 to 1.05 |
| recurrence | 2.9 to 3.8 | 0.98 to 1.04 |

Measured: time against the plain loop, at 3001 to 3,000,017 cells, with `-march=native` and `x86-64-v3`. Not every
kernel ran at every size. The loops stay vectorized. A test that leaves the loop at each cell stops vectorization and
costs 1.3 to 10 times.

What else speaks for it:

- **Arithmetic stays pure.** `+ - * / sqrt` get no failure of their own.
- **No false stops.** A divided lane that a mask throws away is never stored. A hardware flag did report such lanes on
  `x86-64-v3`.
- **A comparison over stored cells needs no test**, since stored cells are clean. `if x > 0.0` over an input array
  costs nothing.

What it gives up:

- A NaN that is made and thrown away is legal, and nobody is told.
- The stop comes later than the operation. The message names the store, not the cause.
- The table in 2.2 must be complete.

### 3.1 The optimizer: arithmetic moves, tests stay

**Built otherwise** (see section 5; the team's choice, not the owner's word): a test is part of the expression it
guards, so whatever moves a kernel moves its tests, and nothing has to be put back. What a pass has to learn is that a
test may move with its cell where nothing observable stands between. Compute elision and fusion have learned it; the
others decline a cell with a test, as they do any cell that may stop (the register's row G848 has the count). Behind
the optimizer, `NanPoison.dropRedundant` removes a test whose NaN a later test is sure to see.

The first outline said that only laundering points touch the failure facts. The code says otherwise: **every statement
that stores a float may now stop.** Two families of passes notice.

| Family | Example | Rule |
|---|---|---|
| Passes that drop a store | `BLADE_COMPUTE_ELIDE`, `FOLD_MAP_ELIDE`, `GATHER_ELIDE`, `CALL_ELIDE`, `REC_WINDOW`, `REC_FOLD`, `TRANSPOSE_ELIDE`, the streaming passes | The dropped store's test moves into the loop that now makes the cells |
| Passes that merge statements | `SIBLING_FOLDS`, `SIBLING_MAPS`, `EPILOGUE_LEGS` | One flag per statement, tested after the shared loop in statement order |

Measured with `blade plan`: in `let r = v / z |> compute`, `let s = reduce(r, (+), 0.0)`, compute elision removes `r`.
The program still says `r` is stored.

- If the consumer only propagates, as a `(+)` fold does, one test of its accumulator covers every dropped cell: 0.98
  to 1.09 of the plain time at 3001 cells (measured, `a * b` summed in 32 lanes).
- If it launders, each cell needs a test: 1.5 to 2.0 at 3001 cells, 0.86 to 1.11 from 100,003 up.

A pass that crosses a write, a print or another failing statement between the two must decline, as it does today for a
producer that may stop.

**Scoped algebra runs before all of this** ([plan-indexed-algebra.md](plan-indexed-algebra.md), "Order, and NaN";
experimental). It is the first optimizer pass of lowering, ahead of `NanPoison.markModule`, and it rewrites cell arithmetic only: no
store, cell or axis goes away, so the list of 2.1 stands and the tests go on the program it leaves. Its own rule is
that a float rewrite needs finite operands and proved ranges on both paths, and keeps the source otherwise. So it
neither makes a NaN nor removes one, clause (b) of the failure contract holds, and the `opt-diff` check of section 10
needs no exception. The facts of section 6 are the ranges it needs, so the two plans share one pass. One proposal in
that plan drops the range for the odd terms of a licensed fold over an antisymmetric pair. It then misses a NaN as a
reassociated fold does (4.1, second row), which the licence sentence of 1.1 allows, ruled on 2026-12-27.

A comparison with an unproven operand does not become "may abort" in `irNodeMayAbort`. It sets a flag that belongs to
its statement. Inside the statement it may move and be vectorized. It may not be hoisted out of an arm or a guarded
body, because that would raise the flag for a branch never taken. The effect on `omp` is an OR reduction, on licensed
folds one flag per lane, on `cuda` section 5.

## 4. Locating and deciding

### 4.1 The default build makes NaNs of its own

Measured, compiled default build against the interpreter:

| Program | Default build | Contraction off, or `BLADE_FP_REPRO=1` | Interpreter |
|---|---|---|---|
| `sqrt(x * x - y * y)` with x = y = 0.1 | `nan` | 0.0 (contraction off) | 0.0 |
| sum of 64 cells, two of `1e308` then two of `-1e308`, repeated | `nan` | `inf` (repro) | `inf` |

The first is the important one. It is ordinary code, there is no fold in it, and `x = y` is not rare. Fusing gives
`x * x - y * y` a residue of about -1e-18, and `sqrt` of that is NaN. The outline named only the reordered fold;
**contraction makes the same problem in every map.**

### 4.2 What a replay would do

When a store's test fails, a cold copy of the statement runs in written order without contraction:

1. It recomputes the cells that are NaN. Every one that comes out clean is stored, and the run goes on.
2. If one is still NaN, the reference fails too. The copy tests every operation and names the first that made a NaN,
   with its position and cell.

A 20-line prototype of step 1 repaired all cells of the `sqrt` example (measured). For flags the replay recomputes the
whole statement, because a wrong decision may have spread.

| Statement | Replayable? |
|---|---|
| Map or fold over arrays it does not write | yes. The borrow rule keeps the inputs unchanged until the map is forced |
| Keyed random draws | yes: the same key gives the same draws |
| `let rec` stored whole | yes |
| `let rec` with a ring of rows | only from the start, and the seeds must still exist |
| A kernel that writes in place, `a(i) = f(a(i))` | no: the input is gone |
| A streamed provider read | yes, at the price of a second read; the file must not have changed |

A stop cannot be caught, so nobody sees an array that was overwritten before the test. In-place statements need no
test before the overwrite; they only cannot be replayed. Emitting them without contraction would make their test
exact.

### 4.3 The price, and what to build first

The cold copy needs a second version of the statement **and of every function it calls**. That is more C++ to compile
in every program. It was not measured, and `plan-cpp-backend-standard.md` shows that compile time already matters.

So the first version has no replay. It offers:

- The message names the statement and the first NaN cell, found by scanning the stored array.
- `BLADE_NAN_POISON=trace` builds the program with every operation tested. The message then names the operation. That
  is the slow column of section 3, and nobody pays it unless they ask. Its tests can keep the C++ compiler from
  fusing, so a NaN of the first kind in 4.1 may not come back; the message then points to 4.1.
- The licence sentence of section 1.1 covers the programs of 4.1. The message says how to avoid them.

Compared with today this loses nothing: those programs print `nan` now. The replay is phase 6.

### 4.4 Flag or test for the laundering points

One flag per traversal, tested after it, against leaving the loop at each cell (measured):

| Kernel over computed cells | Deferred flag | Leave at each cell |
|---|---:|---:|
| `if v > 1.0 then 1.0 else v` | 0.94 to 1.03 | 1.3 to 2.9 |
| running max | 1.04 to 1.49 | 2.1 to 10 |
| count of `v > 40.0` | 1.09 to 1.39 | 2.0 to 6.9 |

The deferred flag wins everywhere; its worst values are at 3001 cells, in cache. It works because nothing observable
happens inside a traversal. Where something does (a kernel that writes, a `while` guard, an arm at module level) the
test stands at the comparison. A function called by a kernel returns its flag through an extra reference parameter;
once inlined, the loop still vectorizes (measured, g++).

## 5. Per lane

**Built otherwise: one marking pass, not a test at each emitter's stores.** What: `src/NanPoison.fs` writes every test
into the IR once, ahead of the optimizer, as an operator (`IRNanTest`) around the value on its way to a store or a
decision, and a scan statement behind an array operation that has no cell of its own. Why: a forgotten emitter site, or a
pass that forgets to move a test, is a silent wrong answer; an operator that a pass does not know makes it decline. This
is the choice of the team that built it (Dec 2026), not the owner's word. The table's columns still say what each lane
has to do with a test; the "places" in the C++ note below are not where it is done.

| Lane | Store test | Laundering flag |
|---|---|---|
| Interpreter, `let static` | At the same stores. This is the reference | At each comparison, exactly when it runs. Per-operation tests only in `trace` |
| C++ | `bad \|= (r != r)` in the loop that fills the array, tested after it | Same flag |
| LLVM | `fcmp uno`, ordinary instructions | Same |
| CUDA | A device error word, OR of all cells, read by the host after the kernel | Same word |
| BLAS, LAPACK | Scan the output | Inputs are clean |
| Providers | Reads and writes are BL8015 already | none |

Notes, by lane:

- **C++.** The test belongs in the fill loop. As a pass of its own it costs 1.15 to 1.47 on `a - b`; in the loop 0.96
  to 1.07 (measured). The places are `genScalarExprBinding`, `genComputeBinding` and its siblings, the `genReduce...`
  family, `genRecStepTimeLoop`, and element assignment. Under OpenMP the flag is a `reduction(|:bad)`.
- **There is a precedent.** A bounded element type is checked cell by cell after the store
  (`TypeCheckInfer.elementBoundOf`, `boundChecksForAssign`). It covers `let`, parameters, returns, fields and
  assignments. It is a separate serial loop with an exit per cell, so copy its coverage, not its form.
- **Flags.** g++ with `-ffinite-math-only` or `-Ofast` deletes `r != r` (measured: the test answers 0 for a NaN).
  Those flags are ruled out for good, and a self-test should hold that.
- **LLVM.** No constrained intrinsics: clang vectorized the test loops with ordinary compares and none with
  `-ffp-exception-behavior=maytrap` (measured). No `nnan` flag anywhere.
- **CUDA.** A run-time check in a kernel has no device form today (read: `CodeGenCuda.fs:145-147`), so kernels with
  one are declined. The error word is new work, and useful for BL8006 and BL8013 later. Until phase 4 such a kernel
  runs on the host when the knob is on.
- **Complex.** Testing the result costs nothing (0.94 to 1.02). Testing the operands of a complex `*` as well costs
  1.3 to 3.9 (measured). The recovery happens only when the plain product has two NaN parts, so Blade should call its
  own product and set the flag on that rare path.

## 6. Proving it away

A pass gives each float expression three facts: a lower bound, an upper bound, and whether it may be NaN.

| Expression | Fact |
|---|---|
| A stored cell, a tested scalar, an array argument's cell | not NaN; may be `inf` |
| A literal, `Float64(i)`, an index | finite, with known bounds |
| `Float64<min=a, max=b>` | finite, with known bounds |
| `x * x` of one clean value | not NaN, at least 0 |
| `a + b` | not NaN if both are finite or both at least 0 |
| `a * b` | not NaN if both are finite |
| `a / b` | not NaN if `a` is finite and `b` is bounded away from 0 |
| `sqrt(x)`, `log(x)` | not NaN if `x` is clean and at least 0 |
| `exp(x)` | not NaN, at least 0, if `x` is clean |
| `sin(x)`, `cos(x)` | finite if `x` is finite |
| A `(+)` fold | as `a + b`, over its cells |

`a - b` over two input arrays is **not** proved clean: both may hold `inf`. That is the price of keeping `inf` as a
value, and it means that many simple maps keep their test.

`blade plan` gets one line per statement that stores floats, rule `nan-poison v1`:

```text
[nan-poison v1] y @ 4:1: applied [1 test per cell in the fill loop; 0 laundering points]
[nan-poison v1] r2 @ 5:1: dropped [sum of squares of stored cells: not NaN]
[nan-poison v1] n @ 6:1: applied [1 comparison with an unproven operand: x / y at 6:20]
```

The proofs have a switch, `BLADE_NAN_PROVE`. With it off, every store is tested.

## 7. Missing data is not NaN

`0.0 / 0.0` was the only way to write a gap for a plot. Three places did it: `stdlib/plot.blade`, and the notebooks
`aspirin_energy.bladenb` and `tetris_shapes.bladenb`, which separate line segments that way. **Built (phase 0):**

- **Gaps.** `display.json_array(A, m)` takes a Bool array of the same shape and writes `null` where it is false.
- **Groups.** `plot.groups` writes each group's `y` with the mask `g(i) == k`. Its frames are byte for byte the old
  ones. (This plan first said to drop the points of other groups, which would have closed the gaps of a line.)
- **The notebooks** put a gap into a group without a name (-1), which `plot.groups` does not draw. No mask is needed.
  Their frames differ from the old ones in one thing: `x` holds a number at a gap, where it was `null`.
- `null` for `inf` stays. No `nan` literal is added.

**Derivatives** follow the rule with no special case. `ad.grad` of `sqrt(x * x)` at 0 gives `(0.0, nan)` today
(measured). It stops where the pair is stored, not where the adjoint is computed. A descent step that compares the
gradient's norm stops at the comparison.

**`ppl`.** Its page says that `sqrt(kappa_2)` with a negative `kappa_2` "evaluates to `NaN` at runtime and propagates
through every read, the honest answer". That sentence becomes "stops where it is stored".

## 8. What changes for existing programs

The census ran the 4857 test binaries of an earlier full run with the invalid flag watched, searched their output for
`nan`, and searched the corpus for `0.0 / 0.0` and its spellings. 4266 of them ended normally and reported the flag;
the rest, nearly all abort tests, were run with the flag trapped. It is a close lower bound, because g++ folds some of
these away. The verdicts below come from reading each program.

| Program | Under this rule |
|---|---|
| `basic/082`, `functions/588`, `numeric-widths/180`, `ppl/135`, `static/169` | stop: a module-level scalar is NaN |
| `sql-sort/006`, `sql-sort/010`, `sql-set-ops/014`, `sibling-folds/003`, `display/006` | stop: an array literal holds a NaN |
| `functions/587` (z-score of a constant row), `loops/606`, `symmetry/134`, `symmetry/145` | stop: a computed cell is NaN |
| `rand/023`, `math/092`, `math/093`, `math/094` | stop earlier, with BL8018 instead of BL8001 or BL8008. `math/095` to `097` keep the `inf` cases |
| `casts/017`, `failure-contract/099`, `251`, `253` | **unchanged**: the NaN goes straight into a cast, BL8014 |

- 18 of 6734 corpus programs change. **No program was found that makes a NaN and only throws it away**, so the corpus
  does not show the gain over a stop at the operation. The shape that shows it:

```blade check
type I = Idx<4>
let z: Float64 = 0.0
let a: Array<Float64 like I> = [1.0, 2.0, 3.0, 4.0]
function safe(x: Float64, y: Float64) -> Float64 = {
    let r = x / y
    if y == 0.0 then 0.0 else r
}
let t = method_for(a) <@> lambda(x) -> safe(z, x - 1.0) |> compute
// EXPECT: t = [0.0, 0.0, 0.0, 0.0]
```

- Pins that go: every `nan` pin, `by_zero`, `by_neg_zero`, `of_inf` and `fz` in 180, `z` in 169, the row of `nan` in
  587. Each program is split. The part that does not need the NaN stays; the rest becomes an `// ABORT: error[BL8018]`
       test. Pins are not loosened.
- Rules that become unreachable: "NaN keys order first", "every NaN is one value" (`features/sql.md`). Keep the code,
  shorten the text.
- The 12 `.blade` examples make no NaN (measured). `lsdft.blade` documents a `nan` cell at frequency 0.
- About 160 lines in 14 harness files under `tests/*.fs` name `nan`. Most are provider fixtures. `OrbitScatterTests`
  and `OmpTests` follow NaN payloads through folds and lose that reason.

## 9. Code and messages

BL8018 is free: BL8017 is the last run-time code (read: `Diagnostics.fs`), and no file names BL8018. BL8013 is titled
for integers and BL8008 for the domain of one function.

```text
error[BL8018]: a NaN would be stored in 'y' (cell 0 of 8)
  --> prog.blade:4
error[BL8018]: a NaN would decide a comparison: 'x / y > 1.0' while computing 'n'
  --> prog.blade:6
error[BL8018]: 0.0 / 0.0 made a NaN that reached 'y' (cell 0 of 8)      (trace only)
  --> prog.blade:4
```

- In a build that may fuse or reorder, a second line says so: "this build fuses `a * b + c`; run with
  `BLADE_FP_REPRO=1 BLADE_FP_CONTRACT=off` to see whether the written order makes one too".
- When a statement fails in two ways, the contract lets a lane report either. For equal reports, the poison test comes
  before a bounds test (BL8001) on the same value.
- A cast keeps BL8014 and its text.
- A `let static` reports BL4002, as every compile-time fold failure does, with the same sentence.

## 10. Knobs and gates

| Knob | Kind | Values |
|---|---|---|
| `BLADE_NAN_POISON` | Policy | `off` (default until phase 5), `on`, `trace` |
| `BLADE_NAN_PROVE` | optimizer gate | on by default; `0` tests every store |

`BLADE_NAN_POISON` is not an optimizer gate. It changes which programs stop, and `opt-diff` turns every gate off for
its reference lane. `BLADE_NAN_PROVE` is one: it must never change an answer.

- `test opt-diff` then checks that the elision and merging passes of 3.1 kept their tests: a program must stop at the
  same statement with every pass off.
- `test interp` pins `BLADE_FP_CONTRACT=off`, so the cases of 4.1 do not show there. It compares the failing statement
  and the code. A few tests on the default build pin the licence sentence.
- No lane prints a NaN any more, so its bits (gap G847) stop mattering.

## 11. Order of work

Each phase leaves the tree green. Until phase 5 the knob is off by default and the new tests turn it on.

| Phase | Work | Pins |
|---|---|---|
| 0 | The masked `display.json_array`; replace the three gap idioms; the finiteness predicate for the math modules | plots byte-equal; `math/095` to `097` unchanged |
| 1 | The exhaustive classification (2.3); the rule in the interpreter and `let static`; BL8018; the formalism text | one program per row of 2.1 and 2.2 |
| 2 | C++: scalar stores, map and fold fills, `let rec`, assignments; the passes of 3.1; `trace` | the same programs; `opt-diff` with the knob on |
| 3 | C++ laundering flags, OpenMP; the LLVM lane. Until it has the tests, LLVM declines a program under the knob | `test llvm` on the same programs |
| 4 | BLAS and LAPACK outputs, the CUDA error word, complex products. Every route must be covered before the default turns on | `opt-diff` with BLAS on; a GPU machine |
| 5 | The proofs of section 6; the bench suite; **the default turns on**; the 18 corpus programs | the plan lines; the bench table |
| 6 | The replay, only if the owner wants it (4.3) | the two programs of 4.1 |

Size: a round of its own, with phases 1 to 3 the bulk. About 10 emitter and runtime files change. Each pass of 3.1
needs a look; 37 source files name today's failure predicates (read), and most need no change.

**What phases 1 to 3 left out** (28 Dec 2026):

- the cell's number in the message (`cell 0 of 8`); the message has the array's name and the line;
- a loop keeps the stop inside, and stays scalar, where it calls a function that may write or stop in another way, where
  the emitter does not claim its cells independent, and in a threaded fold whose kernel does not hand a NaN on (a maximum);
- the passes of 3.1 other than compute elision and fusion decline a cell with a test. The count is in the register, row G848;
- the LLVM lane does not know `trace`, and refuses the scan of an array that is no stored pool of floats;
- a kernel for a device is refused as device code and runs on the host (phase 4);
- products of BLAS and LAPACK are covered already, by a scan behind the call; complex products are tested at their
  operands, with no vector form of their own (phase 4).

**Not built in the first version:** the replay; per-operation positions without `trace`; a `nan` literal; a way to
turn a NaN into a value.

## 12. Questions for the owner

1. **Is a NaN in a scalar `let` inside a function observable?** Recommendation: no. Only arrays, module-level values
   and output count. Otherwise the example in section 8 stops, which is the case this rule exists for.
2. **Is a NaN in an array that a function stores for itself observable?** Recommendation: yes. The program wrote
   `|> compute`, and the answer must not depend on whether the optimizer keeps the array.
3. **May `inf` be stored?** Recommendation: yes. What follows: `a - b` over input arrays can still make a NaN, so many
   simple maps keep their test (section 6). Its measured cost is within noise.
4. **May the default build stop where the written order would not** (4.1)? Recommendation: yes for the first version,
   with the message saying so. Those programs print `nan` today. The alternative is the replay in every program.
5. **Should there be a way to accept a NaN on purpose**, as `x != x` does today? **Ruled: no, by design**, and not
   only for now. Blade aims at mathematics without NaN at the user level. Test the operands (`if y == 0.0`) or use a
   mask. A NaN is caught only in internal layers: the type providers, and the trap of this rule. An `isnan` primitive
   exists for internal use only.
6. **Should a NaN that was thrown away be reported?** Recommendation: only under `trace`, as a count at exit.
   Discarding one is legal.
7. **What cost is acceptable for the default?** Recommendation: turn it on if the median over the bench suite is at
   most 2% and no program loses more than 10%. A guarded division (up to 1.25) and short folds that launder are the
   ones to watch. If a replay is built, limit it to one rerun of the statement.
