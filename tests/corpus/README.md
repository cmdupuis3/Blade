# Blade test corpus

One `.blade` file per test, one directory per category. These files are the
compiler's regression suite **and** the planned differential oracle for the
rewrite (same corpus through both compilers, compare emitted values), so treat
them as assets: edit deliberately, never regenerate mechanically.

## File format

```
// TEST: <exact test name>        <- required first line
// MODULE: <module file name>     <- multi-file tests only (see below)
<optional design-rationale comments>
<Blade source, with // EXPECT: comments>
```

- The `// TEST:` name is what the harness reports and — for names ending in
  `(rejects)` — what marks an intentional reject-probe: the test PASSES when
  the compiler refuses it. Renaming a test changes its semantics; see the
  guard-combinators/007 header for a cautionary tale about duplicate names.
- `// EXPECT: <var> = <value>` lines are parsed by tests/Expect.fs and checked
  against the program's printed output. Scalars, 1-D arrays, 2-D `[[..]]`
  arrays, complex pairs `(re, im)`, and quoted strings are all checked. A
  TUPLE or STRUCT binding prints spelled like its literal, and its pin is
  compared as exact text: `// EXPECT: t = (1, 2.0, true)`,
  `// EXPECT: p = P { a = 1.0, b = 2 }`, and an array of structs prints each
  element the same way, `// EXPECT: ps = [P { a = 1.0 }, P { a = 2.0 }]`, as does an array of tuples,
  `// EXPECT: ts = [(1, true), (2, false)]`, a rank-2 one row by row (a two-number tuple reads as a
  complex pair, which checks the same values and spellings).
- **Numbers are spelled as their type prints** (docs/formalism.md 3.9): a
  float with a decimal point or exponent (`2.0`, `[1.0, 0.5]`, `(1.0, -2.0)`,
  `1e+20`, `nan`), an integer bare (`2`, `[1, 2]`). A numeric pin token matches
  only a printed token of the same spelling class AND value (1e-9 relative), so
  `// EXPECT: y = 2` FAILS against a printed `y = 2.0` ("spelling: pin writes
  an int, program printed a float"). Bool pins keep `true`/`false` (a printed
  `1`/`0` Bool is still accepted).
- **2-D `[[..]]` expectations** are compared against nested actual output
  (`[[0, 1], [20, 21]]`) row count first, then per-row length, then elements.
  If the printer instead emits a flat run — `genPrintArrayFlat` /
  `genPrintArraySymAware` do this for rank-2+ arrays, since the nested loops
  they walk produce one comma-separated run with no row boundaries — the pin
  is compared against its own row-major flattening instead; every element and
  the total count are still checked, only the row split is unobservable.
- Files run in ordinal filename order — keep the `NNN_` prefix.

## Pin forms

Every assertion a test makes is a `//` comment line, parsed by tests/Expect.fs
and enforced by the one verdict function in tests/Runner.fs. A pin that does
not parse FAILS the test — a dropped assertion is worse than no assertion.

| Pin | Asserts |
| --- | --- |
| `// EXPECT: <var> = <value>` | the program printed this value |
| `// ABORT: <substring>` | an `(aborts)` probe's output contains this |
| `// ABORT: <a> \|\| <b>` | an `(aborts)` probe's output contains `<a>` or `<b>` (one pin, alternatives) |
| `// REJECT-AT: lower \| codegen` | the stage a `(rejects)` probe must be refused at |
| `// ERROR: BLxxxx [@ l:c[-l:c]]` | a `(rejects)` probe is refused with this diagnostic |
| `// ERROR-CONTAINS: <substring>` | the refusal message contains this |
| `// WARN: BLxxxx` | the compiler emits this warning CODE |
| `// WARN-CODEGEN: <substring>` | codegen emits a warning containing this |
| `// NOPINS: <reason>` | this VALUE test deliberately pins nothing (required then) |

`// ABORT:` pins are a conjunction: every one must hold. The alternation exists
because of the failure contract (formalism 2.4): when a statement fails, WHICH
of its admissible failures is reported -- code, message, location, frames -- is
unspecified (two
operands of one operator, the arguments of a call, the members of a tuple, a
deferred map's body against the rest of the statement, two cells of one
traversal, two legs of a join). What stays contract is THAT the statement fails,
that no later statement runs, that a failure from an untaken arm or a
short-circuited operand never fires, and the order of two STATEMENTS. So a test
whose failing statement can fail in two ways either makes the statement
single-fault, pins every code it may report (`// ABORT: BL8006 || BL8013`) and
drops the pins only one outcome prints (a message, a `.blade:N` location, an
`at <fn>` frame), or pins only what every outcome prints. A pin that tells two
failures of ONE statement apart is not a contract. The differentials judge an
alternation test by its pins: `test interp` checks each side against the pins,
and `test llvm` / `test opt-diff` / `opt-diff-licensed` check that both sides
fail, each satisfies the pins, and the output before the error agrees, instead
of comparing the two error blocks.

Three pin-hygiene rules make a test fail rather than assert less than it says:

- A value test (not `(rejects)` / `(aborts)`) with no `// EXPECT:` and no
  `// WARN:` pin fails unless it carries `// NOPINS: <reason>` -- it would
  otherwise pass on "compiled and exited 0" alone. A NOPINS marker on a test
  that has EXPECT pins is stale and fails too.
- An `// ERROR:` whose code is not `BLnnnn` or whose `@` span is not `l:c` /
  `l:c-l:c` fails (it used to degrade silently to a code-only pin).
- An `=`-bearing `// EXPECT:` on a `(rejects)` probe fails: the program is
  refused before anything prints, so it is a pin nobody checks. Prose without
  `=` is still allowed there; pin the refusal itself with `// ERROR:`.

Separately, any program output that shows a raw heap pointer (`0x` followed by
eight or more hex digits) fails the test: a printer streaming an address prints
something different on every run, and the differential gates no longer mask it.

`// WARN:` and `// WARN-CODEGEN:` are the warning-side pins, and unlike the
others they are enforced in **both** directions:

- A warning that fires with no pin FAILS the test
  (`unpinned warning[BL4003]: ...`). Warnings used to be printed straight to
  the console from inside the compiler — un-attributed, interleaved with
  parallel progress lines, ~754 per run — which made them indistinguishable
  from noise. A test that means to warn must now say so.
- A pin that never fires FAILS the test
  (`expected // WARN: BL4010 but no such warning fired`), so a pin cannot
  outlive the rule that motivated it: delete the check and its pins go loud
  rather than silently becoming comments.

A **pinned** warning is not printed at all; an unpinned one appears only in the
failing test's detail line. A clean run therefore prints no warning text.

Notes:

- `// WARN:` takes a bare code — no `@ line:col` span. Text after the code is
  ignored as prose, so `// WARN: BL4010  (storage suggestion)` is fine.
- Matching is count-insensitive: one `// WARN: BL4003` licenses every BL4003
  the file emits, because multiplicity tracks how many sites trip the rule,
  which is not what the pin is asserting.
- `(rejects)` probes are held to the same rule. The checker's warning channels
  survive its error path, so a program refused at typecheck has still earned
  whatever it emitted before the refusal.
- `// WARN:` also reads the coded EMITTER warnings of the lane that generated
  the program (`Diagnostics.EmitterWarnings`, single-file runner) -- today only
  BL7005, the opt-in kept inline of gap G69 (`BLADE_EPILOGUE_LEGS=1`). The default
  suite never raises it (the default build declines that inline), so no corpus
  file pins it; the harness tests that build under the explicit arm assert it.
- Multi-file tests take the **union** of the pins across their member sources
  (EXPECT and ERROR pins as well as WARN pins): a cross-module program is
  typechecked as one program, so its warnings cannot be attributed to a single
  file, and a value pin belongs wherever its author put it.

## Categories

Loaded by tests/Corpus.fs and DISCOVERED: every directory holding `.blade`
files runs in the default suite (tests/RunAll.fs's `allTests`), answers to
`blade test <dir>`, and is walked by `blade test interp` -- a new directory
needs no wiring. `diagnostics/` is the exception, owned by its own strict
block (tests/Test_DiagCorpus.fs). `multifile/` holds one subdirectory per
test, one `.blade` per module file (with `// MODULE:`), compiled together.

The wholly-negative directories -- `diagnostics/`, `display-errors/`,
`mutability-errors/`, `unit-errors/` -- run as reject-probes without a
`(rejects)` marker in their names: `Corpus.rejectOnlyCategories` is the one
list every lane reads. `struct-aborts/`
runs unwrapped — its tests expect compile success followed by a nonzero
runtime exit, pinned by `// ABORT:`.

Two directories hold the failure contract and its optimizer:

- `failure-contract/` -- what a lane may and may not do when a statement can
  fail (formalism 2.4, 10.2). A witness there pins what is contract: the value a
  completing program prints in every lane, the PRINT SET (a map only callables
  read does not print), that a failing statement fails and no later statement
  runs, a refusal (BL6002) where no lane can keep the contract, or a failure
  that must not fire (an untaken arm, a kernel over zero cells). Lambda and
  named-function TWINS of one shape give the same values, print set and failing
  statement. A witness never pins which of two failures of one statement is
  reported: it is single-fault, or its `// ABORT:` pin is an alternation.
- `private-memo/` -- the private memo (`BLADE_PRIVATE_MEMO`): a witness is a
  value test whose values are the same with the memo on and off (`blade test
  opt-diff private-memo` compares the two), an `(aborts)` test whose failing
  fill fails at the first executed use, or a `(rejects)` twin (BL4005) where a
  write would reach a memoized map's inputs while the map is still used.
  The plan decisions themselves (applied, declined, fill mode) are pinned by
  the `private-memo-plan` harness block, not by the corpus files.

To add a test: create `<category>/NNN_<slug>.blade` with the next free number.
No recompilation is needed — the suite reads these files at run time. When run
from the repo root it reads `./tests/corpus` directly; elsewhere it falls back
to the copy deployed next to the binary at build time.
