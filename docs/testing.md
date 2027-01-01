# Testing

How to test the compiler, and what each test can see. The pin grammar of a corpus file is in
[tests/corpus/README.md](../tests/corpus/README.md). `blade` with no arguments lists every test key.

## Which test to run

| When | Run | About |
|---|---|---|
| While editing | `blade run` on the program you are working on | seconds |
| Before a commit | `blade test integration` | 15 min, about double from an empty cache |
| When it is red, or you touched an area it leaves out | the keys it prints, or `blade test affected` | |
| After touching an optimizer pass | `blade test opt-diff` | 26 min |
| After changing what a program means | `blade test interp` and `blade test llvm all` | 20 to 30 min each |
| Before landing a large change | `blade test`, and the lanes above | 1 hour and more |

Times are from 2026-12-22. `blade test integration` runs the whole corpus, leaves out five slow blocks,
and takes a sample of the differentials and of the Zarr programs. The interpreter checks the value and
abort pins on the lowered programs, including multi-file groups. Each group runs as one program with
the pins from all its files. The module summary lists eligible groups, walks attempted, declines and
failures. A walk over the step budget counts as skipped. CI runs `blade test smoke` on every push
and the long lanes at night.

Two habits prevent most false conclusions:

- **Read the TOTAL line, not the exit code.** A missing tool makes tests skip, and skips do not fail.
- **Never run two `blade test` processes in one folder.** They share `generated_cpp_tests/`.

`blade test` alone leaves out OpenMP, CUDA, MPI, timing, the interpreter and the example programs. Add
them with `--omp`, `--cuda`, `--mpi`, `--timing`, `--interp`, `--examples`. File formats have their own
keys: `netcdf`, `zarr`, `csv`, `icechunk`, `hybrid`. `test interp`, `opt-diff` and `llvm` take a folder
name of `tests/corpus/`. `blade test cuda` needs a vcvars64 shell (cl.exe and nvcc) with the ucrt64 folder on PATH.

When several sessions work on one machine, each runs its tests in a folder of its own, and full suites
run one after another.

## What each comparison can see

| Test | Compares | Cannot see |
|---|---|---|
| `test interp` | the interpreter with the compiled program, byte for byte, in the reproducible build | optimizer errors: both sides run optimized code |
| `test opt-diff` | every program with all optimizer passes off and on, in the reproducible build | errors that need the fast folds |
| `test opt-diff-licensed` | the same in the default build, to 1e-9 | differences smaller than that |
| `test llvm <dir>` | the LLVM back end with the C++ one | programs LLVM declines, which are skipped |
| `test zarr`, `csv`, `netcdf`, `icechunk` | each program they run, in C++, with the interpreter: the printed values and every store written | programs the interpreter does not run, which each key lists at its end |
| `test proof-bridge` | decisions of the type checker and the borrow walk with the models the theorems are about, in Lean | generated code, and inputs it does not try (see below) |
| `test program-gen` | generated programs whose values the generator knows: the interpreter, the C++ lane and the LLVM lane, each with the known value | errors in what the generator does not write (see below) |

`blade test --interp` is something else: the whole ordinary suite, with the comparison added at the end.
For LLVM alone, run `blade test --llvm-backend basic` with clang. A category with runnable tests fails
if no native program runs. A category made up entirely of rejection tests needs no native run.

`blade test harness-integrity` checks the test runners with deliberately wrong output, missing bindings,
compiler failures and an incorrect cross-module pin.

Printed floats have 15 digits, so a change in the last bits needs a test that prints the bits
(`BLADE_PRINT_BITS`).

## Before a landing

`blade test diff-oracle [folder]` compares this build with an older one: it compiles every program of five
folders with both and requires the same printed values. The older build is the pin, a copy of
`bin/Release/net10.0` in the folder `oracle/` of the checkout, which git ignores. Without one the key fails
(as part of a larger run, `blade test --diff-oracle`, it skips). The program in it has the name that the build
gives it, `Blade.exe` on Windows and `Blade` on Linux, so make the pin on the system that compares with it.

The pin follows master. For every landing on master:

1. Before it, run `blade test diff-oracle` against the pin of the landing before. Read each divergence: whoever
   lands must be able to name the change that made it. One that nobody can name is a bug.
2. After it, copy the build that landed over the pin:
   `rm -rf oracle && cp -r bin/Release/net10.0 oracle`.

The five folders take about an hour and a half (estimated on 27 Dec 2026 from three of them, on 4 cores). Name
a folder to run it alone. CI does not run it. Only the one who lands can: the pin is on his machine.

The five projects under `oracles/` are another thing. They compute expected values without the compiler, and
corpus pins were taken from their output. The nightly CI has a job that builds them, runs the self-tests of `ml`
and `ppl` and the dumps of `math`, `spectra` and `sgs` (row G1401). Nothing compares a dump with the pins that were
taken from it.

## What `test integration` misses

It is a first filter, not a replacement for the long lanes. Measured in December 2026 by putting errors
into the compiler, one at a time, and running it:

| Errors | Caught at first | Remark |
|---|---|---|
| Each of the 57 optimizer switches forced off | 52 of 57, with the tests added since | the other five are for reading Zarr files in blocks; `zarr` catches them |
| 20 random errors, 8 old bugs put back, 4 errors in the C++ headers | 17 of 32 | the longer keys catch 6 of the 15 missed; 9 were caught by nothing that was run |
| 12 new random errors, after tests for the first 15 were added | 7 of 12 | `zarr` catches 1 of the 5 missed; 4 were caught by nothing that was run |

Every missed error now has a fast test that fails with it. The goal was 90% of what the full suite
catches. The new errors are the fair measure, and they give 7 of 8: just short, on a small sample. So:

- A green run does not fully cover a change to a file format, the interpreter or the LLVM back end. Run the
  keys it prints, or `blade test affected`. For the one new error that a longer key catches, that list
  names the key.
- Most of what it misses, the full suite misses too: a decision nobody wrote a test for. A new rule in
  the compiler needs a test that fails without it.

The stored executables were checked by running the suite with and without them, three times: every result was
the same.

## Generated programs

`blade test program-gen` writes small random programs and runs each on every lane. The generator computes the
value of every binding itself, so it also sees an error that all lanes share, such as one in the type checker.
Each successful lane must print every modeled binding exactly once and no extra bindings. If every lane
declines a program, it counts as skipped. The generator cuts a failing program down to a few lines, prints
it and saves it with its `// EXPECT:` pins, ready to move into `tests/corpus/`.

- Without arguments it runs five programs of each class, 45 in all (how long that takes was not measured). The classes are `guards`, `choices`, `structs`, `functions`
  (functions as values), `everyday` (means, anomalies, masks, running totals, matrix products, groups, units) and four
  of arrays with a storage of their own or made step by step:
  - `symmetric`: symmetric and antisymmetric arrays, read, combined, mapped, folded, passed and made dense;
  - `filtered`: masks, and the cells they keep (`compound`), over one axis, over two, and whole rows;
  - `ragged`: groups and uneven rows (`RaggedIdx`), mapped by cell and by row;
  - `recurrences`: `let rec` one to three steps back, over rows and neighbours, with conditions and a `while`.

  Name one to run it alone. Without a class, program k takes the classes in turn, so a program number from before
  28 Dec 2026, when there were five classes, names another program now.
- `--seed N --count K` runs other programs. `--only P` repeats one. A new seed is a new search, so use one after a
  change to the type checker, the lowering or a generator.
- `--lanes interp,cpp,llvm,repro,nogates` picks the lanes. The first three are the default; `repro` is the
  reproducible build, `nogates` the build with every optimizer pass off.
- A program that the front end refuses is counted by its code. `--refusals` cuts each of them down and prints it: some
  are right refusals of a rule the generator does not know, and some are errors.
- It is not part of `blade test` or of the nightly run, because a new seed may find an old error.

`blade test borrow-gen` does the same for one class: writes around uncomputed values.

Not generated yet: symmetric arrays of three axes and more apart from one fixed form, `SparseIdx`, nested symmetries,
sorted groups, writes to such arrays, a `let rec` over tuples, and generic functions other than a few fixed ones.

## The proofs

`blade test proof-links` checks the compiler's citations of theorems: the table `src/ProofLinks.fs`, the
comments that cite it, and the ledgers of `proofs/lean`. It takes a second, needs no Lean and is part of
`blade test`. After a change of the table, or when a theorem was ported, `blade test proof-links --write`
rewrites `proofs/lean/compiler-links.tsv`.

`blade test proof-bridge` also compares about 3,300 observations with the Lean models and
runs the proof audit. Lean and Lake alone can check eight groups covering structural transforms,
arithmetic routes, transpose replay and storage stability. The remaining groups and the audit require the full
Mathlib build. Read the skipped count to see which checks ran.
It is not part of `blade test`. What it compares, and what it does not, is in
[proofs.md](proofs.md#the-lean-layer).

The proofs workflow also runs
`blade plan --verify-transposes --json tests/corpus/index-types/546_transpose_chain_composes.blade`.
It requires three [kernel-checked rewrites](proofs.md#transpose-replay) in order, including the
two identical swap chains at separate sites. This command fails if Lean is unavailable.
The workflow also compares verified and ordinary emission, checks coverage for
named splices, payload cancellations, strict and reordered folds, pointwise
gathers and independent mutable copies. Case 560 distinguishes the exact
Int64 sum from four licensed Float64 folds and tests the reproducible build.
Structural identity cases 012, 018 and 052 check typed-only coverage, shared
premises for named reads and the separate alias proof for an integer copy.
Case 057 in the bridge protects a writable copy. Case 066 composes complex
negation, conjugation and swaps through one or two named intermediates.
The workflow also drops a
typed premise from an otherwise complete batch and checks that neither stage
earns credit. It simulates a checker that returns only one result.
All five compiler commands must refuse that incomplete batch before publishing
output or running a program. Use `--verify-lean` for routine builds where a program
with no eligible sites should succeed.

The bridge also validates the emitted C++ for cases 547, 067 and 068. It changes
a copy count, a write destination, a transpose coordinate and a stride, and inserts an
extra write. Cases 069 through 072 exercise symbolic loops, fused siblings,
a 257-row transpose and integer arithmetic. The bridge shortens loop bounds,
changes operators and operands, redirects a store, changes a capture and
shifts reads. Each changed body must reach Lean and be rejected.
`proofs/lean/scripts/ReplayChecks.lean` also tests a million-element domain,
uninitialized and out-of-bounds reads, duplicate outputs and mismatched
shapes. The proofs
workflow compares verified and ordinary source and exercises failed backend
verification on `emit`, `compile` and `run`. See
[backend translation validation](proofs.md#backend-translation-validation).

## Writing a test

One program per file, in the folder of its subject. The files are found, not listed.

- A test that prints a value pins it with `// EXPECT:`, in the spelling of
  `blade run --print-form test`. A test that pins nothing must say why, with `// NOPINS:`.
- A warning must be pinned, and a pinned warning must appear. When you fix a false warning, remove its
  pin in the same change.
- A line that starts with `internal:` on the compiler's stderr fails the test that printed it, whatever
  the program prints. One printed outside a test fails the run, in a block of its own, "Compiler stderr".
- Integers and Booleans compare exactly. Floating-point values use a relative tolerance of 1e-9,
  with fast folds on. For a value that nearly cancels, use whole numbers. Do not loosen a pin.
- A test that must abort pins the failure with `// ABORT:`. Where either failure is allowed, write
  `// ABORT: BL8006 || BL8013`. Both lanes must abort and the output before the failure must agree.
- For an emitted C++ `#error`, pin the compiler diagnostic with `// ERROR-CONTAINS:`. A matching
  emitter warning alone cannot prove that the compiler rejected the guard.
- A test of the NaN rule (`BLADE_NAN_POISON`, off by default) goes into `tests/nan-poison/`, not into the
  corpus: `blade test nan-poison` runs that folder with the rule on, in the interpreter and in C++. The pins are the
  corpus's.
- Corpus and example files are compared byte for byte. Do not let an editor reformat them.
- The examples in `docs/` and `CLAUDE.md` are tests too: `blade test docs [<page>]`. The flags after
  ```` ```blade ```` are explained at the top of `tests/DocTests.fs`.

A test writes under `generated_cpp_tests/`, or into a folder of its own in the system's temporary directory.
A run that leaves or changes a file anywhere else in the checkout fails, in a block of its own, "Checkout"
(`tests/CheckoutGuard.fs`).

The suite clears every setting that changes the generated code and pins a few, among them BLAS off and
threads for every licensed loop. A test about a setting sets it itself.

## How it stays fast

- **An unchanged program is not compiled again.** The executable is stored under a hash of the generated
  text, the flags and the headers it uses. It is still run and checked every time.
- **The C++ headers are compiled once** per set of flags (`BLADE_PCH`).
- **The comparisons run several programs at once.** `BLADE_INTERP_JOBS=1` and `BLADE_OPT_DIFF_JOBS=1`
  bring back one at a time.
- **Corpus and documentation tests run one per processor.** `BLADE_TEST_JOBS=<n>` sets another number; a C++
  compile takes a few hundred MB, so lower it where memory is short.
- `--timings <file>` writes where the time went.

`tests/TestMap.fs` lists, for every test key, which source files it covers. A key without a row fails the
suite.

## Not built

- Joining the value tests of a folder into larger programs, for a first answer in a minute. Decided and
  tried by hand. A test may take another route through the optimizer there, so it adds to the single
  tests and does not replace them.
- The other 7 of the 10 planned comparisons with and without stored executables. A nightly run could
  collect them.
- Pins for about 25 error codes that no corpus test shows.
- Splitting up the slow `cli` block.
- Running the front end on several programs at once. The record of too-deep recursions is shared by the
  whole process, so one program's failure could be blamed on another.
