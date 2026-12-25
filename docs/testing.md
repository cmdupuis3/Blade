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
and takes a sample of the differentials and of the Zarr programs. The interpreter also runs every corpus
test that pins a value and must print the same. CI runs `blade test smoke` on every push and the long lanes at
night.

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

`blade test --interp` is something else: the whole ordinary suite, with the comparison added at the end.
Printed numbers have 15 digits, so a change in the last bits needs a test that prints the bits
(`BLADE_PRINT_BITS`).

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

## Writing a test

One program per file, in the folder of its subject. The files are found, not listed.

- A test that prints a value pins it with `// EXPECT:`, in the spelling of
  `blade run --print-form test`. A test that pins nothing must say why, with `// NOPINS:`.
- A warning must be pinned, and a pinned warning must appear. When you fix a false warning, remove its
  pin in the same change.
- A line that starts with `internal:` on the compiler's stderr fails the test that printed it, whatever
  the program prints. One printed outside a test fails the run, in a block of its own, "Compiler stderr".
- Values are compared to 1e-9 relative, with fast folds on. For a value that nearly cancels, use whole
  numbers. Do not loosen a pin.
- A test that stops with an error pins one failure. Which of two failures is reported first is not
  specified, so do not pin it.
- Corpus and example files are compared byte for byte. Do not let an editor reformat them.
- The examples in `docs/` and `CLAUDE.md` are tests too: `blade test docs [<page>]`. The flags after
  ```` ```blade ```` are explained at the top of `tests/DocTests.fs`.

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
