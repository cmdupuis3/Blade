# CLAUDE.md

Guidance for AI coding agents working in the Blade repository. It holds what goes wrong often; the
details are in the pages it links.

## What Blade is

Blade is an array-functional language: ML-style syntax over numpy-like mathematics. The compiler is F#
(`src/*.fs`, one project, `Blade.fsproj`). It writes C++17, which g++ compiles. An interpreter
(`src/Interp/`) and an optional LLVM back end (`src/EmitLlvm.fs`) must give the same answers.

- **Loops are values.** `method_for` and `object_for` make them; you store, combine and apply them.
- **An array is a function of its indices.** `A(i, j)` is `A(i)(j)`, and `A(i)` is a row.
- **A function adapts to how many arrays it gets**, and the result's rank and symmetry follow.

**The fastest way is the only way.** Order, storage, threads and library calls come from types and
declarations (`where comm(...)`, `where omp(...)`, index types), never from hand-written code.

## Ask the tools first

- **The `blade` MCP server**, when connected: `blade_corpus_find` ("how do I write X", use it before writing
  anything loop-shaped), `blade_check`, `blade_explain` (any `BLxxxx` code), `blade_eval`, `blade_symbols`,
  `blade_doctor`. They do not run the C++ back end, so they miss BL7xxx refusals.
- **`blade plan prog.blade`** lists every optimization, applied or declined, with the reason. Read it before
  claiming that one did or did not happen.

| For | Read |
|---|---|
| What a program means | [docs/formalism.md](docs/formalism.md), the authority |
| What exists | [docs/features.md](docs/features.md), and a page per feature in `docs/features/` |
| Good Blade code | `examples/01_weather_stations.blade`, `03_signal_conditioning.blade`, `lsdft.blade` |
| Testing | [docs/testing.md](docs/testing.md) |
| Changing the compiler | [docs/reference/compiler-guide.md](docs/reference/compiler-guide.md) |
| Environment settings | [docs/reference/knobs.md](docs/reference/knobs.md), notes in `knob-notes.md` |
| Plans, and what old citations mean | [docs/plans/README.md](docs/plans/README.md), `retired.md` |

## Where things are

| Path | Holds |
|---|---|
| `src/` | the compiler; `src/cpp/` the C++ runtime; `src/providers/` file formats; `src/{ml,ppl,math,...}/compiler/` domain modules |
| `tests/` | the test harness, in the same executable; `tests/corpus/<folder>/*.blade`, one test per file |
| `stdlib/` | the library written in Blade, read at run time, so edits need no build |
| `examples/` | worked programs and notebooks |
| `proofs/`, `oracles/` | the Rocq proofs; programs that compute expected values |
| `bench/` | the comparison with Fortran. `bench/results/stats.csv` is the only table of timings; `bench/notes/gap-register.md` is the list of known defects (its lines are very long: never grep it with a bounded repetition) |
| `protocol/` | the editor and MCP package, and the texts of the error codes |
| `python/` | the Python package `blade`: calls Blade functions on NumPy arrays through `blade build-lib` (its README; `blade test python`) |
| `legacy/` | old; do not imitate |

## Build and run

.NET 10 SDK, and the MSYS2 **ucrt64** g++ first on PATH (`C:\msys64\ucrt64\bin`).

```bash
dotnet build Blade.fsproj -c Release    # must stay at 0 warnings
blade check prog.blade                  # types and lowering, no C++
blade run prog.blade                    # compile and run
blade emit prog.blade                   # print the C++
blade plan prog.blade                   # what the optimizer decided
blade build-lib prog.blade              # a shared library other programs call, and a JSON description
blade doctor                            # is the toolchain in order?
```

`blade` is `bin/Release/net10.0/Blade.exe`; without arguments it lists every command. Printed values have
two spellings: `--print-form display` is the default, and `--print-form test` is the one that `// EXPECT:`
pins use, and the one for any script that reads the output. BL9001 and BL9002 are compiler errors, not
yours.

## Test

- `blade test integration` is the routine check, `blade test <folder>` one part, `blade test docs` the
  examples in this file and `docs/`. Which test sees what is in [docs/testing.md](docs/testing.md).
- **Read the TOTAL line, not the exit code.** Missing tools make tests skip, and skips do not fail.
- **Never run two `blade test` in one folder.** They share `generated_cpp_tests/`.
- After an optimizer change run `blade test opt-diff`: `blade test interp` cannot see optimizer errors.
- A value test pins its values (`// EXPECT: x = 2.0`, a float with its point), a refusal its code
  (`// ERROR: BL3016`), a warning its code. Never loosen a pin.
- Do not let an editor reformat `tests/corpus/` or `examples/`.

## Writing Blade

A file is a list of declarations. There is no `main`; an expression on its own line is printed.

```blade
let static n = 4                 // known at compile time
let x = 1                        // `x = 2` later is allowed in the same scope; a second `let x` is not
let mut y = 2                    // may also be assigned inside functions that use it

function add1(array: T^2) -> T^2 = { array + 1 }

function mean(row: T^1) -> T^0 = reduce(row, (+)) / Float64(extents(row))   // or: from stats import mean
function covariance(a: T^1, b: T^1) where comm(a, b) =
    mean((a - mean(a)) * (b - mean(b)))

Unit meters
Unit seconds
Unit mps = meters / seconds
type Speed = Float64<mps>          // a number with a unit

type LatIdx = Idx<180>           // a named axis: not the same as another axis of length 180
type LonIdx = Idx<360>
type EarthArray = Array<Float64 like LatIdx, LonIdx>
```

### Rules that surprise people

**Numbers** (formalism §2.4)

- `1` is an integer and `1.0` a float. With nothing to fix the width they are Int32 and Float32, so
  `let x = 0.5` is a **Float32**. Write `let x: Float64 = 0.5`.
- Nothing converts by itself, not even Float32 to Float64 (BL3020). Convert with the type's name:
  `Float64(n)`, `Float64(xs)`. A float needs visible rounding: `Int64(floor(x))`.
- A Bool is not a number. Count a mask with `reduce(Int64(m), (+))`.
- Integers wrap. Division by zero stops the program (BL8013).
- Sums are reordered for speed. For the same bits every time: `where repro` on a function, or
  `BLADE_FP_REPRO=1` and `BLADE_FP_CONTRACT=off` ([fast-folds](docs/features/fast-folds.md)).

**Indexing** (§3)

- `()` applies and indexes. `[]` is only for tuples (`t[0]`).
- Named axes of equal length do not mix. An index from `range<I>` or `halo<I, ...>` needs no check; any
  other is checked when the program runs (BL8006).
- `SymIdx<2, n>` stores each pair once, `AntisymIdx` stores no diagonal, `CompoundIdx<mask>` only the
  selected cells ([symmetric-arrays](docs/features/symmetric-arrays.md)).

**Lines** (§15.1): a statement ends at the line's end. A line that starts with an operator continues the
one above; a line that starts with `(` or `[` does not. `-x^2` is `-(x^2)`.

**Maps wait until they are used** (§10.2)

- `let g = method_for(a) <@> f` computes nothing. `|> compute` does, and stores the result.
- Until its last use, a waiting map borrows its inputs: writing to them is BL4005. So is writing to the
  map. Bind `|> compute` first.
- Force a map before a condition that uses it. An `if` or `match` inside a function may choose between
  arrays, waiting or computed; where the compiler cannot place such a choice it refuses it (BL6002).
- `let b = a` is a copy, and so is what a function returns. Only `let row = G(0)` and a `mut` parameter
  handed back share storage.

**Writing** (§2.7)

- A function may change an outer variable only if it is `let mut`. A parameter must be a `mut` array with
  its full type, `a: mut Array<Float64 like I>`; `mut T^1` is refused.
- Kernels with `omp` or `cuda`, and the parts of a `<&!>` join, may not write outside themselves.

**Functions** (§5)

- They may call themselves, but not each other in a circle, unless they are `static function`s.
- A function that reads a field must name the struct in its parameter's type (BL3024).
- `where` comes before the return type: `function f(a: T^1) where omp(a: 1) -> T^0 = ...`.

**Refusals are features.** On a clash of units, axes, lengths or symmetry, fix the declaration. Do not
cast around it.

## Style guide

**Parallel structure is a loop object; sequential structure is a recursive array.** There is no other
loop:

```blade rejects
function f() -> Int64 = {
    let mut s = 0
    for k in 0..3 { s += k }   // removed from the language
    s
}
// ERROR: BL1003
```

| You want | Write |
|---|---|
| the same operation on every cell | `A + B`, or `method_for(zip(A, B)) <@> f` |
| all pairs | `A [*] B`, or `method_for(A, B) <@> f` |
| the sum of an array | `reduce(A, (+))` for one axis, `reduce(A, (+), axes = k)` for k. **Without `axes`, only the innermost axis is summed** |
| several statistics in one pass | `reduce((L <@> k1) <&!> (L <@> k2), (+))`, then take the tuple apart |
| only some cells | `mask(xs, pred)` and `compound(data, mask)`; join masks with `&&`, `\|\|` |
| a stretch of an axis, cells at given positions, an array cut in two | `v(1..3)`, `v(ix)`, `subset(A, d, lo..hi)`, `let (l, r) = split(A, d, i)`, the inverse of `join(A, B, d)` ([subset and split](docs/features/subset-split.md)) |
| a band, a triangle, a selection rule | a `static struct` with a `where` clause, and `range<Band>` ([domains](docs/features/domains.md)) |
| neighbours, differences, windows | `method_for(halo<I, [-1, 0, 1]>) <@> lambda(w) -> A(w(1)) - A(w(-1))` |
| the numbers 0 to n-1 | `0..n` (the end is excluded), or `range<I>` to keep the axis's name |
| evenly spaced points | `x0 + dx * Float64(0..n)` |
| several steps in a row | `object_for(f) >>@ object_for(g)`, applied with `<@>` |
| a recurrence, time steps, a running total | `let rec`, below |
| to repeat until it converges | a `while` guard on the `let rec` arm ([recursive arrays](docs/features/recursive-array-storage.md)) |
| symmetric statistics | `where comm(a, b)`, `gram(R, R)`, or `reynolds(g)` to make a kernel symmetric |
| several solves with one matrix | `m.lu(A)` once, then `m.lu_solve(f, b)` ([linear algebra](docs/features/linear-algebra.md)) |
| a matrix `gram(A, B)` times a vector | `gram_apply(A, B, x)` |
| derivatives | `ad.grad`, `ad.jvp`, `ad.vjp` ([derivatives](docs/features/automatic-differentiation.md)) |
| random draws that survive splitting | `r.uniform_at(key, stream, offset, n)` ([random numbers](docs/features/random-numbers.md)) |
| work per chunk or per file | `segments`, `files`, `group_by` ([chunked data](docs/features/chunked-data.md)) |
| weighted averages over pairs | a kernel per row that folds a waiting map (`examples/10_pairwise_normalized_sums.blade`) |

Use the simplest form that fits: arithmetic on a range, then `method_for(range<...>)`, then `let rec`.
`method_for(range<...>)` is right when the body picks cells or decides something, when the range has
several axes, or when the axis's name matters.

### Recurrences

```blade
type Step = Idx<6>
let rec x: Array<Float64 like Step> =
    match x with
    | zero -> zero
    | zero :: s -> zero :: 1.0
    | prefix :: n -> prefix :: prefix(n - 1) * 0.5 + 1.0
let total = reduce(x, (+))
```

Reading before the start gives zero, so earlier steps need no `if n >= k` guard. The first axis is the
one that recurs, and its length is known at compile time. Larger examples:
`tests/corpus/recursive-arrays/007` and `008`.

### Mistakes that give wrong results

- **`method_for(A, B)` pairs every cell with every cell. `method_for(zip(A, B))` walks them together.**
- **`reduce` folds from the left, in storage order**: `reduce([1, 2, 3, 4], lambda(a, b) -> a - b)` is -8.
- **Do not optimize by hand.** No triangular index arithmetic, no pragmas, no BLAS calls. Declare `comm`
  or `omp` and pass the same array twice, side by side. Two different arrays, or `method_for(A, B, A)`,
  save nothing.
- **A `comm` claim the compiler cannot check is believed.** A false one gives wrong values. It is an error
  when disproved (BL4013) and a warning when it could not be examined (BL4023); `blade plan` prints the
  verdict under `claims:`.
- **Do not measure at sizes that are powers of two**: dense arrays can be seven times slower there.
  Alternate the two versions and compare medians.

### Names and layout

Types, axes: `PascalCase`. Type variables: one capital. Units: lowercase (`meters`). Values, functions:
`snake_case`. Four spaces inside `{ }`. `///` documents a declaration, `//` starts a comment.

## Working on the compiler

The rules, with reasons and names, are in [compiler-guide.md](docs/reference/compiler-guide.md). Read it
before the first change. The ones broken most often:

- A new file needs an entry in `Blade.fsproj`, in dependency order.
- A change of behaviour goes into the interpreter, the C++ generator and the LLVM back end together.
- No new module-level mutable state, no bare `failwith`, no `%A` in a message or key, no `#nowarn`.
- Environment variables are read only through `src/Knobs.fs`, at every call.
- A recursion over user input calls `StackGuard.check`.
- A catch-all handler lets serious failures through: `when not (Failure.mustSurface ex)`.
- An optimizer pass has a switch, declines when unsure, and says so in `blade plan`.
- Error codes are pinned by tests: change the pins with the code.
- Source comments cite plans by section. When a plan is finished, `docs/plans/retired.md` says what its
  sections meant.

Write docs in plain, short sentences: what it does, an example that runs, what is refused, what is not
built.
