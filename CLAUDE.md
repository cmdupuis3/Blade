# CLAUDE.md

Guidance for AI coding agents working in the Blade repository.

## What Blade is

Blade is an array-functional programming language: ML-style syntax over a numpy/R-flavored
math surface. The compiler is F# (`src/*.fs`, one exe project `Blade.fsproj`) emitting C++17
(every compile of generated code passes `-std=c++17`), compiled with g++ and run. A
tree-walking interpreter (`src/Interp/`) mirrors codegen for differential testing and the REPL;
a direct LLVM back end (`src/EmitLlvm.fs`, opt-in) is the third lane.

Three concepts carry the language ("structure-first" programming, `docs/quickstart-1.md`):

- **Loop reification** — for-loops are first-class values (`method_for`, `object_for`) you
  store, compose, join, and apply later.
- **Dimensional currying** — an `Array<T like I, J>` *is* the function `I → J → T`;
  `A(i, j) ≡ A(i)(j)`, and partial indexing yields a lower-rank view.
- **Arity polymorphism** — one function typechecks and compiles differently depending on how
  many array arguments it receives, deducing output rank and symmetry.

The design invariant is **"the fastest way is the only way"**: iteration order, storage
layout, parallelism, and BLAS routing are derived from types and kernel annotations, never
hand-authored. Declaring structure (`where comm(...)`, `where omp(...)`, index types) *is*
the optimization interface.

## Ask the tools before reading source

- **The `blade` MCP server**, when it is connected, answers language questions faster and more
  reliably than this file: `blade_check` (typecheck a file or snippet: diagnostics, binding
  types, deduced symmetry), `blade_explain` (any `BLxxxx` code), `blade_corpus_find` ("how do I
  write X": the construct and real corpus files that show it — use it before writing anything
  loop-shaped), `blade_eval` (run source in a persistent session), `blade_symbols`,
  `blade_doctor` (toolchain health). They typecheck, lower and interpret; backend-only refusals
  (BL7xxx) show up only with `blade run` / `blade emit`.
- **`blade plan prog.blade`** lists every optimization decision for a program (rule, subject,
  applied or declined with the first failed condition, evidence). Read it before concluding
  that a pass did or did not fire.
- **`docs/reference/knobs.md`** is the generated index of every environment knob;
  `docs/reference/knob-notes.md` holds the long per-knob notes (admission rules, measurements).
- **`docs/formalism.md`** is the canonical semantics; this file states a rule only where an
  agent gets it wrong often.

## Repo layout

```
Blade.fsproj / Blade.sln   root exe project: compiler + test harness in one binary.
                           EnableDefaultItems=false — new .fs files MUST be added to
                           Blade.fsproj by hand, in dependency order. fsproj compile order is
                           NOT phase order: read the fsproj's group comments before choosing
                           where to insert a <Compile> entry.
src/*.fs                   compiler pipeline. Runtime phases: Lexer/Parser → TypeCheck/
                           Unify/Deduce → Lowering → IR passes (IRMono, Optimize*) →
                           EmitCpp/CodeGen. The big phases are FILE GROUPS in dependency order:
                           Parser* (grammar in ParserGrammar.fs), Grad* (AD pipeline), IR* (hot
                           surface in IR.fs), TypeCheck* (the inference chain in
                           TypeCheckInfer.fs; Blade.TypeCheck = the driver), Optimize*,
                           CodeGen* (chains in CodeGenExpr.fs / CodeGenBinding.fs;
                           Blade.CodeGen = assembly + re-exported surface). See "Recursive
                           chains" below for how code may leave a chain.
src/Knobs.fs               the registry of every environment knob (see "Environment knobs").
src/cpp/                   C++ runtime headers, deployed beside every generated .cpp.
src/Interp/                IR interpreter (used by `test interp`, `repl`, diff gates).
src/{ml,ppl,math,rand,display,spectra,sgs}/compiler/
                           domain elaborators compiled INTO Blade.exe.
oracles/{math,ml,ppl,sgs,spectra}/
                           5 SEPARATE oracle .fsproj — standalone reference programs whose
                           dump verbs generate corpus EXPECT pins; not part of Blade.exe.
                           Run: dotnet run --project oracles/<domain>.
tests/                     harness compiled into Blade.fsproj (no xunit). Corpus tests live
                           in tests/corpus/<category>/*.blade, one test per file.
stdlib/                    Blade-source stdlib (units/SI.blade, stats.blade, plot.blade), beside
                           the binary; BLADE_STDLIB adds a search root. Read at RUN time: in a
                           CHECKOUT the resolver prefers this directory over the deployed copy,
                           so edits need no rebuild (`blade doctor` names the root that answered).
examples/                  10 numbered worked programs, lsdft.blade / lswosa.blade and several
                           .bladenb notebooks — the best source of idiomatic Blade; physics/ is
                           a second, self-contained corpus with its own README.
docs/                      formalism.md (canonical semantics), features.md (feature census),
                           quickstart-1/2.md (tutorial), proofs.md (Coq correspondence),
                           reference/ (knobs), plans/*.md (design docs; plans/README.md
                           indexes status).
proofs/                    the Coq/Rocq formalization itself.
protocol/                  the editor / MCP protocol package (JavaScript).
bench/                     the Fortran comparison suite; bench/results/stats.csv is THE stats
                           table; bench/notes/gap-register.md is the gap ledger (its lines are
                           thousands of characters long: never grep it with a bounded
                           repetition, cut lines instead).
generated_cpp_tests/       gitignored scratch dir the harness writes .cpp/.exe into.
                           It is CWD-RELATIVE: never run two `blade test` processes from the
                           same working directory.
legacy/                    pre-rename Blade-DSL artifacts. Do not imitate.
```

## Build and CLI

```bash
dotnet build Blade.fsproj -c Release
```

The build must stay at 0 warnings. The binary is `bin/Release/net10.0/Blade.exe` (below,
`blade` = that exe or `dotnet run --project Blade.fsproj -c Release --`):

```bash
blade check prog.blade        # typecheck + lower (no C++)
blade emit prog.blade         # emit C++ without compiling
blade compile prog.blade      # produce an executable
blade run prog.blade          # compile and run (--verbose, --mpi N, --memcheck, --run-record out.json,
                              #                  --print a,b -- print only these top-level bindings,
                              #                  --print-form test|display -- default display, see below)
blade plan prog.blade         # optimization decisions + the input manifest (--json)
blade doctor                  # native-toolchain health (g++/OpenMP, BLAS, NetCDF, MPI, CUDA)
blade test integration        # the routine check (below); ends with the blocks your change still calls for
blade test                    # full default suite
blade test docs               # every `blade` code block in CLAUDE.md + docs/ (tests/DocTests.fs)
blade test smoke              # a fixed ~370-program corpus sample, every directory (the CI push lane)
```

Bare `blade` (no verb) prints the usage, which lists every `blade test` key. `blade run` /
`compile` build in a private `%TEMP%\blade-build\...` directory and run the program with the
SOURCE's directory as its working directory. `--verbose` keeps the build directory. A g++
rejection of generated code is an internal error, BL9002.

`blade run` / `compile` / `emit` / `plan` print the DISPLAY form by default (formalism 3.9:
shortest round-trip floats, units after the value, bare expressions unlabelled, sum types
printed); `--print-form test` (or `BLADE_PRINT_FORM=test`) gives the TEST form, the spelling
every `// EXPECT:` pin is written in — write pins from `--print-form test` output. `blade test`,
the REPL, notebooks and the IDE always use the test form. Anything that parses a program's
printed output passes `--print-form test`.

`--strict-pins` (on `check`/`emit`/`compile`/`run`) promotes BL4010 pin suggestions to errors.

Requirements: .NET 10 SDK (F# 10); MSYS2 **ucrt64** g++ on PATH for anything that compiles C++
(`C:\msys64\ucrt64\bin`, first on PATH). `blade test cuda` additionally needs a vcvars64
environment (cl.exe + nvcc) with ucrt64 layered on top.

## Testing

- **`blade test integration` is the routine check.** It runs the whole corpus and every default
  block except the slow ones (`cell-epilogue`, `orbit-scatter`, `rec-step`, `owned-move`, `cli`),
  plus a fixed corpus sample (the smoke sample) of `interp`, `opt-diff` and `llvm`. It ends by
  naming the blocks it did not run in full that the change since `master` calls for
  (`blade test affected [<ref>]` prints that list alone): run those. The table behind it is
  `tests/TestMap.fs`; a new test key needs a row there (the "Tier Wiring" block fails without
  one). The list is advice, not proof: the full suite and the full differentials stay the ground
  truth, once per round and nightly.
- `blade test` runs the default suite. OMP/CUDA/MPI/timing/interp/diff-oracle/examples are
  **excluded by default** — opt in with
  `blade test --omp --cuda --mpi --timing --interp --diff-oracle --examples`. The
  NetCDF/Zarr/CSV/hybrid provider blocks are reachable **only standalone**
  (`blade test netcdf|zarr|csv|hybrid`). `blade test examples` runs `examples/` and
  `examples/physics/` where they sit, held to their pins.
- **Read the totals, not the exit code.** Missing toolchain pieces make tests **skip, not fail**,
  and skips do not affect the exit code: check the TOTAL line and its `, N skipped` suffix before
  trusting a green run.
- `blade test smoke` is the corpus slice CI runs on every push and pull request. The nightly CI
  lanes add `--omp --mpi`, `--llvm-backend`, `test interp`, `test opt-diff` and the providers.
- Two category namespaces: `blade test <key>` uses alias keys from `src/CliSelfTests.fs`
  (multiword categories accept both spellings, `index-types` / `indextypes`);
  `blade test interp <dir>` / `diff-oracle <dir>` / `opt-diff <dir>` / `opt-diff-licensed <dir>` /
  `llvm <dir>` take the **literal** `tests/corpus/<dir>` name.
- **The differentials, and what each can see:**
  - `test interp` (interpreter vs compiled, every corpus directory) pins the reproducible build
    (`BLADE_FP_REPRO=1 BLADE_FP_CONTRACT=off`) and compares bytes. The optimizer runs BEFORE the
    interpreter/codegen split, so `test interp` cannot see an optimizer miscompile.
  - `test opt-diff` emits every program with all optimizer gates OFF and ON and runs the pairs
    whose C++ differs, under the reproducible build. Run it after touching any pass; a new
    pass's gate goes in `optimizerGates`. `test opt-diff-licensed` does the same under the
    default FP policy with a 1e-9 token rule. Both emit in worker processes
    (`BLADE_OPT_DIFF_JOBS`); the verdicts do not depend on how many.
  - `test llvm` compares the LLVM lane with the C++ lane.
  - `blade test --interp` is NOT `test interp`: it is the whole default suite with the
    differential appended.
- FOLD ASSOCIATION POLICY: the default suite runs the FAST default (licensed folds reassociated,
  contraction on) and its `// EXPECT:` pins hold at 1e-9 relative, so pins read
  association-invariant values; a test ABOUT a value under cancellation uses integer-valued or
  unlicensed folds, never a loosened pin.
- The corpus is DISCOVERED, not listed: every single-file directory runs in the default suite,
  answers to `blade test <its-literal-dir-name>`, and is walked by `test interp`. The
  wholly-negative directories are ONE list, `Corpus.rejectOnlyCategories`. The default suite's
  "Corpus Wiring" block fails if a hand-written fact stops matching the disk; its "Knobs Sync"
  block fails if an environment knob is not registered.
- `blade test` clears every emission-affecting knob for its duration and pins a few
  (`suiteClearedKnobs` / `suitePinnedKnobs` in `src/CliSelfTests.fs`: `BLADE_BLAS=off`,
  `BLADE_BLAS_PREFER=native`, `BLADE_OMP_MIN_LENGTH=0`, `BLADE_POOL_RETAIN=default`, the test print form), prints one line
  naming any it found set, and restores them after; blocks that exercise a knob set it themselves.
- Pin hygiene is enforced: a value test with no `// EXPECT:` or `// WARN:` pin FAILS unless it
  carries `// NOPINS: <reason>`; an `// ERROR:` whose code or span does not parse fails; an
  `=`-bearing `// EXPECT:` on a `(rejects)` probe fails; any program output containing a raw heap
  pointer fails.
- `blade test docs [<page>]` checks every `blade` code fence in CLAUDE.md and docs/: a plain
  block must lower, one with `// EXPECT:` lines is also run and its pins checked. Fence flags
  after `blade` — `sketch` / `rejects` / `prelude` / `cont` / `check` — are specified in
  `tests/DocTests.fs`. A doc example that cannot compile is a sketch or a bug.
- To iterate on a single corpus test, `blade run tests/corpus/<cat>/<file>.blade` (fast, but
  pins are only validated by the harness, not by `run`).
- Full-suite runs from concurrent sessions must use private working directories (the scratch dir
  is cwd-relative) and should not overlap in time. Every run ends with a `Timings` table
  (reporting only).

### Corpus test conventions

One `.blade` file per test; pins are comments (grammar documented in `tests/corpus/README.md`):

- `// TEST: <name>` — required first line; a `(rejects)` suffix is semantically load-bearing.
- `// EXPECT: <var> = <value>` — pins a printed value. Numbers are spelled as their type prints:
  `2.0` for a float, `2` for an int (the harness checks the spelling class as well as the value).
- `// ERROR: BLxxxx [@ l:c[-l:c]]`, `// ERROR-CONTAINS: <substring>`, `// ABORT: <substring>`,
  `// REJECT-AT: lower|codegen`.
- An `(aborts)` test pins only what the failure contract fixes: make the failing statement
  single-fault, or pin every code it may report as one alternation (`// ABORT: BL8006 || BL8013`)
  and nothing only one outcome prints (a message, a line, an `at <fn>` frame).
- `// WARN: BLxxxx` and `// WARN-CODEGEN: <substring>` are **strict in both directions**: an
  unpinned warning fails the test AND a pin that never fires fails the test. If you fix a
  warning false-positive, remove its now-dead pins in the same change.
- `// MODULE: <name>` for multi-file tests (pins union across member files).
- `// NOPINS: <reason>` — required on a value test that pins nothing; a stale marker fails.

`.editorconfig` exempts `tests/corpus/**` and `examples/**` from trailing-whitespace and
final-newline fixing — these are byte-pinned assets; never auto-reformat them.

## Environment knobs

Every environment variable the compiler, the compiled programs and the harness read is one
entry of the registry `src/Knobs.fs` (name, kind, default, accepted values, what `blade test`
does with it). `docs/reference/knobs.md` is GENERATED from it; `docs/reference/knob-notes.md`
holds the hand-written notes per knob — admission rules, what was measured, which tests pin it.
Read the notes row before changing or relying on an optimizer gate.

Rules:

- Gates are **functions read per call, never cached values**, so a harness can pin and restore
  one mid-process. Do not "optimize" a gate into a module-level `let`.
- Every read goes through the registry: no `Environment.GetEnvironmentVariable` in `src/` outside
  `Knobs.fs` (`PATH` and `INCLUDE` in `Build.fs` are the system's, not knobs), and
  `Toolchain.envFlag` / `envSwitch` and `OptimizeGates.gateOn` take the registry ENTRY
  (`Knobs.fusion`), never a name. A knob has ONE parser: two sites that read it call the same
  reading in `Knobs.fs` (`fpContracting`, `tileCacheOn`, `word`). `blade test knobs` checks both.
- A new knob: an entry in `src/Knobs.fs` (and in `all`), then `blade test knobs --write`
  regenerates the index; give it a row in the notes when it carries an admission rule. A knob
  that changes the EMISSION is keyed by the exe cache for free and belongs in
  `suiteClearedKnobs`; an optimizer pass's on/off switch belongs in `Optimize.optimizerGates`
  (a non-default arm in `optimizerGateMirrors`), so `test opt-diff` compares it.
- A disabled or declined plan still records its decision in `blade plan` (`declined -- ...`).

The ones you meet daily:

| Variable | Effect |
|---|---|
| `OPENBLAS_DIR` / `BLADE_BLAS` | BLAS/LAPACK install root; its presence enables the BLAS route unless `BLADE_BLAS=0`. `blade test` pins the route off |
| `BLADE_OMP_THREADS` | `1`/`0`/`off` suppresses OpenMP pragma emission; the runtime thread count is plain `OMP_NUM_THREADS` |
| `BLADE_OMP_MIN_LENGTH` / `--omp-min-length n` | the shortest loop a `where omp` licence opens a thread team for, in cells of simple arithmetic (default 500000; a division counts as 1 cell more, an `exp` or `sin` as 32 more; `0` threads every licensed loop). `blade test` pins it at 0 |
| `BLADE_FP_REPRO` | `1`: every fold keeps the ascending serial association the interpreter evaluates. Unset: licensed folds take their fastest form |
| `BLADE_FP_CONTRACT` | g++ `-ffp-contract=` (default `fast`); `off` with `BLADE_FP_REPRO=1` is the byte-reproducible build the differentials pin |
| `BLADE_MARCH` | g++ `-march=` (default `native`) |
| `BLADE_PRINT` / `--print a,b` | which top-level bindings print; an imported module's binding is named qualified (`Lib.y`) |
| `BLADE_PRINT_FORM` | `test` or `display` spelling of printed values (see "Build and CLI") |
| `BLADE_PRINT_BITS` | run-time test instrument: appends each printed float's raw bits |
| `BLADE_LLVM` | `1`: `run`/`compile`/`emit` try the LLVM back end first (falls back to C++ when it declines) |
| `BLADE_MEMCHECK` | ASan-instrumented Debug build (`--memcheck`) |
| `BLADE_EXE_CACHE` / `BLADE_PCH` | the content-addressed executable cache and the precompiled prelude; `0` disables |
| `BLADE_STDLIB` | extra stdlib search root |
| `BLADE_TOOLCHAIN_FILE` | the `blade.toolchain.json` consulted (written by `blade setup`); its keys mirror env vars |
| `BLADE_RUN_RECORD` / `--run-record` | path of the JSON run record the compiled program writes at exit |
| `BLADE_INTERP_TIMEOUT_MS` / `BLADE_INTERP_JOBS` | the interpreter differential's per-test ceiling and look-ahead |
| `NETCDF_DIR` | NetCDF provider include/link root |

Each optimizer pass has its own switch (`BLADE_FUSION`, `BLADE_CSE`, `BLADE_HOIST`,
`BLADE_COMPUTE_ELIDE`, `BLADE_SIBLING_FOLDS`, ... about fifty): unset is the default arm, `0` /
`off` is the as-written form, and some have named opt-in arms. Their rows in the notes say
what each admits and declines.

## Writing Blade: language essentials

A `.blade` file is a flat sequence of declarations; there is no `main` — bare top-level
expressions evaluate and print. `module Name` / `import X` / `from X import name` handle
multi-file programs.

```blade
let static n = 4                 // compile-time, immutable everywhere
let x = 1                        // reassign with `x = 2` in its OWN scope; a second top-level `let x` is BL2009
let mut y = 2                    // reassignable; `mut` params are ARRAY-only (element writes alias the caller; scalars: return instead, BL4005)

function add1(array: T^2) -> T^2 = { array + 1 }

function mean(row: T^1) -> T^0 = reduce(row, (+)) / Float64(extents(row))   // or: from stats import mean
function covariance(a: T^1, b: T^1) where comm(a, b) =
    mean((a - mean(a)) * (b - mean(b)))

Unit meters
Unit seconds
Unit mps = meters / seconds
type Speed = Float64<mps>          // unit-carrying scalar type

type LatIdx = Idx<180>           // named index types give structural identity
type LonIdx = Idx<360>
type EarthArray = Array<Float64 like LatIdx, LonIdx>
```

- Functions see **abstract types** `T^r` (element type + rank + symmetry); arrays have
  concrete types `Array<T like I, J, ...>`. `T<u>` marks a unit-carrying type variable.
- **Index types are the type system's spine**: `Idx<N>`, `EnumIdx<S>`,
  `SymIdx<r, N>` (canonical tuples `i₁ ≤ … ≤ iᵣ`, triangular storage),
  `AntisymIdx<r, N>` (strict `i₁ < … < iᵣ`, sign-tracked, **no stored diagonal**),
  `HermitianIdx<N>`, `CompoundIdx<mask>` (flat `B(lat, lon)` subscripts),
  `SparseIdx<keys>` (hashed; owns wildcard/partial reads `S((lat, _))`), `RaggedIdx`,
  `OrbIdx` (declarable at any depth, but beyond depth 1 only *deduced* classes reach
  storage), `IrrepsIdx<spec>` (equivariant ML).
- `Nat<LatIdx>` and `Nat<LonIdx>` don't unify even at equal extent — index provenance is
  part of the type. A subscript is either proven (a literal, an iteration index or parameter of
  exactly that type, a cast/guard) or checked at run time (BL8006), in every lane, for named and
  anonymous slots alike (`docs/formalism.md` §3.10). Iterate with `range<I>` / `halo<I, ...>` to
  get the proofs. An index value is an Int64 carrying its index type as a unit: `i + 1`,
  `(k * 8) / 4`, `i - j` are POSITIONS of the left operand's type (never proven; checked as
  subscripts), annotated (`i: Nat<I>`) or not; beside a float it is BL3020 (`Float64(i)`).
- `()` is application/indexing (curried); `[]` is ONLY tuple/pack structural access
  (`t[0]`, `args[k]`), never array indexing. The wrong bracket is refused: `a[i]` on an array
  is BL3035, `t(k)` on a tuple or a pack is BL3036. A tuple pattern matches the value's
  structure at every depth (`let (a, b), (c, d) = ((1, 2), (3, 4))`; four flat names there are
  BL3004) and each leaf has its component's type. An infix join chain is the FLAT tuple of its
  legs (`reduce(m1 <&!> m2 <&!> m3, (+))` is a 3-tuple: `let (s, ss, n) = ...`, `j[2]`). A
  width-only `Tuple<N>` parameter takes a tuple of any component types (each call is checked at
  its own), and a tuple parameter takes ONE tuple argument or operand, never k plain ones, at a
  direct call (`f((a, b))`) and at `<@>` alike (BL3002).
- A tuple is a value: `(g, 1.0)` evaluates every deferred map member AT CONSTRUCTION, as
  `g |> compute` would — a failing member fails that statement even if never projected
  (members that write run left to right; a tuple of ONLY deferred computations stays
  deferred; formalism §10.2).
- A callable body reads a deferred map PRIVATELY: a named function, a lambda, a block-local
  function and a kernel (map, fold, join leg, stage, sort key) behave identically aside from
  naming. A module or top-level-block map a callable uses is evaluated where a call or a
  traversal's cell EXECUTES the use — never where the closure is formed or a traversal
  starts — and that use never makes it print: an uncalled lambda, an untaken arm and a kernel
  over zero cells force nothing (formalism §10.2). A map bound inside a function or lambda
  body is evaluated at its binding.
- A deferred map (a `let` of a map with no `|> compute`) has no storage of its own: writing
  through it, a top-level alias or a view of it, or handing it to a `mut` parameter that is
  written or to a callback, is BL4005 — bind `|> compute` first. It also BORROWS what it reads
  (formalism §10.2): from its binding to its last use, the storage it reads (operands, kernel
  captures, names it reads) is read-only, and a write to it — an element write, a whole
  reassignment, a writing call or callback, a kernel or seed writing during a traversal of it —
  while a later use may follow is BL4005 at the write. A callable's or kernel's use counts where
  it EXECUTES (each call, each traversal whose kernel reads the map), so a map only callables
  and kernels read is free after its last such use. Only a top-level map that PRINTS (one a
  top-level statement reads by position or passes whole) is used at the end of the program,
  so no write to its inputs may follow its binding at all.
  Snapshot first (`let c = g |> compute`) or re-apply the loop object after the write
  (`let f = object_for(k)`, `f <@> x` at each use).
  Over a STORED array `a |> compute` is the array's copy too: `let b = a |> compute` is the
  binding `let b = a`, so a write through either name never reaches the other. What a function
  or lambda RETURNS is the caller's own storage too, and so is an `if` / `match` / block value
  once it is bound or assigned, and a whole assignment `w = a` (formalism §2.7): a write never
  crosses, and the copy is made only where a write that runs while the value is read could tell. Two things share by design: a
  `mut` parameter handed back (`let w = bump(arr)` is `arr`), and a partial index `G(0)` bound
  directly (a view); `|> compute` on either is a copy. An
  `if` VALUE selecting between computed arrays inside a function / lambda / loop body is
  BL6002. In top-level code a CONDITIONAL position — an `if` arm, a `match` case, the right
  operand of `&&` / `||`, a scalar guard's body or choice's right operand, a let-rec step after
  its `while` guard — that forces a deferred map is BL6002 unless the map is forced
  unconditionally by the same statement (each let of a top-level block counts on its own) or
  already by an earlier statement, let or the condition — force it before
  (`let v = g |> compute`; formalism §10.2 has the exact rule).
- Statements end at a newline, `;`, or a closer; anything else on the same line is BL1001
  (no implicit multiplication). A line opening with a binary operator continues the one
  above (indented past the statement's column); a line opening with `(`/`[` starts a new
  statement, never a call or index of the line above. At top level a `let`'s value starts on
  the `=` line (inside a block it may break after `=`). Prefix minus binds looser than `^`:
  `-x^2` is `-(x^2)` (formalism §15.1).
- Numeric literals (formalism §2.4): the spelling is the class (`1` integer, `1.0` float), the
  context is the width — an operator partner, an annotation, a parameter, a cast, the other
  `if`/`match` branch, the other array-literal elements, an index position (Int64). A
  literal-only expression adapts as a whole (`let c: Float64 = 1.0 / 3.0`). A literal that does
  not FIT the width its context fixes (`5000000000` where an Int32 is fixed, `1e40` where a
  Float32 is, `1e400` anywhere) is BL3020, never wrapped or rounded to inf / zero. With nothing
  fixing it the DEFAULT is the smaller width: Int32 (Int64 only past Int32's range), Float32
  (Float64 only outside Float32's finite range). So `let x = 0.5` is a Float32 VARIABLE: spell
  `let x: Float64 = 0.5` when you mean a Float64. A named integer is Int32 the same way
  (`let k = 2`): annotate it `Int64` when it meets an extent or a count. **Nothing converts implicitly**, not even a
  widening at a call (BL3020): annotate, or cast with the type name in call position
  (`Float64(n)`, `Float64(xs)`).
- Arithmetic is defined on NUMBERS ONLY (formalism §2.4): a Bool, String, struct, sum-type
  value, tuple or function — or an array of them, a mask included — in `+ - * / % ^`,
  negation, `reduce(m, (+))`, `prodsum` or a math intrinsic, or compared with a number, is
  BL3001 (`+` joining two Strings is the one exception); `!` `&&` `||` take Bools only. A Bool is
  not a number: convert it with `Int64(b)` / `Float64(m)`; `reduce(Int64(m), (+))` counts a
  mask's true cells.
- Arithmetic has one contract in every lane (formalism §2.4): integers wrap; integer `/`
  `%` by zero and a negative integer exponent panic BL8013; a NaN/out-of-range float→int
  cast panics BL8014. Floating-point ROUNDING is fast by default (a compiled build may
  contract `a*b + c` to one FMA, and every LICENSED fold is reassociated into lanes /
  `omp simd reduction`); bit-reproducibility is opt-in: `where repro` per function,
  `BLADE_FP_REPRO=1 BLADE_FP_CONTRACT=off` per build.
- A failing statement fails in every lane and build, and no later statement runs; WHICH of its
  failures is reported (two failing operands, call arguments, tuple members, cells of one
  traversal, join legs, a deferred map against the rest of the statement) is NOT specified, so
  never pin it. A lane never reports a failure the interpreter's reading cannot reach (an
  untaken arm, a short-circuited operand), and writes keep their order (formalism §2.4).
- A `<$>` stage over an UNCOMPUTED guard or choice must not move a zero (BL4022, formalism
  §10.4): over a guard it must map `0.0` to exactly `0.0`, over a choice it must be one of the
  stages that keep zero cells zero and non-zero cells non-zero (`z * 2.0`, `-z`, a widening
  cast); otherwise write the stage inside (`guard(p, f <$> c)`, `(f <$> a) <|> (f <$> b)`) or
  stage the computed value (`f <$> (c |> compute)`).
- `where` clauses carry kernel metadata: `comm(a, b)` / `anticomm(...)` (interchangeable
  args), `omp(x: n)` (parallelism license, depth-capped), `cuda`, `tdim({...})`. A bare
  `omp` on a `reduce` kernel licenses fold reordering and requires commutativity (else
  BL4016) — and, for a kernel that is not a builtin `+`/`*`, ASSOCIATIVITY proved (ring normal
  form or by cases: `(a + b) / 2.0` keeps the serial chain, G444; the fold kernel's `comm` claim
  gets its verdict like any claim) — and is emitted vectorized/laned by default — unless its kernel may fail (an integer
  `/` `%`, a float→int cast, a checked read, a call not proved total): then the serial chain,
  since a licence reorders values, never failures; `BLADE_FP_REPRO=1` restores the serial
  association everywhere. A fold that is the WHOLE value of its own `let` threads in a
  function body exactly as at top level; a fold that is an operand of arithmetic or a bare
  kernel return opens no team (the `[omp]` census says so). `reynolds(g)` *manufactures* a commutative kernel by
  symmetrization when you can't annotate one.

## Style guide

**The golden rule: iteration is declarative. Parallel structure is a loop object;
sequential structure is a recursive array. There is nothing else, by design.**

The imperative loop is not merely missing — it was removed and diagnosed:

```blade rejects
function f() -> Int64 = {
    let mut s = 0
    for k in 0..3 { s += k }   // removed from the language
    s
}
// ERROR: BL1003
```

(BL1003 fires at top level and inside blocks alike.)

Do not try to reintroduce it through workarounds. Every "loop-shaped" problem has a
first-class construct:

| You want | Write | Not |
|---|---|---|
| elementwise op over same index space | `A + B`, or `method_for(zip(A, B)) <@> f` | index-juggling |
| all-pairs / outer product | `A [+] B`, `A [*] B`, or `method_for(A, B) <@> f` | nested loops |
| full fold to a scalar | rank 1: `reduce(A, (+))`; rank k: `reduce(A, (+), axes = k)` | accumulator mutation |
| peel the innermost axis (partial reduction) | bare `reduce(A, (+))` — the default is `axes = 1`, so on rank ≥ 2 it returns an array, not a scalar | manual row loops |
| several statistics in ONE pass | `reduce((L <@> k1) <&!> (L <@> k2) <&!> (L <@> k3), (+))` then tuple-destructure | separate passes |
| filter / WHERE | `mask(xs, pred)` + `compound(data, mask)`; compose masks with `&&`/`\|\|` | a filter loop |
| iterate a constrained index domain (a band, a triangle, a selection rule) | `static struct Band { i: Int32<min=0, max=n-1>, j: Int32<min=0, max=n-1> } where abs(i - j) <= w` (`let static` n and w) then `reduce(method_for(range<Band>) <@> lambda(i, j) -> ..., (+))` — linear conjuncts enumerate in closed form as an affine loop nest, and the fold streams it with no array and no key table; `\|> compute` fills a sparse-shaped array for keyed reads `R((i, j))` | a dense nest with an `if` in the kernel; a mask over the whole box |
| stencil / lags / rolling window | `method_for(halo<I, [-1, 0, 1]>) <@> lambda(w) -> A(w(1)) - A(w(-1))` | index arithmetic with edge guards |
| index generation | `0..8` anonymous range (a first-class rank-1 array), or `range<I>` when the named tag should flow | materialized iota; `method_for(range) <@> lambda(i) -> i \|> compute` |
| coordinate axis / linspace | `x0 + dx * Float64(0..n)` — implicit lifting over the range | `method_for(range<I>) <@> lambda(j) -> x0 + dx * Float64(j)` for a body that is just affine in the index |
| sum/product of an index range | `reduce(0..n, (+))` | wrapping the range in a map first |
| numeric width/class conversion | `Float64(n)`, `Float32(x)`, `Int64(floor(x))` — scalar type name in call position; it converts the element only (arrays, generic `T`, `T^k` keep their shape, symmetry and units) | `* 1.0` fudges; any implicit int/float mix — `x * 2` over a float, `let y: Float64 = 1`, an Int64 into a Float64 parameter — is BL3020; bare `Int64(x)` on a float is BL3019 (the rounding must be visible: `Int64(floor(x))`) |
| pipeline of stages | compose values: `object_for(f) >>@ object_for(g)`, apply with `<@>`, materialize with `\|> compute` | eager temporaries per stage |
| recurrence / time-stepping / running state | `let rec` recursive array (see below) | `let mut` + a loop |
| iterate to convergence (trip count not known up front) | the inductive arm's `while` guard over a BUDGET extent: `\| prefix :: n while <cond> -> prefix :: <step>` — frozen once the guard goes false, runtime BL8010 if the budget runs out with it still true | a `while` loop; running the full budget unconditionally and hoping |
| sum over EVERY logical cell of a compact (SymIdx/AntisymIdx) array | `reduce(S, (+), axes = r)` (or the nested `range<I>` walk reading `f(S(i, j))`): one pass over the packed pool with orbit weights | `decompact` then fold; hand-weighted `2 * off + diag` triangle sums |
| symmetric pairwise stats (covariance, comoments) | `where comm(a, b)` kernels, `reynolds(...)`, `gram(R, R)` | hand-written triangular loops |
| several solves against one matrix | `let f = m.lu(A)` once, then `m.lu_solve(f, b)` / `m.lu_solve_t(f, b)` per side | `m.solve(A, b)` per side, refactoring A each time |
| Jacobian actions of an array-valued function, no Jacobian formed | `ad.jvp(f)(args..., seeds...)` = `(y, J v)`; `ad.vjp(f)(args..., w, buffers...)` accumulates `Jᵀ w` | a dense Jacobian by finite differences |
| random draws that survive chunking, reordering, restart | `import rand as r` then `r.uniform_at(key, stream, offset, n)` (and `normal_at`, ...): cell i is logical sample `offset + i`, a pure function of its address; give draws meant to be independent different `stream` ids | `r.uniform(key, n)` sliced — sequenced draws shift when the fill's extent or order changes |
| apply a Gram operator to a vector (`(A Bᴴ) x`) | `gram_apply(A, B, x)` — two rank-1 temporaries, never the N×N matrix | `gram(A, B)` then `decompact` then a row `prodsum` |
| per-chunk / per-file work over a chunked or multi-file axis | `type CI = Chunked<I, K>`, then `let seg = segments(CI)` / `files(T)` and `group_by(a, seg)` for per-run kernels; `ungroup(g)` restores the axis (docs/features/sql.md 7c) | hand-computed offsets; `join` (mints a fresh axis) |
| normalized / weighted pairwise sums (kernel smoothing, softmax rows) | a per-row kernel over `range<I>` whose body NAMES the deferred producer and folds it with a reduction join: `let w = method_for(xs) <@> k; let z, u = object_for(<&!>) <@> (reduce(w, (+)), prodsum(w, v)); u / z` (`examples/10`) | an M x N weight array then two partial folds |

Pick the highest idiom rung the body admits: implicit lifting over a range
(`x0 + dx * Float64(0..n)`) beats `method_for(range<...>) <@> lambda`, which in
turn beats `let rec` — but only when the body really is arithmetic in the
index. `method_for(range<...>)` stays the right spelling when the kernel is a
block or a gather/conditional, when the loop composes with combinators
(`>>@`, `<&!>`, multi-operand `method_for(range<I>, A, B)`), when the range is
multi-slot (`range<Y, X>`) or non-plain (`SymIdx`/`CompoundIdx`/`halo`), or
when you want the named index tag to flow into the result.

Real code (excerpts from `examples/` — the full files compile and run):

```blade sketch
// Filter + aggregate (examples/01_weather_stations.blade)
let qc_ok = mask(r_qc, lambda(q) -> q == 0)
let good_temps = compound(r_temp, qc_ok)
let n_good = extents(good_temps)
let sum_good = reduce(good_temps, (+))

// Pipeline as a value; nothing runs until compute (examples/03_signal_conditioning.blade)
let condition = object_for(calibrate) >>@ object_for(deadband)
let cond0 = condition <@> r0 |> compute

// One traversal, several accumulators (examples/03_signal_conditioning.blade)
let (s0, ss0, n0) = reduce((L0 <@> k_id) <&!> (L0 <@> square) <&!> (L0 <@> k_one), (+))
```

Sequential structure — the replacement for accumulation loops — is `let rec` by structural
induction on the leading axis (`docs/formalism.md` §7.5):

```blade
// tests/corpus/recursive-arrays/002_running_reduce.blade
type Step = Idx<6>
let rec x: Array<Float64 like Step> =
    match x with
    | zero -> zero
    | zero :: s -> zero :: 1.0
    | prefix :: n -> prefix :: prefix(n - 1) * 0.5 + 1.0
let total = reduce(x, (+))
```

This compiles to one pre-allocated buffer (no recursion frames), or to a small ring when its
prefix reads are all constant lags and its later uses are fixed-row reads or folds (`blade plan`
rules `rec-window`, `rec-fold-ring`). Reads past the built prefix are implicitly zero, so lag
schemes need **no** bounds guards — don't write `if n >= k then prefix(n - k) else 0.0`. The
recursion axis is always the leading axis and its extent must be static. The same shape scales
to RK4 time-stepping and DP tables (`tests/corpus/recursive-arrays/007`, `008`).

### Rules that prevent real bugs

- **`method_for(A, B)` is the outer product; `method_for(zip(A, B))` is co-iteration.**
  Confusing them silently changes the output rank.
- **`reduce` is a LEFT fold in ascending storage order, innermost axis first**:
  `reduce([1, 2, 3, 4], lambda(a, b) -> a - b)` is `((1 - 2) - 3) - 4 = -8`. Irrelevant for
  `(+)`; decisive the moment your fold kernel isn't commutative or associative.
- **Observable writes: refused in parallel bodies and joins, ordered everywhere else.** A
  kernel or function may assign a captured `let mut` binding in serial code; inside an
  `omp` / `cuda` body the same write is refused (BL4005, a race), and so is a `<&!>` / `<&>` /
  reduction-join leg whose map kernel, fold kernel, or a named deferred map it reads writes one
  (the join defines no order for it; `|> compute` the map first). Writes to storage the body
  makes itself (local scalars, fresh scratch arrays, let-rec buffers) are fine anywhere; a
  write through a view or alias of a captured array (`let t = G(0)`) is a write to G. A serial
  write is an ORDERED side effect, so no licence reorders it: a fold whose kernel or deferred
  map body writes keeps the serial chain in every build and lane (`blade plan` says why). And
  no write may land under a BORROW: storage that an uncomputed map still in use reads is
  read-only until that map's last use, and a map that prints is used at the end of the
  program (BL4005; a write after the last use of a map that never prints, or to a
  `|> compute` copy, is fine).
- **Only a `let mut` is writable from a callable that captures it.** A plain `let` may be
  assigned in the callable that defines it; a nested function, lambda or kernel — and a
  top-level function naming a module binding — that writes a binding it captures, directly or
  through a view, alias, tuple member, callee or `mut` argument, needs it declared `let mut`
  (BL4005; formalism 2.7). A parameter is read-only unless declared `mut`, through a local view
  or alias of it too; the declaration spells it `a: mut T^1`. A whole `v = e` rebinds and
  writes no storage; but an operand that rebinds an array whole beside another operand reading
  it (`rd(arr, { arr = [7]; 0 })`) is BL6002 where no lane can keep source order — give the
  rebinding its own statement, or read a copy first (`let a0 = arr |> compute`).
- **A lambda bound to a name is the function it abbreviates**: `let f = lambda(v) -> body`, at
  top level or in a block, is typed and instantiated as `function f(v) = body` (each call, alias,
  map kernel takes its own instance); `let mut`, an ascription, a reassigned name, or the name
  passed as an argument / put in a tuple / used in a non-map kernel slot keeps it ONE value
  (formalism 4.3 lists them). An operator section
  bound to a name (`let op = (+)`) IS the lambda `lambda(x, y) -> x + y` (`op(a, b)` and
  `a :op: b` are direct calls); a section in a kernel slot (`reduce(A, (+))`) is the slot's operator.
- **A function that reads a field names the struct**: `function getx(p) = p.x` with `p`
  unannotated is BL3024, and so is a lambda bound to a name and called (`let getx = lambda(p) ->
  p.x`, in a block as at top level); an inline kernel or a directly applied lambda is typed by
  its operand.
- **Don't hand-optimize.** No manual triangular index math, no hand-placed OpenMP pragmas,
  no manual BLAS calls. Declare `comm`/`anticomm`/`omp` and use array identity at the call
  site; the compiler derives triangular storage/iteration (r! savings), pragma placement,
  and BLAS routing. Symmetric output storage is *only* licensed when the SAME array occupies
  ADJACENT commuting positions (the same array includes a neutral chain over a never-written
  one, `transpose(transpose(Q, [0, 1]), [0, 1])`, and two equal views of it; and `Q` beside
  `-Q` packs when the kernel is in a small closed language (`a * b`, `prodsum(a, b)`) and proved, bit for bit, commutative and jointly sign-even
  (an odd law of two cells, `a + b`, stores the strict triangle: exactly over integers; over floats up to the sign of a zero, for kernels with no product below a sum); under a declared dense layout a proved pair space of rows long enough to pay is still compiled
  as its triangle and reconstructed (`BLADE_PRIVATE_MIRROR`; the interpreter evaluates every pair):
  formalism §8.3 "Structural views", "Relative views", "Private mirrors") — two different arrays over the same index space get nothing,
  and a non-adjacent repeat (`method_for(A, B, A)` with `comm(x, z)`) is stored dense in
  operand order with a BL4010 naming the adjacent spelling (formalism §8.3); both refusals
  are proved correct in the Rocq model (`docs/proofs.md` says what the model covers), and the
  second is proved sound-but-not-optimal. Every `comm` / `anticomm` claim gets ONE verdict,
  printed by `blade plan` (`claims:`): PROVED (mirror-exact by the parity tables, or equal as polynomials by the ring normal form),
  REFUTED (BL4013, a counterexample -- rows are sampled as rows), CONSISTENT (no counterexample,
  not proved), UNEVALUATED (the evaluator stops at a named construct), LICENCE (`reynolds`).
  Only a claim that PROVABLY contradicts the code is refused (REFUTED); an UNEVALUATED one is
  accepted with the WARNING BL4023 and a CONSISTENT one silently, both TRUSTED: a false one returns
  wrong values (`ClaimVerdicts.warns` is the one line deciding which verdicts warn). The evaluator
  follows writes in order (a read after a write sees it, both orders from one state; a value that
  reads what earlier calls left is refused when two calls in a row differ, else it warns, G447),
  reads no body of a reassigned name (G448), holds tuples and sum types, and runs
  `match`, sorts, folds over ranges and halo windows, and passed-in functions; the provers read the
  same, split conditions by VALUE, and compare quotients over one denominator. A CONSISTENT claim in
  the corpus, the examples or the docs is a
  checker gap to close (formalism §4 lists the rules, `blade test ring-prover` holds them), not a claim to
  leave trusted.
- **Named runtime functions can self-recurse; mutual recursion is rejected (BL2001)** — a
  body sees only names bound before it. Restructure into one function, or make both
  `static function`s (compile-time, may mutually recurse).
- **Refusals are features.** Unit clashes, index-type mismatches, extent disagreements
  (BL3016), unlicensed symmetry claims: the compiler refuses to compile a plausible-but-wrong
  fast path. When you hit one, fix the declaration, don't cast around it.
- Benchmark discipline: never measure at power-of-two extents (known ~7x cache artifact);
  interleave A/B runs and report medians, not single passes.

### Naming and formatting

- Types and index aliases: `PascalCase` (`StationIdx`, `Speed`); rank-polymorphic type vars
  are single capitals (`T`, `X`). Units: lowercase physical names (`meters`, `mps`).
- Values/functions: `snake_case` (`station_means`, `co_gain_dense`); short math scratch
  names (`k1`, `Z2`) are fine locally. Leading `__` marks internal non-API bindings.
- `///` doc comment above a declaration; `//` banner blocks as section headers; `// EXPECT:`
  comment lines pin values in examples and corpus tests. A pin is a line of its own: one
  written after code on the same line is not read.
- 4-space indent inside `{ }` blocks. `where` goes between the parameter list and the return
  type (`function f(a: T^1, b: T^1) where comm(a, b) -> T^0 = ...`; after `->` it is a parse
  error).

## Working on the compiler (F#)

- **Compile order** in `Blade.fsproj` is dependency order and default items are disabled: adding
  a file means adding a `<Compile Include=...>` entry in the right position.
- **Recursive chains.** `TypeCheckInfer.fs` (inferExpr .. checkExpr), `CodeGenExpr.fs` and
  `CodeGenBinding.fs` each hold one `let rec ... and ...` chain. Keep a chain's functions small:
  a large match arm is a named function of the same chain, and a fall-through pyramid is a
  chain of named attempts tried in order (`dispatchAppOrIndex` in `TypeCheckSupport.fs` is the
  model). A chain holds only what recurses; the rest LEAVES it for another file, in one of
  three ways (the `TypeCheckInfer*.fs` files are the model, and the fsproj group comment lists
  them): a group the chain calls that never calls back goes in a file BEFORE the chain and
  takes no extra parameter (`TypeCheckInferUnits.fs`, `TypeCheckInferApply.fs`); a group that
  calls back takes the chain's entry points as its first argument, an immutable record the
  chain builds ONCE (`InferEntries` in `TypeCheckInferEntries.fs`, the value `inferEntries`),
  and binds the entries it uses under their own names (`TypeCheckInferRecArray.fs`); a group
  that only calls the chain goes in a file AFTER it (`TypeCheckInferDecl.fs`). Never a mutable
  forward reference, and never a closure built per call.
- **Shapes and traversals have names — use them.** `IR.fs` defines struct-returning active
  patterns for the shapes that repeat (`CallOfNamed`, `IndexOfNamed`, `ReduceOfNamed`,
  `ProjOfNamed`, `Tagged`, `IntTaggedIndex`, `NegIntLit`) and the generic walkers
  `existsIRExpr` / `visitTopDown` / `rewriteTopDown` over `(|ExprShape|)`, the one exhaustive
  match on all IR cases. `ExprShape` does NOT visit types and the extents they carry, callable
  bodies, module side tables or match patterns: an analysis that must see those says so and
  walks them (missed channels of exactly this kind are the optimizer's recurring bug class).
  A hand-written walker with a `| _ ->` default is not interchangeable with a generic one.
  A hand-written recursive walker over `IRExpr` must hand the cases it does not list to the
  generic descent, or carry `// WALKER: <spine|whitelist|evaluator|rule|channel> -- <reason>`
  saying what its default answers and why that is safe (name functions, not line numbers); a
  default that only "fails later" in a back end is not safe. The default suite checks it
  (`tests/IRWalkerCensus.fs`): every walker in `src/` is converted, exhaustive, marked, or a
  finding listed by name, so a new one fails the census until it declares itself.
  `docs/reference/ir-walkers.md` is the generated census (`blade test ir-traversal --write`).
- **`TypeEnv` is scoped values plus one shared object.** A `{ env with ... }` copy changes a
  scoped field for a sub-term; every table all copies share lives in `env.Shared`
  (`SharedTables`, built only in `emptyEnv`), so a write reads as program-wide where it is
  written (`env.Shared.FuncWitnessBodies[k] <- v`). A new table goes there, never a new
  record field holding a Dictionary and never a forwarding member.
- **Per-compilation emitter state is one object per back end.** The C++ generator's cells are
  fields of `CodeGenState.CppEmission`, built only by `newCppEmission` and installed fresh by
  `beginEmission` at every program assembly (and at the LLVM lane's entry); the settings a
  harness sets across programs are the `EmitModes` record. The LLVM lane's state is
  `EmitLlvm.Ctx`, five records by lifetime (`Out`, `Mod`, `Fn` -- one frame per body --,
  `Stmt`, `Scope`). A new cell is a field there: no module-level `AsyncLocal`, `ThreadLocal`
  or `let mutable` in the generator files.
- **The optimizer's plan tables are one object per compilation.** Every plan table is a field
  of the immutable `OptimizePlans.OptimizerPlans`, built only by `newOptimizerPlans` and
  installed by `beginOptimization` at the head of `Lowering.lowerTypedProgram`, the one point
  every driver passes; both generators read it until the next lowering in the flow replaces
  it. A table write installs a new object in the current flow (`updatePlans`). A new plan
  table is a field there, and a test that calls a planner directly begins a compilation first.
  The tables are flow-local and the pipeline lowers on its own thread: a harness that runs the
  interpreter or an emitter in another flow carries the lowering's plans there with
  `Runner.withLoweredPlans`. The interpreter IGNORES a plan table that is not its program's (the
  memo off for that run) and records it (`InterpResult.IgnoredPlanTable`); every harness that
  runs the interpreter asserts the record is empty, so a missing transport fails a test.
- **A failure is one of three kinds** (`Diagnostics.Codes.kindOf`; raising functions in
  `src/Failure.fs`): a user diagnostic; an INTERNAL failure (`Failure.internalError` /
  `unreachable`: BL9001 naming its component, recorded in StackGuard's ledger so a catch-all
  that swallows it cannot let the compile go on -- a probe that must abstain uses
  `StackGuard.abstainOnInternal` and says why its fallback is right); an ENVIRONMENT failure
  (`Failure.environment`: BL2011, a store or file the program names cannot be read; a
  provider's load site stays BL2008). A limit of a back end or provider is a USER diagnostic,
  `Failure.unsupported` (BL7001). No bare `failwith` / `invalidOp` / `invalidArg` in `src/`, and
  no `%A` in a message or a key: the Diagnostics Core block scans for both, against an exact
  table of two justified rows. `StableKey.text` prints a structural key and FAILS CLOSED
  (BL9001) on an object with no structural text; a class names its own key text through
  `StableKey.IStableKey`. A catch-all lets these through:
  `with ex when not (Failure.mustSurface ex) -> ...`. An exception out of lowering is reported
  through `Lowering.funnelDiagnostic` (a refusal keeps its code, an exception from outside the
  compiler keeps the funnel's, anything else is BL9001). A build or run failure is the typed
  `Build.BuildFailure` (`Skipped` / `ToolMissing` / `CompileFailed` / `TimedOut` /
  `ProcessError`), made only by the `BuildFailure` module's functions: classify it by its case
  (`BuildFailure.isSkip`, `sanitizerUnavailable`), never by reading `BuildFailure.text`.
- **Nullness is checked.** `Blade.fsproj` and the five oracle projects build with
  `<Nullable>enable</Nullable>`: a value that can be null carries `| null` in its type from the
  .NET API that produces it to the one place that decides what null means there, and that place
  turns it into an F# value at once (an option, a default, a coded failure). `src/Nullness.fs`
  holds the places that repeat: the `NullOrEmpty` / `NonEmpty` and `NullOrBlank` / `NonBlank`
  patterns (an `if String.IsNullOrEmpty` does not narrow), `startProcess`, `fileName` /
  `fileStem` / `changeExtension` / `directoryOf`, `jsonText`, and `boxed`, the ONE unchecked
  assertion in `src/` -- no other `Unchecked.nonNull`, and no `#nowarn`. An environment value is
  `string | null` (`Knobs.raw`); a flow-local cell of a reference type is `AsyncLocal<T | null>`
  with a `match` at its read.
- **Functions nothing names are not written.** The C++ assembler (`CodeGen.settleCallables`) reads
  the finished text: a callable no written text names is left out, a file-scope one is `static`, and a
  closure that is only called is `auto` instead of `std::function`. An emission test that reads the
  text of a function its program never calls wraps the emission in `TestHarness.withUncalled`.
- **Error-or-continue staircases** in the type checker use the `typed { }` builder
  (`src/TypedBuilder.fs`). The hand-offs earlier rounds BOUND (`let r = f x in r`) to dodge the
  slow `tail.` helper are no longer needed for speed (tail calls are off, below).
- **Build switches and the stack (`TAILCALLS-OFF`).** `Blade.fsproj` builds with
  `<Tailcalls>false</Tailcalls>` (no F# tail calls: `blade check` about 30 % faster),
  `<TieredPGO>false</TieredPGO>` (4 to 6 % less CPU on a short run) and
  `<TreatWarningsAsErrors>true</TreatWarningsAsErrors>` (a default-set warning fails the build;
  the NuGet advisories NU1900-NU1905 stay warnings). The opt-in warnings fail it too: the
  `<WarnOn>` list, with a table beside it in `Blade.fsproj` of every opt-in code -- ON, or LEFT
  OFF with its reason and count -- and the same list in the five oracle projects; no `#nowarn`
  and no `NoWarn` hides a site. With tail calls off, a recursion ACROSS
  functions (mutual recursion, a continuation hand-off, a closure-based loop) grows the stack per
  step; a function calling ITSELF in tail position is still a jump, and `[<TailCall>]` says nothing
  about stack use across functions. The compiler runs on a 256 MB stack (`Runtime.largeStackBytes`,
  the one place the number lives), and the floor under it is `src/StackGuard.fs`: a recursion over
  user-sized structure (expressions, statements, declarations, arms, elements) calls
  `StackGuard.check "<phase>" <span>` at its head, which raises the coded diagnostic BL7006 at
  that span instead of letting the process die with 0xC00000FD (an IR-side guard knows no span:
  the per-declaration loops re-raise it at the declaration, `StackGuard.at` / `atWith`). A trip
  a catch-all swallows is still caught: every driver entry and both back ends' entries are
  `StackGuard.compileUnit`s, which refuse with BL7006 when a trip inside them went unanswered (a
  process-wide ledger; the only sites allowed to swallow one are the listed abstentions,
  `abstainWhenTooDeep` and the LLVM lane declining). A catch-all around a guarded recursion should
  still let it through (`with ex when not (StackGuard.isTooDeep ex) -> ...`). A loop that must
  not grow the stack is a self-recursive function or an explicit loop. The program's own runaway
  recursion is BL8017: an interpreter panic (`Interp/Core.fs`); a compiled program on Windows
  reports it itself, naming the function its shadow stack recorded (a vectored handler in
  `blade_runtime.hpp` / `blade_llvm_shim.c`, nothing per call), and `blade run` adds the note.
  `grep TAILCALLS-OFF` lists every site whose stack use grows with user input; a raw "Stack
  overflow." trace names the next one in its repeated block.
- **Environment gates** are functions over the `Knobs` registry, not module-level `let`s, so
  tests can pin and restore them mid-process.
- **The lanes are differential twins.** The interpreter (`src/Interp/`), the C++ generator and
  the LLVM lane must agree: a behaviour change lands in all of them or the `test interp` /
  `test llvm` gates catch the drift. Scalar arithmetic has ONE written contract,
  `docs/formalism.md` §2.4; a change to it lands in every lane at once
  (`CodeGenExprSupport.renderContractBinOp` / `renderUnaryOpTyped` + `src/cpp/blade_runtime.hpp`,
  `src/Interp/Numerics.fs`, `src/EmitLlvm.fs` + `src/cpp/blade_llvm_shim.c`,
  `StaticEval.evalBinOp`).
- **Optimizer plans** follow one template: a gate in `optimizerGates`, an admission that fails
  closed and records the first failed condition (an `admission { }` block of `require` /
  `noProblem` steps and named checks, `OptimizeGates.fs`: conditions in order, one decline
  text each), a `blade plan` record either way, a corpus
  witness, and an `opt-diff` comparison. The shared analyses (`scheduleMayWriteIn`,
  `storedArrayProof`, `aliasWriteClosure`, `IRTotality`) are the only accepted proofs of
  "nothing writes", "stored" and "cannot fail"; do not write a local approximation. The private
  memo's proof that a map's inputs do not change is the borrow judgment's own published facts
  (`OptimizePlans.BorrowJudgmentFacts`) AND the storage gate (no memo at all while the program
  writes array storage and either some callable may return array storage it does not allocate
  or some `<operand> |> compute` is not proved to allocate its result -- the judgment publishes
  those sites, `BorrowJudgmentFacts.UnprovedDetached`; one proof of "allocates",
  `OptimizePrivateMemo.isProvedFreshOperandIn`): a plan whose legality rests on separate
  storage must not assume a call result or a computed `if` / block value is fresh.
- **Diagnostics** have stable `BLxxxx` codes (`src/Diagnostics.fs`); corpus tests pin them, so
  changing a code or message means updating pins in the same change.
- **C++ names** come from ONE per-program table, `CodeGenState.installCppNameTable`: binding
  renames are keyed by the RAW IR spelling, callables are renamed at IR level, and a user
  spelling the emitted TU reserves moves. The reserved set is GENERATED: rerun
  `bash -o igncr tools/cpp-reserved-names/generate.sh` after adding a runtime header or a
  preamble `#define`. A name the emitter mints for a body local goes through `localVarName` /
  `avoidUserSpelled`.
- **Line endings.** The git index is LF except `src/cpp/index_types.{cpp,h}` (and `legacy/`
  `.edgi` files); `.gitattributes` only marks binary fixtures, and `core.autocrlf=true` makes
  working trees CRLF. Editing tools can silently flip a file's *stored* endings — check with
  `git ls-files --eol <path>`, and don't flip a file wholesale in an unrelated change.
- **F# style in this code base**: `xs[i]` index notation (`.[` fails the build, FS3366; an
  indexed ARGUMENT is written `f (xs[i])`, never `f xs[i]`), `_.Member` for a
  one-member lambda, `[<TailCall>]` on a module-level function that is meant to loop,
  `[<return: Struct>]` on partial active patterns, no `%A` in anything a cache key or a
  message depends on, no new module-level mutable state.

## Docs map

`docs/formalism.md` is canonical for semantics (types, index types, loop objects,
combinators, symmetry, §2.4 arithmetic, §3.10 subscripts, §15 concrete syntax).
`docs/features.md` is the feature census with a per-row Status; trust formalism.md and the
corpus when they disagree. Every `blade` code block in the docs is checked by `blade test docs`.
`docs/proofs.md` maps which guarantees are machine-checked in `proofs/` versus
implemented-and-corpus-pinned. `docs/reference/knobs.md` and `knob-notes.md` cover the
environment knobs. Tutorials: `docs/quickstart-1.md`, `docs/quickstart-2.md`.
The richest idiom sources are `examples/01_weather_stations.blade`,
`examples/03_signal_conditioning.blade`, and `examples/lsdft.blade`.
