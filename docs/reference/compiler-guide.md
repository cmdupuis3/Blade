# Working on the compiler

Rules for changing the F# sources. The short list is in [CLAUDE.md](../../CLAUDE.md); this page has the
reasons and the names. Testing is in [testing.md](../testing.md), settings in [knobs.md](knobs.md).

## Files and order

`Blade.fsproj` lists every file by hand, in dependency order, so a new file needs a `<Compile>` entry in
the right place. That order is not the order of the compiler's phases: read the group comments first.

The phases run: lexer and parser, type checking with deduction of symmetry, lowering, passes over the
intermediate representation (IR), code generation. Each big phase is a group of files: `Parser*`,
`TypeCheck*`, `Grad*` (derivatives), `IR*`, `Optimize*`, `CodeGen*`. Domain modules (`src/math`, `src/ml`,
`src/ppl`, ...) are compiled into the same program. `oracles/` holds five separate projects that compute
expected values for tests.

## Three back ends, one meaning

The interpreter (`src/Interp/`), the C++ generator and the LLVM back end must agree. A change of behaviour
goes into all of them in one change. Scalar arithmetic has one contract, [formalism.md](../formalism.md)
§2.4, and it is implemented in:

- C++: `CodeGenExprSupport.renderContractBinOp`, `renderUnaryOpTyped`, `src/cpp/blade_runtime.hpp`
- the interpreter: `src/Interp/Numerics.fs`
- LLVM: `src/EmitLlvm.fs`, `src/cpp/blade_llvm_shim.c`
- compile time: `StaticEval.evalBinOp`

## Long recursive chains

`TypeCheckInfer.fs`, `CodeGenExpr.fs` and `CodeGenBinding.fs` each hold one `let rec ... and ...` chain.
Only what recurses belongs there. Keep its functions small: a large match arm becomes a function of its
own, and a pyramid of fallbacks becomes a list of named attempts (`dispatchAppOrIndex` is the model).
Code leaves a chain in one of three ways:

- It never calls back: a file before the chain (`TypeCheckInferUnits.fs`).
- It calls back: it takes the chain's entry points as its first argument, one record built once
  (`InferEntries` in `TypeCheckInferEntries.fs`; used by `TypeCheckInferRecArray.fs`).
- It only calls the chain: a file after it (`TypeCheckInferDecl.fs`).

Never use a mutable forward reference, or a closure built at every call. Chains of "stop at the first
error" in the type checker use the `typed { }` builder (`src/TypedBuilder.fs`).

## Walking the IR

`IR.fs` has names for the shapes that repeat (`CallOfNamed`, `IndexOfNamed`, `ReduceOfNamed`, `ProjOfNamed`,
`Tagged`, `IntTaggedIndex`, `NegIntLit`) and general walkers: `existsIRExpr`, `visitTopDown`,
`rewriteTopDown`. They rest on `(|ExprShape|)`, the one match that covers every case.

`ExprShape` does not visit types and the lengths inside them, bodies of callables, tables of the module, or
match patterns. An analysis that needs those must walk them itself. Missing one has been the optimizer's
most common bug.

For the lengths inside types (`0..extents(x)[0]` names `x` there and nowhere else) use the walkers of
`IRLift.fs`: `iterWithTypeChannel` and `existsWithTypeChannel` read them, `mapWithTypeChannel` rewrites. A
pass that renames variables or redirects calls rewrites with that one, never with `mapIRExpr` alone.

A walker written by hand must pass the cases it does not list to the general one, or carry a comment

```
// WALKER: <spine|whitelist|evaluator|rule|channel> -- <what the default answers, and why that is safe>
```

"It fails later" is not safe. The suite checks this, and `blade test ir-traversal --write` rewrites the
list, [ir-walkers.md](ir-walkers.md).

## Where state lives

There is no new module-level mutable state.

| State | Lives in |
|---|---|
| Tables of one type check | `env.Shared` (`SharedTables`, built in `emptyEnv`). `{ env with ... }` changes scoped fields only |
| The C++ generator's | `CodeGenState.CppEmission`, new for every program (`beginEmission`) |
| Settings a test harness makes | the `EmitModes` record |
| The LLVM back end's | `EmitLlvm.Ctx`, five records by lifetime |
| The optimizer's plans | `OptimizePlans.OptimizerPlans`, installed by `beginOptimization` at the start of lowering |

The plans belong to the current flow of execution. A harness that runs the interpreter or a generator in
another flow carries them over with `Runner.withLoweredPlans`. The interpreter ignores plans that are not
its program's and records that it did (`InterpResult.IgnoredPlanTable`); harnesses check that the record
is empty. A test that calls a planner directly calls `beginOptimization` first.

## Optimizer passes

Every pass follows one pattern:

1. a switch in `optimizerGates`, so that `test opt-diff` compares the pass on and off;
2. an admission that says no when unsure, written as an `admission { }` block (`OptimizeGates.fs`), and
   gives the first condition that failed;
3. a line in `blade plan` either way;
4. a corpus test that shows it firing.

Use the shared proofs: `scheduleMayWriteIn` and `aliasWriteClosure` for "nothing writes",
`storedArrayProof` for "stored", `IRTotality` for "cannot fail". Do not write a local approximation. A
declared literal extent does not prove how many cells an array has: `OptimizeStorage.builtToType` does. A
co-iteration can fail on its lengths (BL8011) whatever its kernel does: ask `OptimizeStorage.coIterationAgrees`. A
plan that needs separate storage must not assume that a call result, or a computed `if` or block value,
is new: `OptimizePrivateMemo.isProvedFreshOperandIn` is the proof of that, and
`OptimizePlans.BorrowJudgmentFacts` publishes what the borrow check found.

**Facts from callers need a closed world.** `OptimizeRanges.fs` drops a range check when every call in the
program passes a position in range: `function g(m: T^1, k: Int64) = m(k)` that is only called as `g(A, 1)`
reads without a check. This is sound only because the compiler sees every caller: Blade has no separate
compilation, no exported function and no foreign caller. A feature that adds one must drop the caller facts of
the functions it exposes.

- The mechanism is `foreignRefs`, the ids that another module of the program names. Such a function gets no facts
  from its callers. Without that set the pass proves nothing.
- A call in a function that nothing reaches does not count. It cannot run.
- A notebook or REPL lowers every cell again for each new cell, so a later call counts. It keeps finished values
  only. It must never keep a closure or a waiting map of an earlier cell.

One pass works on the finished text of both compiled lanes: `CodeGenSmallStorage.fs` moves small arrays
into the frame. Which scope frees a pool is known only when every ownership pass has run, and the free
lines are what they decided. An emitter that frees or hands on an array in a new way needs no change
there: a line the pass does not know keeps the array on the heap.

## Settings from the environment

Every variable is one entry of `src/Knobs.fs`.

- Nothing outside that file reads the environment, except `PATH` and `INCLUDE` in `Build.fs`. A knob has
  one parser.
- A switch is a function that reads at every call, never a stored value: tests change settings while the
  process runs.
- For a new one: add the entry, also to `all`; run `blade test knobs --write`; add a row to
  [knob-notes.md](knob-notes.md) if it has rules of its own. If it changes the generated code, add it to
  `suiteClearedKnobs`. If it switches an optimizer pass, add it to `Optimize.optimizerGates`, with any
  extra modes in `optimizerGateMirrors`.

## Failures

There are three kinds (`Diagnostics.Codes.kindOf`, `src/Failure.fs`):

| Kind | Raise with | Code |
|---|---|---|
| The user's program is wrong, or asks for something a back end lacks | a diagnostic; `Failure.unsupported` | its own; BL7001 |
| The compiler is wrong | `Failure.internalError`, `Failure.unreachable` | BL9001; BL9002 when g++ rejects generated code |
| A file or store cannot be read | `Failure.environment` | BL2011; BL2008 where a store is loaded |

- No bare `failwith`, `invalidOp` or `invalidArg` in `src/`. No `%A` in a message or a key; use
  `StableKey.text`. The suite scans for both.
- A handler for everything must let serious failures through:
  `with ex when not (Failure.mustSurface ex) -> ...`. A probe that should give up instead uses
  `StackGuard.abstainOnInternal` and says why that is right.
- An exception out of lowering is reported by `Lowering.funnelDiagnostic`. A failed build or run is a
  `Build.BuildFailure`: decide by its case, never by its text.
- A driver hands a refusal on as a `Diagnostics.DriverFailure`: the diagnostics with their text. A session
  (`blade repl`, `ide serve`) turns every exception of an evaluation into the diagnostic it carries, with the
  lane and the place; an internal failure is shown as BL9001, never taken for "no compiled lane".
- Codes are pinned by tests. Changing a code or message means changing the pins in the same change. A new
  code needs an entry in `protocol/data/diagnostics.json`.

## Deep recursion

F# tail calls are off (`TAILCALLS-OFF`), which makes checking about 30% faster. A function that calls
itself last is still a loop, but calls between functions use stack. So:

- A recursion over anything the user can make large calls `StackGuard.check "<phase>" <span>` first. It
  raises BL7006 instead of letting the process die.
- A handler around it lets that through (`StackGuard.isTooDeep`). Entry points are
  `StackGuard.compileUnit`s, which notice a trip that was swallowed.
- A loop that must not grow the stack is written as a loop, or as a function that calls itself.
- The compiler runs on a 256 MB stack (`Runtime.largeStackBytes`). `grep TAILCALLS-OFF` lists the places
  that grow with the input.

Endless recursion in the user's program is BL8017.

## Warnings and null

The build has no warnings, and any warning fails it. The optional warnings are listed in `Blade.fsproj`,
each one on, or off with its reason. No `#nowarn` and no `NoWarn`.

Null is checked. A value that can be null has `| null` in its type from the .NET call that returns it to
the one place that decides what null means. `src/Nullness.fs` has the common cases (`NullOrEmpty`,
`NonBlank`, `startProcess`, `fileName`, ...) and the only unchecked assertion, `boxed`.

## Who frees an array

The C++ generator frees an array at the end of the statements that made it, as soon as it can prove that no
name of it is left (`CodeGenLoopNest.computeScopeEscapes`, the owned moves, `CodeGenExpr.blockReleases`).
Three answers are possible for an array it cannot place:

- The function knows that nothing outlives a call but what it returns (`computeClosedFrames`). Then the array
  is handed to the call's `frame_pools` (`src/cpp/nested_array_types.hpp`) where it is made. It is freed when
  the call ends, unless the returned value names it. This covers views, second names, assignments in a branch,
  and closures that store or return an array of the body.
- A block written into one of main's loops, whose value is plain data, holds such arrays in the same way.
- Otherwise it stays allocated: a module variable, a returned closure or a caller's array may name it.

A function tells its caller whether it owns the result (`computeFreshReturnFacts`). To add a form that makes
an array, register the array (`registerPoolAlloc`); do not write a free by hand. The LLVM back end tracks
every array of a call and needs only the second fact.

## Citing a theorem

A source comment does not name a file or a result of the proof tower. It cites a link: `proof link <id>`, an
entry of `src/ProofLinks.fs`. An entry has the files and functions that cite it, one sentence on what the
theorems say there, and the theorems.

- To cite: add the entry, or add your file and function to an existing one, and write `proof link <id>` in the
  comment. Then run `blade test proof-links --write`, which rewrites `proofs/lean/compiler-links.tsv`.
- Cite only a result that says what the comment needs. The sentence says what the theorem says about its model,
  not that the F# was verified.
- `lean` names a result Lean has checked, `rocq` one that only Rocq has. The ledger in `proofs/lean/ledger/`
  decides, and `blade test proof-links` fails until the entry agrees with it.
- A decision that `blade plan` reports and that rests on a link prints `ProofLinks.evidence "<id>"` last.
- A function a theorem is about should have a row group in `tests/ProofBridgeTests.fs`. The group calls the
  function itself (make it `internal`, not `private`) and compares it with a definition of
  `proofs/lean/BladeProofs/`, never with a copy of the model in the test. When you change such a function, run
  `blade test proof-bridge`.

## Names in generated C++

All names come from one table per program, `CodeGenState.installCppNameTable`. A user's name that C++ or
the runtime reserves is changed. Types, sum-type constructors and struct fields are spelled only through
`typeCppName`, `ctorCppName` and `fieldCppName`. The reserved list is generated, one file per system
(MinGW, Linux), and both are read everywhere: after adding a runtime header or a
`#define`, run `bash -o igncr tools/cpp-reserved-names/generate.sh`. Names the generator invents for
locals go through `localVarName` or `avoidUserSpelled`.

## Style

- `xs[i]`, not `xs.[i]`; as an argument, `f (xs[i])`.
- `_.Member` for a lambda that reads one member.
- `[<TailCall>]` on a module-level function meant to loop; `[<return: Struct>]` on partial active patterns.
- Line endings: LF in git, except `src/cpp/index_types.{cpp,h}`. Working copies on Windows have CRLF. Check
  with `git ls-files --eol <path>`, and do not convert a whole file in another change.
