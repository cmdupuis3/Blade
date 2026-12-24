# 3. A lambda is typed differently from a function, and differently at top level and in a block

**Status:** BUILT 2026-12-19 ("A lambda bound to a name is the function it abbreviates"), to the
contract below. Top level: `TypeCheck.generalizeArrowLetLambdas` turns every eligible named lambda
into its `function` declaration (value uses, defaults, `where` clauses and captured `let mut`s no
longer exclude it; a binding whose kernel uses were all spliced and that has no use left stays a
lambda). Blocks: `inferBlock` marks every eligible named lambda a nested function (BindConst) with
no monomorphic-first check and no retries; a nested function in a kernel slot now takes an instance
as a top-level function does (`isNestedGenericFunction`). Two exclusions remain, implementation gaps
rather than rules (see "Narrowed during the build"): a named lambda held as a value where a generic
declaration is not instantiated (`TypeCheckSupport.namedLambdaHeldAsValue`: an argument, a tuple
member, a non-map kernel slot), and a lambda whose body applies an unannotated parameter (an arrow)
used anywhere but in a direct call; both keep the one-value reading, because the `function`
spelling of each is an internal failure on master (a nested function's array instance of an arrow
parameter is not built either: its result falls to Float64). G454 is real (it
reproduces in one file) but the new rule does not depend on it: a lambda and a function behave the
same there. The structural rows of the performance gate were run; see "Performance gate, results".

**Ruling (owner, 2026-12-19):** "Lambdas should behave like functions do, aside from the anonymity.
Potentially there were some recent decisions based on performance, so you should check that this
behavior change doesn't break anything significantly in that regard." Option 2 below is the plan,
behind the gate in "Performance gate".

## Contract (phase 1, written 2026-12-19 before the build)

**The rule.** A lambda bound to a name by a plain `let NAME = lambda(params) -> body` is the
declaration `function NAME(params) = body` in the same place: same parameters, annotations,
defaults and `where` clause, typed, generalized and instantiated as that declaration is, at top
level, in a block and through an alias. Each use takes its own instance: a direct call, an alias's
call, a kernel slot, an argument. An operator section bound to a name (`let op = (+)`) is the lambda
it abbreviates, so the same holds for it.

**What keeps a binding one value** (the value restriction, the same for a lambda and for any other
value of function type): `let mut NAME = ...`; a type ascription on the binding (`let f: (Float64)
-> Float64 = ...`, which fixes the type as annotated parameters would); any assignment `NAME = ...`
(a reassigned binding holds several values of one type); a lambda that is not the whole value of
its `let` (a block's value, a tuple member, an argument, a returned closure: container and
higher-order cases stay monomorphic, note option 2). A lambda whose parameters are all annotated
has one type in either reading. A `let` does not see its own name, so a self-referencing lambda is
another program than the recursive `function` and is not converted. An unbound lambda in a kernel
slot is checked against its slot, as before.

**Narrowed during the build (2026-12-19):** two more uses keep a named lambda one value, because a
generic declaration is not instantiated there today and the `function` spelling is an internal
failure on master (BL6001 / BL9001 / BL9002, measured): the name held as a value other than as an
alias or a map's kernel (an argument, a tuple or array member, a block's value, a fold / reynolds /
mask / sort / `object_for` slot; a top-level kernel use is spliced, so it is its own instance
anyway), and a lambda whose body uses an unannotated parameter where a declaration is typed
differently -- it applies it (an arrow: no array instance for a declaration named as a value), reads
a field or tuple component of it (BL3024 for a `function`: structs/060, 064, tuples/090 would turn
into refusals), or hands it to a binary math intrinsic (`log_base(v, 2.0)` fixes a declaration's
`v` at Float64: numeric-widths/094 would refuse a Float32) -- used anywhere but in a direct call (at
top level; in a block such a lambda keeps the one-value reading whatever its uses). In a block two
more keep it: a `where` clause (the nested function's kernel instance drops the `comm` metadata:
basic/012's packed triangle came back square) and a name another let-bound lambda of the block
calls in its body (that lambda's lifted body calls the nested function out of scope, BL9002:
basic/597); at top level a `where`-clause lambda used as a value other than a spliced kernel keeps
it too. These are gap rows, not rulings: when the declaration path handles them, the exclusion goes. The field-read row is
also a question for the owner: should a `function` reading a field of an unannotated parameter be
judged per instance (as the named lambda now is by its call) rather than refused?

Lambdas take no `mut` parameters; a function's `mut` parameter is unchanged. A captured `let mut` is shared with the scope (formalism 5.2) exactly as a
`function` reads the binding, so it changes nothing here.

| Spelling | Position | Use | Before | After |
|---|---|---|---|---|
| `function f(v) = v` | top level | `f(1.5)`, `f(2)` | accepted, two instances | same |
| `let f = lambda(v) -> v` | top level | `f(1.5)`, `f(2)` | accepted (arrow-let declaration) | same |
| `let f = lambda(v) -> v` | top level | alias `let s = f; s(1.5); s(2)` | BL3020 at `s(2)` | accepted; `s` is `(T) -> T` |
| `let f = lambda(v) -> v` | top level | `let t = (f, 1); f(2.5); f(2)` | BL3020 | BL3020: held in a tuple, one value (built: a generic `function` in a tuple is BL6001 on master) |
| `let g = lambda(v) -> v * 2.0` | top level | `ap(g, xs)` into a declared slot | as the slot decides | unchanged: passed as an argument, one value (the generic `function` spelling is BL9001 / BL6001 on master) |
| `let k = lambda(v) -> v > 0.1` | block | `mask(x, k)`, `sort(x, k)`, `reynolds(k)`, `object_for(k)`, a fold kernel | one value | unchanged, one value (a nested generic function there is not emitted in scope on master) |
| `let u = lambda(c) -> c(0) + 1.0` | top level / block | used anywhere but a direct call | one value | unchanged, one value: an arrow parameter's array instance is not built for a declaration named as a value (BL9001 on master) |
| `let f = lambda(v) -> v * v` | top level | kernel slot, then `f(3)` | accepted | accepted (the kernel use is spliced, typed at its use) |
| `let f = lambda(v) -> v * v` | top level | kernel slot, then `f(3)`, `f(2.5)` | BL3020 | accepted |
| `let f = lambda(v) -> v * v` | block | kernel slot, then `f(3)` | BL3020 | accepted |
| `let f = lambda(x) -> x` | block | `f(1)`, `f(2.0)` | accepted (D5 retry) | accepted (one reading) |
| `let f = lambda(x) -> x` | block | alias `let g = f`, `f(1)`, `f(2.0)` | BL3001 (functions/793) | accepted |
| `let f = lambda(c) -> c(0) + 1.0` | block | `f([5.0])`, `f(2.0)` | BL3001 | BL3001 (no reading admits a scalar) |
| `let f = lambda(v) -> v / 3.0` | block | `let a = f(1.0)`, `let b: Float64 = f(2.0)` | `a` Float64 (one value) | `a` Float32, `b` Float64 (as the `function`) |
| `let mut f = lambda(v) -> v` | any | `f(1.5)`, `f(2)` | BL3020 | BL3020 (a variable) |
| `let f = lambda(v) -> v`, then `f = lambda(v) -> v * 2.0` | any | `f(2.5)` | one type | one type (a reassigned binding) |
| `let f: (Float64) -> Float64 = lambda(v) -> v` | any | `f(f32)` | BL3020 | BL3020 (ascribed) |
| `let h = { lambda(v) -> v + 1.0 }` | top level | `h(a32)` | BL3020 (functions/1079) | BL3020 (a block's value is one value) |
| `let h = lambda(v: Float64) -> v; let s = h` | top level | `s(f32)` | BL3020 (functions/1071) | BL3020 (the declared parameter) |
| `let f = lambda(a, b = 2.0) -> a * b` | top level | `f(1.5)` | accepted | accepted (a declaration's default) |
| `let f = lambda(a, b) where comm(a, b) -> a * b` | top level | kernel, `f(2, 3)` | accepted | accepted (the declaration's `where`) |
| module `M`: `let f = lambda(v) -> v` | importer | `M.f(1.5)`, `M.f(2)` | as the module's lambda | as the module's exported `function` |

All three lanes run every accepted witness to the same values; the LLVM lane may decline a program
and fall back to C++ (it refuses indirect calls).

## The finding

On 2026-12-09 the owner stated a principle: "Lambdas and functions should behave identically aside
from naming." It was decided for how a callable body reads a deferred map. Typing does not follow it.

**Through an alias, a function stays generic and a lambda does not.**

```blade sketch
let h = lambda(v) -> v
let s1 = h
let r1 = s1(1.5)
let r2 = s1(2)         // BL3020: h was fixed at its binding

function hf(v) = v
let s2 = hf
let q1 = s2(1.5)
let q2 = s2(2)         // accepted: s2 is (T) -> T
```

**The same three lines are accepted at top level and refused in a block.**

```blade sketch
let h = lambda(v) -> v * v
let ys = method_for([1.0, 2.0]) <@> h |> compute
let a = h(3)                       // accepted

function outer3(xs: Float64^1) -> Float64 = {
    let sq = lambda(v) -> v * v
    let ys = method_for(xs) <@> sq |> compute
    let n = sq(3)                  // BL3020: an integer literal where a Float64 is expected
    reduce(ys, (+)) + Float64(n)
}
```

Both checked on the build of 2026-12-19. Formalism 4.3 describes four regimes: a `function` is
generic; a top-level lambda that is only applied "is that declaration"; a block lambda is monomorphic
"whenever the block checks that way" and otherwise generic in the types it is used at; a lambda held
as a value is fixed by its first direct call. The deep review 2 page has no row for the question; two
open rows sit beside it (G454: a generic function called by another generic function is tied to the
first width it is used at; G302: splitting a program into modules changes whether it type-checks).

## What the research found

Read from the source by Codex, not run.

- Named functions mark unannotated parameters polymorphic (`TypeCheckInferDecl.checkFunctionDeclWith`).
- Eligible top-level lambdas are turned into declarations (`TypeCheck.generalizeArrowLetLambdas`), and
  a top-level lambda in a kernel slot is spliced fresh at each use
  (`instantiateLetLambdaKernels`). Block lambdas take neither path, which is the second witness.
- Blocks are checked monomorphically first and retried with eligible lambdas generalized only on
  failure (`TypeCheckInfer.generalizableBlockLambdas`, `inferBlock`).
- An alias of a declaration keeps generic dispatch; an alias of a lambda does not get the direct-call
  decision (`TypeCheckSupport.instantiateGenericValueUse`, `judgeOpenParams`), which is the first witness.
- G454 is a separate leak: `instantiatedReturn` lets a declaration's own variables into a call's
  instance. (Fixed 2026-12-24; its row in `bench/notes/gap-register.md` says how.)

## Options

1. **Keep the regimes.** Document them better and improve the BL3020 text. G302 and G454 still need
   their own fixes.
2. **One rule for callable bindings.** A callable bound by `function` or by a `let` that is never
   reassigned is generalized over the type variables it owns (those not free in what it captures). The
   scheme survives an alias and a module export, and each call or typed slot takes a fresh instance.
   Annotations, `mut` and captured mutable state restrict a lambda exactly as they restrict a function.
   Both witnesses are then accepted, with no conversion anywhere.
3. **Polymorphic values everywhere.** Schemes also survive tuples, arrays and returned closures. That
   needs quantified value types and a much wider specialization step; the witnesses do not ask for it.

## Recommendation

Option 2, if the owner extends the principle to typing. Codex and I agree on the rule; I would stage
it so that the two witnessed asymmetries close first (alias of a lambda, block against top level)
and container and higher-order cases stay monomorphic as they are.

It is a real decision, not a repair: it supersedes D5 (block lambdas are generic only in the types
they are used at), the wave-10 ruling that a lambda held as a value is fixed by its first direct call
(G275), and the ruling that an operator section bound to a name is the lambda it abbreviates.

**Question for the owner:** should "identical aside from naming" also govern typing, so that a
never-reassigned lambda binding is generalized exactly as a `function` is, replacing the
monomorphic-first and first-use rules?

## Phases

1. **Contract.** A table of accept / refuse / resulting type across spelling (function, lambda,
   section), position (top level, block, module export) and use (direct call, alias, kernel slot),
   agreed before any code. It states what reassignment, `mut` parameters and captured `let mut` do.
2. **Checker.** One scheme-and-instance path replaces the promotion, the retry and the first-use rule
   at the sites named above. G454's leak in `instantiatedReturn` is fixed here, since the new rule
   depends on instance-owned results.
3. **Monomorphization and lanes.** `IRMono` specializes lifted closures and value references and keeps
   their captures (`hmValueRefRewrite`, `eliminateGenericAliases`, `specializeHMFunction`). C++
   `genFuncDefAsLambdaCore` and the interpreter's `makeClosure` are audited; the LLVM lane refuses
   indirect calls today and keeps refusing them.
4. **Corpus and text.** The refusal tests that pin today's regimes flip (`functions/790`-`796`,
   `1070`-`1079` and neighbours); formalism 4.3 and 5.1 shrink to one rule.

## Performance gate

The owner asked that the change not undo recent performance decisions. Looked up on 2026-12-19; none of
these was measured against the change, because nothing is built.

| Decision near lambdas that was made for speed | What the change could do to it | Gate |
|---|---|---|
| D5's retry cap (2026-11-14): one driver per block nest, three checks at most, because nested retries were 3^depth | The retry goes away, but more bindings are generalized and instantiated per call | `blade check` over the corpus within 3 % of master |
| The private memo (2026-12-09): a deferred map read inside a callable body is evaluated once; without it a kernel case measured about 55 times slower | One lambda becomes several specialized bodies; each instance's reads must still count as private uses of the same map | The number of applied `private-memo` records over the corpus does not fall; `private-memo` block green |
| A top-level lambda in a kernel slot is spliced into the nest at each use | A lambda turned into a generalized declaration could be called instead of spliced | Emitted C++ byte-identical for every corpus program whose types do not change |
| Shadow frames are kept out of hot loops (the BLADE_FRAME round) | A specialized instance emitted as a function could bring a frame into a kernel | The same byte-identity check; bench kernels A/B, interleaved medians, no kernel slower beyond noise |
| The LLVM lane refuses indirect calls | An alias of a generic lambda must resolve statically or the program falls back to C++ | The count of programs the LLVM lane takes does not fall |

A row that fails is reported to the owner with its numbers before the change lands.

## Performance gate, results (structural rows, 2026-12-20)

Baseline `C:\bt_dfp\w` (fe93a923) against `claude/df-callables`, over the 737 corpus and example
programs the change can reach (a named lambda, a bound operator section, or an indented `function`;
the rest take none of the changed paths). Per program and per build: `blade emit` (SHA-1 of the C++),
`blade plan` (lines `[private-memo v1] ...: applied`), `BLADE_LLVM=1 blade emit` (LLVM IR or the C++
fallback on stdout).

| Row | Result |
|---|---|
| Emitted C++ byte-identical | 524 programs emit under both builds; 485 identical, 39 differ. Every difference is the named lambda emitted as its declaration: a specialization `name_HM_<id>_<type>` called directly, where the baseline lifted a `__lambda_N` and called it through a function-pointer alias (`auto __v2 = __lambda_5; __v2(2.0f)`). Kernel uses stay inline: a top-level kernel use is still spliced, and all 57 bench kernels (fusedchain's four named stages included) emit byte-identical C++. 26 programs change acceptance (the migrated flips and new witnesses). |
| Applied `private-memo` records | 78 under both builds over the programs both accept; no program gains or loses one. `blade test private-memo` 122/122, `private-memo-plan` 63/63. |
| LLVM lane takes | 365 under both builds over the 524 programs both accept, none lost; 386 counting the programs the change newly accepts. |
| `blade check` time (3 %) | not run here (four lanes building); `C:\bt_dfp\s\gate_timing.py <baseline exe> <candidate exe>` runs it interleaved on a quiet machine. |
| Bench kernels A/B | not run here; the bench kernels with named lambdas in kernel positions are `bench/kernels/fusedchain/fusedchain.blade` (`affine`, `squash`, `bend`, `square` under `object_for(...) >>@`); their C++ is byte-identical, so the A/B is expected to be flat. |

## Risks

- Specialization growth: one body per type a lambda is used at, where today there is one body.
- Capture timing and shared mutable state under generalization need their own witnesses.
- Compile time: the retry disappears, but more bindings are generalized. `blade check` time is gated.
- Not verified: how many corpus refusals flip, and the cost in `IRMono`. No witness was rerun by Codex.
