# 9. `reynolds(g)` packs its output only when `g` carries a `comm` clause

**Status:** BUILT 2026-12-19 ("A clause-free reynolds over a repeated array draws the BL4010
advice"). The explicit licence is unchanged. A clause-free `reynolds(g)` whose operands repeat an
array in adjacent positions draws BL4010 naming `where comm(...)` for each run of positions (a pin
suggestion, so `--strict-pins` refuses it); `reynolds(g, Antisymmetric)` draws `where anticomm(...)`
only when no `<$>` / `@>>` stage reads a map of that kernel (the BL4015 exception), decided after the
whole program is checked (`SharedTables.ReynoldsAntiAdvice`). Formalism 5.3 states the ruled rule and
its corpus pairs (reynolds/022 with 041, 023 with 042). Pins added: reynolds/032, 037,
failure-contract/514, numeric-defaults/113.

**Ruling (owner, 2026-12-19):** "Keep and advise." Option 2 below: `reynolds` keeps its explicit
packing licence, and a clause-free `reynolds` over a repeated array draws the advice a plain kernel
draws (BL4010), except where the pin would make the program invalid (the BL4015 stage cases). The open
question in formalism 5.3 is closed with it.

## The finding

```blade sketch
let P = method_for(A, A) <@> reynolds(lambda(a, b) -> a * a * b) |> compute
// Array<Float64 like Idx<3>, Idx<3>>: dense
let Q = method_for(A, A) <@> reynolds(lambda(a, b) where comm(a, b) -> a * a * b) |> compute
// Array<Float64 like SymIdx<2, 3>>: packed
```

Checked on the build of 2026-12-19. The first review objected that the clause asserts something
false about `g` (`a * a * b` is not commutative). Formalism 5.3 calls self-licensing "an open design
question".

## What changed since

The objection is answered. Since the owner's ruling of 2026-12-16 every symmetry claim gets one
verdict, and a clause on a `reynolds` kernel has the verdict LICENCE: it is printed as such by
`blade plan` and is never read as a law about `g` (decision 2 of deep review 2; master 44cec077).
The same holds for a plain kernel: a `comm` the compiler deduces from `a * b` packs nothing until it
is pinned (BL4010). So "the pin grants the storage" is one rule for both, and `reynolds` is not a
special case of it.

What is left is the sentence in 5.3 that still calls the matter open.

## What the research found

Read from the source by Codex, not run.

- `TypeCheckInferApply.buildApplySymmetry` forms the iteration groups from the DECLARED groups only;
  `reynolds` adds none. `kernelClaimCheck` records the clause as LICENCE.
- Programs that use `reynolds`: 105 in the corpus (58 only with a clause, 45 only without, 2 mixed;
  two of the 45 carry `anticomm`, which licenses too), 1 in `examples/`, 5 in the documentation.
- Self-licensing would change the output type of every clause-free use over a repeated array, and
  `reynolds/035` shows accepted dense programs (an even or affine stage over an antisymmetric
  Reynolds) that packing would then refuse with BL4015.
- 5.3 cites `reynolds/022`-`023` as pinning "both behaviors" (with and without the clause). Both files
  carry a clause (confirmed by grep), so the citation is wrong.

## Options

1. **Keep the explicit licence; close the question.** No compiler change.
2. **Keep it, and advise.** A clause-free `reynolds` over a repeated array draws the BL4010 advice a
   plain kernel draws. The advice must not be offered where the pin would make the program invalid
   (the BL4015 cases).
3. **Self-license.** Packed by default. The types and printed layouts of up to 47 corpus programs
   change, and some accepted programs become refusals.

## Recommendation

Option 1. Codex recommends it and I agree. Packing changes what a program prints, how its cells are
rounded (one evaluation per canonical cell) and which stages it accepts; the language asks for a
written pin before it does any of that for an ordinary kernel, and the same reason applies here.
Option 2 is a fair small addition if the owner wants the hint.

**Question for the owner:** confirm that `reynolds` keeps its explicit packing licence, so the open
question in 5.3 can be closed?

## Phases (option 1)

1. Formalism 5.3: replace "Whether `reynolds` should SELF-license ... is an open design question" with
   the rule and its reason (the pin grants storage, as BL4010 does for a deduced `comm`).
2. Replace the `reynolds/022`-`023` citation with a pair that really is with and without the clause,
   or add that pair.

## Risks

None for option 1 beyond the text. Not verified: the program counts (a static search), and no
program was run by Codex.
