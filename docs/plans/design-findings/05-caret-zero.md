# 5. `T^0` is the same variable as `T` and accepts an array

**Status:** BUILT 2026-12-19 ("An explicit T^0 declares a scalar; a bare T keeps any rank"). A
written `T^0` (and `T<u>^0`) is a SIGNATURE fact, not a substitution pin: the parameters and the
return it types (bare `T` of the same signature included) are recorded per callable
(`SharedTables.FuncDeclaredScalars`), an array argument there is BL3001 "the parameter expects a
scalar (T^0)" and is never lifted around, and a body returning an array under `-> T^0` is BL3001. A
substitution pin was tried first and refused correct programs: a generic body's arithmetic merges a
scalar variable with a `T^1` one (`sqrt(lmean(v * v)) * v`, functions/198), so the pin reached the
array parameter. The contract in one sentence: a caret counts dimensions, so `U^0` is "U declared a
scalar", and a bare `U` instantiated at an array type still takes the array whole (D1). Witnesses
arity/511-515; migrated arity/034-042, 050, functions/405, 521, 523, numeric-defaults/055, 065,
zero-combinators/009, docs/quickstart-1.md.

Follow-up 2026-12-20 ("A written T^0 is a scalar wherever it is written"): the Codex once-over found
two holes, both closed. A nested `function` (and a lambda) recorded a written `-> T^0` without
enforcing it; the return check now runs in `inferLambdaFullHinted` too. And a `^0` written inside a
type (a tuple component, a pack element, a function type's parameter or result) was ignored; the
signature now keeps its annotations and every call (`declaredScalarArgClash`) and return
(`declaredScalarReturnClash`) walks them against the argument / body type. Witnesses arity/516
(accepted twins) and 517-523 (refusals).

**Ruling (owner, 2026-12-19):** "2 is reasonable. For the question, the point is more that you can
have an arbitrary type `U` which could be `T^n` and `U^0` would still be semantically meaningful as
'scalar of type `T^n`'. So, it's more like `T^n^0`. But yes, 2 feels closer to the Hindley Milner types
of F#/OCaml, so that works." Option 2 below is the plan.

The remark explains where today's behaviour comes from: a caret counts the dimensions added over its
element, and an element variable may itself stand for an array type, so `U^0` reads "no dimensions
over a `U`". Option 2 gives that reading up for explicit `^0`. The contract phase must say so in one
sentence, and say what bare `U` instantiated at an array type still means (it keeps taking the array
whole, by D1).

## The finding

```blade sketch
function idg(a: T^0) -> T^0 = a
let v = idg([1.0, 2.0])          // accepted; v is an array

function idf(a: Float64^0) -> Float64^0 = a
let w = idf([1.0, 2.0])          // BL3001: rank mismatch
```

Checked on the build of 2026-12-19. `Float64^0` is a scalar and `T^1` is exactly rank 1, but `T^0`
takes any rank (formalism 5.1, "Rank at a direct call"). A reader takes `-> T^0` for "returns a
scalar"; `CLAUDE.md` writes `function mean(row: T^1) -> T^0` and means exactly that.

No program gets a wrong value from this: the accepted call computes the natural elementwise result.
The cost is a signature that says less than it appears to.

## What changed, and what is deliberate

Nothing on master changed it, and the deep review 2 page has no row for it. Part of it is a ruling:
the test `functions/521` records D1, "the body decides the output rank", and states in its header
that "a declared `T^0` is the same variable as `T`, which an array instantiates whole". The ruling is
about bare `T`; that `^0` is a synonym is how it was implemented and written down.

## What the research found

Read from the source by Codex, not run.

- `ParserTypes.fs` keeps an explicit zero as `TyVar(name, Some 0)`. `TypeLower.lowerTypeExpr` gives an
  absent rank the same zero, and `Unify.Subst.LookupOrCreateTypeVar` keys both as `name^0`. Rank
  constraints are recorded only above zero.
- **Declarations that write `^0` on a variable:** 265 in 223 corpus files, 2 more on corpus lambdas,
  29 in 12 documentation files, none in `examples/` or `stdlib/`.
- **Declarations that actually receive an array there:** 13 in the corpus (`arity/034`-`041`,
  `functions/521` `gt0`, `numeric-defaults/055`, two in `numeric-defaults/065`, `zero-combinators/009`
  `addz`) and one in `docs/quickstart-1.md` (`add(A, B)`). Four more already pin a refusal of an array
  call (`arity/042`, `functions/405`, `522`, `523`).
- **Declarations with an explicit `-> T^0` that return an array:** 9 in the corpus.

So about 250 of the 265 declarations use `T^0` as "a scalar" and are never given anything else.

## Options

1. **Keep the synonym.** Correct the wording that calls `T^0` a scalar, and add a paired test that
   shows the generic and the concrete caret side by side.
2. **`T^0` means rank 0; bare `T` stays any rank.** An array passed at `T^0`, or returned under
   `-> T^0`, is a rank mismatch (BL3001), and the 13 declarations that want any rank drop the `^0`.
   D1 is untouched: it is about what `T` takes.
3. **A new spelling for "scalar generic".** No breakage, and `^0` stays surprising.

## Recommendation

Option 2. Codex recommends it and I agree: it makes the three carets read the same way, and the
migration is mechanical and small (13 declarations, 9 return types, one tutorial line). It is still a
change to a written rule, so it is the owner's call, and option 1 is a reasonable answer if the
synonym is wanted.

**Question for the owner:** should an explicit `^0` on a type variable require rank 0, on parameters
and on returns, while bare `T` keeps taking any rank?

## Phases

1. **Contract.** Accept / refuse examples for: a scalar and an array at `T^0`; a variable shared
   between a bare `T` parameter and a `T^0` parameter; `Poly<T^0>` packs; a `T^0` return under an
   elementwise body.
2. **Checker.** `lowerTypeExpr` keeps the explicit zero apart from the absent rank;
   `Subst.PinScalar` (which exists) pins it; `judgeCallInstance` / `argPairClash` and the return check
   enforce it. `tryArityLiftCall` must not lift around it.
3. **Migrate.** The 13 declarations and 9 returns move to bare `T`; four refusal tests keep their pins.
4. **Text.** Formalism 2.4, 4.1 and 5.1, `CLAUDE.md`, `docs/quickstart-1.md`, the header of
   `functions/521`.

No lane changes: the rule lives in the shared checker.

## Risks

- Pinning every zero-ranked lookup would also constrain bare `T`. The two must stay distinct in the
  substitution, which is the delicate part of phase 2.
- The counts are static (source text and pins), not a reachability analysis.
- Not verified: anything beyond the two probes above.
