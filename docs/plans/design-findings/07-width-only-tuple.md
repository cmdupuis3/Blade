# 7. A width-only `Tuple<N>` parameter given arrays passes the checker and breaks the C++ lane

**Status:** BUILT 2026-12-19 on `claude/df-tuples` ("Nested let-patterns type every leaf as the
component it names"; "Tuples: patterns match depth, the wrong bracket is refused, Tuple<N> is a
partial type, the regroup is retired"). Nested pattern leaves keep their component types (T1); a
pattern matches the value's depth, with an infix join chain's legs the one flat reading (T2); `a[i]`
on an array is BL3035 and `t(k)` on a tuple or pack is BL3036 (T3); a declaration's `Tuple<N>`
parameter is checked per call at the argument's tuple type (T4); a `<@>` kernel's `Tuple<k>`
parameter takes one written tuple operand, never k plain ones (T5). The options and recommendation
further down predate the rulings and are kept as the record.

**Ruling (owner, 2026-12-19):** "There was some historical back and forth that may have muddled what
is supposed to happen. Note that `[]` indexes tuples and poly-packs, while `()` indexes arrays.
Indexing a tuple or array with the wrong brackets should be a compiler error. That should help
simplify things. Next, nested tuples should be *allowed*. However, you are correct that the types
should be `Tuple<Array<...>, Array<...>>` vs `Tuple<Tuple<...>, Tuple<...>>`."

## What the ruling asks for, against today's build

**1. The wrong bracket is a compile error.** It is not one today, in three different ways:

| Program | `blade check` | Running it |
|---|---|---|
| `let a = [1.0, 2.0]` then `a[1]` | OK | `2.0`: read as an array subscript, silently |
| `let t = (1.0, 2.0)` then `t(1)` | OK | BL9002, internal error in the C++ lane |
| `args(0)` on a `Poly<T^1>` pack | BL6001, an internal IR validation error | |

So this part is new work: one coded refusal at type checking for each, naming the right bracket.

**2. Nested tuples are allowed, with their component types written.** That already works. Checked and
run in the C++ lane:

```blade sketch
function pickn(r: Tuple<Tuple<Float64, Float64>, Tuple<Float64, Float64>>) -> Float64 = r[0][1]
function second(t: Tuple<Array<Float64 like I>, Array<Float64 like I>>) -> Array<Float64 like I> = t[1]
let nested = ((1.0, 2.0), (A, B))
let b1 = nested[1][1](0)         // 3.0: tuple, tuple, then an array subscript
```

What does not work is the width-only spelling given such a value, which is the finding below.

## Further rulings (owner, 2026-12-19)

**On width-only `Tuple<N>`:** "The thing to avoid is spelling out whole series of types. The idea of
`Tuple<N>` is that the tuple elements could have different types, and we don't want to enumerate them
in some contexts, although the actual type of the tuple would in fact have its full type spelled out.
In that sense, `Tuple<N>` is a partial type specification rather than a complete type."

So `Tuple<N>` stays and means "N components, each of whatever type the value has": N fresh component
types, decided per use as an unannotated parameter's type is. This REVERSES the recommendation further
down (a coded refusal): the array case must work, and so must the nested case that `check` refuses
today. It is "Option 2" of the options below.

**On patterns:** "Matching the top level is correct. However, it should also match depths on the left
side, e.g. `let (a,b), (c, d) = ((1,2),(3,4))`".

Against today's build:

| Pattern over `((1, 2), (3, 4))` | Today | After the ruling |
|---|---|---|
| `let p, q = ...` | two pairs | unchanged |
| `let a, b, c, d = ...` | the four leaves (flattened) | an error: the width is 2 |
| `let (a, b), (c, d) = ...` | accepted, but `a` is `1.0`, a Float64 | four Int32 leaves |

The last row is a defect found while probing: the checker types EVERY leaf of a nested pattern as
Float64, whatever the value holds. Integer leaves become floats (`a + d` is `5.0`), and over
`(("x", true), (3, 4))` the String and the Bool leaves are typed Float64 too. A one-level pattern,
`let (a, b) = (1, 2)`, is right (two Int32). So nested patterns parse but are not really checked yet.

**Ruling (owner, 2026-12-19):** "Yes, the nested structuring type problem is serious. We should make
sure all literals are typed as they usually are outside of tuples."

The defect is confined to the nested PATTERN. Literals inside tuple VALUES are already typed as they
are anywhere else, checked the same day: `(1, 2.5, (3, 4.5))` is `(Int32, Float32, (Int32, Float32))`,
an annotation adapts them (`let t1: Tuple<Float64, Int64> = (1.5, 2)`), a typed parameter does too,
and a one-level pattern keeps each leaf's type (`let q, s = (x, 2)` gives a Float64 and an Int32). So
the rule to build is: a leaf bound by a pattern, at any depth, has exactly the type of the component
it names. Of the things in this note it is the one that is plainly a bug rather than a design change.

**On the `<@>` seam:** "Keep the splice, retire the regroup."

So a tuple-typed name offered as the operand list is still the pack it names (`K <@> P`), and plain
operands are no longer gathered into a `Tuple<k>` parameter: `K2 <@> (A, B, C)` against
`lambda(x, p: Tuple<2>)` becomes an arity error, and the grouping is written, `K2 <@> (A, (B, C))`.
How many corpus programs rely on the regroup has not been counted.

## The questions as they were put

The first two points below are answered above. The third was put to the owner with these snippets,
all run on the build of 2026-12-19 (interpreter lane):

```blade sketch
let K = object_for(lambda(a, b) -> a + b)
let P = (A, B)
let r1 = K <@> (A, B) |> compute          // two operands
let r2 = K <@> P |> compute               // SPLICE: one tuple-typed name is unpacked; same result

let K2 = object_for(lambda(x, p: Tuple<2>) -> x + p[0] * p[1])
let r3 = K2 <@> (A, B, C) |> compute      // REGROUP: three plain operands; B and C are gathered into p
let r4 = K2 <@> (A, (B, C)) |> compute    // the grouping written out; same result as r3

function two(x: Float64, y: Float64) -> Float64 = x + y
let s = two(pair)                         // BL3001: a direct call does neither

let z1 = method_for(zip(B, C)) <@> lambda(a, b) -> a + b |> compute
let z2 = method_for(zip(B, C)) <@> lambda(p: Tuple<2>) -> p[0] + p[1] |> compute     // same result
```


- **Does width-only `Tuple<N>` stay?** If the written form is the rule for arrays and tuples, the
  width-only form would be kept for scalar components only (`wsum(t: Tuple<2>) = t[0] + t[1]` works
  today), and a composite component offered to it becomes a coded refusal naming the written type.
  The alternative is to retire it.
- **Does a pattern still flatten?** `let a, b, c, d = ((1, 2), (3, 4))` binds the four leaves today,
  and `let p, q = ...` the two pairs. If nesting is real structure, flattening by leaf count sits
  oddly beside it; matching the top-level width only would be the tighter rule.
- **Does a tuple still splice into an operand list?** At the `<@>` seam, one tuple of width k offered
  where k separate parameters are wanted is unpacked (`K <@> P` with `let P = (A, B)`; formalism 2.8,
  "splice"), and k plain operands regroup into one `Tuple<k>` parameter. A direct call never does
  either. This is the part of 2.8 most likely to be the "back and forth".

## The finding (as first written)

```blade sketch
let A: Array<Float64 like Idx<2>> = [1.0, 2.0]
let B: Array<Float64 like Idx<2>> = [3.0, 4.0]
function second(t: Tuple<2>) -> Array<Float64 like Idx<2>> = t[1]
let r = second((A, B))
```

| Step | Result on the build of 2026-12-19 |
|---|---|
| `blade check` | OK |
| Interpreter | `[3.0, 4.0]` |
| `blade run` (C++) | BL9002, internal compiler error: g++ rejects the generated code |
| `BLADE_LLVM=1` | the lane declines, falls back to C++, same BL9002 |

Formalism 2.8 already says what should happen: a tuple of arrays is something "the width-only form
cannot express at all", and the written form `Tuple<Array<...>, Array<...>>` is the supported one. So
this should be a coded refusal at the call, and it is an internal error instead.

## What this replaces from the first review

The first review said tuple destructuring was ambiguous. It is not: the name count decides
(`let a, b, c, d = ((1, 2), (3, 4))` binds four leaves, `let p, q = ...` binds two pairs, any other
count is an error). It also listed `::` binding an ordinal in a `let rec` pattern; with induction over
index domains (`docs/plans/plan-scheduled-recurrences.md`) binding the KEY of the step is the design.
Both are dropped. What is left is this seam.

## A stale sentence found on the way

Formalism 2.8 says a NESTED value through a width-only parameter "fails in codegen, not in `check`".
It no longer does: the full check refuses it.

```blade sketch
function pickn(r: Tuple<2>) -> Float64 = r[0][1]
let result = pickn(((x, x + 1.0), (x + 2.0, x + 3.0)))     // BL3001 at the call
```

## What the research found

Read from the source by Codex, not run, except the probes above (mine).

- The call path is `TypeCheckSupport.dispatchAppOrIndex`, `applyFunction`, `prepareCallArgs`,
  `judgeCall`, `judgeCallInstance`. `TypeLower.lowerTypeExpr` gives a width-only tuple fresh slots, and
  `unitClashOf` skips slots that are still unresolved.
- The nested case is refused at lowering by `Lowering.acJudgeCall` through
  `refuseArgumentConversions`. Its `acClash` compares tuples component by component but lets a numeric
  array meet a scalar slot, because lifting needs that elsewhere. Codex offers this as the likely
  reason the array case passes; it is not proved.
- 16 corpus files use a width-only `Tuple<N>` annotation. None passes a nested or an array component
  to one, so no test holds either behaviour.

## Options

1. **Refuse at the call.** An array or tuple component offered to a width-only slot is a coded error
   naming the written form (`t: Tuple<Array<Float64 like I>, Array<Float64 like I>>`). The program the
   interpreter runs today stops being accepted.
2. **Carry the component types per call.** `Tuple<2>` works for arrays. That needs per-call
   instantiation of the slots and specialization of the callee, where the formalism deliberately keeps
   tuple-ness written.
3. **Fix only the text.**

## Recommendation

Option 1. It is what 2.8 already promises, it is small, and it turns an internal error into a
refusal with its fix. Codex recommends the same, after reproducing the back-end failure, which the
table above now does.

## Phases

1. **Locate.** Confirm in `acClash` (or in `judgeCallInstance` / `argPairClash`) where an array meets
   an unresolved width-only slot, and refuse there without touching the array-beside-scalar lifting.
2. **Witnesses.** In `tuples/`: the array case and the nested case as rejections with their codes, the
   written-type twins as controls, a `let`-bound tuple argument, and two call sites in both orders (a
   slot bound by one call must not leak into the next).
3. **Text.** Correct the "fails in codegen, not in `check`" sentence in formalism 2.8. Codex reports
   the header comments of `tuples/002` and `tuples/012` as stale on the same seam; I did not read them.
4. **Validate.** The `tuples` and `diagnostics` blocks, `test interp tuples`.

## Risks

- A refusal placed too widely would break array-and-scalar lifting at ordinary calls. The control
  tests in phase 2 are there for that.
- Not verified: the root cause in `acClash`, and whether any program outside the repository relies on
  the interpreter accepting the array case.
