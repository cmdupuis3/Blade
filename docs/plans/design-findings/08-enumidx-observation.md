# 8. A generic function that looks at `EnumIdx` values hands back plain integers

**Status:** BUILT 2026-12-19 (claude/df-index, commit "A generic callee observing an array of
EnumIdx values is checked at it; a negative written value is its member"): a call handing an
observing generic parameter an array of EnumIdx values is the call of the callee's array instance
at it (a callee with no instance, and a grouped argument, keep the old conversion); a negated
literal that is a written value of the enum is that member; formalism 3.10 says "written value"
and "hidden ordinal".

**The owner's reading (2026-12-19):** "`let ys = pick(xs)` This line is strange to me. the `reduce`
forced `v` to have array type `T^1` so both returns of `v` should return the whole array with the enum
type intact, right?"

Right, and the compiler agrees as soon as the parameter is annotated. Checked on the build of
2026-12-19:

```blade sketch
function pick(v) = if reduce(v, (+)) > 5 then v else v
function pick_t(v: Array<R like Idx<4>>) = if reduce(v, (+)) > 5 then v else v
let ys = pick(xs)        // Array<Int64 like Idx<_>>
let yt = pick_t(xs)      // Array<Nat<R> like Idx<4>>: the enum type intact
```

The checker even prints `pick` as `(v: Array<T like Idx<_>>) -> Array<T like Idx<_>>`, which at
`T = R` promises an `R` array. The two functions have the same body and differ only in the
annotation, so this is an inconsistency, not a consequence of R3. R3 says an observation produces the
key; it does not say the value stops being an `R`.

**Confirmed (owner, 2026-12-19):** "Correct.", to the plan below.

**Why it happens.** A generic body is typed once, before any call says `T` is an `EnumIdx`, so the
checker has nowhere to insert "produce the key here" at the `reduce`. It converts the whole argument
to keys at the call instead (`observeEnumKeyArrayArgs`), and the callee is specialized at Int64.

**The plan this implies** (it is option 3 below, which I had ranked last on cost): a generic callee
called with an `EnumIdx` argument is checked as the declaration with the parameter typed as that
argument, the way an ARRAY INSTANCE of a declaration is checked today (formalism 4.3). Each
observation then produces its key where it stands (`reduce(v, (+))` adds keys, as it does in
`pick_t`), a value that only travels stays an `R`, and a body that computes on the values returns
what it computes (`twice(v) = v + v` is still Int64). The call-boundary conversion goes away, and with
it the grouping-order change below.

## The finding

The owner's ruling R3 (2026-11-15) stands: every observation of an `EnumIdx` value produces its key.
Its consequence for a generic callee is what a user may not expect:

```blade sketch
type R = EnumIdx<[100, 200, 300]>
let xs: Array<R like Idx<4>> = [300, 100, 300, 200]
function ident(v) = v
function pick(v) = if reduce(v, (+)) > 5 then v else v      // looks at v, returns v
let a = ident(xs)                // Array<Nat<R> ...>
let ys = pick(xs)                // Array<Int64 ...>: the same numbers, no longer of type R
let cx = group_by(xs, group_keys(xs))
let cy = group_by(ys, group_keys(ys))
// Int64(cx(0, 0)) is 100: xs groups in R's declared order
// cy(0, 0) is 300:        ys groups in first-occurrence order
```

Checked and run on the build of 2026-12-19 (interpreter lane). Formalism 3.10 documents both the
type and the grouping order. Nothing is wrong by the rule; the surprise is that a function which only
returns its argument changes what a later `group_keys` does, because its body also read the values.

Two other parts of the first review's finding are closed or deliberate:

- Index arithmetic on an annotated against an unannotated index value: decided 2026-12-15
  (decision 11 of deep review 2, G289). Both give a range-checked position.
- `-1` admitted in a `Nat<I>` value as `group_by`'s excluded key: documented, guarded, and pinned by
  seven corpus tests. Replacing it needs optional keys in grouping, storage and every lane; nothing
  observed justifies that.

## What the research found

Read from the source by Codex, not run.

- `TypeCheckSupport.prepareCallArgs` calls `observeEnumKeyArrayArgs`: when a generic callee's
  obligations include an observation, the whole argument is converted to keys before the callee is
  specialized (`TypeCheckInfer.enumKeyArgTyped` builds `Int64(argument)`, evaluated once). The callee's
  instance is an Int64 one, so whatever it returns is Int64.
- 13 corpus tests cover the conversion (`index-types/506`, `638`-`642`, `646`, `647`, `649`-`651`,
  `666`, `667`); two of them, `646` and `647`, pin the returned type.

## Options

1. **Nothing.** The rule is written down and the type shows it.
2. **An advisory.** When the implicit key conversion reaches a callee's RESULT type, the call draws a
   warning that names the explicit spelling (`pick(Int64(xs))`) and says the result is no longer of
   type `R`. Values do not change. It needs the conversion's provenance carried through result
   inference, and WARN pins on `646` and `647`.
3. **Keep `R` on a path that returns the argument unchanged.** `pick` returns `R`. That needs the
   callee specialized at `R` with keys produced only where it observes, in every lane. Retagging an
   Int64 result as `R` afterwards is unsound.

## Recommendation

Option 2 if the owner wants the surprise flagged, option 1 otherwise; not option 3. Codex recommends
the advisory. I rank this low: the program is accepted, the type is visible in `blade check`, and an
annotation on the result (`let ys: Array<R like ...> = pick(xs)`) already fails with BL3001.

**Question for the owner:** should a call whose result silently stops being an `EnumIdx` value draw
an advisory, or is the written rule enough?

## A defect found while probing

An `EnumIdx` with a negative key accepts a negated literal in an array literal and then fails at
run time:

```blade sketch
type R = EnumIdx<[-1, 0, 1]>
let xs: Array<R like Idx<3>> = [-1, 1, 0]
let k0 = Int64(xs(0))            // BL8006 at run time; `blade check` is OK
```

`group_keys(xs)` fails the same way ("a group_keys key outside its EnumIdx").

**The owner (2026-12-19):** "This is a bug. It probably stems from the distinction between keys and
values. The keys are hidden and enumerated unsigned, while the values are what are written. In the
case of `-1` it's possible Claude confused the key versus value rules."

That is what the probes show. (A note on words: the formalism calls the WRITTEN member a "key" and
the hidden ordinal a "position"; the owner's "value" and "key" are those two, in that order. Below:
written value, hidden ordinal.)

**The owner's model (2026-12-19):** "The key for the enum is the hidden ordinal, while the key for an
array is the value of the enum. Think of it as two databases with a key:value->key:value
relationship." Two tables chained: the enum maps hidden ordinal -> written value; an array over the
enum maps written value -> cell. "Key" is always relative to a table, which is why the formalism's
bare word misleads. Its 3.10 text should be rewritten in these terms when this note is built.

| Program | Result |
|---|---|
| `EnumIdx<[-2, 0, 1]>`, cells `[-2, 1, 0]`, read back | `-2, 1, 0`: a negative written value is translated |
| `EnumIdx<[-1, 0, 1]>`, subscript `w(-1)` | `10.0`: `-1` as a subscript is looked up as a written value |
| `EnumIdx<[-1, 0, 1]>`, `let k: Nat<R> = -1`, or `-1` in an array literal | BL8006 at the first read: stored raw |

So only the literal `-1` in VALUE position is wrong. Formalism 3.10 exempts exactly that literal from
the range check on index-typed values, because `-1` is `group_by`'s "excluded" marker, a hidden
ordinal. For an `EnumIdx` whose written values include `-1`, that exemption fires first and the
literal is never translated. The fix is to let the type's written values win: in an `EnumIdx` type
`-1` is a member when the type lists it and a compile-time error when it does not, and the "excluded"
marker is not writable as an `EnumIdx` literal at all. It wants a ledger row; it is independent of
the plan above.

## Phases (option 2)

1. Decide the trigger exactly: `ident` silent, `twice` (returns a computed value) silent, `pick`
   (returns its argument after observing it) advised.
2. Carry "this argument was converted to keys" from `observeEnumKeyArrayArgs` to the call's result
   type; register the advisory code; add the explicit-conversion twin that stays silent.
3. Formalism 3.10: one sentence at the generic-callee rule.

## Risks

- Warning noise through wrappers that forward to an observing callee.
- Not verified: the trace of the negative-key defect; the compiled lanes for the grouping-order probe.
