# 6. A named integer literal is Int32 and meets Int64 extents

**Status:** BUILT 2026-12-19 ("A named Int32 literal beside an Int64 names its binding"). Option 1:
no rule changed; the BL3020 at a variable bound by an unannotated `let NAME = <integer literal>`
that took the default Int32 now says which binding fixed the width and offers `let NAME: Int64 =
...` before the cast `Int64(NAME)` (`SharedTables.IntDefaultLets`, read by
`TypeCheckSupport.numericMixMessage`). No pin quoted the old text. Witnesses numeric-defaults/179
(refusal), 180 (the literal, annotated, cast and static twins, a range bound, a subscript), 181 (a
block `let mut`).

**Ruling (owner, 2026-12-19):** "The default width should be the same, regardless of what we choose.
Int's default width should make sense relative to the default for Float and Complex." The defaults move
together or not at all: Int32 stays beside Float32 and Complex64, and option 2 below (Int64 for
integers alone) is out. Option 1, the better message, is what remains; it has not been asked for yet.

**Confirmed (owner, 2026-12-19):** "In that case, Int32 can be the default width".

## The finding

```blade sketch
let a = [1.0, 2.0, 3.0]
let k = 2
let m = extents(a) * k           // BL3020: an Int32 value meets an Int64 operand
```

Checked on the build of 2026-12-19. `extents(a) * 2` is accepted, because a literal takes its
partner's width; giving the literal a name fixes it at the default, Int32, and extents, counts and
subscripts are Int64.

## It is narrower than the first review said

The same build accepts all of these with the Int32 `k`:

```blade sketch
let r = reduce(0..k, (+))        // a range bound
let e = a(k)                     // a subscript
let half = extents(a) / 2        // a literal partner
```

So the refusal appears only where a NAMED Int32 meets an Int64 in arithmetic or a comparison. It is
a coded refusal with a correct fix in its message (`Int64(k)`), not a wrong value.

Two rulings stand behind it: nothing converts implicitly, and the default width is the smaller one
(decision 4 of deep review 2, 2026-12-15, kept the Float32 default and gave the modules Float32
paths). The page has no row for the integer side.

## What the research found

Read from the source by Codex, not run.

- `Types.LiteralDefaults.intDefault` picks Int32 when the value fits. `TypeCheckSupport.isLiteralOnly`
  excludes names, so a named value never adapts; `judgeNumericMix` and `judgeCallInstance` let an
  integer `let static` adapt, by name.
- 30 corpus files have an ordinary integer `let` that feeds a bound, an extent or a subscript: 25
  annotate it `Int64`, 5 leave the default. `examples/` holds 27 annotated integer statics in six
  files. Whether those annotations were written to get past BL3020 is not recorded anywhere.

## Options

1. **Keep the rule; make the message point at the binding.** BL3020 says which `let` fixed the width
   and offers `let k: Int64 = 2` beside the cast. Small: `TypeCheckSupport.numericMixMessage`, the pins
   that quote it, two paragraphs of documentation.
2. **Integer literals default to Int64.** The trap goes. Inferred array element types, generic
   instances, storage sizes and wrap-around points change across the corpus, and the integer default
   stops matching the float one.
3. **A plain `let` of an integer literal adapts like a static.** No migration, but a plain `let` is
   assignable, so the rule needs "never reassigned" and "literal-only" conditions that a reader cannot
   see at the use site, and widening an already computed Int32 cannot undo a wrap.

## Recommendation

Option 1. Codex recommends it and I agree. The exposure is a handful of programs, the failure is a
refusal with its fix, and options 2 and 3 each trade a visible refusal for a rule that is harder to
state than the one it replaces. If the owner wants the trap gone outright, option 2 is the honest
form of that, and it is a default change of the size of 2026-10-31's.

**Question for the owner (only if option 1 is not enough):** should the integer literal default
become Int64?

## Phases (option 1)

1. `numericMixMessage` names the binding that fixed the width when one operand is a plain `let` of a
   literal-only integer expression, and offers the annotation first.
2. Corpus twins in `numeric-defaults`: the literal, the named `let`, the `let static`, the annotated
   `let`, the cast.
3. Formalism 2.4 gains the three-line example above; `CLAUDE.md`'s literal paragraph gains the
   sentence "a named integer is Int32: annotate it `Int64` when it meets an extent".

No lane changes.

## Risks

- Diagnostic pins that quote the old BL3020 text change with it.
- Not verified: the count of programs outside the repository that meet this.
