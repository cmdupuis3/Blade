# 10. `<|>` takes the first non-zero cell

**Status:** NO ACTION, confirmed by the owner on 2026-12-19 ("No action"). Recorded so the question
is not raised again without new evidence.

## The finding

```blade sketch
let r = [0.0, 1.0, 0.0] <|> [5.0, 6.0, 7.0]      // [5.0, 1.0, 7.0]
```

A measured zero in the left operand reads as "absent" and the right operand's cell is taken. The
first review also noted that `zero` names three things (the empty-array pattern of `let rec`, the
zero kernel, the zero value of a type).

## Why no action

- **The owner has looked at exactly this and kept it.** On 2026-11-24, deciding how a stage over an
  uncomputed guard or choice behaves, the owner kept the zero-encoded choice and refused the stages
  that would move a zero (BL4022, formalism 10.4, gap G335). The laws of 10.4 are stated for this
  encoding and are checked in the proof stack.
- **Programs rely on it.** `examples/03_signal_conditioning.blade` uses zero as the fallback signal on
  purpose. 108 corpus programs use a choice or a guard (59 and 60; 31 are rejection tests), one
  example and four documentation programs do.
- **The alternative is a different feature.** Telling a present zero from an absent cell needs an
  explicit presence type, new algebra and lowering in three lanes. Reinterpreting `<|>` would break
  every intentional zero fallback. For data with real missing values the language already has the
  storage-keyed forms: `compound` over a mask, and `<|:>`.
- **The three uses of `zero` are documented and do not collide** in any program found; 10.4 marks the
  one unfinished part (resolving `zero` to the operation's identity) as planned.

Codex reached the same verdict independently from the ledger and the stage-zero implementation
(`StageZero.fs`: `keepsZeroCells`, `refuseZeroMovingStages`).

## What stays open elsewhere

These are already tracked and are not reopened here:

- **G336** (an open decision on the deep review 2 page): what `c @>> L` means when `c` is a guard or a
  choice. Codex suggests enforcing 10.3's existing restriction to applications of the same method
  loop; that is the owner's to decide there.
- **G337**: a function that returns a guard fails in code generation.
- **G339**: a `<$>` stage over a choice inside a function body is refused by the C++ lane and computed
  by the interpreter.

## Not verified

The usage counts are a text search. No program was run for this note beyond the one-line witness.
