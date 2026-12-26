# Blade proofs in Lean

The Lean 4 port of the Rocq tower in `proofs/`, on Mathlib. One Lean module per Rocq file:
`BladeProofs/Core.lean` is `proofs/BladeCore.v`, in namespace `Blade.Core`. `reals/BladeX.v` is
`BladeProofs/Reals/X.lean`; `floats/BladeX.v` is `BladeProofs/Floats/X.lean`.

## Build

    lake exe cache get     # once: Mathlib's prebuilt objects, from cache.mathlib.org
    lake build             # every module under BladeProofs/

Lean and Mathlib are pinned in `lean-toolchain` and `lakefile.toml` (v4.37.1). Do not run
`lake update` unless you mean to move the pin.

## The ledger

`ledger/<RocqFile>.tsv` has one row per counted Rocq result (the convention of
`../count-theorems.ps1`): `rocq_name`, `status`, `lean_ref`, `note`.

| status | means | `lean_ref` |
|---|---|---|
| `ported` | the same statement, proved in Lean | the Lean theorem, fully qualified |
| `mathlib` | the result is a Mathlib theorem; nothing was re-proved | the Mathlib name |
| `subsumed` | a stronger Lean or Mathlib theorem implies it; the note says how | that theorem |
| `dropped` | not carried over; the note says why (a helper Lean does not need, a duplicate) | empty |
| `todo` | not ported; the Rocq proof is the only one | empty |

`python3 scripts/inventory.py` rebuilds the rows from the `.v` files and keeps the statuses;
`--check` fails when a ledger is out of step; `--summary` prints the counts.

A row says `ported` only when the Lean statement says what the Rocq one says. A change of
encoding (a list becomes a `Finset`, a `nat` function becomes a `Fin n → ℕ`) is allowed when the
note names it. A weaker statement is `todo`.

These changes of encoding are the same in every file, and the notes do not repeat them:

- Rocq's `Type` is Lean's `Type`, the lowest universe, not `Type u`.
- A variable of a Rocq section is an argument. A hypothesis of a section is an argument only where
  the proof uses it, as in Rocq once the section is closed.
- `seq a n` is `List.range' a n`, `nth i l d` is `l.getD i d`, `Permutation` is `List.Perm`,
  `StronglySorted` is `List.Pairwise`.
- `Nat.eqb`, `Nat.leb` and `Z.eqb` are the decidable tests, as a `Prop` in an `if` or as a `Bool`.

## Rules for a module

```lean
module

public import Mathlib
public import BladeProofs.DMWF

@[expose] public section

namespace Blade.Binomial

/-- BladeBinomial.v `mscard_binom`. -/
theorem mscard_binom (r l u : ℕ) : ... := by
  ...

end Blade.Binomial
```

- Keep the Rocq names of definitions and theorems, so that `docs/proofs.md` and the citations in
  `src/` still find them.
- Definitions that model the compiler stay computable and structural, close to the Rocq text, so
  that `decide` can evaluate them.
- Standard mathematics comes from Mathlib: binomial identities, permutations, finite sets,
  determinants, polynomials, analysis. Connect a Blade definition to the Mathlib object with one
  bridging theorem and use Mathlib from there. Do not re-prove a Mathlib lemma under a Blade name.
- No `sorry`, no `axiom`, no `admit`. A theorem that does not go through stays `todo`.
- Computed pins use `decide` or `decide +kernel`. `native_decide` is allowed only where the kernel
  cannot finish; the ledger note of such a row starts with `native:`. Such a proof trusts Lean's
  compiler, and `#print axioms` shows an axiom for it.
- `python3 scripts/audit.py`, after `lake build`, checks all of this: every `lean_ref` exists,
  every ported theorem's axioms, no `sorry`, the ledgers in step with the `.v` files.
- Every other theorem may depend on `propext`, `Classical.choice` and `Quot.sound` and on nothing
  else. The Rocq tower depends on no axiom at all; the Lean layer does not keep that property,
  because Mathlib is classical.
