# Blade proofs in Lean

The Lean 4 port of the Rocq tower in `proofs/`, on Mathlib. One Lean module per Rocq file:
`BladeProofs/Core.lean` is `proofs/BladeCore.v`, in namespace `Blade.Core`. `reals/BladeX.v` is
`BladeProofs/Reals/X.lean`; `floats/BladeX.v` is `BladeProofs/Floats/X.lean`.

`BladeProofs/TransformCore.lean` holds the shared structural operations and proofs
from StructuralCalls, RelativeAction and SharedTransform, in their original namespaces.
The compiler's [transpose replay](../../docs/proofs.md#transpose-replay) uses
the same sources as the full build. `StorageReplay.lean` proves stability over a
projected IR graph and compares shared reads to an independent copy.
`TransposeReplay.lean` uses `SharedTransform.replay_sound` to check swaps and
copy-on-bind identities. The proofs for named splices and subsequent aliases
take the earlier proofs as arguments. `PayloadReplay.lean` composes sign-bit
identities with those storage proofs. `IdentityReplay.lean` proves typed
structural value identities, contextual reads through stable snapshots and
independent materializations. The optimizer can consume a typed value proof
before checking its own storage requirements. `IndexDomain.lean` describes named
rectangles and ordered reads. `ComputationReplay.lean` checks pointwise maps,
strict folds, modular addition and licensed floating-point permutations.
[BackendReplay.lean](BladeProofs/BackendReplay.lean) validates the complete
[computation body](../../docs/proofs.md#backend-translation-validation) of
supported C++ programs. It checks the emitted lines and proves a simulation
of rectangular values by handles and flat pools after every statement.
[KernelReplay.lean](BladeProofs/KernelReplay.lean) extends validation to
[arithmetic kernels](../../docs/proofs.md#symbolic-loops-and-arithmetic).
It proves flat and nested loops by induction, proves unique writes for
blocked transposes and checks the dependencies of fused output groups.
Both the local replay project and the
full audit check dependencies against the permitted axioms. These additions
live outside the Rocq migration ledger.

## Build

For [compiler replay](../../docs/proofs.md#transpose-replay), put the pinned Lean distribution's
`bin` on PATH or use elan. Run the following from `proofs/lean` to check the replay modules alone.

    lake -d replay build

The replay project uses Lean's built-in library and has no package dependencies.
It builds the same sources as the full project into `replay/.lake`. Blade runs
`lake -d replay lean` on the generated file, so no manual build is needed.

For the full tower and audit, run these commands in `proofs/lean`.

    lake exe cache get     # once: Mathlib's prebuilt objects, from cache.mathlib.org
    lake build             # every module under BladeProofs/

On a machine with 16 GB of RAM, set `$env:LEAN_NUM_THREADS = '1'` in PowerShell
before building the full library. This keeps large kernel computations from
running at the same time. The permutation checks can take several minutes.
`BladeProofs.FiniteChecks` splits these computations into smaller kernel proofs
and includes the rest of the list in the final goal.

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

The audit script keeps the ledgers in step with the `.v` files:

    lake env lean --run scripts/Audit.lean --rebuild    # add missing rows, drop stale ones, keep statuses
    lake env lean --run scripts/Audit.lean --ledgers    # only check that they are in step
    lake env lean --run scripts/Audit.lean --summary    # counts per file

`compiler-links.tsv` is the compiler's table of citations (`src/ProofLinks.fs`), written by
`blade test proof-links --write`. When a row becomes `ported` and the compiler cites that
result, `blade test proof-links` fails until the table names the Lean theorem.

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

Import the Mathlib modules a proof needs. The shared list lemmas and tactics live
in `BladeProofs.Basic` and are re-exported by `BladeProofs.DMWF`. Importing the
whole of Mathlib in every file makes even the small compiler models load the full
analysis and algebra libraries. The audit checks citations against the modules
imported by the proof library itself.

```lean
module

public import Mathlib.Data.Sym.Card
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
- `lake env lean --run scripts/Audit.lean`, after `lake build`, checks all of this: every
  `lean_ref` exists, every ported theorem's axioms, no `sorry`, the ledgers in step with the
  `.v` files, and the compiler's links. It exits with 1 on any finding. CI runs it.
- `blade test proof-bridge` compares the definitions that model the compiler with the compiler
  (`docs/proofs.md`, "The Lean layer"). Changing such a definition can make it fail.
- Every other theorem may depend on `propext`, `Classical.choice` and `Quot.sound` and on nothing
  else. The Rocq tower depends on no axiom at all; the Lean layer does not keep that property,
  because Mathlib is classical.
