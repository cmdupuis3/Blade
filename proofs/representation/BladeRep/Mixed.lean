module

public import BladeRep.ExteriorCounts
public import BladeRep.Product

@[expose] public section

/-! A worked product layout. Each block acts only on its own positions. -/

namespace BladeRep

noncomputable def mixed (n k m l : ℕ) :=
  (symCensus n k).prod (extCensus m l)

theorem mixed_valid (n k m l : ℕ) : (mixed n k m l).Valid :=
  Census.Valid.prod (p := symCensus n k) (q := extCensus m l) (sym_valid n k) (ext_valid m l)

theorem mixed_zeros (n k m l : ℕ) :
    (mixed n k m l).zeros = n^k * (m^l - m.choose l * l.factorial) := by
  have h := Census.Valid.cover (p := symCensus n k) (sym_valid n k)
  simp only [symCensus, zero_add, Word, Fintype.card_fun, Fintype.card_fin] at h
  simp only [mixed, Census.prod, symCensus, extCensus, zero_mul, zero_add, ← h]

/-- Executable keys and signed weights in row-major order. The inner block
uses one constant count, so a compiler can elide that column entirely. -/
def mixedRows (n k m l : ℕ) :=
  (states n k).flatMap fun s => (feedback 1 l 0 m).map fun a =>
    ((key (repr s), a), (Multiplicity.mk (orbitSize s) 0).mul (extCounts l))

theorem mixedRows_correct (n k m l : ℕ) :
    mixedRows n k m l =
      (List.ofFn (symmetric n k).rank.symm).flatMap fun s =>
        List.ofFn fun j =>
          let t := (exterior m l).rank.symm j
          ((key (repr s), key (exteriorRepr t)), (mixed n k m l).count (s,t)) := by
  rw [mixedRows, states_enum, storage_ext]
  simp only [List.map_ofFn, Function.comp_def, mixed, Census.prod, symCensus, extCensus]

end BladeRep
