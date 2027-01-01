/-
The diagonal argument adapts sy_diag_of_blockTriangular in gln's SymmetricPowerTraces.lean.
The characteristic polynomial proof follows the minor strategy of gln's Minors.lean.
Source credit and changes in UPSTREAM.md. Apache-2.0 text in LICENSE-gln.
-/
module

public import BladeRep.Action
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

namespace BladeRep
open Matrix Polynomial

variable {n k : ℕ} {R : Type} [CommSemiring R] {A : Mat n R}

theorem tensor_support (h : A.BlockTriangular id) {f g : Word n k}
    (hne : tensor k A f g ≠ 0) : f ≤ g :=
  fun i => le_of_not_gt fun hi => hne (Finset.prod_eq_zero (Finset.mem_univ i) (h hi))

/-- A surviving matching in the column orbit forces sorted coordinatewise order. -/
theorem sym_support (h : A.BlockTriangular id) {s t : SIdx n k}
    (hne : symHom k A s t ≠ 0) : repr s ≤ repr t := by
  change row A (repr s) t ≠ 0 at hne
  obtain ⟨g, _, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  split_ifs at hg with ht
  · obtain ⟨e, he⟩ := orbit_eq_iff.mp (ht.trans (orbit_repr t).symm)
    exact matching_le (repr_mono s) (repr_mono t) e fun i => by
      rw [he]; exact tensor_support h hg i
  · contradiction

theorem sym_diag (h : A.BlockTriangular id) (s : SIdx n k) :
    symHom k A s s = ∏ i, A (repr s i) (repr s i) := by
  change row A (repr s) s = _
  rw [row, Finset.sum_eq_single_of_mem (repr s) (Finset.mem_univ _), ite_eq_left (orbit_repr s)]
  · rfl
  intro g _ hg
  split_ifs with ht
  · by_contra hv
    have le : ∀ i, (repr s i).val ≤ (g i).val := tensor_support h hv
    have eq : ∑ i, (repr s i).val = ∑ i, (g i).val := by
      obtain ⟨e, he⟩ := orbit_eq_iff.mp ((orbit_repr s).trans ht.symm)
      rw [← Equiv.sum_comp e (fun i => (g i).val)]
      simp only [he]
    exact hg (funext fun i => Fin.ext
      ((Finset.sum_eq_sum_iff_of_le fun j _ => le j).mp eq i (Finset.mem_univ _)).symm)
  · rfl

theorem Layout.triangular {I : Type} [Fintype I] (L : Layout I n k)
    {B : Matrix I I R} (supp : ∀ {s t}, B s t ≠ 0 → L.word s ≤ L.word t) :
    B.BlockTriangular L.rank := by
  intro i j h
  exact of_not_not fun hne => (not_le_of_gt h) ((L.le_iff i j).mpr (key_mono (supp hne)))

theorem sym_triangular (h : A.BlockTriangular id) :
    (symHom k A).BlockTriangular (symmetric n k).rank :=
  (symmetric n k).triangular (sym_support h)

section Ring
variable {B : Type} [CommRing B] {T : Mat n B}

/-- The same reindexing proof works for either layout. -/
theorem charpoly_of_rank {I : Type} [Fintype I] [DecidableEq I]
    {M : Matrix I I B} {e : I ≃ Fin (Fintype.card I)} (h : M.BlockTriangular e) :
    M.charpoly = ∏ i, (X - C (M i i)) := by
  have ht : (reindex e e M).IsUpperTriangular := by
    intro i j hij
    apply h (i := e.symm i) (j := e.symm j)
    simpa using hij
  rw [← charpoly_reindex e, charpoly_of_isUpperTriangular _ ht]
  exact Equiv.prod_comp e.symm (fun i => X - C (M i i))

theorem sym_charpoly (h : T.BlockTriangular id) :
    (symHom k T).charpoly =
      ∏ s : SIdx n k, (X - C (∏ i, T (repr s i) (repr s i))) := by
  rw [charpoly_of_rank (sym_triangular h)]
  simp_rw [sym_diag h]

theorem roots_prod {I : Type} [Fintype I] [IsDomain B] (d : I → B) :
    (∏ i, (X - C (d i))).roots = Finset.univ.val.map d := by
  rw [Finset.prod_eq_multiset_prod, ← roots_multiset_prod_X_sub_C (Finset.univ.val.map d),
    Multiset.map_map]
  rfl

theorem sym_roots [IsDomain B] (h : T.BlockTriangular id) :
    (symHom k T).charpoly.roots =
      Finset.univ.val.map (fun s : SIdx n k => ∏ i, T (repr s i) (repr s i)) := by
  rw [sym_charpoly h, roots_prod]

end Ring
end BladeRep
