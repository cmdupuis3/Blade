/-
The exterior product argument follows gln's SubsetProducts.lean, with a different
finite-set reindexing proof. The two actions use the same triangularization here.
Source credit and changes in UPSTREAM.md. Apache-2.0 text in LICENSE-gln.
-/
module

public import BladeRep.Spectrum
public import BladeRep.Exterior

@[expose] public section

/-! Position multiplicities for both functors, including repeated eigenvalues. -/

namespace BladeRep
open Matrix
variable {n k : ℕ}

theorem exteriorProducts_map {R : Type} [CommMonoid R] (d : Fin n → R) :
    Finset.univ.val.map (fun s : EIdx n k => ∏ i, d (exteriorRepr s i)) =
      ((Finset.univ.val.map d).powersetCard k).map Multiset.prod := by
  let inc : EIdx n k ↪ Finset (Fin n) := ⟨Subtype.val, Subtype.val_injective⟩
  have hs : Finset.univ.map inc = Finset.univ.powersetCard k := by
    ext u
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    exact ⟨fun ⟨s, h⟩ => h ▸ Set.powersetCard.card_eq s,
      fun h => ⟨Set.powersetCard.ofCard h, rfl⟩⟩
  rw [Multiset.powersetCard_map, ← Finset.map_val_val_powersetCard, ← hs, Finset.map_val]
  simp only [Multiset.map_map, Function.comp_apply]
  refine Multiset.map_congr rfl fun s _ => ?_
  change _ = (s.val.val.map d).prod
  rw [← Finset.prod_eq_multiset_prod, ← Finset.prod_coe_sort s.val d]
  exact Equiv.prod_comp (s.val.orderIsoOfFin s.prop).toEquiv (fun i => d i.val)

variable {K : Type} [Field K] [IsAlgClosed K]

theorem ext_eigenvalues (k : ℕ) (A : Mat n K) :
    (extHom k A).charpoly.roots = (A.charpoly.roots.powersetCard k).map Multiset.prod := by
  obtain ⟨P, Q, T, ht, h, rfl⟩ := triangularize A
  rw [charpoly_change h, map_mul, map_mul,
    charpoly_change (show extHom k Q * extHom k P = 1 by rw [← map_mul, h, map_one]),
    ext_charpoly ht, roots_prod, Matrix.charpoly_of_isUpperTriangular T ht, roots_prod,
    exteriorProducts_map (fun i => T i i)]

/-- Even when D is singular, the polynomial and orbit actions have the same roots. -/
theorem poly_eigenvalues (k : ℕ) (A : Mat n K) :
    (polyHom k A).charpoly.roots = eigenProducts k A.charpoly.roots := by
  change (symHom k Aᵀ)ᵀ.charpoly.roots = _
  rw [charpoly_transpose, sym_eigenvalues, charpoly_transpose]

end BladeRep
