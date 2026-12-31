/-
The triangularization and root relabeling arguments adapt gln's Triangularization.lean
and SymmetricPowerTraces.lean. This version uses a fixed dimension and direct roots.
Source credit and changes in UPSTREAM.md. Apache-2.0 text in LICENSE-gln.
-/
module

public import BladeRep.Triangular
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

@[expose] public section

/-! The eigenline and quotient argument follows gln's
AnabelianGeometry/Foundations/LinearAlgebra/ExteriorPowerEigenvalues/Triangularization.lean
(Apache-2.0, see LICENSE-gln). Adapted to return a basis of the prescribed size.
The passage to symmetric powers uses characteristic polynomials throughout. -/

namespace BladeRep
open Module Matrix Polynomial

section
variable {K : Type} [Field K] [IsAlgClosed K]

private theorem flag (d : ℕ) (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (hd : finrank K V = d) (f : V →ₗ[K] V) :
    ∃ b : Basis (Fin d) K V, ∀ i j, j < i → b.repr (f (b j)) i = 0 := by
  induction d generalizing V with
  | zero => exact ⟨finBasisOfFinrankEq K V hd, fun i => i.elim0⟩
  | succ d ih =>
    let _ := Module.nontrivial_of_finrank_eq_succ hd
    obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue f
    obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
    let W : Submodule K V := K ∙ v
    have stable : W ≤ W.comap f := by
      intro x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [Submodule.mem_comap, map_smul, hv.apply_eq_smul]
      exact W.smul_mem c (W.smul_mem a (Submodule.mem_span_singleton_self _))
    have hw : finrank K W = 1 := finrank_span_singleton hv.2
    have hq : finrank K (V ⧸ W) = d := by
      have := Submodule.finrank_quotient_add_finrank W
      omega
    obtain ⟨q, h⟩ := ih (V ⧸ W) hq (W.mapQ W f stable)
    let w := finBasisOfFinrankEq K W hw
    let e : Fin 1 ⊕ Fin d ≃ Fin (d + 1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 d))
    refine ⟨(Basis.sumQuot w q).reindex e, ?_⟩
    intro i j hji
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    simp only [Basis.repr_reindex_apply, Basis.reindex_apply, Equiv.symm_apply_apply]
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [e, Equiv.trans_apply, finCongr_apply, Fin.lt_def, Fin.val_cast,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd] at hji
    · omega
    · omega
    · apply Basis.sumQuot_repr_inr_of_mem
      rw [Basis.sumQuot_inl]
      exact stable (w j).property
    · rw [Basis.sumQuot_repr_inr]
      have hx : W.mkQ (f (Basis.sumQuot w q (Sum.inr j))) = W.mapQ W f stable (q j) := by
        rw [← Basis.sumQuot_inr w q j]
        rfl
      rw [hx]
      exact h i j (by omega)

/-- Triangularization with one common change of basis for the matrix and its powers. -/
theorem triangularize {n : ℕ} (A : Mat n K) :
    ∃ P Q T : Mat n K, T.BlockTriangular id ∧ Q * P = 1 ∧ A = P * T * Q := by
  obtain ⟨b, hb⟩ := flag n (Fin n → K) (by simp) A.toLin'
  let c := Pi.basisFun K (Fin n)
  refine ⟨c.toMatrix b, b.toMatrix c, LinearMap.toMatrix b b A.toLin', ?_,
    b.toMatrix_mul_toMatrix_flip c, ?_⟩
  · intro i j h
    rw [LinearMap.toMatrix_apply]
    exact hb i j h
  · rw [basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
    rw [LinearMap.toMatrix_eq_toMatrix']
    exact (Matrix.toMatrix'_mulVecLin A).symm
end

/-- Multiplicities are retained by indexing the positions of the input multiset. -/
noncomputable def eigenProducts {R : Type} [CommMonoid R] (k : ℕ) (a : Multiset R) :=
  (Finset.univ : Finset (SIdx a.toList.length k)).val.map fun s =>
    (s.val.map a.toList.get).prod

theorem eigenProducts_map {R : Type} [CommMonoid R] {n : ℕ} (k : ℕ) (d : Fin n → R) :
    eigenProducts k (Finset.univ.val.map d) =
      Finset.univ.val.map (fun s : SIdx n k => ∏ i, d (repr s i)) := by
  classical
  generalize ha : Finset.univ.val.map d = a
  have h : Finset.univ.val.map a.toList.get = Finset.univ.val.map d := by
    rw [ha, Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  have he : ∃ e : Fin a.toList.length ≃ Fin n, ∀ i, d (e i) = a.toList.get i := by
    refine ⟨Equiv.ofFiberEquiv (f := a.toList.get) (g := d)
      (fun x => Fintype.equivOfCardEq ?_), Equiv.ofFiberEquiv_map _⟩
    simpa only [Multiset.count_map, Fintype.card_subtype, Finset.card, Finset.filter_val,
      eq_comm] using congrArg (Multiset.count x) h
  obtain ⟨e, he⟩ := he
  unfold eigenProducts
  rw [← Multiset.map_univ_val_equiv (Sym.equivCongr (n := k) e), Multiset.map_map]
  refine Multiset.map_congr rfl fun s _ => ?_
  have diag (t : SIdx n k) : (∏ i, d (repr t i)) = (t.val.map d).prod := by
    conv_rhs => rw [← orbit_repr t]
    simp only [orbit, Multiset.map_map, Finset.prod_eq_multiset_prod]
    rfl
  rw [Function.comp_apply, diag]
  change _ = ((s.val.map e).map d).prod
  simp [Multiset.map_map, he]

theorem charpoly_change {R : Type} [CommRing R] {I : Type} [Fintype I] [DecidableEq I]
    {P Q : Matrix I I R} (h : Q * P = 1) (T : Matrix I I R) :
    (P * T * Q).charpoly = T.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]

/-- Direct symmetric-power eigenvalues, with multiplicities, for arbitrary characteristic.
No invertibility, semisimplicity or restriction on k is needed. -/
theorem sym_eigenvalues {K : Type} [Field K] [IsAlgClosed K] {n : ℕ} (k : ℕ) (A : Mat n K) :
    (symHom k A).charpoly.roots = eigenProducts k A.charpoly.roots := by
  obtain ⟨P, Q, T, ht, h, rfl⟩ := triangularize A
  rw [charpoly_change h, map_mul, map_mul,
    charpoly_change (show symHom k Q * symHom k P = 1 by rw [← map_mul, h, map_one]),
    sym_roots ht, Matrix.charpoly_of_isUpperTriangular T ht, roots_prod, eigenProducts_map]

end BladeRep
