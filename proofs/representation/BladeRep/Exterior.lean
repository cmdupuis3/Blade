/-
Adapted from gln's SymmetricExteriorPowers.lean and Minors.lean. Here the support proof
uses coordinatewise matching and the basis is ranked in Blade order.
Source credit and changes in UPSTREAM.md. Apache-2.0 text in LICENSE-gln.
-/
module

public import BladeRep.Triangular
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

@[expose] public section

/-! Exterior powers use the same storage-order argument as symmetric powers.
The homomorphism comes from Mathlib's exterior power functor. -/

namespace BladeRep
open Matrix exteriorPower Polynomial
noncomputable section

variable {n k : ℕ} {R : Type} [CommRing R]

def extHom (k : ℕ) : Mat n R →* Matrix (EIdx n k) (EIdx n k) R :=
  let b := (Pi.basisFun R (Fin n)).exteriorPower k
  (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp
    { toFun := fun A : Mat n R => exteriorPower.map k A.toLin'
      map_one' := by simp [Module.End.one_eq_id]
      map_mul' := by simp [Module.End.mul_eq_comp] }

theorem ext_minor (A : Mat n R) (s t : EIdx n k) :
    extHom k A s t = (A.submatrix (exteriorRepr s) (exteriorRepr t)).det := by
  let b := Pi.basisFun R (Fin n)
  change LinearMap.toMatrix (b.exteriorPower k) (b.exteriorPower k)
    (exteriorPower.map k A.toLin') s t = _
  rw [LinearMap.toMatrix_apply, basis_repr_apply, basis_apply, ιMulti_family,
    map_apply_ιMulti, ιMultiDual_apply_ιMulti, ← Matrix.det_transpose (A.submatrix _ _)]
  congr 1
  ext
  simp [b, exteriorRepr]

variable {A : Mat n R}

theorem ext_support (h : A.BlockTriangular id) {s t : EIdx n k}
    (hne : extHom k A s t ≠ 0) : ∀ i, exteriorRepr s i ≤ exteriorRepr t i := by
  rw [ext_minor, Matrix.det_apply] at hne
  obtain ⟨e, _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  apply matching_le (exteriorRepr s).monotone (exteriorRepr t).monotone e.symm
  intro i
  by_contra! hi
  apply he
  have hz : (∏ j, A (exteriorRepr s (e j)) (exteriorRepr t j)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ (e.symm i))
    rw [e.apply_symm_apply]
    exact h hi
  simp only [submatrix_apply, hz, smul_zero]

theorem ext_triangular (h : A.BlockTriangular id) :
    (extHom k A).BlockTriangular (exterior n k).rank :=
  (exterior n k).triangular (ext_support h)

theorem ext_diag (h : A.BlockTriangular id) (s : EIdx n k) :
    extHom k A s s = ∏ i, A (exteriorRepr s i) (exteriorRepr s i) := by
  rw [ext_minor, Matrix.det_of_isUpperTriangular]
  · rfl
  · exact fun _ _ hij => h ((exteriorRepr s).strictMono hij)

theorem ext_charpoly (h : A.BlockTriangular id) :
    (extHom k A).charpoly =
      ∏ s : EIdx n k, (X - C (∏ i, A (exteriorRepr s i) (exteriorRepr s i))) := by
  rw [charpoly_of_rank (ext_triangular h)]
  simp_rw [ext_diag h]

end
end BladeRep
