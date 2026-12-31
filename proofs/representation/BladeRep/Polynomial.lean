/-
The substitution convention follows gln's PowerEigenvalues.lean. We compute all matrix
coefficients and relate them to the orbit action over a commutative semiring.
Source credit and changes in UPSTREAM.md. Apache-2.0 text in LICENSE-gln.
-/
module

public import BladeRep.Action
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

namespace BladeRep
open MvPolynomial Matrix

variable {n k : ℕ} {R : Type} [CommSemiring R]

def powers (s : SIdx n k) : Fin n →₀ ℕ := s.val.toFinsupp

theorem powers_injective : Function.Injective (powers (n := n) (k := k)) :=
  fun _ _ h => Subtype.ext (Multiset.toFinsupp.injective h)

theorem powers_orbit (g : Word n k) :
    powers (orbit g) = ∑ i, Finsupp.single (g i) 1 := by
  apply Multiset.toFinsupp.symm.injective
  change (powers (orbit g)).toMultiset = (∑ i, Finsupp.single (g i) 1).toMultiset
  rw [powers, Multiset.toFinsupp_toMultiset, Finsupp.toMultiset_sum]
  simp only [orbit, Finsupp.toMultiset_single, one_smul]
  rw [← Finset.sum_multiset_singleton]
  exact map_sum (Multiset.mapAddMonoidHom g) _ _

/-- A column monomial after substituting Xⱼ ↦ ∑ᵢ Aᵢⱼ Xᵢ. -/
noncomputable def substitute (A : Mat n R) (t : SIdx n k) : MvPolynomial (Fin n) R :=
  ∏ i, ∑ j, C (A j (repr t i)) * X j

theorem poly_coeff (A : Mat n R) (s t : SIdx n k) :
    (substitute A t).coeff (powers s) = polyHom k A s t := by
  change _ = row Aᵀ (repr t) s
  rw [substitute, Fintype.prod_sum, coeff_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp_rw [C_mul_X_eq_monomial]
  rw [← monomial_sum_prod, ← powers_orbit, coeff_monomial]
  simp only [powers_injective.eq_iff, eq_comm (a := s), tensor, of_apply, transpose_apply]

/-- The column substitution in the form used by gln's PowerEigenvalues. -/
theorem poly_aeval (A : Mat n R) (s t : SIdx n k) :
    (aeval (fun j => ∑ i, A i j • (X i : MvPolynomial (Fin n) R))
      (t.val.map (X (R := R))).prod).coeff (powers s) = polyHom k A s t := by
  rw [← poly_coeff]
  congr 1
  rw [map_multiset_prod, Multiset.map_map]
  conv_lhs => rw [← orbit_repr t]
  simp only [orbit, Multiset.map_map, Function.comp_apply, aeval_X, smul_eq_C_mul,
    substitute, Finset.prod_eq_multiset_prod]

private theorem variables_prod (s : SIdx n k) :
    (s.val.map (X (R := ℕ))).prod = monomial (powers s) 1 := by
  have aux (f : Word n k) :
      ((orbit f).val.map (X (R := ℕ))).prod = monomial (powers (orbit f)) 1 := by
    rw [powers_orbit]
    simp only [orbit, Multiset.map_map]
    rw [← Finset.prod_eq_multiset_prod]
    simpa [← C_mul_X_eq_monomial] using (monomial_sum_prod Finset.univ (fun i => Finsupp.single (f i) 1)
      (fun _ => (1 : ℕ))).symm
  simpa using aux (repr s)

/-- Compare the two expansions of (∑ Xᵢ)^k over ℕ, before any base change. -/
theorem weight_countPerms (s : SIdx n k) : weight s = s.val.countPerms := by
  let A : Mat n ℕ := Matrix.of fun _ _ => 1
  have h : weight s = (substitute A s).coeff (powers s) := by
    rw [poly_coeff]
    change _ = row Aᵀ (repr s) s
    simp [weight, row, tensor, A]
  rw [h, show substitute A s = (∑ i : Fin n, X (R := ℕ) i) ^ k by
    simp [substitute, A], Finset.sum_pow, Finset.sym_univ, coeff_sum]
  simp_rw [variables_prod, ← MvPolynomial.C_eq_natCast, coeff_C_mul, coeff_monomial,
    powers_injective.eq_iff]
  simp

theorem weight_factorial (s : SIdx n k) :
    weight s = k.factorial / ∏ a : Fin n, (s.val.count a).factorial := by
  rw [weight_countPerms, Multiset.countPerms,
    Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _), Nat.multinomial]
  simp only [Multiset.toFinsupp_apply, Multiset.sum_count_eq_card (fun _ _ => Finset.mem_univ _),
    s.prop]

/-- Executable orbit size with no enumeration of ordered words. -/
def orbitSize (s : SIdx n k) : ℕ :=
  k.factorial / ∏ a : Fin n, (s.val.count a).factorial

theorem orbitSize_correct (s : SIdx n k) : orbitSize s = weight s :=
  (weight_factorial s).symm

end BladeRep
