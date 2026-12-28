module

public import Mathlib.Tactic.Ring
public import BladeProofs.Binomial
public import BladeProofs.Summary
public import BladeProofs.MomentClosure
public import BladeProofs.RankBound
public import BladeProofs.Descartes

@[expose] public section

/-!
# BladeRankDomain.v: the algebra of the rank bound over any integral domain

A matrix that factors through fewer columns than it has rows has linearly dependent rows. A square
integer matrix with trivial left kernel has a right inverse up to a nonzero scalar, one column at a
time, and so keeps a trivial left kernel along any ring map from the integers that kills no nonzero
integer.

Encoding. The section's ring `K` with its hypotheses (`ring_theory`, `k1 <> k0`, no zero divisors)
is
`[CommRing K]` with `[Nontrivial K]` or `[NoZeroDivisors K]` where the proof uses it; decidable
equality on `K` is not needed. `ksumf f n` is
`∑ i ∈ Finset.range n, f i`. The general forms of the elimination lemmas and of
`homogeneous_has_solution` are in `BladeProofs.RankBound`; the ledger points there. The map `phi`
stays a function with its hypotheses.
-/

namespace Blade.RankDomain

open Blade.RankBound Blade.Descartes

/-- BladeRankDomain.v `integer_right_inverse_col`. -/
theorem integer_right_inverse_col (s : ℕ) (A : ℕ → ℕ → ℤ)
    (hleft : ∀ lam : ℕ → ℤ, (∀ l, l < s → ∑ i ∈ Finset.range s, lam i * A i l = 0) →
      ∀ i, i < s → lam i = 0) (k : ℕ) (hk : k < s) :
    ∃ (b : ℕ → ℤ) (d : ℤ), d ≠ 0 ∧
      ∀ i, i < s → ∑ l ∈ Finset.range s, A i l * b l = if i = k then d else 0 := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  obtain ⟨b, hb, hsol⟩ := homogeneous_has_solution s (s + 1) (fun j l => A (skip k j) l)
    (Nat.lt_succ_self s)
  have hrows : ∀ i, i < s + 1 → i ≠ k → ∑ l ∈ Finset.range (s + 1), A i l * b l = 0 := by
    intro i hi hne
    have h := hsol (unskip k i) (by
      unfold unskip
      split
      · omega
      · rw [Nat.pred_eq_sub_one]
        omega)
    simpa only [skip_unskip k i hne] using h
  refine ⟨b, ∑ l ∈ Finset.range (s + 1), A k l * b l, fun hd0 => ?_, fun i hi => ?_⟩
  · obtain ⟨c, ⟨t, ht, hct⟩, hc⟩ :=
      square_kernel_transpose (s + 1) (fun l t => A t l) b hb fun t ht => by
        simp only [mul_comm (b _)]
        by_cases hne : t = k
        · rw [hne]
          exact hd0
        · exact hrows t ht hne
    refine hct (hleft c (fun l hl => ?_) t ht)
    simp only [mul_comm (c _)]
    exact hc l hl
  · split
    · next h => rw [h]
    · next h => exact hrows i hi h

section Domain

variable {K : Type} [CommRing K]

/-- BladeRankDomain.v `factor_rows_dependent`: a matrix that factors through fewer columns than it
has
rows has linearly dependent rows. -/
theorem factor_rows_dependent [Nontrivial K] (m s N : ℕ) (C B A : ℕ → ℕ → K) (hms : m < s)
    (hA : ∀ i l, i < s → l < N → A i l = ∑ j ∈ Finset.range m, C i j * B j l) :
    ∃ lam : ℕ → K, (∃ i, i < s ∧ lam i ≠ 0) ∧
      ∀ l, l < N → ∑ i ∈ Finset.range s, lam i * A i l = 0 := by
  obtain ⟨lam, hnz, hsol⟩ := homogeneous_has_solution m s (fun j i => C i j) hms
  refine ⟨lam, hnz, fun l hl => ?_⟩
  have e : ∀ i ∈ Finset.range s, lam i * A i l =
      ∑ j ∈ Finset.range m, B j l * (C i j * lam i) := fun i hi => by
    rw [hA i l (Finset.mem_range.mp hi) hl, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [← Finset.mul_sum, hsol j (Finset.mem_range.mp hj), mul_zero]

/-- BladeRankDomain.v `phi_zsumf`. -/
theorem phi_zsumf (phi : ℤ → K) (phi_zero : phi 0 = 0)
    (phi_add : ∀ a b, phi (a + b) = phi a + phi b) (f : ℕ → ℤ) (n : ℕ) :
    phi (∑ i ∈ Finset.range n, f i) = ∑ i ∈ Finset.range n, phi (f i) := by
  induction n with
  | zero => simpa using phi_zero
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, phi_add, ih]

/-- BladeRankDomain.v `left_kernel_transfer`: along any ring map from the integers that kills no
nonzero integer, a square integer matrix with trivial left kernel keeps a trivial left kernel. -/
theorem left_kernel_transfer [NoZeroDivisors K] (phi : ℤ → K) (phi_zero : phi 0 = 0)
    (phi_add : ∀ a b, phi (a + b) = phi a + phi b) (phi_mul : ∀ a b, phi (a * b) = phi a * phi b)
    (phi_faithful : ∀ d, phi d = 0 → d = 0) (s : ℕ) (A : ℕ → ℕ → ℤ)
    (hleft : ∀ lam : ℕ → ℤ, (∀ l, l < s → ∑ i ∈ Finset.range s, lam i * A i l = 0) →
      ∀ i, i < s → lam i = 0) (lamK : ℕ → K)
    (hK : ∀ l, l < s → ∑ i ∈ Finset.range s, lamK i * phi (A i l) = 0) :
    ∀ i, i < s → lamK i = 0 := by
  intro k hk
  obtain ⟨b, d, hd, hb⟩ := integer_right_inverse_col s A hleft k hk
  have e : ∑ l ∈ Finset.range s, (∑ i ∈ Finset.range s, lamK i * phi (A i l)) * phi (b l) = 0 :=
    Finset.sum_eq_zero fun l hl => by rw [hK l (Finset.mem_range.mp hl), zero_mul]
  simp only [Finset.sum_mul] at e
  rw [Finset.sum_comm] at e
  have e1 : ∀ i ∈ Finset.range s, ∑ l ∈ Finset.range s, lamK i * phi (A i l) * phi (b l) =
      lamK i * phi (if i = k then d else 0) := fun i hi => by
    rw [← hb i (Finset.mem_range.mp hi), phi_zsumf phi phi_zero phi_add, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [phi_mul, mul_assoc]
  rw [Finset.sum_congr rfl e1, Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)
    fun i _ hne => by rw [ite_eq_right hne, phi_zero, mul_zero], ite_eq_left rfl, mul_eq_zero] at e
  exact e.resolve_right fun h => hd (phi_faithful d h)

end Domain

end Blade.RankDomain
