module

public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.Order.Group.Nat
public import BladeProofs.DMWF
public import BladeProofs.Lowering

@[expose] public section

/-!
# BladeCompleteness.v: Theorem 9.11 is exact

For the maximally symmetric kernel the uniformly licensed permutations are exactly the
stabilizer of the binding; and kernel invariance is necessary for any kernel.

Encoding: `Permutation` is `List.Perm`; the indicator `if p =? k then 1 else 0` uses decidable
equality on `ℕ`; the section variables `r`, `B` are explicit arguments.
-/

namespace Blade.Completeness

open Blade.DMWF Blade.Lowering

/-- BladeCompleteness.v `lsum_zero_all`. -/
theorem lsum_zero_all {A : Type} (f : A → ℕ) (l : List A) (h : ∀ x, x ∈ l → f x = 0) :
    lsum (l.map f) = 0 := by
  simp only [lsum, List.sum_eq_zero_iff, List.mem_map]
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

/-- BladeCompleteness.v `lsum_ind_out`. -/
theorem lsum_ind_out : ∀ (n a k : ℕ), (k < a ∨ a + n ≤ k) →
    lsum ((List.range' a n).map fun p => if p = k then 1 else 0) = 0 := by
  intro n
  induction n with
  | zero => intro a k _; rfl
  | succ n ih =>
    intro a k hk
    have hne : a ≠ k := by omega
    have := ih (a + 1) k (by omega)
    simp only [lsum] at this ⊢
    rw [List.range'_succ, List.map_cons, List.sum_cons, ite_eq_right hne, this]

/-- BladeCompleteness.v `lsum_ind_in`. -/
theorem lsum_ind_in : ∀ (n a k : ℕ), (a ≤ k ∧ k < a + n) →
    lsum ((List.range' a n).map fun p => if p = k then 1 else 0) = 1 := by
  intro n
  induction n with
  | zero => intro a k hk; omega
  | succ n ih =>
    intro a k hk
    by_cases e : a = k
    · subst e
      have := lsum_ind_out n (a + 1) a (by omega)
      simp only [lsum] at this ⊢
      rw [List.range'_succ, List.map_cons, List.sum_cons, ite_eq_left rfl, this]
    · have := ih (a + 1) k (by omega)
      simp only [lsum] at this ⊢
      rw [List.range'_succ, List.map_cons, List.sum_cons, ite_eq_right e, this]

/-- BladeCompleteness.v `perm_pair`: `s` permutes `[0, r)`, with explicit two-sided inverse
`s'`. -/
def perm_pair (r : ℕ) (s s' : ℕ → ℕ) : Prop :=
  (∀ p, p < r → s p < r) ∧ (∀ p, p < r → s' p < r) ∧
    (∀ p, p < r → s' (s p) = p) ∧ (∀ p, p < r → s (s' p) = p)

/-- BladeCompleteness.v `fsum`: the maximally symmetric kernel, the sum of the argument
tuple. -/
def fsum (r : ℕ) (v : ℕ → ℕ) : ℕ := lsum ((List.range' 0 r).map v)

/-- BladeCompleteness.v `fsum_ext`: `fsum` reads only positions below `r`. -/
theorem fsum_ext (r : ℕ) (v v' : ℕ → ℕ) (h : ∀ p, p < r → v p = v' p) : fsum r v = fsum r v' := by
  unfold fsum
  congr 1
  refine List.map_congr_left fun a ha => h a ?_
  have := List.mem_range'_1.mp ha
  omega

/-- BladeCompleteness.v `map_s_perm`. -/
theorem map_s_perm (r : ℕ) (s s' : ℕ → ℕ) (hp : perm_pair r s s') :
    ((List.range' 0 r).map s).Perm (List.range' 0 r) := by
  obtain ⟨hs, hs', hi1, hi2⟩ := hp
  have hnd : ((List.range' 0 r).map s).Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range'
    intro x hx y hy e
    have hx' := List.mem_range'_1.mp hx
    have hy' := List.mem_range'_1.mp hy
    rw [← hi1 x (by omega), e, hi1 y (by omega)]
  refine (List.perm_ext_iff_of_nodup hnd List.nodup_range').mpr fun x => ?_
  simp only [List.mem_map, List.mem_range'_1]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have := hs p (by omega)
    omega
  · intro hx
    have := hs' x (by omega)
    exact ⟨s' x, by omega, hi2 x (by omega)⟩

/-- BladeCompleteness.v `fsum_max_symmetric`: `fsum` is invariant under every position
permutation. -/
theorem fsum_max_symmetric (r : ℕ) (s s' : ℕ → ℕ) (hp : perm_pair r s s') (v : ℕ → ℕ) :
    fsum r (fun p => v (s p)) = fsum r v := by
  unfold fsum lsum
  have h : (List.range' 0 r).map (fun p => v (s p)) = ((List.range' 0 r).map s).map v := by
    rw [List.map_map]
    rfl
  rw [h]
  exact ((map_s_perm r s s' hp).map v).sum_eq

/-- BladeCompleteness.v `stab_violation_core`: the core counterexample, in `fsum` form. -/
theorem stab_violation_core (r : ℕ) (B : ℕ → ℕ) (s s' : ℕ → ℕ) (hp : perm_pair r s s')
    (p0 : ℕ) (hp0 : p0 < r) (hviol : B (s p0) ≠ B p0) :
    ∃ (D : ℕ → ℕ → ℕ) (ix : ℕ → ℕ),
      fsum r (fun p => D (B p) (ix (s p))) ≠ fsum r (fun p => D (B p) (ix p)) := by
  obtain ⟨hs, _, hi1, _⟩ := hp
  refine ⟨fun a i => if a = B (s p0) then i else 0, fun q => if q = s p0 then 1 else 0, ?_⟩
  have hR : fsum r (fun p => if B p = B (s p0) then (if p = s p0 then 1 else 0) else 0) = 1 := by
    have hfun : (fun p => if B p = B (s p0) then (if p = s p0 then 1 else 0) else 0) =
        fun p => if p = s p0 then 1 else 0 := by
      funext p
      by_cases e : p = s p0
      · subst e
        simp
      · simp [e]
    rw [hfun]
    exact lsum_ind_in r 0 (s p0) ⟨Nat.zero_le _, by have := hs p0 hp0; omega⟩
  have hL : fsum r (fun p => if B p = B (s p0) then (if s p = s p0 then 1 else 0) else 0) = 0 := by
    refine lsum_zero_all _ _ fun p hp => ?_
    have hp' := List.mem_range'_1.mp hp
    by_cases eB : B p = B (s p0)
    · by_cases eS : s p = s p0
      · exfalso
        have ep : p = p0 := by rw [← hi1 p (by omega), eS, hi1 p0 hp0]
        subst ep
        exact hviol eB.symm
      · simp [eS]
    · simp [eB]
  show fsum r (fun p => if B p = B (s p0) then (if s p = s p0 then 1 else 0) else 0) ≠
    fsum r (fun p => if B p = B (s p0) then (if p = s p0 then 1 else 0) else 0)
  rw [hR, hL]
  decide

/-- BladeCompleteness.v `stab_violation_detected`: the stabilizer condition is necessary; even
the maximally symmetric kernel detects a violation. -/
theorem stab_violation_detected (r : ℕ) (B : ℕ → ℕ) (s s' : ℕ → ℕ) (hp : perm_pair r s s')
    (p0 : ℕ) (hp0 : p0 < r) (hviol : B (s p0) ≠ B p0) :
    ∃ (D : ℕ → ℕ → ℕ) (ix : ℕ → ℕ),
      Out (fsum r) B D (fun p => ix (s p)) ≠ Out (fsum r) B D ix :=
  stab_violation_core r B s s' hp p0 hp0 hviol

/-- BladeCompleteness.v `kernel_invariance_necessary`: a kernel not invariant under `s` is
distinguished by free data. Holds for any kernel and any `s`. -/
theorem kernel_invariance_necessary (B : ℕ → ℕ) {T U : Type} (f : (ℕ → T) → U) (s : ℕ → ℕ)
    (h : ∃ v : ℕ → T, f (fun p => v (s p)) ≠ f v) :
    ∃ (D : ℕ → ℕ → T) (ix : ℕ → ℕ),
      Out f B D (fun p => ix (s p)) ≠ Out f B D ix := by
  obtain ⟨v, hv⟩ := h
  exact ⟨fun _ i => v i, fun q => q, hv⟩

/-- BladeCompleteness.v `license_exactness`: for the maximally symmetric kernel the uniformly
licensed permutations are exactly the stabilizer. -/
theorem license_exactness (r : ℕ) (B : ℕ → ℕ) (s s' : ℕ → ℕ) (hp : perm_pair r s s') :
    (∀ (D : ℕ → ℕ → ℕ) (ix : ℕ → ℕ),
        Out (fsum r) B D (fun p => ix (s p)) = Out (fsum r) B D ix) ↔ stabilizes r B s := by
  constructor
  · intro hlic p0 hp0
    by_contra hN
    obtain ⟨D, ix, hne⟩ := stab_violation_detected r B s s' hp p0 hp0 hN
    exact hne (hlic D ix)
  · intro hstab D ix
    exact output_symmetry_soundness r (fsum r) (fsum_ext r) B D s
      (fsum_max_symmetric r s s' hp) hstab ix

end Blade.Completeness
