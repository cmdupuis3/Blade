module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import BladeProofs.Binomial
public import BladeProofs.Summary
public import BladeProofs.MomentClosure
public import BladeProofs.RankBound
public import BladeProofs.Descartes
public import BladeProofs.RankDomain
public import BladeProofs.Prouhet
public import BladeProofs.Newton
public import BladeProofs.Reals.SmoothRank

/-!
# reals/BladeRealCollision.v: P8 at its own threshold `N ≥ d r`, over the reals

* `EN_sign_change`: `prod (1 - Y / rt i)`, for increasing positive roots `rt`, changes sign between
  consecutive test points.
* `perturbed_roots`: the coefficient of `Y ^ m` moved by a small `t` leaves every one of those signs,
  so the intermediate value theorem returns `N` real roots, one in each interval.
* `ideal_partner`: every array of distinct positive reals has a partner of the same extent that
  agrees with it on `p_0 .. p_(m-1)` and differs on `p_m`.
* `closure_refused_R_at_point`, `power_never_closes_R_at_threshold`,
  `closure_refused_R_at_threshold`.

Encoding. `INR` is the cast, `continuity` is Mathlib's `Continuous`, `/ x` is `x⁻¹`; `Rrpow t d` is
`t ^ d`. The section variable `rt` is an argument; its hypotheses `rt_pos` and `rt_incr` are
arguments of the theorems that use them. The file declares no axiom of its own: the three it lists
are those of Rocq's real numbers.
-/

@[expose] public noncomputable section

namespace Blade.Reals.RealCollision

open Blade.MomentClosure Blade.Prouhet Blade.Newton

/-! ## Part A. Continuity; three finite-choice facts -/

/-- reals/BladeRealCollision.v `peval_continuous`. -/
theorem peval_continuous (l : List ℝ) : Continuous fun Y => peval l Y := by
  induction l with
  | nil => exact continuous_const
  | cons c l ih => exact continuous_const.add (continuous_id.mul ih)

/-- reals/BladeRealCollision.v `finite_choice`. -/
theorem finite_choice (n : ℕ) (P : ℕ → ℝ → Prop) (h : ∀ j, j < n → ∃ z, P j z) :
    ∃ f : ℕ → ℝ, ∀ j, j < n → P j (f j) := by
  classical
  exact ⟨fun j => if hj : j < n then (h j hj).choose else 0, fun j hj => by
    simpa only [hj, dite_true] using (h j hj).choose_spec⟩

/-- reals/BladeRealCollision.v `finite_lower`. -/
theorem finite_lower (n : ℕ) (f : ℕ → ℝ) (h : ∀ j, j < n → 0 < f j) :
    ∃ b, 0 < b ∧ ∀ j, j < n → b ≤ f j := by
  induction n with
  | zero => exact ⟨1, one_pos, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ n ih =>
    obtain ⟨b, hb, hle⟩ := ih fun j hj => h j (by omega)
    refine ⟨min b (f n), lt_min hb (h n (by omega)), fun j hj => ?_⟩
    by_cases e : j = n
    · exact e ▸ min_le_right _ _
    · exact (min_le_left _ _).trans (hle j (by omega))

/-- reals/BladeRealCollision.v `finite_upper`. -/
theorem finite_upper (n : ℕ) (f : ℕ → ℝ) : ∃ M, 0 ≤ M ∧ ∀ j, j < n → f j ≤ M := by
  induction n with
  | zero => exact ⟨0, le_rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ n ih =>
    obtain ⟨M, hM, hle⟩ := ih
    refine ⟨max M (f n), hM.trans (le_max_left _ _), fun j hj => ?_⟩
    by_cases e : j = n
    · exact e ▸ le_max_right _ _
    · exact (hle j (by omega)).trans (le_max_left _ _)

/-! ## Part B. The base polynomial and its signs -/

/-- reals/BladeRealCollision.v `lstN`: the first `N` values, last first. -/
def lstN (f : ℕ → ℝ) : ℕ → List ℝ
  | 0 => []
  | n + 1 => f n :: lstN f n

/-- reals/BladeRealCollision.v `lstN_length`. -/
theorem lstN_length (f : ℕ → ℝ) (N : ℕ) : (lstN f N).length = N := by
  induction N with
  | zero => rfl
  | succ N ih => rw [lstN, List.length_cons, ih]

/-- reals/BladeRealCollision.v `In_lstN`. -/
theorem In_lstN (f : ℕ → ℝ) (N j : ℕ) (hj : j < N) : f j ∈ lstN f N := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [lstN, List.mem_cons]
    by_cases e : j = N
    · exact Or.inl (by rw [e])
    · exact Or.inr (ih (by omega))

/-- reals/BladeRealCollision.v `lstN_In`. -/
theorem lstN_In (f : ℕ → ℝ) (N : ℕ) (z : ℝ) (hz : z ∈ lstN f N) : ∃ j, j < N ∧ z = f j := by
  induction N with
  | zero => simp [lstN] at hz
  | succ N ih =>
    rw [lstN, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨N, by omega, rfl⟩
    · obtain ⟨j, hj, e⟩ := ih hz
      exact ⟨j, by omega, e⟩

/-- reals/BladeRealCollision.v `NoDup_lstN`. -/
theorem NoDup_lstN (f : ℕ → ℝ) (N : ℕ) (hmono : ∀ i j, i < j → j < N → f i < f j) :
    (lstN f N).Nodup := by
  induction N with
  | zero => exact List.nodup_nil
  | succ N ih =>
    refine List.nodup_cons.mpr ⟨fun hin => ?_, ih fun i j hij hj => hmono i j hij (by omega)⟩
    obtain ⟨j, hj, e⟩ := lstN_In f N _ hin
    exact (hmono j N hj (by omega)).ne' e

/-- reals/BladeRealCollision.v `rt_mono`. -/
theorem rt_mono (rt : ℕ → ℝ) (rt_incr : ∀ i, rt i < rt (i + 1)) (a b : ℕ) (h : a ≤ b) :
    rt a ≤ rt b :=
  (strictMono_nat_of_lt_succ rt_incr).monotone h

/-- reals/BladeRealCollision.v `xN`: the reciprocal of a root. -/
def xN (rt : ℕ → ℝ) (i : ℕ) : ℝ := (rt i)⁻¹

/-- reals/BladeRealCollision.v `EN`: `prod (1 - Y / rt i)`, through its coefficient list. -/
def EN (rt : ℕ → ℝ) (N : ℕ) (Y : ℝ) : ℝ := peval (elist (lstN (xN rt) N)) Y

/-- reals/BladeRealCollision.v `EN_0`. -/
theorem EN_0 (rt : ℕ → ℝ) (Y : ℝ) : EN rt 0 Y = 1 := by simp [EN, lstN, elist, peval]

/-- reals/BladeRealCollision.v `EN_S`. -/
theorem EN_S (rt : ℕ → ℝ) (n : ℕ) (Y : ℝ) :
    EN rt (n + 1) Y = EN rt n Y * (1 - xN rt n * Y) := peval_elist_cons _ _ _

/-- reals/BladeRealCollision.v `tau`: test points, below the first root and then between
consecutive roots. -/
def tau (rt : ℕ → ℝ) : ℕ → ℝ
  | 0 => rt 0 / 2
  | j + 1 => (rt j + rt (j + 1)) / 2

section Roots

variable (rt : ℕ → ℝ) (rt_pos : ∀ i, 0 < rt i) (rt_incr : ∀ i, rt i < rt (i + 1))

include rt_pos rt_incr in
/-- reals/BladeRealCollision.v `tau_below`. -/
theorem tau_below (j : ℕ) : tau rt j < rt j := by
  cases j with
  | zero =>
    have := rt_pos 0
    rw [tau]
    linarith
  | succ j =>
    have := rt_incr j
    rw [tau]
    linarith

include rt_incr in
/-- reals/BladeRealCollision.v `tau_above`. -/
theorem tau_above (j : ℕ) : rt j < tau rt (j + 1) := by
  have := rt_incr j
  rw [tau]
  linarith

include rt_pos rt_incr in
/-- reals/BladeRealCollision.v `tau_lt`. -/
theorem tau_lt (i j : ℕ) (h : j ≤ i) : tau rt j < rt i :=
  (tau_below rt rt_pos rt_incr j).trans_le (rt_mono rt rt_incr j i h)

include rt_incr in
/-- reals/BladeRealCollision.v `tau_gt`. -/
theorem tau_gt (i j : ℕ) (h : i + 1 ≤ j) : rt i < tau rt j := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  exact (rt_mono rt rt_incr i j (by omega)).trans_lt (tau_above rt rt_incr j)

include rt_pos rt_incr in
/-- reals/BladeRealCollision.v `tau_le`. -/
theorem tau_le (a b : ℕ) (h : a ≤ b) : tau rt a ≤ tau rt b :=
  monotone_nat_of_le_succ (fun n =>
    ((tau_below rt rt_pos rt_incr n).trans (tau_above rt rt_incr n)).le) h

include rt_pos rt_incr in
/-- reals/BladeRealCollision.v `tau_pos`. -/
theorem tau_pos (j : ℕ) : 0 < tau rt j := by
  have h := tau_le rt rt_pos rt_incr 0 j (Nat.zero_le j)
  have := rt_pos 0
  rw [tau] at h
  linarith

include rt_pos in
/-- reals/BladeRealCollision.v `factor_pos`. -/
theorem factor_pos (i : ℕ) (t : ℝ) (h : t < rt i) : 0 < 1 - xN rt i * t := by
  have hp := rt_pos i
  rw [xN, sub_pos, inv_mul_lt_iff₀ hp, mul_one]
  exact h

include rt_pos in
/-- reals/BladeRealCollision.v `factor_neg`. -/
theorem factor_neg (i : ℕ) (t : ℝ) (h : rt i < t) : 1 - xN rt i * t < 0 := by
  have hp := rt_pos i
  rw [xN, sub_neg, lt_inv_mul_iff₀ hp, mul_one]
  exact h

include rt_pos in
/-- reals/BladeRealCollision.v `EN_same_side`: beyond every root so far, all factors are negative
together. -/
theorem EN_same_side (n : ℕ) (a b : ℝ) (ha : ∀ i, i < n → rt i < a)
    (hb : ∀ i, i < n → rt i < b) : 0 < EN rt n a * EN rt n b := by
  induction n with
  | zero =>
    rw [EN_0, EN_0]
    norm_num
  | succ n ih =>
    have h1 := ih (fun i hi => ha i (by omega)) fun i hi => hb i (by omega)
    have h2 := mul_pos_of_neg_of_neg (factor_neg rt rt_pos n a (ha n (by omega)))
      (factor_neg rt rt_pos n b (hb n (by omega)))
    rw [EN_S, EN_S, mul_mul_mul_comm]
    exact mul_pos h1 h2

include rt_pos rt_incr in
/-- reals/BladeRealCollision.v `EN_sign_change`. -/
theorem EN_sign_change (N j : ℕ) (hj : j < N) :
    EN rt N (tau rt j) * EN rt N (tau rt (j + 1)) < 0 := by
  induction N with
  | zero => omega
  | succ n ih =>
    rw [EN_S, EN_S, mul_mul_mul_comm]
    by_cases e : j = n
    · subst e
      refine mul_neg_of_pos_of_neg (EN_same_side rt rt_pos j _ _
        (fun i hi => tau_gt rt rt_incr i j (by omega))
        fun i hi => tau_gt rt rt_incr i (j + 1) (by omega)) ?_
      exact mul_neg_of_pos_of_neg
        (factor_pos rt rt_pos j _ (tau_lt rt rt_pos rt_incr j j le_rfl))
        (factor_neg rt rt_pos j _ (tau_gt rt rt_incr j (j + 1) le_rfl))
    · exact mul_neg_of_neg_of_pos (ih (by omega))
        (mul_pos (factor_pos rt rt_pos n _ (tau_lt rt rt_pos rt_incr n j (by omega)))
          (factor_pos rt rt_pos n _ (tau_lt rt rt_pos rt_incr n (j + 1) (by omega))))

include rt_pos rt_incr in
/-- reals/BladeRealCollision.v `EN_tau_nonzero`. -/
theorem EN_tau_nonzero (N j : ℕ) (hN : 1 ≤ N) (hj : j ≤ N) : EN rt N (tau rt j) ≠ 0 := by
  intro e
  by_cases h : j = N
  · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    have := EN_sign_change rt rt_pos rt_incr (n + 1) n (by omega)
    rw [h] at e
    rw [e, mul_zero] at this
    exact lt_irrefl _ this
  · have := EN_sign_change rt rt_pos rt_incr N j (by omega)
    rw [e, zero_mul] at this
    exact lt_irrefl _ this

omit rt_pos rt_incr rt in
/-- reals/BladeRealCollision.v `sign_stable`: a perturbation smaller than half the size of two
values of opposite sign leaves them of opposite sign. -/
theorem sign_stable (A B pa pb beta : ℝ) (hb : 0 < beta) (hA : beta ≤ |A|) (hB : beta ≤ |B|)
    (hpa : |pa| ≤ beta / 2) (hpb : |pb| ≤ beta / 2) (hAB : A * B < 0) :
    (A + pa) * (B + pb) < 0 := by
  rw [abs_le] at hpa hpb
  rcases mul_neg_iff.mp hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_pos h1] at hA
    rw [abs_of_neg h2] at hB
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  · rw [abs_of_neg h1] at hA
    rw [abs_of_pos h2] at hB
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith)

/-! ## Part C. The perturbed polynomial has `N` real roots -/

omit rt_pos rt_incr rt in
/-- A continuous function with values of opposite sign at `a ≤ b` has a root strictly between. -/
theorem root_between (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ) (hab : a ≤ b)
    (h : f a * f b < 0) : ∃ z, (a < z ∧ z < b) ∧ f z = 0 := by
  rcases mul_neg_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨z, hz, e⟩ := intermediate_value_Ioo' hab hf.continuousOn ⟨h2, h1⟩
    exact ⟨z, hz, e⟩
  · obtain ⟨z, hz, e⟩ := intermediate_value_Ioo hab hf.continuousOn ⟨h1, h2⟩
    exact ⟨z, hz, e⟩

include rt_pos rt_incr in
/-- reals/BladeRealCollision.v `perturbed_roots`. -/
theorem perturbed_roots (N m : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    ∃ (t : ℝ) (rho : ℕ → ℝ), 0 < t ∧
      (∀ j, j < N → tau rt j < rho j ∧ rho j < tau rt (j + 1)) ∧
      (∀ j, j < N → peval (bump m t (elist (lstN (xN rt) N))) (rho j) = 0) := by
  obtain ⟨beta, hbeta, hlow⟩ := finite_lower (N + 1) (fun j => |EN rt N (tau rt j)|)
    fun j hj => abs_pos.mpr (EN_tau_nonzero rt rt_pos rt_incr N j (by omega) (by omega))
  obtain ⟨M, hM, hup⟩ := finite_upper (N + 1) fun j => |tau rt j ^ m|
  obtain ⟨t, ht, hte⟩ : ∃ t, 0 < t ∧ t * (M + 1) = beta / 2 :=
    ⟨beta / 2 / (M + 1), by positivity, by field_simp⟩
  have hEt : ∀ Y, peval (bump m t (elist (lstN (xN rt) N))) Y = EN rt N Y + t * Y ^ m :=
    fun Y => peval_bump m t _ Y
  have hpert : ∀ j, j ≤ N → |t * tau rt j ^ m| ≤ beta / 2 := by
    intro j hj
    have h1 := hup j (by omega)
    have h2 := mul_le_mul_of_nonneg_left h1 ht.le
    rw [abs_mul, abs_of_pos ht]
    linarith
  obtain ⟨rho, hrho⟩ := finite_choice N (fun j z => (tau rt j < z ∧ z < tau rt (j + 1)) ∧
    peval (bump m t (elist (lstN (xN rt) N))) z = 0) fun j hj => by
      refine root_between _ (peval_continuous _) _ _
        (tau_le rt rt_pos rt_incr j (j + 1) (by omega)) ?_
      rw [hEt, hEt]
      exact sign_stable _ _ _ _ beta hbeta (hlow j (by omega)) (hlow (j + 1) (by omega))
        (hpert j (by omega)) (hpert (j + 1) (by omega)) (EN_sign_change rt rt_pos rt_incr N j hj)
  exact ⟨t, rho, ht, fun j hj => (hrho j hj).1, fun j hj => (hrho j hj).2⟩

/-! ## Part D. Ideal pairs over `ℝ`, at every extent -/

include rt_pos rt_incr in
/-- reals/BladeRealCollision.v `ideal_partner`: every array of distinct positive reals has a
partner of the same extent that agrees with it on `p_0 .. p_(m-1)` and differs on `p_m`. -/
theorem ideal_partner (m N : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    ∃ ys : List ℝ, ys.length = N ∧ (∀ k, k < m → psum k (lstN (xN rt) N) = psum k ys) ∧
      psum m (lstN (xN rt) N) ≠ psum m ys := by
  obtain ⟨t, rho, ht, hint, hroot⟩ := perturbed_roots rt rt_pos rt_incr N m hm1 hmN
  have hpos : ∀ j, j < N → 0 < rho j := fun j hj =>
    (tau_pos rt rt_pos rt_incr j).trans (hint j hj).1
  refine ⟨lstN (fun j => (rho j)⁻¹) N, lstN_length _ _, ?_⟩
  refine ideal_pair_from_bump _ _ m t hm1 (by rw [lstN_length, lstN_length]) ht.ne' ?_
  refine coefficients_from_values _ _ (0 :: lstN rho N) ?_ ?_ ?_ ?_
  · refine List.nodup_cons.mpr ⟨fun hin => ?_, NoDup_lstN rho N fun i j hij hj => ?_⟩
    · obtain ⟨j, hj, e⟩ := lstN_In rho N 0 hin
      exact (hpos j hj).ne e
    · exact ((hint i (by omega)).2.trans_le
        (tau_le rt rt_pos rt_incr (i + 1) j (by omega))).trans (hint j hj).1
  · rw [elist_length, List.length_cons, lstN_length, lstN_length]
  · rw [bump_length m t _ (by rw [elist_length, lstN_length]; omega), elist_length,
      List.length_cons, lstN_length, lstN_length]
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [peval_elist_zero, peval_bump, peval_elist_zero, zero_pow (by omega), mul_zero, add_zero]
    · obtain ⟨j, hj, rfl⟩ := lstN_In rho N a ha
      rw [hroot j hj]
      exact peval_elist_root _ (rho j)⁻¹ _ (In_lstN (fun j => (rho j)⁻¹) N j hj)
        (inv_mul_cancel₀ (hpos j hj).ne')

end Roots

/-! ## Part E. P8, negative half, at the threshold `N ≥ d r` -/

/-- reals/BladeRealCollision.v `closure_refused_R_at_point`: at any array of distinct positive
reals where the leading coefficient is nonzero, no function of the first `r` power sums closes the
update, for `N ≥ d r`. -/
theorem closure_refused_R_at_point (rt : ℕ → ℝ) (d r N : ℕ) (a : ℕ → List ℝ → ℝ)
    (hpos : ∀ i, 0 < rt i) (hincr : ∀ i, rt i < rt (i + 1)) (hd : 2 ≤ d) (hr : 1 ≤ r)
    (hN : d * r ≤ N) (hlead : a d (qr r (lstN (xN rt) N)) ≠ 0) (G : Unit → List ℝ → List ℝ) :
    ¬∀ u y, y.length = N → qr r (Fgen d r a y) = G u (qr r y) := by
  obtain ⟨ys, hy, heq, hne⟩ := ideal_partner rt hpos hincr (d * r) N (by nlinarith) hN
  exact closure_refused_at_collision d r N a (lstN (xN rt) N) ys hd hr (lstN_length _ N) hy heq hne
    hlead G

/-- reals/BladeRealCollision.v `harmonic_roots`. -/
theorem harmonic_roots :
    (∀ i : ℕ, (0 : ℝ) < ((i + 1 : ℕ) : ℝ)) ∧
      (∀ i : ℕ, ((i + 1 : ℕ) : ℝ) < ((i + 1 + 1 : ℕ) : ℝ)) :=
  ⟨fun i => by positivity, fun i => by exact_mod_cast Nat.lt_succ_self (i + 1)⟩

/-- reals/BladeRealCollision.v `power_never_closes_R_at_threshold`. -/
theorem power_never_closes_R_at_threshold (d r N : ℕ) (hd : 2 ≤ d) (hr : 1 ≤ r)
    (hN : d * r ≤ N) (G : Unit → List ℝ → List ℝ) :
    ¬∀ u y, y.length = N → qr r (y.map fun t => t ^ d) = G u (qr r y) := by
  obtain ⟨ys, hy, heq, hne⟩ := ideal_partner (fun i => ((i + 1 : ℕ) : ℝ)) harmonic_roots.1
    harmonic_roots.2 (d * r) N (by nlinarith) hN
  exact power_refused_at_collision d r N _ ys hd hr (lstN_length _ N) hy heq hne G

/-- reals/BladeRealCollision.v `closure_refused_R_at_threshold`: whenever the leading coefficient
vanishes nowhere. -/
theorem closure_refused_R_at_threshold (d r N : ℕ) (a : ℕ → List ℝ → ℝ) (hd : 2 ≤ d)
    (hr : 1 ≤ r) (hN : d * r ≤ N) (hlead : ∀ z, a d z ≠ 0) (G : Unit → List ℝ → List ℝ) :
    ¬∀ u y, y.length = N → qr r (Fgen d r a y) = G u (qr r y) :=
  closure_refused_R_at_point (fun i => ((i + 1 : ℕ) : ℝ)) d r N a harmonic_roots.1
    harmonic_roots.2 hd hr hN (hlead _) G

end Blade.Reals.RealCollision
