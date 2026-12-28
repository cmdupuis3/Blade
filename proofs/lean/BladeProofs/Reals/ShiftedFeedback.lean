module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import BladeProofs.Binomial
public import BladeProofs.Summary
public import BladeProofs.MomentClosure
public import BladeProofs.ShiftedMoments

/-!
# reals/BladeShiftedFeedback.v: the float contract when the coefficient reads the summary

`BladeShiftedRounding.v` takes the coefficients from the input. Here the multiplier `a` is computed
from the moments, by the float program from its own rounded moments. The shift's update never
enters the moments (`M_k' = a^k M_k`), so the moments are a closed feedback loop.

* Part A: log-relative error `rcl l xh x`, that is `xh = θ x` with `exp (-l) ≤ θ ≤ exp l`.
  Products add, powers scale, reciprocals keep, square roots halve; a sum of nonnegative terms
  keeps the worst.
* Part B: one rounding costs `lu u = -ln (1 - u)`; the coefficient `fl(g / fl(sqrt M_2))`.
* Part C: `feedback_bound`: after `T` steps the float moments are within `rad T`, under the
  stability hypothesis `alpha_stable`. `rad` is a worst-case upper bound, not a proved cost.
* Parts D, E: against the true particle system; the normalized ensemble.
* Part F: mixed relative and absolute seeds (`mcl`).
* Part G: under `g / sqrt M_2` the float `M_2` stays within `6 lu` of `g^2` and every other
  moment's radius is linear in `T`; no divisor or radicand leaves its domain.

The standard rounding model is the hypothesis `rnd_rel` of each theorem that uses it.

Encoding: the section variables are arguments (those that a later one determines are implicit).
`a / b` written `a * / b` in Rocq is `a * b⁻¹`; both libraries have `/ 0 = 0` and `sqrt x = 0` for
`x ≤ 0`. Rocq's `ln` is 0 on `x ≤ 0` and Mathlib's `Real.log` is not, so `ln` is `rln`, which is
Rocq's function on every argument. Two section hypotheses are not needed: `1 ≤ r`, and
`alpha_ext` (that `alpha` reads only `M_1 .. M_r`), which the Rocq proofs use where Lean has
function extensionality.
-/

@[expose] public noncomputable section

namespace Blade.Reals.ShiftedFeedback

open Blade.MomentClosure Blade.ShiftedMoments
open Real (exp)

/-- Rocq's `ln` on `ℝ`: the logarithm of a positive number, 0 elsewhere. -/
def rln (x : ℝ) : ℝ := if 0 < x then Real.log x else 0

theorem rln_of_pos {x : ℝ} (h : 0 < x) : rln x = Real.log x := ite_eq_left h

theorem exp_rln {x : ℝ} (h : 0 < x) : exp (rln x) = x := by rw [rln_of_pos h, Real.exp_log h]

theorem exp_neg_rln {x : ℝ} (h : 0 < x) : exp (-rln x) = x⁻¹ := by rw [Real.exp_neg, exp_rln h]

/-! ## Part A. Log-relative error -/

/-- reals/BladeShiftedFeedback.v `rcl`: `xh = θ x` with `exp (-l) ≤ θ ≤ exp l`. -/
def rcl (l xh x : ℝ) : Prop := ∃ th, xh = th * x ∧ exp (-l) ≤ th ∧ th ≤ exp l

/-- reals/BladeShiftedFeedback.v `rcl_refl`. -/
theorem rcl_refl (x : ℝ) : rcl 0 x x := ⟨1, by ring, by simp, by simp⟩

/-- reals/BladeShiftedFeedback.v `rcl_eq`. -/
theorem rcl_eq (xh x : ℝ) (H : rcl 0 xh x) : xh = x := by
  obtain ⟨th, e, b1, b2⟩ := H
  rw [neg_zero, Real.exp_zero] at b1
  rw [Real.exp_zero] at b2
  rw [e, le_antisymm b2 b1, one_mul]

/-- reals/BladeShiftedFeedback.v `rcl_mono`. -/
theorem rcl_mono (l l' xh x : ℝ) (Hl : l ≤ l') (H : rcl l xh x) : rcl l' xh x := by
  obtain ⟨th, e, b1, b2⟩ := H
  exact ⟨th, e, (Real.exp_le_exp.2 (neg_le_neg Hl)).trans b1, b2.trans (Real.exp_le_exp.2 Hl)⟩

/-- reals/BladeShiftedFeedback.v `factor_mul`: two log-bounded factors multiply into one. -/
theorem factor_mul (l1 l2 t1 t2 : ℝ) (B1 : exp (-l1) ≤ t1 ∧ t1 ≤ exp l1)
    (B2 : exp (-l2) ≤ t2 ∧ t2 ≤ exp l2) :
    exp (-(l1 + l2)) ≤ t1 * t2 ∧ t1 * t2 ≤ exp (l1 + l2) := by
  have p1 := Real.exp_pos (-l1)
  have p2 := Real.exp_pos (-l2)
  rw [neg_add, Real.exp_add, Real.exp_add]
  exact ⟨mul_le_mul B1.1 B2.1 p2.le (p1.le.trans B1.1),
    mul_le_mul B1.2 B2.2 (p2.le.trans B2.1) (Real.exp_pos _).le⟩

/-- reals/BladeShiftedFeedback.v `rcl_mul`. -/
theorem rcl_mul (l1 l2 yh y zh z : ℝ) (H1 : rcl l1 yh y) (H2 : rcl l2 zh z) :
    rcl (l1 + l2) (yh * zh) (y * z) := by
  obtain ⟨t1, rfl, b1⟩ := H1
  obtain ⟨t2, rfl, b2⟩ := H2
  exact ⟨t1 * t2, by ring, factor_mul l1 l2 t1 t2 b1 b2⟩

/-- reals/BladeShiftedFeedback.v `rcl_trans`: approximating an approximation. -/
theorem rcl_trans (l1 l2 zh yh x : ℝ) (H1 : rcl l1 zh yh) (H2 : rcl l2 yh x) :
    rcl (l1 + l2) zh x := by
  obtain ⟨t1, rfl, b1⟩ := H1
  obtain ⟨t2, rfl, b2⟩ := H2
  exact ⟨t1 * t2, by ring, factor_mul l1 l2 t1 t2 b1 b2⟩

/-- reals/BladeShiftedFeedback.v `rcl_rel`: a log-relative error as an ordinary relative error. -/
theorem rcl_rel (l xh x : ℝ) (_Hl : 0 ≤ l) (H : rcl l xh x) :
    |xh - x| ≤ (exp l - 1) * |x| := by
  obtain ⟨th, rfl, b1, b2⟩ := H
  have h := Real.one_le_cosh l
  rw [Real.cosh_eq] at h
  rw [← sub_one_mul, abs_mul]
  refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg x) <;> linarith

/-- reals/BladeShiftedFeedback.v `rcl_pow`. -/
theorem rcl_pow (l xh x : ℝ) (p : ℕ) (H : rcl l xh x) : rcl ((p : ℝ) * l) (xh ^ p) (x ^ p) := by
  induction p with
  | zero => simpa using rcl_refl 1
  | succ p ih =>
    have h := rcl_mul _ _ _ _ _ _ H ih
    rw [pow_succ', pow_succ', Nat.cast_succ, show ((p : ℝ) + 1) * l = l + p * l by ring]
    exact h

/-- reals/BladeShiftedFeedback.v `rcl_nonneg`. -/
theorem rcl_nonneg (l xh x : ℝ) (H : rcl l xh x) : 0 ≤ l := by
  obtain ⟨th, -, b1, b2⟩ := H
  have := Real.exp_le_exp.1 (b1.trans b2)
  linarith

/-- reals/BladeShiftedFeedback.v `exp_ge1`. -/
theorem exp_ge1 (l : ℝ) (H : 0 ≤ l) : 1 ≤ exp l ∧ exp (-l) ≤ 1 :=
  ⟨Real.one_le_exp H, Real.exp_le_one_iff.2 (by linarith)⟩

theorem rcl_zero_right (l : ℝ) (Hl : 0 ≤ l) : rcl l 0 0 :=
  ⟨1, by ring, (exp_ge1 l Hl).2, (exp_ge1 l Hl).1⟩

/-- reals/BladeShiftedFeedback.v `rcl_inv`. -/
theorem rcl_inv (l xh x : ℝ) (H : rcl l xh x) : rcl l xh⁻¹ x⁻¹ := by
  obtain ⟨th, rfl, b1, b2⟩ := H
  have p := Real.exp_pos (-l)
  refine ⟨th⁻¹, mul_inv _ _, ?_, ?_⟩
  · rw [Real.exp_neg]
    exact inv_anti₀ (p.trans_le b1) b2
  · rw [← neg_neg l, Real.exp_neg (-l)]
    exact inv_anti₀ p b1

/-- reals/BladeShiftedFeedback.v `rcl_add_pos`: a sum of nonnegative terms is no worse than its
worst term. -/
theorem rcl_add_pos (l1 l2 ah a bh b : ℝ) (Ha : 0 ≤ a) (Hb : 0 ≤ b) (H1 : rcl l1 ah a)
    (H2 : rcl l2 bh b) : rcl (max l1 l2) (ah + bh) (a + b) := by
  have N := (rcl_nonneg _ _ _ H1).trans (le_max_left l1 l2)
  obtain ⟨t1, rfl, b1, c1⟩ := rcl_mono _ _ _ _ (le_max_left l1 l2) H1
  obtain ⟨t2, rfl, b2, c2⟩ := rcl_mono _ _ _ _ (le_max_right l1 l2) H2
  rcases (add_nonneg Ha Hb).eq_or_lt with h | h
  · obtain rfl : a = 0 := by linarith
    obtain rfl : b = 0 := by linarith
    simpa using rcl_zero_right _ N
  · refine ⟨(t1 * a + t2 * b) / (a + b), (div_mul_cancel₀ _ h.ne').symm, ?_, ?_⟩
    · rw [le_div_iff₀ h, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right b1 Ha) (mul_le_mul_of_nonneg_right b2 Hb)
    · rw [div_le_iff₀ h, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right c1 Ha) (mul_le_mul_of_nonneg_right c2 Hb)

/-- reals/BladeShiftedFeedback.v `rcl_sqrt`. -/
theorem rcl_sqrt (l xh x : ℝ) (H : rcl l xh x) : rcl (l / 2) (√xh) (√x) := by
  have Hl := rcl_nonneg _ _ _ H
  obtain ⟨th, rfl, b1, b2⟩ := H
  have hp : 0 ≤ th := (Real.exp_pos _).le.trans b1
  refine ⟨√th, Real.sqrt_mul hp x, ?_, ?_⟩
  · rw [← neg_div, Real.exp_half]
    exact Real.sqrt_le_sqrt b1
  · rw [Real.exp_half]
    exact Real.sqrt_le_sqrt b2

/-! ## Part B. Rounded arithmetic, the standard model as a hypothesis -/

/-- reals/BladeShiftedFeedback.v `lu`: one rounding, in log-relative form. -/
def lu (u : ℝ) : ℝ := -rln (1 - u)

/-- reals/BladeShiftedFeedback.v `fpow`: `a^k` by repeated multiplication, `k - 1` roundings. -/
def fpow (rnd : ℝ → ℝ) (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => a
  | k' + 2 => rnd (a * fpow rnd a (k' + 1))

section Rounding

variable {u : ℝ} (Hu : 0 ≤ u ∧ u < 1)

include Hu

/-- reals/BladeShiftedFeedback.v `lu_nonneg`. -/
theorem lu_nonneg : 0 ≤ lu u := by
  rw [lu, rln_of_pos (by linarith [Hu.2])]
  exact neg_nonneg.2 (Real.log_nonpos (by linarith [Hu.2]) (by linarith [Hu.1]))

/-- reals/BladeShiftedFeedback.v `exp_lu`. -/
theorem exp_lu : exp (lu u) = (1 - u)⁻¹ := exp_neg_rln (by linarith [Hu.2])

/-- reals/BladeShiftedFeedback.v `exp_mlu`. -/
theorem exp_mlu : exp (-lu u) = 1 - u := by
  rw [lu, neg_neg]
  exact exp_rln (by linarith [Hu.2])

variable {rnd : ℝ → ℝ} (rnd_rel : ∀ x, |rnd x - x| ≤ u * |x|)

include rnd_rel

/-- reals/BladeShiftedFeedback.v `rnd_rcl`. -/
theorem rnd_rcl (y : ℝ) : rcl (lu u) (rnd y) y := by
  have H := rnd_rel y
  rcases eq_or_ne y 0 with rfl | hy
  · have h0 : rnd 0 = 0 := by simpa using H
    rw [h0]
    exact rcl_zero_right _ (lu_nonneg Hu)
  · refine ⟨rnd y / y, (div_mul_cancel₀ _ hy).symm, ?_⟩
    have hq : |rnd y / y - 1| ≤ u := by
      rw [div_sub_one hy, abs_div]
      exact (div_le_iff₀ (abs_pos.2 hy)).2 H
    obtain ⟨h1, h2⟩ := abs_le.1 hq
    rw [exp_mlu Hu, exp_lu Hu]
    refine ⟨by linarith, ?_⟩
    have : 1 + u ≤ (1 - u)⁻¹ := by
      rw [le_inv_comm₀ (by linarith [Hu.1]) (by linarith [Hu.2]), ← one_div,
        le_div_iff₀ (by linarith [Hu.1])]
      nlinarith [Hu.1]
    linarith

/-- reals/BladeShiftedFeedback.v `rcl_rnd`. -/
theorem rcl_rnd (l xh x : ℝ) (H : rcl l xh x) : rcl (lu u + l) (rnd xh) x :=
  rcl_trans _ _ _ _ _ (rnd_rcl Hu rnd_rel xh) H

/-- reals/BladeShiftedFeedback.v `normalizing_coefficient_stable`: `a = g / sqrt M_2`, computed as
`fl(g / fl(sqrt M_2))`, satisfies the stability hypothesis below with `L = 1/2` and
`eps = 2 lu`. -/
theorem normalizing_coefficient_stable (g l : ℝ) (mh m : ℕ → ℝ) (_Hl : 0 ≤ l)
    (H : rcl l (mh 2) (m 2)) :
    rcl (2⁻¹ * l + 2 * lu u) (rnd (g * (rnd √(mh 2))⁻¹)) (g * (√(m 2))⁻¹) := by
  have s1 := rcl_rnd Hu rnd_rel _ _ _ (rcl_sqrt _ _ _ H)
  have s3 := rcl_mul _ _ _ _ _ _ (rcl_refl g) (rcl_inv _ _ _ s1)
  exact rcl_mono _ _ _ _ (by linarith) (rcl_rnd Hu rnd_rel _ _ _ s3)

/-- reals/BladeShiftedFeedback.v `fpow_rcl`. -/
theorem fpow_rcl (la ah a : ℝ) (k : ℕ) (Hk : 1 ≤ k) (_Hla : 0 ≤ la) (Ha : rcl la ah a) :
    rcl ((k : ℝ) * la + ((k - 1 : ℕ) : ℝ) * lu u) (fpow rnd ah k) (a ^ k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa [fpow] using Ha
    | succ k =>
      have h := rcl_rnd Hu rnd_rel _ _ _ (rcl_mul _ _ _ _ _ _ Ha (ih (by omega)))
      rw [fpow, pow_succ' a (k + 1)]
      refine rcl_mono _ _ _ _ (le_of_eq ?_) h
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
      push_cast
      ring

end Rounding

/-! ## Part C. The feedback loop

The moments `m = (M_1 .. M_r)` and a coefficient `a = alpha m` that reads them. `b` never enters
the moments, so this subsystem is closed. `alpha` is the exact coefficient and `alphah` the one the
float program computes. -/

/-- reals/BladeShiftedFeedback.v `estep`. -/
def estep (alpha : (ℕ → ℝ) → ℝ) (m : ℕ → ℝ) : ℕ → ℝ := fun k => alpha m ^ k * m k

/-- reals/BladeShiftedFeedback.v `fstep`. -/
def fstep (rnd : ℝ → ℝ) (alphah : (ℕ → ℝ) → ℝ) (mh : ℕ → ℝ) : ℕ → ℝ :=
  fun k => rnd (fpow rnd (alphah mh) k * mh k)

/-- reals/BladeShiftedFeedback.v `eiter`. -/
def eiter (alpha : (ℕ → ℝ) → ℝ) : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, m => m
  | T' + 1, m => eiter alpha T' (estep alpha m)

/-- reals/BladeShiftedFeedback.v `fiter`. -/
def fiter (rnd : ℝ → ℝ) (alphah : (ℕ → ℝ) → ℝ) : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, mh => mh
  | T' + 1, mh => fiter rnd alphah T' (fstep rnd alphah mh)

/-- reals/BladeShiftedFeedback.v `rad`: the error radius, one step at a time. -/
def rad (u : ℝ) (r : ℕ) (L eps l0 : ℝ) : ℕ → ℝ
  | 0 => l0
  | T' + 1 => (1 + (r : ℝ) * L) * rad u r L eps l0 T' + (r : ℝ) * (eps + lu u)

/-- reals/BladeShiftedFeedback.v `step_l`. -/
def step_l (u : ℝ) (r : ℕ) (L eps l : ℝ) : ℝ := (1 + (r : ℝ) * L) * l + (r : ℝ) * (eps + lu u)

/-- reals/BladeShiftedFeedback.v `gsum`: `1 + q + ... + q^(T-1)`, in Horner form. -/
def gsum (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | T' + 1 => 1 + q * gsum q T'

section Radius

variable {u : ℝ} (Hu : 0 ≤ u ∧ u < 1) (r : ℕ) {L eps : ℝ} (HL0 : 0 ≤ L) (He0 : 0 ≤ eps)

include Hu HL0 He0

/-- reals/BladeShiftedFeedback.v `step_l_nonneg`. -/
theorem step_l_nonneg (l : ℝ) (Hl : 0 ≤ l) : 0 ≤ step_l u r L eps l := by
  have := lu_nonneg Hu
  unfold step_l
  positivity

/-- reals/BladeShiftedFeedback.v `rad_nonneg`. -/
theorem rad_nonneg (l0 : ℝ) (T : ℕ) (H : 0 ≤ l0) : 0 ≤ rad u r L eps l0 T := by
  induction T with
  | zero => exact H
  | succ T ih => exact step_l_nonneg Hu r HL0 He0 _ ih

/-- The arithmetic of one step: `k` factors and one rounding, for `k ≤ r`. -/
theorem step_arith (k : ℕ) (Hkr : k ≤ r) (l : ℝ) (Hl : 0 ≤ l) :
    (k : ℝ) * (L * l + eps) + (k : ℝ) * lu u ≤ step_l u r L eps l - l := by
  have hlu := lu_nonneg Hu
  have hk : (k : ℝ) ≤ r := Nat.cast_le.2 Hkr
  have h : (k : ℝ) * (L * l + eps + lu u) ≤ r * (L * l + eps + lu u) :=
    mul_le_mul_of_nonneg_right hk (by positivity)
  unfold step_l
  linarith

end Radius

/-- reals/BladeShiftedFeedback.v `rad_shift`: peeling the first step instead of the last. -/
theorem rad_shift (u : ℝ) (r : ℕ) (L eps : ℝ) (T : ℕ) (l0 : ℝ) :
    rad u r L eps l0 (T + 1) = rad u r L eps (step_l u r L eps l0) T := by
  induction T with
  | zero => rfl
  | succ T ih => rw [rad, ih, rad]

/-- reals/BladeShiftedFeedback.v `gsum_geometric`. -/
theorem gsum_geometric (q : ℝ) (T : ℕ) (Hq : q ≠ 1) : gsum q T = (q ^ T - 1) / (q - 1) := by
  have h : q - 1 ≠ 0 := sub_ne_zero.2 Hq
  induction T with
  | zero => simp [gsum]
  | succ T ih =>
    rw [gsum, ih]
    field_simp
    ring

/-- reals/BladeShiftedFeedback.v `rad_closed`: the radius in closed form. -/
theorem rad_closed (u : ℝ) (r : ℕ) (L eps l0 : ℝ) (T : ℕ) :
    rad u r L eps l0 T = (1 + (r : ℝ) * L) ^ T * l0 +
      (r : ℝ) * (eps + lu u) * gsum (1 + (r : ℝ) * L) T := by
  induction T with
  | zero => simp [rad, gsum]
  | succ T ih =>
    rw [rad, ih, gsum]
    ring

/-- reals/BladeShiftedFeedback.v `rad_no_feedback`: without feedback (`L = 0`) the radius grows
linearly in `T`. -/
theorem rad_no_feedback (u : ℝ) (r : ℕ) (L eps : ℝ) (H0 : L = 0) (l0 : ℝ) (T : ℕ) :
    rad u r L eps l0 T = l0 + (T : ℝ) * (r : ℝ) * (eps + lu u) := by
  induction T with
  | zero => simp [rad]
  | succ T ih =>
    rw [rad, ih, H0]
    push_cast
    ring

section Feedback

variable {u : ℝ} (Hu : 0 ≤ u ∧ u < 1) {rnd : ℝ → ℝ} (rnd_rel : ∀ x, |rnd x - x| ≤ u * |x|)
  (r : ℕ) {alpha alphah : (ℕ → ℝ) → ℝ} {L eps : ℝ} (HL0 : 0 ≤ L) (He0 : 0 ≤ eps)
  (alpha_stable : ∀ (l : ℝ) (mh m : ℕ → ℝ), 0 ≤ l →
    (∀ k, 1 ≤ k → k ≤ r → rcl l (mh k) (m k)) → rcl (L * l + eps) (alphah mh) (alpha m))

include Hu rnd_rel HL0 He0 alpha_stable

/-- reals/BladeShiftedFeedback.v `step_rcl`. -/
theorem step_rcl (l : ℝ) (mh m : ℕ → ℝ) (Hl : 0 ≤ l)
    (Hm : ∀ k, 1 ≤ k → k ≤ r → rcl l (mh k) (m k)) (k : ℕ) (Hk1 : 1 ≤ k) (Hkr : k ≤ r) :
    rcl ((1 + (r : ℝ) * L) * l + (r : ℝ) * (eps + lu u)) (fstep rnd alphah mh k)
      (estep alpha m k) := by
  have p := fpow_rcl Hu rnd_rel _ _ _ k Hk1 (by positivity) (alpha_stable l mh m Hl Hm)
  have s := rcl_rnd Hu rnd_rel _ _ _ (rcl_mul _ _ _ _ _ _ p (Hm k Hk1 Hkr))
  refine rcl_mono _ _ _ _ ?_ s
  have h := step_arith Hu r HL0 He0 k Hkr l Hl
  rw [step_l] at h
  rw [Nat.cast_sub Hk1, Nat.cast_one]
  linarith

/-- reals/BladeShiftedFeedback.v `feedback_bound`: moments known to log-relative error `l0` at the
seed stay within `rad l0 T` after `T` steps of the float program, whose coefficient is computed
from its own rounded moments. -/
theorem feedback_bound (T : ℕ) : ∀ (l0 : ℝ) (mh m : ℕ → ℝ), 0 ≤ l0 →
    (∀ k, 1 ≤ k → k ≤ r → rcl l0 (mh k) (m k)) → ∀ k, 1 ≤ k → k ≤ r →
      rcl (rad u r L eps l0 T) (fiter rnd alphah T mh k) (eiter alpha T m k) := by
  induction T with
  | zero => intro l0 mh m _ Hm; exact Hm
  | succ T ih =>
    intro l0 mh m Hl0 Hm
    rw [rad_shift]
    exact ih _ _ _ (step_l_nonneg Hu r HL0 He0 l0 Hl0)
      (step_rcl Hu rnd_rel r HL0 He0 alpha_stable l0 mh m Hl0 Hm)

end Feedback

/-! ## Part D. The exact run is the true particle system

Particles move by `x' = a x + b` with `a = alpha` of the shifted sums and `b = beta` of
anything. -/

/-- reals/BladeShiftedFeedback.v `smv`. -/
def smv (c : ℝ) (xs : List ℝ) : ℕ → ℝ := fun k => smom c k xs

/-- reals/BladeShiftedFeedback.v `pstep`. -/
def pstep (alpha : (ℕ → ℝ) → ℝ) (beta : ℝ → (ℕ → ℝ) → ℝ) (st : ℝ × List ℝ) : ℝ × List ℝ :=
  let m := smv st.1 st.2
  let a := alpha m
  let b := beta st.1 m
  (aff a b st.1, st.2.map (aff a b))

/-- reals/BladeShiftedFeedback.v `piter`. -/
def piter (alpha : (ℕ → ℝ) → ℝ) (beta : ℝ → (ℕ → ℝ) → ℝ) : ℕ → ℝ × List ℝ → ℝ × List ℝ
  | 0, st => st
  | T' + 1, st => piter alpha beta T' (pstep alpha beta st)

/-- reals/BladeShiftedFeedback.v `eiter_ext`. -/
theorem eiter_ext (alpha : (ℕ → ℝ) → ℝ) (T : ℕ) (f g : ℕ → ℝ) (H : ∀ k, f k = g k) (k : ℕ) :
    eiter alpha T f k = eiter alpha T g k := by
  rw [funext H]

/-- reals/BladeShiftedFeedback.v `smv_step`. -/
theorem smv_step (alpha : (ℕ → ℝ) → ℝ) (beta : ℝ → (ℕ → ℝ) → ℝ) (c : ℝ) (xs : List ℝ) (k : ℕ) :
    smv (pstep alpha beta (c, xs)).1 (pstep alpha beta (c, xs)).2 k =
      estep alpha (smv c xs) k :=
  smom_aff _ _ _ _ _

/-- reals/BladeShiftedFeedback.v `eiter_is_particles`: the exact reduced run is the shifted sums of
the true particles, whose coefficient is computed from their true moments. -/
theorem eiter_is_particles (alpha : (ℕ → ℝ) → ℝ) (beta : ℝ → (ℕ → ℝ) → ℝ) (T : ℕ) :
    ∀ (c : ℝ) (xs : List ℝ) (k : ℕ),
      smv (piter alpha beta T (c, xs)).1 (piter alpha beta T (c, xs)).2 k =
        eiter alpha T (smv c xs) k := by
  induction T with
  | zero => intro c xs k; rfl
  | succ T ih =>
    intro c xs k
    rw [eiter, ← funext (smv_step alpha beta c xs)]
    exact ih _ _ k

section Particles

variable {u : ℝ} (Hu : 0 ≤ u ∧ u < 1) {rnd : ℝ → ℝ} (rnd_rel : ∀ x, |rnd x - x| ≤ u * |x|)
  (r : ℕ) {alpha alphah : (ℕ → ℝ) → ℝ} {L eps : ℝ} (HL0 : 0 ≤ L) (He0 : 0 ≤ eps)
  (alpha_stable : ∀ (l : ℝ) (mh m : ℕ → ℝ), 0 ≤ l →
    (∀ k, 1 ≤ k → k ≤ r → rcl l (mh k) (m k)) → rcl (L * l + eps) (alphah mh) (alpha m))

include Hu rnd_rel HL0 He0 alpha_stable

/-- reals/BladeShiftedFeedback.v `feedback_particles`, the contract with feedback: the float
reduced run, its coefficient computed from its own rounded moments, against the true particle
system with the coefficient computed from the true moments. -/
theorem feedback_particles (beta : ℝ → (ℕ → ℝ) → ℝ) (l0 : ℝ) (mh : ℕ → ℝ) (c : ℝ) (xs : List ℝ)
    (Hl0 : 0 ≤ l0) (Hm : ∀ k, 1 ≤ k → k ≤ r → rcl l0 (mh k) (smom c k xs)) (T k : ℕ)
    (Hk1 : 1 ≤ k) (Hkr : k ≤ r) :
    rcl (rad u r L eps l0 T) (fiter rnd alphah T mh k)
      (smom (piter alpha beta T (c, xs)).1 k (piter alpha beta T (c, xs)).2) := by
  have h := feedback_bound Hu rnd_rel r HL0 He0 alpha_stable T l0 mh (smv c xs) Hl0 Hm k Hk1 Hkr
  rwa [← eiter_is_particles alpha beta T c xs k] at h

/-- reals/BladeShiftedFeedback.v `feedback_particles_rel`: the same as an ordinary relative error,
`exp rad - 1`. -/
theorem feedback_particles_rel (beta : ℝ → (ℕ → ℝ) → ℝ) (l0 : ℝ) (mh : ℕ → ℝ) (c : ℝ)
    (xs : List ℝ) (Hl0 : 0 ≤ l0) (Hm : ∀ k, 1 ≤ k → k ≤ r → rcl l0 (mh k) (smom c k xs))
    (T k : ℕ) (Hk1 : 1 ≤ k) (Hkr : k ≤ r) :
    let M := smom (piter alpha beta T (c, xs)).1 k (piter alpha beta T (c, xs)).2
    |fiter rnd alphah T mh k - M| ≤ (exp (rad u r L eps l0 T) - 1) * |M| :=
  rcl_rel _ _ _ (rad_nonneg Hu r HL0 He0 l0 T Hl0)
    (feedback_particles Hu rnd_rel r HL0 He0 alpha_stable beta l0 mh c xs Hl0 Hm T k Hk1 Hkr)

end Particles

/-! ## Part E. The contract, instantiated

An ensemble renormalized by its own spread each step, `x' = (g / sqrt M_2) x + b`. The corollary
has no domain hypothesis: it holds over the totalized reals, so it does not say that an IEEE run
stays finite. `normalized_ensemble_bound_dom` (Part G) adds `M_2 > 0` and `g ≠ 0`. -/

/-- reals/BladeShiftedFeedback.v `normalized_ensemble_bound`. -/
theorem normalized_ensemble_bound (u : ℝ) (rnd : ℝ → ℝ) (g : ℝ) (beta : ℝ → (ℕ → ℝ) → ℝ) (r : ℕ)
    (l0 : ℝ) (mh : ℕ → ℝ) (c : ℝ) (xs : List ℝ) (Hu : 0 ≤ u ∧ u < 1)
    (Hrnd : ∀ x, |rnd x - x| ≤ u * |x|) (Hr : 2 ≤ r) (Hl0 : 0 ≤ l0)
    (Hm : ∀ k, 1 ≤ k → k ≤ r → rcl l0 (mh k) (smom c k xs)) (T k : ℕ) (Hk1 : 1 ≤ k)
    (Hkr : k ≤ r) :
    rcl (rad u r 2⁻¹ (2 * lu u) l0 T) (fiter rnd (fun mh => rnd (g * (rnd √(mh 2))⁻¹)) T mh k)
      (smom (piter (fun m => g * (√(m 2))⁻¹) beta T (c, xs)).1 k
        (piter (fun m => g * (√(m 2))⁻¹) beta T (c, xs)).2) :=
  feedback_particles Hu Hrnd r (by norm_num) (by linarith [lu_nonneg Hu])
    (fun l mh1 m1 Hl H =>
      normalizing_coefficient_stable Hu Hrnd g l mh1 m1 Hl (H 2 (by omega) Hr))
    beta l0 mh c xs Hl0 Hm T k Hk1 Hkr

/-! ## Part F. A seed that is not relatively accurate

`rcl l xh 0` forces `xh = 0`, so the theorems above need the seed exact at a zero moment. `mcl` is
a mixed error `xh = θ x + e`, `θ` log-bounded by `l` and `|e| ≤ d`. -/

/-- reals/BladeShiftedFeedback.v `mcl`. -/
def mcl (l d xh x : ℝ) : Prop :=
  ∃ th e, xh = th * x + e ∧ (exp (-l) ≤ th ∧ th ≤ exp l) ∧ |e| ≤ d

/-- reals/BladeShiftedFeedback.v `rcl_mcl`. -/
theorem rcl_mcl (l xh x : ℝ) (H : rcl l xh x) : mcl l 0 xh x := by
  obtain ⟨th, e, b⟩ := H
  exact ⟨th, 0, by rw [e, add_zero], b, by simp⟩

/-- reals/BladeShiftedFeedback.v `mcl_rcl`. -/
theorem mcl_rcl (l xh x : ℝ) (H : mcl l 0 xh x) : rcl l xh x := by
  obtain ⟨th, e, h, b, d⟩ := H
  exact ⟨th, by rw [h, abs_nonpos_iff.1 d, add_zero], b⟩

/-- reals/BladeShiftedFeedback.v `mcl_abs`. -/
theorem mcl_abs (d xh x : ℝ) (H : |xh - x| ≤ d) : mcl 0 d xh x :=
  ⟨1, xh - x, by ring, by simp, H⟩

/-- reals/BladeShiftedFeedback.v `mcl_d_nonneg`. -/
theorem mcl_d_nonneg (l d xh x : ℝ) (H : mcl l d xh x) : 0 ≤ d := by
  obtain ⟨_, e, _, _, h⟩ := H
  exact (abs_nonneg e).trans h

/-- reals/BladeShiftedFeedback.v `mcl_mono`. -/
theorem mcl_mono (l l' d d' xh x : ℝ) (Hl : l ≤ l') (Hd : d ≤ d') (H : mcl l d xh x) :
    mcl l' d' xh x := by
  obtain ⟨th, e, h, ⟨b1, b2⟩, k⟩ := H
  exact ⟨th, e, h, ⟨(Real.exp_le_exp.2 (neg_le_neg Hl)).trans b1,
    b2.trans (Real.exp_le_exp.2 Hl)⟩, k.trans Hd⟩

/-- reals/BladeShiftedFeedback.v `mflw`: coefficients from the input, a word of pairs. -/
def mflw (rnd : ℝ → ℝ) (k : ℕ) : List (ℝ × ℝ) → ℝ → ℝ
  | [], M => M
  | (a, _) :: w', M => mflw rnd k w' (rnd (fpow rnd a k * M))

/-- reals/BladeShiftedFeedback.v `mexw`. -/
def mexw (k : ℕ) : List (ℝ × ℝ) → ℝ → ℝ
  | [], M => M
  | (a, _) :: w', M => mexw k w' (a ^ k * M)

/-- reals/BladeShiftedFeedback.v `wprod`. -/
def wprod : List (ℝ × ℝ) → ℝ
  | [] => 1
  | (a, _) :: w' => a * wprod w'

section MixedStep

variable {u : ℝ} (Hu : 0 ≤ u ∧ u < 1) {rnd : ℝ → ℝ} (rnd_rel : ∀ x, |rnd x - x| ≤ u * |x|)

include Hu rnd_rel

/-- reals/BladeShiftedFeedback.v `mcl_step`: one float step `M ← fl(fl(a^k) M)` from a coefficient
at log-error `la`. The relative part gains `k la + k lu`; the absolute part is scaled by `|a|^k`
and by the same rounding factor. -/
theorem mcl_step (l d la ah a xh x : ℝ) (k : ℕ) (Hk : 1 ≤ k) (Hla : 0 ≤ la) (H : mcl l d xh x)
    (Ha : rcl la ah a) :
    mcl (l + ((k : ℝ) * la + (k : ℝ) * lu u))
      (exp ((k : ℝ) * la + (k : ℝ) * lu u) * (|a| ^ k * d))
      (rnd (fpow rnd ah k * xh)) (a ^ k * x) := by
  obtain ⟨th, e, rfl, B, D⟩ := H
  obtain ⟨tp, Ep, Bp⟩ := fpow_rcl Hu rnd_rel la ah a k Hk Hla Ha
  obtain ⟨tr, Er, Br⟩ := rnd_rcl Hu rnd_rel (fpow rnd ah k * (th * x + e))
  have hls : lu u + ((k : ℝ) * la + ((k - 1 : ℕ) : ℝ) * lu u) =
      (k : ℝ) * la + (k : ℝ) * lu u := by
    rw [Nat.cast_sub Hk, Nat.cast_one]
    ring
  have Btp := factor_mul _ _ _ _ Br Bp
  rw [hls] at Btp
  have Ball := factor_mul _ _ _ _ Btp B
  have h0 : 0 < tr * tp := (Real.exp_pos _).trans_le Btp.1
  refine ⟨tr * tp * th, tr * tp * a ^ k * e, by rw [Er, Ep]; ring, ?_, ?_⟩
  · rwa [add_comm l]
  · rw [mul_assoc (tr * tp), abs_mul, abs_of_pos h0, abs_mul, abs_pow]
    exact mul_le_mul Btp.2 (mul_le_mul_of_nonneg_left D (by positivity)) (by positivity)
      (Real.exp_pos _).le

/-- reals/BladeShiftedFeedback.v `mixed_seed_input_bound`: a mixed seed stays mixed, the relative
part gaining `k lu` a step, the absolute part carried by `|a_1 ... a_T|^k`. -/
theorem mixed_seed_input_bound (k : ℕ) (w : List (ℝ × ℝ)) : ∀ (l d Mh M : ℝ), 1 ≤ k →
    mcl l d Mh M →
    mcl (l + (w.length : ℝ) * ((k : ℝ) * lu u))
      (exp ((w.length : ℝ) * ((k : ℝ) * lu u)) * (|wprod w| ^ k * d)) (mflw rnd k w Mh)
      (mexw k w M) := by
  induction w with
  | nil => intro l d Mh M _ Hm; simpa [mflw, mexw, wprod] using Hm
  | cons p w ih =>
    intro l d Mh M Hk Hm
    obtain ⟨a, b⟩ := p
    have s1 := mcl_step Hu rnd_rel l d 0 a a Mh M k Hk le_rfl Hm (rcl_refl a)
    rw [mul_zero, zero_add] at s1
    refine mcl_mono _ _ _ _ _ _ (le_of_eq ?_) (le_of_eq ?_) (ih _ _ _ _ Hk s1)
    · rw [List.length_cons]
      push_cast
      ring
    · rw [List.length_cons, wprod, abs_mul, mul_pow, Nat.cast_succ, add_one_mul, Real.exp_add]
      ring

end MixedStep

/-- reals/BladeShiftedFeedback.v `aprod`: the product of the exact coefficients along the exact
run. -/
def aprod (alpha : (ℕ → ℝ) → ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 1
  | T' + 1, m => alpha m * aprod alpha T' (estep alpha m)

/-- reals/BladeShiftedFeedback.v `eiter_aprod`. -/
theorem eiter_aprod (alpha : (ℕ → ℝ) → ℝ) (T : ℕ) : ∀ (m : ℕ → ℝ) (k : ℕ),
    eiter alpha T m k = aprod alpha T m ^ k * m k := by
  induction T with
  | zero => intro m k; simp [eiter, aprod]
  | succ T ih =>
    intro m k
    rw [eiter, ih, aprod, estep, mul_pow]
    ring

section FeedbackRead

variable {u : ℝ} (Hu : 0 ≤ u ∧ u < 1) {rnd : ℝ → ℝ} (rnd_rel : ∀ x, |rnd x - x| ≤ u * |x|)
  (r : ℕ) (rd : ℕ → Prop) {alpha alphah : (ℕ → ℝ) → ℝ} {L eps : ℝ} (HL0 : 0 ≤ L)
  (He0 : 0 ≤ eps)
  (alpha_stable_read : ∀ (l : ℝ) (mh m : ℕ → ℝ), 0 ≤ l →
    (∀ k, 1 ≤ k → k ≤ r → rd k → rcl l (mh k) (m k)) → rcl (L * l + eps) (alphah mh) (alpha m))

include Hu rnd_rel HL0 He0 alpha_stable_read

/-- reals/BladeShiftedFeedback.v `step_read`. -/
theorem step_read (l : ℝ) (d mh m : ℕ → ℝ) (Hl : 0 ≤ l)
    (Hm : ∀ k, 1 ≤ k → k ≤ r → mcl l (d k) (mh k) (m k))
    (Hd : ∀ k, 1 ≤ k → k ≤ r → rd k → d k = 0) (k : ℕ) (Hk1 : 1 ≤ k) (Hkr : k ≤ r) :
    mcl (step_l u r L eps l) (exp (step_l u r L eps l - l) * (|alpha m| ^ k * d k))
      (fstep rnd alphah mh k) (estep alpha m k) := by
  have ha : rcl (L * l + eps) (alphah mh) (alpha m) := by
    refine alpha_stable_read l mh m Hl fun j h1 h2 h3 => mcl_rcl _ _ _ ?_
    rw [← Hd j h1 h2 h3]
    exact Hm j h1 h2
  have s := mcl_step Hu rnd_rel _ _ _ _ _ _ _ k Hk1 (by positivity) (Hm k Hk1 Hkr) ha
  have h := step_arith Hu r HL0 He0 k Hkr l Hl
  have h0 := mcl_d_nonneg _ _ _ _ (Hm k Hk1 Hkr)
  exact mcl_mono _ _ _ _ _ _ (by linarith)
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h) (by positivity)) s

/-- reals/BladeShiftedFeedback.v `feedback_bound_read`, the feedback bound from a mixed seed. The
moments read (`rd`) are seeded relatively (`d k = 0`); every other moment may carry an absolute
error `d k`, which is transported by the exact dynamics. -/
theorem feedback_bound_read (T : ℕ) : ∀ (l0 : ℝ) (d mh m : ℕ → ℝ), 0 ≤ l0 →
    (∀ k, 1 ≤ k → k ≤ r → mcl l0 (d k) (mh k) (m k)) →
    (∀ k, 1 ≤ k → k ≤ r → rd k → d k = 0) → ∀ k, 1 ≤ k → k ≤ r →
      mcl (rad u r L eps l0 T) (exp (rad u r L eps l0 T - l0) * (|aprod alpha T m| ^ k * d k))
        (fiter rnd alphah T mh k) (eiter alpha T m k) := by
  induction T with
  | zero =>
    intro l0 d mh m _ Hm _ k Hk1 Hkr
    simpa [rad, aprod, fiter, eiter] using Hm k Hk1 Hkr
  | succ T ih =>
    intro l0 d mh m Hl0 Hm Hd k Hk1 Hkr
    have b := ih (step_l u r L eps l0)
      (fun j => exp (step_l u r L eps l0 - l0) * (|alpha m| ^ j * d j)) _ _
      (step_l_nonneg Hu r HL0 He0 l0 Hl0)
      (step_read Hu rnd_rel r rd HL0 He0 alpha_stable_read l0 d mh m Hl0 Hm Hd)
      (fun j h1 h2 h3 => by simp [Hd j h1 h2 h3]) k Hk1 Hkr
    rw [rad_shift]
    refine mcl_mono _ _ _ _ _ _ le_rfl (le_of_eq ?_) b
    have hs : rad u r L eps (step_l u r L eps l0) T - l0 =
        (rad u r L eps (step_l u r L eps l0) T - step_l u r L eps l0) +
          (step_l u r L eps l0 - l0) := by ring
    rw [aprod, abs_mul, mul_pow, hs, Real.exp_add]
    ring

end FeedbackRead

/-- reals/BladeShiftedFeedback.v `alpha_n`: the `g / sqrt M_2` normalization reads only `M_2`. -/
def alpha_n (g : ℝ) (m : ℕ → ℝ) : ℝ := g * (√(m 2))⁻¹

/-- reals/BladeShiftedFeedback.v `alphah_n`. -/
def alphah_n (rnd : ℝ → ℝ) (g : ℝ) (mh : ℕ → ℝ) : ℝ := rnd (g * (rnd √(mh 2))⁻¹)

/-- reals/BladeShiftedFeedback.v `normalized_ensemble_bound_seed`: `normalized_ensemble_bound` with
a mixed seed: `M_2` relative, every other moment relative plus absolute. -/
theorem normalized_ensemble_bound_seed (u : ℝ) (rnd : ℝ → ℝ) (g : ℝ) (beta : ℝ → (ℕ → ℝ) → ℝ)
    (r : ℕ) (l0 : ℝ) (d mh : ℕ → ℝ) (c : ℝ) (xs : List ℝ) (Hu : 0 ≤ u ∧ u < 1)
    (Hrnd : ∀ x, |rnd x - x| ≤ u * |x|) (Hr : 2 ≤ r) (Hl0 : 0 ≤ l0)
    (Hm : ∀ k, 1 ≤ k → k ≤ r → mcl l0 (d k) (mh k) (smom c k xs)) (Hd2 : d 2 = 0) (T k : ℕ)
    (Hk1 : 1 ≤ k) (Hkr : k ≤ r) :
    mcl (rad u r 2⁻¹ (2 * lu u) l0 T)
      (exp (rad u r 2⁻¹ (2 * lu u) l0 T - l0) * (|aprod (alpha_n g) T (smv c xs)| ^ k * d k))
      (fiter rnd (alphah_n rnd g) T mh k)
      (smom (piter (alpha_n g) beta T (c, xs)).1 k (piter (alpha_n g) beta T (c, xs)).2) := by
  have h := feedback_bound_read (alpha := alpha_n g) (alphah := alphah_n rnd g) Hu Hrnd r
    (fun j => j = 2) (L := 2⁻¹) (eps := 2 * lu u) (by norm_num) (by linarith [lu_nonneg Hu])
    (fun l mh1 m1 Hl H =>
      normalizing_coefficient_stable Hu Hrnd g l mh1 m1 Hl (H 2 (by omega) Hr rfl))
    T l0 d mh (smv c xs) Hl0 Hm (fun j _ _ hj => hj ▸ Hd2) k Hk1 Hkr
  rwa [← eiter_is_particles (alpha_n g) beta T c xs k] at h

/-- reals/BladeShiftedFeedback.v `seed_xs`: the obstruction. The true `M_1` about the binary64
two-pass mean `c = 1` is 0; binary64 computes 2. -/
def seed_xs : List ℝ := [3, -10000000000000000, 10000000000000000]

/-- reals/BladeShiftedFeedback.v `seed_true_first_moment_zero`. -/
theorem seed_true_first_moment_zero : smom 1 1 seed_xs = 0 := by
  norm_num [smom, psum, seed_xs]

/-- reals/BladeShiftedFeedback.v `seed_no_relative_radius`. -/
theorem seed_no_relative_radius (l : ℝ) : ¬ rcl l 2 (smom 1 1 seed_xs) := by
  rintro ⟨th, e, -⟩
  rw [seed_true_first_moment_zero, mul_zero] at e
  norm_num at e

/-- reals/BladeShiftedFeedback.v `seed_mixed_radius`. -/
theorem seed_mixed_radius : mcl 0 2 2 (smom 1 1 seed_xs) :=
  mcl_abs _ _ _ (by rw [seed_true_first_moment_zero]; norm_num)

/-! ## Part G. The normalized second moment does not accumulate error

`feedback_bound` bounds the coefficient and the moment it multiplies separately, and so discards
their correlation. For `a = g / sqrt M_2` the correlation is total: `(g / sqrt M_2)^2 M_2 = g^2`. -/

/-- reals/BladeShiftedFeedback.v `normalized_second_moment_resets`. -/
theorem normalized_second_moment_resets (g x : ℝ) (Hx : 0 < x) : (g * (√x)⁻¹) ^ 2 * x = g ^ 2 := by
  rw [mul_pow, inv_pow, Real.sq_sqrt Hx.le, mul_assoc, inv_mul_cancel₀ Hx.ne', mul_one]

/-- reals/BladeShiftedFeedback.v `normalized_exact_step`. -/
theorem normalized_exact_step (g : ℝ) (m : ℕ → ℝ) (H : 0 < m 2) :
    estep (alpha_n g) m 2 = g ^ 2 := normalized_second_moment_resets g _ H

/-- reals/BladeShiftedFeedback.v `normalized_exact_resets`. -/
theorem normalized_exact_resets (g : ℝ) (T : ℕ) : ∀ m : ℕ → ℝ, g ≠ 0 → 0 < m 2 →
    eiter (alpha_n g) (T + 1) m 2 = g ^ 2 := by
  induction T with
  | zero => intro m _ Hm; exact normalized_exact_step g m Hm
  | succ T ih =>
    intro m Hg Hm
    exact ih _ Hg (by rw [normalized_exact_step g m Hm]; positivity)

/-- reals/BladeShiftedFeedback.v `normalized_seed_error_erased`. -/
theorem normalized_seed_error_erased (g : ℝ) (mh m : ℕ → ℝ) (Hg : g ≠ 0) (H1 : 0 < mh 2)
    (H2 : 0 < m 2) : eiter (alpha_n g) 1 mh 2 = eiter (alpha_n g) 1 m 2 := by
  rw [normalized_exact_resets g 0 mh Hg H1, normalized_exact_resets g 0 m Hg H2]

/-- reals/BladeShiftedFeedback.v `alpha_n_unit`: after the reset the exact coefficient is
`g / |g|`, that is `1` or `-1`. -/
theorem alpha_n_unit (g : ℝ) (m : ℕ → ℝ) (Hg : g ≠ 0) (Hm : m 2 = g ^ 2) : |alpha_n g m| = 1 := by
  rw [alpha_n, Hm, Real.sqrt_sq_eq_abs, abs_mul, abs_inv, abs_abs,
    mul_inv_cancel₀ (abs_ne_zero.2 Hg)]

theorem rcl_pos (l xh x : ℝ) (H : rcl l xh x) (Hx : 0 < x) : 0 < xh := by
  obtain ⟨th, rfl, b, -⟩ := H
  exact mul_pos ((Real.exp_pos _).trans_le b) Hx

section NormalizedRounded

variable {u : ℝ} (Hu : 0 ≤ u ∧ u < 1) {rnd : ℝ → ℝ} (rnd_rel : ∀ x, |rnd x - x| ≤ u * |x|)

include Hu rnd_rel

/-- reals/BladeShiftedFeedback.v `rnd_pos`. -/
theorem rnd_pos (y : ℝ) (Hy : 0 < y) : 0 < rnd y := rcl_pos _ _ _ (rnd_rcl Hu rnd_rel y) Hy

/-- reals/BladeShiftedFeedback.v `normalized_m2_step`: one rounded step is `g^2` times six rounding
factors; the float `M_2` cancels. -/
theorem normalized_m2_step (g : ℝ) (mh : ℕ → ℝ) (Hg : g ≠ 0) (Hm : 0 < mh 2) :
    rcl (6 * lu u) (fstep rnd (alphah_n rnd g) mh 2) (g ^ 2) ∧
      0 < fstep rnd (alphah_n rnd g) mh 2 := by
  have hlu := lu_nonneg Hu
  have ha := normalizing_coefficient_stable Hu rnd_rel g 0 mh mh le_rfl (rcl_refl _)
  have p := fpow_rcl Hu rnd_rel _ _ _ 2 (by omega) (by linarith) ha
  have s := rcl_rnd Hu rnd_rel _ _ _ (rcl_mul _ _ _ _ _ _ p (rcl_refl (mh 2)))
  rw [normalized_second_moment_resets g _ Hm] at s
  have r6 : rcl (6 * lu u) (fstep rnd (alphah_n rnd g) mh 2) (g ^ 2) := by
    refine rcl_mono _ _ _ _ ?_ s
    norm_num
    linarith
  exact ⟨r6, rcl_pos _ _ _ r6 (by positivity)⟩

/-- reals/BladeShiftedFeedback.v `normalized_m2_nongrowing`: the float `M_2` is within log-error
`6 lu` of `g^2` after every step from the first on, whatever the seed error. -/
theorem normalized_m2_nongrowing (g : ℝ) (T : ℕ) : ∀ mh : ℕ → ℝ, g ≠ 0 → 0 < mh 2 →
    rcl (6 * lu u) (fiter rnd (alphah_n rnd g) (T + 1) mh 2) (g ^ 2) ∧
      0 < fiter rnd (alphah_n rnd g) (T + 1) mh 2 := by
  induction T with
  | zero => intro mh Hg Hm; exact normalized_m2_step Hu rnd_rel g mh Hg Hm
  | succ T ih =>
    intro mh Hg Hm
    exact ih _ Hg (normalized_m2_step Hu rnd_rel g mh Hg Hm).2

/-- reals/BladeShiftedFeedback.v `normalized_m2_radius_constant`. -/
theorem normalized_m2_radius_constant (g : ℝ) (beta : ℝ → (ℕ → ℝ) → ℝ) (T : ℕ) (mh : ℕ → ℝ)
    (c : ℝ) (xs : List ℝ) (Hg : g ≠ 0) (Hmh : 0 < mh 2) (Hm : 0 < smom c 2 xs) :
    rcl (6 * lu u) (fiter rnd (alphah_n rnd g) (T + 1) mh 2)
      (smom (piter (alpha_n g) beta (T + 1) (c, xs)).1 2
        (piter (alpha_n g) beta (T + 1) (c, xs)).2) := by
  have h := (normalized_m2_nongrowing Hu rnd_rel g T mh Hg Hmh).1
  rwa [← normalized_exact_resets g T (smv c xs) Hg Hm,
    ← eiter_is_particles (alpha_n g) beta (T + 1) c xs 2] at h

/-- reals/BladeShiftedFeedback.v `normalized_domain`: with `M_2 > 0` and `g ≠ 0` every radicand is
positive and every divisor nonzero, in both runs, at every step. -/
theorem normalized_domain (g : ℝ) (T : ℕ) (m mh : ℕ → ℝ) (Hg : g ≠ 0) (Hm : 0 < m 2)
    (Hmh : 0 < mh 2) :
    0 < eiter (alpha_n g) T m 2 ∧ 0 < √(eiter (alpha_n g) T m 2) ∧
      0 < fiter rnd (alphah_n rnd g) T mh 2 ∧ 0 < rnd √(fiter rnd (alphah_n rnd g) T mh 2) := by
  have e : 0 < eiter (alpha_n g) T m 2 := by
    cases T with
    | zero => exact Hm
    | succ T =>
      rw [normalized_exact_resets g T m Hg Hm]
      positivity
  have f : 0 < fiter rnd (alphah_n rnd g) T mh 2 := by
    cases T with
    | zero => exact Hmh
    | succ T => exact (normalized_m2_nongrowing Hu rnd_rel g T mh Hg Hmh).2
  exact ⟨e, Real.sqrt_pos.2 e, f, rnd_pos Hu rnd_rel _ (Real.sqrt_pos.2 f)⟩

/-- reals/BladeShiftedFeedback.v `normalized_linear_tail`: after the reset every moment's radius
grows linearly. -/
theorem normalized_linear_tail (g : ℝ) (k T : ℕ) : ∀ (l d : ℝ) (mh m : ℕ → ℝ), 1 ≤ k → g ≠ 0 →
    m 2 = g ^ 2 → 0 < mh 2 → rcl (6 * lu u) (mh 2) (m 2) → mcl l d (mh k) (m k) →
    mcl (l + (T : ℝ) * (6 * (k : ℝ) * lu u)) (exp ((T : ℝ) * (6 * (k : ℝ) * lu u)) * d)
      (fiter rnd (alphah_n rnd g) T mh k) (eiter (alpha_n g) T m k) := by
  have hlu := lu_nonneg Hu
  induction T with
  | zero => intro l d mh m _ _ _ _ _ Hm; simpa [fiter, eiter] using Hm
  | succ T ih =>
    intro l d mh m Hk Hg Hm2 Hmh R2 Hm
    have ha := normalizing_coefficient_stable Hu rnd_rel g (6 * lu u) mh m (by linarith) R2
    have s := mcl_step Hu rnd_rel _ _ _ _ _ _ _ k Hk (by linarith) Hm ha
    change mcl _ (_ * (|alpha_n g m| ^ k * d)) (fstep rnd (alphah_n rnd g) mh k)
      (estep (alpha_n g) m k) at s
    rw [alpha_n_unit g m Hg Hm2, one_pow, one_mul,
      show (k : ℝ) * (2⁻¹ * (6 * lu u) + 2 * lu u) + (k : ℝ) * lu u = 6 * (k : ℝ) * lu u by
        ring] at s
    have hm2' : estep (alpha_n g) m 2 = g ^ 2 :=
      normalized_exact_step g m (by rw [Hm2]; positivity)
    obtain ⟨r2', p2'⟩ := normalized_m2_step Hu rnd_rel g mh Hg Hmh
    have b := ih _ _ (fstep rnd (alphah_n rnd g) mh) (estep (alpha_n g) m) Hk Hg hm2' p2'
      (by rwa [hm2']) s
    refine mcl_mono _ _ _ _ _ _ (le_of_eq ?_) (le_of_eq ?_) b
    · push_cast
      ring
    · rw [Nat.cast_succ, add_one_mul, Real.exp_add]
      ring

/-- reals/BladeShiftedFeedback.v `normalized_linear_bound`: from a mixed seed, `M_2` at log-error
`l2` and `M_k` at `(l0, d)`, the radius after `T + 1` steps is linear in `T`. -/
theorem normalized_linear_bound (g : ℝ) (k T : ℕ) (l0 l2 d : ℝ) (mh m : ℕ → ℝ) (Hk : 1 ≤ k)
    (Hg : g ≠ 0) (Hm2 : 0 < m 2) (Hl2 : 0 ≤ l2) (R2 : rcl l2 (mh 2) (m 2))
    (Hm : mcl l0 d (mh k) (m k)) :
    mcl (l0 + (k : ℝ) * (2⁻¹ * l2 + 3 * lu u) + (T : ℝ) * (6 * (k : ℝ) * lu u))
      (exp ((k : ℝ) * (2⁻¹ * l2 + 3 * lu u) + (T : ℝ) * (6 * (k : ℝ) * lu u)) *
        (|alpha_n g m| ^ k * d))
      (fiter rnd (alphah_n rnd g) (T + 1) mh k) (eiter (alpha_n g) (T + 1) m k) := by
  have hlu := lu_nonneg Hu
  have ha := normalizing_coefficient_stable Hu rnd_rel g l2 mh m Hl2 R2
  have s := mcl_step Hu rnd_rel _ _ _ _ _ _ _ k Hk (by linarith) Hm ha
  have hm2' : estep (alpha_n g) m 2 = g ^ 2 := normalized_exact_step g m Hm2
  obtain ⟨r2', p2'⟩ := normalized_m2_step Hu rnd_rel g mh Hg (rcl_pos _ _ _ R2 Hm2)
  have b := normalized_linear_tail Hu rnd_rel g k T _ _ (fstep rnd (alphah_n rnd g) mh)
    (estep (alpha_n g) m) Hk Hg hm2' p2' (by rwa [hm2']) s
  refine mcl_mono _ _ _ _ _ _ (le_of_eq (by ring)) (le_of_eq ?_) b
  rw [← mul_assoc, ← Real.exp_add]
  change _ * (|alpha_n g m| ^ k * d) = _
  congr 2
  ring

/-- reals/BladeShiftedFeedback.v `normalized_particles_linear`. -/
theorem normalized_particles_linear (g : ℝ) (beta : ℝ → (ℕ → ℝ) → ℝ) (k T : ℕ) (l0 l2 d : ℝ)
    (mh : ℕ → ℝ) (c : ℝ) (xs : List ℝ) (Hk : 1 ≤ k) (Hg : g ≠ 0) (Hm2 : 0 < smom c 2 xs)
    (Hl2 : 0 ≤ l2) (R2 : rcl l2 (mh 2) (smom c 2 xs)) (Hm : mcl l0 d (mh k) (smom c k xs)) :
    mcl (l0 + (k : ℝ) * (2⁻¹ * l2 + 3 * lu u) + (T : ℝ) * (6 * (k : ℝ) * lu u))
      (exp ((k : ℝ) * (2⁻¹ * l2 + 3 * lu u) + (T : ℝ) * (6 * (k : ℝ) * lu u)) *
        (|alpha_n g (smv c xs)| ^ k * d))
      (fiter rnd (alphah_n rnd g) (T + 1) mh k)
      (smom (piter (alpha_n g) beta (T + 1) (c, xs)).1 k
        (piter (alpha_n g) beta (T + 1) (c, xs)).2) := by
  have h := normalized_linear_bound Hu rnd_rel g k T l0 l2 d mh (smv c xs) Hk Hg Hm2 Hl2 R2 Hm
  rwa [← eiter_is_particles (alpha_n g) beta (T + 1) c xs k] at h

/-- reals/BladeShiftedFeedback.v `normalized_ensemble_bound_dom`: `normalized_ensemble_bound` with
its domain: the bound, and at every step a positive true `M_2`, a positive float `M_2` and a
nonzero float divisor `fl(sqrt M_2)`. -/
theorem normalized_ensemble_bound_dom (g : ℝ) (beta : ℝ → (ℕ → ℝ) → ℝ) (r : ℕ) (l0 : ℝ)
    (mh : ℕ → ℝ) (c : ℝ) (xs : List ℝ) (Hr : 2 ≤ r) (Hl0 : 0 ≤ l0) (Hg : g ≠ 0)
    (Hm2 : 0 < smom c 2 xs) (Hm : ∀ k, 1 ≤ k → k ≤ r → rcl l0 (mh k) (smom c k xs)) (T : ℕ) :
    (∀ k, 1 ≤ k → k ≤ r →
      rcl (rad u r 2⁻¹ (2 * lu u) l0 T) (fiter rnd (alphah_n rnd g) T mh k)
        (smom (piter (alpha_n g) beta T (c, xs)).1 k (piter (alpha_n g) beta T (c, xs)).2)) ∧
      0 < smom (piter (alpha_n g) beta T (c, xs)).1 2 (piter (alpha_n g) beta T (c, xs)).2 ∧
      0 < fiter rnd (alphah_n rnd g) T mh 2 ∧
      0 < rnd √(fiter rnd (alphah_n rnd g) T mh 2) := by
  have hmh : 0 < mh 2 := rcl_pos _ _ _ (Hm 2 (by omega) Hr) Hm2
  obtain ⟨e, -, f1, f2⟩ := normalized_domain Hu rnd_rel g T (smv c xs) mh Hg Hm2 hmh
  rw [← eiter_is_particles (alpha_n g) beta T c xs 2] at e
  exact ⟨normalized_ensemble_bound u rnd g beta r l0 mh c xs Hu rnd_rel Hr Hl0 Hm T, e, f1, f2⟩

end NormalizedRounded

/-- reals/BladeShiftedFeedback.v `piter_length`: the particle iteration keeps the particle
count. -/
theorem piter_length (alpha : (ℕ → ℝ) → ℝ) (beta : ℝ → (ℕ → ℝ) → ℝ) (T : ℕ) :
    ∀ (c : ℝ) (xs : List ℝ), (piter alpha beta T (c, xs)).2.length = xs.length := by
  induction T with
  | zero => intro c xs; rfl
  | succ T ih => intro c xs; exact (ih _ _).trans (List.length_map ..)

end Blade.Reals.ShiftedFeedback
