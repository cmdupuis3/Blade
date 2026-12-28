module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import BladeProofs.Binomial
public import BladeProofs.Summary
public import BladeProofs.MomentClosure
public import BladeProofs.ShiftedMoments
public import BladeProofs.Reals.ShiftedFeedback

/-!
# reals/BladeShiftedVariance.v: the variance in a floating-point coefficient

`BladeShiftedFeedback.v` bounds coefficients built by products, powers, reciprocals, square roots
and positive sums. The variance `M_2/N - (M_1/N)^2` has a subtraction. It is harmless because the
subtrahend is dominated: `rho = M_1^2 / (N M_2)` is invariant under affine steps.

* Part A: `rcl_diff_dominant`: for `0 ≤ z ≤ rho y`, `rho < 1`, operands at log-errors `ly`, `lz`
  give `y - z` to log-error `-ln Lo`, whenever `Lo > 0`.
* Part B: `variance_rcl`: the variance as a float program computes it.
* Part C: `feedback_bound_inv`: the feedback theorem with a general error function and an invariant
  of the true run.
* Part D: `renormalized_by_stddev_bound`: `x' = (g / sd) x + b`.
* Part E: the same from an absolute error on `M_1`, which enters the variance squared.
* Part F: the run-time check of `rho`: `rho_certified_upper`, `stddev_admission_sound`.
* Part G: with `N` the particle count, `vex` is the particles' population variance.

The standard rounding model is the hypothesis `rnd_rel` of each theorem that uses it. The radius is
a worst-case upper bound, not a proved cost.

Encoding: as in `ShiftedFeedback`. Rocq's `ln` is `rln` (0 on `x ≤ 0`), which `neg_ln_nonneg`
needs: `Real.log x` is `Real.log |x|`, which is positive for `x < -1`.
-/

@[expose] public noncomputable section

namespace Blade.Reals.ShiftedVariance

open Blade.MomentClosure Blade.ShiftedMoments Blade.Reals.ShiftedFeedback
open Real (exp)

/-! ## Part A. Subtraction with a dominant minuend -/

/-- reals/BladeShiftedVariance.v `Lo`. -/
def Lo (ly lz rho : ℝ) : ℝ := (exp (-ly) - exp lz * rho) / (1 - rho)

/-- reals/BladeShiftedVariance.v `exp_inv_pair`. -/
theorem exp_inv_pair (l : ℝ) : exp l * exp (-l) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

theorem Lo_mul (ly lz rho : ℝ) (Hr : rho < 1) :
    Lo ly lz rho * (1 - rho) = exp (-ly) - exp lz * rho :=
  div_mul_cancel₀ _ (by linarith)

theorem Lo_antitone (ly lz ly' lz' rho : ℝ) (Hr : 0 ≤ rho ∧ rho < 1) (h1 : ly ≤ ly')
    (h2 : lz ≤ lz') : Lo ly' lz' rho ≤ Lo ly lz rho := by
  have e1 : exp (-ly') ≤ exp (-ly) := Real.exp_le_exp.2 (by linarith)
  have e2 : exp lz * rho ≤ exp lz' * rho :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h2) Hr.1
  exact div_le_div_of_nonneg_right (by linarith) (by linarith [Hr.2])

/-- reals/BladeShiftedVariance.v `rcl_diff_dominant`. -/
theorem rcl_diff_dominant (ly lz rho yh y zh z : ℝ) (Hy : 0 < y) (Hz0 : 0 ≤ z)
    (Hzr : z ≤ rho * y) (Hrho : 0 ≤ rho ∧ rho < 1) (Ry : rcl ly yh y) (Rz : rcl lz zh z)
    (HLo : 0 < Lo ly lz rho) : rcl (-rln (Lo ly lz rho)) (yh - zh) (y - z) := by
  have P1 := (exp_ge1 ly (rcl_nonneg _ _ _ Ry))
  have Q1 := (exp_ge1 lz (rcl_nonneg _ _ _ Rz))
  obtain ⟨ty, rfl, By1, By2⟩ := Ry
  obtain ⟨tz, rfl, Bz1, Bz2⟩ := Rz
  have PP := exp_inv_pair ly
  have QQ := exp_inv_pair lz
  have hr1 : 0 < 1 - rho := by linarith [Hrho.2]
  have EL := Lo_mul ly lz rho Hrho.2
  have hL : 0 < exp (-ly) - exp lz * rho := EL ▸ mul_pos HLo hr1
  have hPQ : 2 ≤ exp ly * exp lz + exp (-ly) * exp (-lz) := by
    have h := Real.one_le_cosh (ly + lz)
    rw [Real.cosh_eq, neg_add, Real.exp_add, Real.exp_add] at h
    linarith
  rw [rcl, neg_neg, exp_rln HLo, exp_neg_rln HLo]
  generalize Lo ly lz rho = L0 at *
  generalize exp ly = P at *
  generalize exp (-ly) = P' at *
  generalize exp lz = Q at *
  generalize exp (-lz) = Q' at *
  -- the actual ratio
  obtain ⟨ra, rfl⟩ : ∃ ra, z = ra * y := ⟨z / y, (div_mul_cancel₀ _ Hy.ne').symm⟩
  have hra0 : 0 ≤ ra := nonneg_of_mul_nonneg_left Hz0 Hy
  have hrar : ra ≤ rho := le_of_mul_le_mul_right Hzr Hy
  have hra1 : 0 < 1 - ra := by linarith
  have z1 : tz * ra ≤ Q * ra := mul_le_mul_of_nonneg_right Bz2 hra0
  have z2 : Q' * ra ≤ tz * ra := mul_le_mul_of_nonneg_right Bz1 hra0
  refine ⟨(ty - tz * ra) / (1 - ra), ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff hra1.ne']
    ring
  · rw [le_div_iff₀ hra1]
    refine le_trans ?_ (by linarith : P' - Q * ra ≤ ty - tz * ra)
    refine le_of_mul_le_mul_right ?_ hr1
    have h := mul_nonneg (by linarith : 0 ≤ Q - P') (by linarith : 0 ≤ rho - ra)
    calc L0 * (1 - ra) * (1 - rho) = L0 * (1 - rho) * (1 - ra) := by ring
      _ = (P' - Q * rho) * (1 - ra) := by rw [EL]
      _ ≤ (P' - Q * ra) * (1 - rho) := by linarith
  · rw [div_le_iff₀ hra1, inv_mul_eq_div, le_div_iff₀ HLo]
    refine le_trans (mul_le_mul_of_nonneg_right
      (by linarith : ty - tz * ra ≤ P - Q' * ra) HLo.le) ?_
    refine le_of_mul_le_mul_right ?_ (mul_pos hr1 hr1)
    have h := mul_nonneg (by linarith : 0 ≤ P - Q') (by linarith : 0 ≤ rho - ra)
    have u2 : (P - Q' * ra) * (1 - rho) ≤ (P - Q' * rho) * (1 - ra) := by linarith
    have u4 : (P - Q' * rho) * (P' - Q * rho) ≤ (1 - rho) * (1 - rho) := by
      have e : (P - Q' * rho) * (P' - Q * rho) =
          P * P' - rho * (P * Q + P' * Q') + Q * Q' * (rho * rho) := by ring
      have := mul_le_mul_of_nonneg_left hPQ Hrho.1
      rw [e, PP, QQ]
      linarith
    calc (P - Q' * ra) * L0 * ((1 - rho) * (1 - rho))
        = (P - Q' * ra) * (1 - rho) * (L0 * (1 - rho)) := by ring
      _ = (P - Q' * ra) * (1 - rho) * (P' - Q * rho) := by rw [EL]
      _ ≤ (P - Q' * rho) * (1 - ra) * (P' - Q * rho) := mul_le_mul_of_nonneg_right u2 hL.le
      _ = (P - Q' * rho) * (P' - Q * rho) * (1 - ra) := by ring
      _ ≤ (1 - rho) * (1 - rho) * (1 - ra) := mul_le_mul_of_nonneg_right u4 hra1.le
      _ = (1 - ra) * ((1 - rho) * (1 - rho)) := by ring

/-- reals/BladeShiftedVariance.v `Lo_le_1`. -/
theorem Lo_le_1 (ly lz rho : ℝ) (H1 : 0 ≤ ly) (H2 : 0 ≤ lz) (Hr : 0 ≤ rho ∧ rho < 1) :
    Lo ly lz rho ≤ 1 := by
  have := mul_le_mul_of_nonneg_right (exp_ge1 lz H2).1 Hr.1
  rw [Lo, div_le_one (by linarith [Hr.2])]
  linarith [(exp_ge1 ly H1).2]

/-- reals/BladeShiftedVariance.v `neg_ln_nonneg`. -/
theorem neg_ln_nonneg (x : ℝ) (Hx : x ≤ 1) : 0 ≤ -rln x := by
  rw [rln]
  split
  · rename_i h
    exact neg_nonneg.2 (Real.log_nonpos h.le Hx)
  · simp

/-- reals/BladeShiftedVariance.v `rcl_scale_const`. -/
theorem rcl_scale_const (l xh x k : ℝ) (H : rcl l xh x) : rcl l (xh * k) (x * k) := by
  obtain ⟨t, rfl, b⟩ := H
  exact ⟨t, by ring, b⟩

/-! ## Part B. The variance, as a float program computes it -/

/-- reals/BladeShiftedVariance.v `vex`: `M_2 / N - (M_1 / N)^2`. -/
def vex (N : ℝ) (m : ℕ → ℝ) : ℝ := m 2 * N⁻¹ - m 1 * N⁻¹ * (m 1 * N⁻¹)

/-- reals/BladeShiftedVariance.v `vfl`: the same in floating point. -/
def vfl (rnd : ℝ → ℝ) (N : ℝ) (mh : ℕ → ℝ) : ℝ :=
  let q := rnd (mh 1 * N⁻¹)
  rnd (rnd (mh 2 * N⁻¹) - rnd (q * q))

/-- reals/BladeShiftedVariance.v `DV`: the log-error of the float variance, from moments at
log-error `l`. -/
def DV (u rho l : ℝ) : ℝ :=
  lu u + -rln (Lo (lu u + l) (lu u + ((lu u + l) + (lu u + l))) rho)

theorem rho_div (N rho m1 m2 : ℝ) (HN : 0 < N) (H : m1 * m1 ≤ rho * (N * m2)) :
    m1 * N⁻¹ * (m1 * N⁻¹) ≤ rho * (m2 * N⁻¹) := by
  have h := mul_le_mul_of_nonneg_right H (by positivity : 0 ≤ N⁻¹ * N⁻¹)
  have e : rho * (N * m2) * (N⁻¹ * N⁻¹) = rho * (m2 * N⁻¹) * (N * N⁻¹) := by ring
  rw [e, mul_inv_cancel₀ HN.ne', mul_one] at h
  linarith

section Variance

variable {u : ℝ} (Hu : 0 ≤ u ∧ u < 1) {rnd : ℝ → ℝ} (rnd_rel : ∀ x, |rnd x - x| ≤ u * |x|)

include Hu rnd_rel

/-- reals/BladeShiftedVariance.v `variance_rcl`. -/
theorem variance_rcl (N rho l : ℝ) (mh m : ℕ → ℝ) (HN : 0 < N) (Hm2 : 0 < m 2)
    (Hrho : m 1 * m 1 ≤ rho * (N * m 2)) (Hr : 0 ≤ rho ∧ rho < 1) (_Hl : 0 ≤ l)
    (H1 : rcl l (mh 1) (m 1)) (H2 : rcl l (mh 2) (m 2))
    (HLo : 0 < Lo (lu u + l) (lu u + ((lu u + l) + (lu u + l))) rho) :
    rcl (DV u rho l) (vfl rnd N mh) (vex N m) := by
  have q := rcl_rnd Hu rnd_rel _ _ _ (rcl_scale_const _ _ _ N⁻¹ H1)
  exact rcl_rnd Hu rnd_rel _ _ _ (rcl_diff_dominant _ _ _ _ _ _ _ (by positivity)
    (mul_self_nonneg _) (rho_div N rho _ _ HN Hrho) Hr
    (rcl_rnd Hu rnd_rel _ _ _ (rcl_scale_const _ _ _ _ H2))
    (rcl_rnd Hu rnd_rel _ _ _ (rcl_mul _ _ _ _ _ _ q q)) HLo)

end Variance

/-! ## Part C. The feedback theorem with a general error function

`phi` need not be linear: the variance rule is not. The radius iterates `phi` and is checked
against the range where `phi` is valid. -/

/-- reals/BladeShiftedVariance.v `gstep`. -/
def gstep (u : ℝ) (r : ℕ) (phi : ℝ → ℝ) (l : ℝ) : ℝ := l + (r : ℝ) * (phi l + lu u)

/-- reals/BladeShiftedVariance.v `grad`. -/
def grad (u : ℝ) (r : ℕ) (phi : ℝ → ℝ) (l : ℝ) : ℕ → ℝ
  | 0 => l
  | T' + 1 => grad u r phi (gstep u r phi l) T'

section General

variable {u : ℝ} (Hu : 0 ≤ u ∧ u < 1) (r : ℕ) {phi : ℝ → ℝ} (phi_nonneg : ∀ l, 0 ≤ l → 0 ≤ phi l)

include Hu phi_nonneg

/-- reals/BladeShiftedVariance.v `gstep_ge`. -/
theorem gstep_ge (l : ℝ) (Hl : 0 ≤ l) : l ≤ gstep u r phi l := by
  have h1 := phi_nonneg l Hl
  have h2 := lu_nonneg Hu
  have : 0 ≤ (r : ℝ) * (phi l + lu u) := by positivity
  rw [gstep]
  linarith

/-- reals/BladeShiftedVariance.v `grad_ge`. -/
theorem grad_ge (T : ℕ) : ∀ l : ℝ, 0 ≤ l → l ≤ grad u r phi l T := by
  induction T with
  | zero => intro l _; exact le_rfl
  | succ T ih =>
    intro l Hl
    have h := gstep_ge Hu r phi_nonneg l Hl
    exact h.trans (ih _ (Hl.trans h))

/-- reals/BladeShiftedVariance.v `feedback_bound_rel`: the feedback theorem over an arbitrary
radius-indexed relation. -/
theorem feedback_bound_rel {rnd : ℝ → ℝ} {alpha alphah : (ℕ → ℝ) → ℝ} (lmax : ℝ)
    (Inv : (ℕ → ℝ) → Prop) (Rel : ℝ → (ℕ → ℝ) → (ℕ → ℝ) → Prop)
    (Rel_step : ∀ (l : ℝ) (mh m : ℕ → ℝ), 0 ≤ l → l ≤ lmax → Inv m → Rel l mh m →
      Rel (gstep u r phi l) (fstep rnd alphah mh) (estep alpha m))
    (Inv_step : ∀ m, Inv m → Inv (estep alpha m)) (T : ℕ) :
    ∀ (l0 : ℝ) (mh m : ℕ → ℝ), 0 ≤ l0 → Inv m → grad u r phi l0 T ≤ lmax → Rel l0 mh m →
      Rel (grad u r phi l0 T) (fiter rnd alphah T mh) (eiter alpha T m) := by
  induction T with
  | zero => intro l0 mh m _ _ _ HR; exact HR
  | succ T ih =>
    intro l0 mh m Hl0 HI Hmax HR
    have g1 := gstep_ge Hu r phi_nonneg l0 Hl0
    have g2 := grad_ge Hu r phi_nonneg T _ (Hl0.trans g1)
    exact ih _ _ _ (Hl0.trans g1) (Inv_step m HI) Hmax
      (Rel_step l0 mh m Hl0 (g1.trans (g2.trans Hmax)) HI HR)

variable {rnd : ℝ → ℝ} (rnd_rel : ∀ x, |rnd x - x| ≤ u * |x|) {alpha alphah : (ℕ → ℝ) → ℝ}
  {lmax : ℝ} {Inv : (ℕ → ℝ) → Prop}
  (alpha_stable_on : ∀ (l : ℝ) (mh m : ℕ → ℝ), 0 ≤ l → l ≤ lmax → Inv m →
    (∀ k, 1 ≤ k → k ≤ r → rcl l (mh k) (m k)) → rcl (phi l) (alphah mh) (alpha m))

include rnd_rel alpha_stable_on

/-- reals/BladeShiftedVariance.v `gstep_rcl`. -/
theorem gstep_rcl (l : ℝ) (mh m : ℕ → ℝ) (Hl : 0 ≤ l) (Hlm : l ≤ lmax) (HI : Inv m)
    (Hm : ∀ k, 1 ≤ k → k ≤ r → rcl l (mh k) (m k)) (k : ℕ) (Hk1 : 1 ≤ k) (Hkr : k ≤ r) :
    rcl (gstep u r phi l) (fstep rnd alphah mh k) (estep alpha m k) := by
  have hp := phi_nonneg l Hl
  have hlu := lu_nonneg Hu
  have p := fpow_rcl Hu rnd_rel _ _ _ k Hk1 hp (alpha_stable_on l mh m Hl Hlm HI Hm)
  refine rcl_mono _ _ _ _ ?_
    (rcl_rnd Hu rnd_rel _ _ _ (rcl_mul _ _ _ _ _ _ p (Hm k Hk1 Hkr)))
  have h : (k : ℝ) * (phi l + lu u) ≤ r * (phi l + lu u) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 Hkr) (by positivity)
  rw [gstep, Nat.cast_sub Hk1, Nat.cast_one]
  linarith

/-- reals/BladeShiftedVariance.v `feedback_bound_inv`, the general feedback bound: valid as long as
the radius stays in the range where the coefficient's error rule holds. -/
theorem feedback_bound_inv (Inv_step : ∀ m, Inv m → Inv (estep alpha m)) (T : ℕ) (l0 : ℝ)
    (mh m : ℕ → ℝ) (Hl0 : 0 ≤ l0) (HI : Inv m) (Hmax : grad u r phi l0 T ≤ lmax)
    (Hm : ∀ k, 1 ≤ k → k ≤ r → rcl l0 (mh k) (m k)) :
    ∀ k, 1 ≤ k → k ≤ r →
      rcl (grad u r phi l0 T) (fiter rnd alphah T mh k) (eiter alpha T m k) :=
  feedback_bound_rel Hu r phi_nonneg lmax Inv
    (fun l mh m => ∀ k, 1 ≤ k → k ≤ r → rcl l (mh k) (m k))
    (fun l mh m => gstep_rcl Hu r phi_nonneg rnd_rel alpha_stable_on l mh m) Inv_step T l0 mh m
    Hl0 HI Hmax Hm

end General

/-! ## Part D. The instance: renormalization by the floating-point standard deviation -/

/-- reals/BladeShiftedVariance.v `alpha_sd`. -/
def alpha_sd (N g : ℝ) (m : ℕ → ℝ) : ℝ := g * (√(vex N m))⁻¹

/-- reals/BladeShiftedVariance.v `alphah_sd`. -/
def alphah_sd (rnd : ℝ → ℝ) (N g : ℝ) (mh : ℕ → ℝ) : ℝ := rnd (g * (rnd √(vfl rnd N mh))⁻¹)

/-- reals/BladeShiftedVariance.v `Inv_sd`: `rho` bounds `M_1^2 / (N M_2)`. -/
def Inv_sd (N rho : ℝ) (m : ℕ → ℝ) : Prop := 0 < m 2 ∧ m 1 * m 1 ≤ rho * (N * m 2)

/-- reals/BladeShiftedVariance.v `phi_sd`. -/
def phi_sd (u rho l : ℝ) : ℝ := lu u + (lu u + DV u rho l / 2)

section Stddev

variable {N rho : ℝ} (HN : 0 < N) (Hrho : 0 ≤ rho ∧ rho < 1)

include HN Hrho

/-- reals/BladeShiftedVariance.v `vex_pos`. -/
theorem vex_pos (m : ℕ → ℝ) (HI : Inv_sd N rho m) : 0 < vex N m := by
  have h := rho_div N rho _ _ HN HI.2
  have hp : 0 < m 2 * N⁻¹ := mul_pos HI.1 (inv_pos.2 HN)
  have := mul_lt_mul_of_pos_right Hrho.2 hp
  rw [vex]
  linarith

/-- reals/BladeShiftedVariance.v `Inv_sd_step`: `rho` is invariant under the exact affine
step. -/
theorem Inv_sd_step {g : ℝ} (Hg : g ≠ 0) (m : ℕ → ℝ) (HI : Inv_sd N rho m) :
    Inv_sd N rho (estep (alpha_sd N g) m) := by
  have ha : alpha_sd N g m ≠ 0 :=
    mul_ne_zero Hg (inv_ne_zero (Real.sqrt_pos.2 (vex_pos HN Hrho m HI)).ne')
  obtain ⟨H2, H1⟩ := HI
  unfold Inv_sd estep
  refine ⟨by positivity, ?_⟩
  have h := mul_le_mul_of_nonneg_left H1 (sq_nonneg (alpha_sd N g m))
  linarith

variable {u : ℝ} (Hu : 0 ≤ u ∧ u < 1) {rnd : ℝ → ℝ} (rnd_rel : ∀ x, |rnd x - x| ≤ u * |x|)

include Hu rnd_rel

omit HN Hrho in
/-- A coefficient `fl(g / fl(sqrt v))` from a float `v` at log-error `d`. -/
theorem coefficient_rcl (g d vh v : ℝ) (V : rcl d vh v) :
    rcl (lu u + (lu u + d / 2)) (rnd (g * (rnd √vh)⁻¹)) (g * (√v)⁻¹) := by
  have s1 := rcl_rnd Hu rnd_rel _ _ _ (rcl_sqrt _ _ _ V)
  have s3 := rcl_mul _ _ _ _ _ _ (rcl_refl g) (rcl_inv _ _ _ s1)
  rw [zero_add] at s3
  exact rcl_rnd Hu rnd_rel _ _ _ s3

/-- reals/BladeShiftedVariance.v `alpha_sd_stable`: the coefficient's error rule, valid while the
difference rule is. -/
theorem alpha_sd_stable (g lmax l : ℝ) (mh m : ℕ → ℝ) (Hl : 0 ≤ l) (Hlm : l ≤ lmax)
    (HLo : 0 < Lo (lu u + lmax) (lu u + ((lu u + lmax) + (lu u + lmax))) rho)
    (HI : Inv_sd N rho m) (Hm : ∀ k, 1 ≤ k → k ≤ 2 → rcl l (mh k) (m k)) :
    rcl (phi_sd u rho l) (alphah_sd rnd N g mh) (alpha_sd N g m) := by
  have hL := HLo.trans_le (Lo_antitone (lu u + l) (lu u + ((lu u + l) + (lu u + l))) _ _ rho Hrho
    (by linarith) (by linarith))
  exact coefficient_rcl Hu rnd_rel g _ _ _ (variance_rcl Hu rnd_rel N rho l mh m HN HI.1 HI.2 Hrho
    Hl (Hm 1 le_rfl (by omega)) (Hm 2 (by omega) le_rfl) hL)

omit HN rnd_rel in
theorem phi_sd_nonneg (l : ℝ) (Hl : 0 ≤ l) : 0 ≤ phi_sd u rho l := by
  have h := lu_nonneg Hu
  have := neg_ln_nonneg _ (Lo_le_1 (lu u + l) (lu u + ((lu u + l) + (lu u + l))) rho
    (by linarith) (by linarith) Hrho)
  unfold phi_sd DV
  linarith

/-- reals/BladeShiftedVariance.v `renormalized_by_stddev_bound`: the float reduced run against the
true particle system, whose coefficient is `g` over its true standard deviation. -/
theorem renormalized_by_stddev_bound {g : ℝ} (Hg : g ≠ 0) (beta : ℝ → (ℕ → ℝ) → ℝ)
    (lmax l0 : ℝ) (mh : ℕ → ℝ) (c : ℝ) (xs : List ℝ) (T : ℕ)
    (HLo : 0 < Lo (lu u + lmax) (lu u + ((lu u + lmax) + (lu u + lmax))) rho) (Hl0 : 0 ≤ l0)
    (HI : Inv_sd N rho (smv c xs)) (Hmax : grad u 2 (phi_sd u rho) l0 T ≤ lmax)
    (Hm : ∀ k, 1 ≤ k → k ≤ 2 → rcl l0 (mh k) (smom c k xs)) (k : ℕ) (Hk1 : 1 ≤ k) (Hkr : k ≤ 2) :
    rcl (grad u 2 (phi_sd u rho) l0 T) (fiter rnd (alphah_sd rnd N g) T mh k)
      (smom (piter (alpha_sd N g) beta T (c, xs)).1 k
        (piter (alpha_sd N g) beta T (c, xs)).2) := by
  have h := feedback_bound_inv Hu 2 (phi_sd_nonneg Hrho Hu) rnd_rel
    (fun l mh1 m1 Hl Hlm HI1 Hm1 =>
      alpha_sd_stable HN Hrho Hu rnd_rel g lmax l mh1 m1 Hl Hlm HLo HI1 Hm1)
    (Inv_sd_step HN Hrho Hg) T l0 mh (smv c xs) Hl0 HI Hmax Hm k Hk1 Hkr
  rwa [← eiter_is_particles (alpha_sd N g) beta T c xs k] at h

end Stddev

/-! ## Part E. The variance from an absolute `M_1` error

`M_1` enters the variance only through `(M_1 / N)^2`, so an absolute error on it is harmless. -/

/-- reals/BladeShiftedVariance.v `rcl_diff_dominant_mixed`: the dominant subtraction with an
absolute error `|ez| ≤ delta y` on the subtrahend. -/
theorem rcl_diff_dominant_mixed (ly lz rho delta yh y zh0 z ez : ℝ) (Hy : 0 < y) (Hz0 : 0 ≤ z)
    (Hzr : z ≤ rho * y) (Hrho : 0 ≤ rho ∧ rho < 1) (Hd : 0 ≤ delta) (Ry : rcl ly yh y)
    (Rz : rcl lz zh0 z) (He : |ez| ≤ delta * y) (HL : 0 < Lo ly lz rho - delta / (1 - rho)) :
    rcl (-rln (Lo ly lz rho - delta / (1 - rho))) (yh - (zh0 + ez)) (y - z) := by
  have hr1 : 0 < 1 - rho := by linarith [Hrho.2]
  have hL1 := Lo_le_1 ly lz rho (rcl_nonneg _ _ _ Ry) (rcl_nonneg _ _ _ Rz) Hrho
  have hx : 0 ≤ delta / (1 - rho) := by positivity
  have hxe : delta / (1 - rho) * (1 - rho) = delta := div_mul_cancel₀ _ hr1.ne'
  have ha : 0 < Lo ly lz rho := by linarith
  obtain ⟨th, E, B1, B2⟩ := rcl_diff_dominant ly lz rho yh y zh0 z Hy Hz0 Hzr Hrho Ry Rz ha
  rw [neg_neg, exp_rln ha] at B1
  rw [exp_neg_rln ha] at B2
  rw [rcl, neg_neg, exp_rln HL, exp_neg_rln HL]
  generalize Lo ly lz rho = a at *
  generalize delta / (1 - rho) = x at *
  have hyz : (1 - rho) * y ≤ y - z := by linarith
  have hyz0 : 0 < y - z := (mul_pos hr1 Hy).trans_le hyz
  have hez : |ez| ≤ x * (y - z) :=
    calc |ez| ≤ delta * y := He
      _ = x * ((1 - rho) * y) := by rw [← hxe]; ring
      _ ≤ x * (y - z) := mul_le_mul_of_nonneg_left hyz hx
  have hq : |ez / (y - z)| ≤ x := by
    rwa [abs_div, abs_of_pos hyz0, div_le_iff₀ hyz0]
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  refine ⟨th - ez / (y - z), ?_, by linarith, ?_⟩
  · rw [sub_mul, div_mul_cancel₀ _ hyz0.ne', ← E]
    ring
  · have hi : 1 ≤ a⁻¹ := (one_le_inv₀ ha).2 hL1
    have key : (a⁻¹ + x) * (a - x) ≤ 1 := by
      have h1 : a⁻¹ * a = 1 := inv_mul_cancel₀ ha.ne'
      have h2 : 0 ≤ x * (a⁻¹ - a + x) := mul_nonneg hx (by linarith)
      have h3 : (a⁻¹ + x) * (a - x) = a⁻¹ * a - x * (a⁻¹ - a + x) := by ring
      linarith
    have h : a⁻¹ + x ≤ (a - x)⁻¹ := by
      rw [← one_div (a - x), le_div_iff₀ HL]
      exact key
    linarith

/-- reals/BladeShiftedVariance.v `deltam`: the absolute part of the float `(M_1 / N)^2`, in units
of `M_2 / N`, from `M_1` seeded with the absolute error `s sqrt(N M_2)`. -/
def deltam (u rho l s : ℝ) : ℝ := exp (3 * lu u) * (2 * exp l * √rho * s + s * s)

/-- reals/BladeShiftedVariance.v `DVm`. -/
def DVm (u rho l s : ℝ) : ℝ :=
  lu u + -rln (Lo (lu u + l) (lu u + ((lu u + l) + (lu u + l))) rho -
    deltam u rho l s / (1 - rho))

/-- reals/BladeShiftedVariance.v `deltam_nonneg`. -/
theorem deltam_nonneg (u rho l s : ℝ) (Hs : 0 ≤ s) : 0 ≤ deltam u rho l s := by
  unfold deltam
  positivity

/-- reals/BladeShiftedVariance.v `deltam_exact_mean`: at an exact mean the `M_1` error enters
squared. -/
theorem deltam_exact_mean (u l s : ℝ) : deltam u 0 l s = exp (3 * lu u) * (s * s) := by
  rw [deltam, Real.sqrt_zero]
  ring

section VarianceMixed

variable {u : ℝ} (Hu : 0 ≤ u ∧ u < 1) {rnd : ℝ → ℝ} (rnd_rel : ∀ x, |rnd x - x| ≤ u * |x|)

include Hu rnd_rel

/-- reals/BladeShiftedVariance.v `variance_rcl_mixed`. -/
theorem variance_rcl_mixed (N rho l s : ℝ) (mh m : ℕ → ℝ) (HN : 0 < N) (Hm2 : 0 < m 2)
    (Hrho : m 1 * m 1 ≤ rho * (N * m 2)) (Hr : 0 ≤ rho ∧ rho < 1) (_Hl : 0 ≤ l) (Hs : 0 ≤ s)
    (M1 : mcl l (s * √(N * m 2)) (mh 1) (m 1)) (H2 : rcl l (mh 2) (m 2))
    (HLo : 0 < Lo (lu u + l) (lu u + ((lu u + l) + (lu u + l))) rho -
      deltam u rho l s / (1 - rho)) :
    rcl (DVm u rho l s) (vfl rnd N mh) (vex N m) := by
  obtain ⟨t1, e1, E1, B1, D1⟩ := M1
  refine rcl_rnd Hu rnd_rel _ _ _ ?_
  obtain ⟨tq, Eq, Bq⟩ := rnd_rcl Hu rnd_rel (mh 1 * N⁻¹)
  obtain ⟨tr, Er, Br⟩ := rnd_rcl Hu rnd_rel (rnd (mh 1 * N⁻¹) * rnd (mh 1 * N⁻¹))
  have Ez : rnd (rnd (mh 1 * N⁻¹) * rnd (mh 1 * N⁻¹)) =
      tr * ((tq * t1) * (tq * t1)) * (m 1 * N⁻¹ * (m 1 * N⁻¹)) +
        tr * (tq * tq) * (2 * t1 * m 1 * e1 + e1 * e1) * (N⁻¹ * N⁻¹) := by
    rw [Er, Eq, E1]
    ring
  rw [Ez]
  have Bk := factor_mul _ _ _ _ Br (factor_mul _ _ _ _ Bq Bq)
  have hk0 : 0 < tr * (tq * tq) := (Real.exp_pos _).trans_le Bk.1
  have ht1 : 0 < t1 := (Real.exp_pos _).trans_le B1.1
  have hNm : 0 < N * m 2 := mul_pos HN Hm2
  refine rcl_diff_dominant_mixed _ _ rho (deltam u rho l s) _ _ _ _ _ (by positivity)
    (mul_self_nonneg _) (rho_div N rho _ _ HN Hrho) Hr (deltam_nonneg u rho l s Hs)
    (rcl_rnd Hu rnd_rel _ _ _ (rcl_scale_const _ _ _ _ H2))
    ⟨_, rfl, factor_mul _ _ _ _ Br
      (factor_mul _ _ _ _ (factor_mul _ _ _ _ Bq B1) (factor_mul _ _ _ _ Bq B1))⟩ ?_ HLo
  -- the absolute part of the square, against `M_2 / N`
  have hK : tr * (tq * tq) ≤ exp (3 * lu u) :=
    Bk.2.trans (le_of_eq (congrArg exp (by ring)))
  have hm1 : |m 1| ≤ √rho * √(N * m 2) := by
    rw [← Real.sqrt_mul Hr.1]
    exact Real.abs_le_sqrt (by rw [sq]; exact Hrho)
  have hSS : √(N * m 2) * √(N * m 2) = N * m 2 := Real.mul_self_sqrt hNm.le
  have hW : |2 * t1 * m 1 * e1 + e1 * e1| ≤ (2 * exp l * √rho * s + s * s) * (N * m 2) := by
    have a1 : t1 * |m 1| ≤ exp l * (√rho * √(N * m 2)) :=
      mul_le_mul B1.2 hm1 (abs_nonneg _) (Real.exp_pos _).le
    have a2 : t1 * |m 1| * |e1| ≤ exp l * (√rho * √(N * m 2)) * (s * √(N * m 2)) :=
      mul_le_mul a1 D1 (abs_nonneg _) (by positivity)
    have a3 : |e1| * |e1| ≤ s * √(N * m 2) * (s * √(N * m 2)) :=
      mul_le_mul D1 D1 (abs_nonneg _) (by positivity)
    calc |2 * t1 * m 1 * e1 + e1 * e1| ≤ |2 * t1 * m 1 * e1| + |e1 * e1| := abs_add_le _ _
      _ = 2 * (t1 * |m 1| * |e1|) + |e1| * |e1| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos ht1, abs_two]
        ring
      _ ≤ 2 * (exp l * (√rho * √(N * m 2)) * (s * √(N * m 2))) +
          s * √(N * m 2) * (s * √(N * m 2)) := by linarith
      _ = (2 * exp l * √rho * s + s * s) * (√(N * m 2) * √(N * m 2)) := by ring
      _ = _ := by rw [hSS]
  rw [abs_mul, abs_mul, abs_of_pos hk0, abs_of_pos (by positivity : 0 < N⁻¹ * N⁻¹)]
  calc tr * (tq * tq) * |2 * t1 * m 1 * e1 + e1 * e1| * (N⁻¹ * N⁻¹)
      ≤ exp (3 * lu u) * ((2 * exp l * √rho * s + s * s) * (N * m 2)) * (N⁻¹ * N⁻¹) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hK hW (abs_nonneg _) (Real.exp_pos _).le)
          (by positivity)
    _ = deltam u rho l s * (m 2 * N⁻¹) * (N * N⁻¹) := by rw [deltam]; ring
    _ = deltam u rho l s * (m 2 * N⁻¹) := by rw [mul_inv_cancel₀ HN.ne', mul_one]

end VarianceMixed

/-! ### The standard-deviation instance with an absolute `M_1` seed error -/

/-- reals/BladeShiftedVariance.v `sig`. -/
def sig (s0 l0 l : ℝ) : ℝ := s0 * exp (l - l0)

/-- reals/BladeShiftedVariance.v `phi_m`. -/
def phi_m (u rho s0 l0 l : ℝ) : ℝ := lu u + (lu u + DVm u rho l (sig s0 l0 l) / 2)

/-- reals/BladeShiftedVariance.v `Rel_sd`: `M_2` at log-error `l`, `M_1` at log-error `l` plus an
absolute error `sig(l) sqrt(N M_2)`. -/
def Rel_sd (N s0 l0 l : ℝ) (mh m : ℕ → ℝ) : Prop :=
  rcl l (mh 2) (m 2) ∧ mcl l (sig s0 l0 l * √(N * m 2)) (mh 1) (m 1)

/-- reals/BladeShiftedVariance.v `sig_nonneg`. -/
theorem sig_nonneg (s0 l0 : ℝ) (Hs0 : 0 ≤ s0) (l : ℝ) : 0 ≤ sig s0 l0 l := by
  unfold sig
  positivity

section StddevMixed

variable {u : ℝ} (Hu : 0 ≤ u ∧ u < 1) {rho s0 : ℝ} (l0 : ℝ) (Hrho : 0 ≤ rho ∧ rho < 1)
  (Hs0 : 0 ≤ s0)

include Hrho Hs0

/-- reals/BladeShiftedVariance.v `Lom_mono`. -/
theorem Lom_mono (l lmax : ℝ) (_Hl : 0 ≤ l) (Hlm : l ≤ lmax)
    (H : 0 < Lo (lu u + lmax) (lu u + ((lu u + lmax) + (lu u + lmax))) rho -
      deltam u rho lmax (sig s0 l0 lmax) / (1 - rho)) :
    0 < Lo (lu u + l) (lu u + ((lu u + l) + (lu u + l))) rho -
      deltam u rho l (sig s0 l0 l) / (1 - rho) := by
  have h1 := Lo_antitone (lu u + l) (lu u + ((lu u + l) + (lu u + l))) (lu u + lmax)
    (lu u + ((lu u + lmax) + (lu u + lmax))) rho Hrho (by linarith) (by linarith)
  have x1 : exp l ≤ exp lmax := Real.exp_le_exp.2 Hlm
  have x3 : sig s0 l0 l ≤ sig s0 l0 lmax :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) Hs0
  have x0 := sig_nonneg s0 l0 Hs0 l
  have x4 := x0.trans x3
  have hd : deltam u rho l (sig s0 l0 l) ≤ deltam u rho lmax (sig s0 l0 lmax) := by
    unfold deltam
    gcongr
  have h2 := div_le_div_of_nonneg_right hd (by linarith [Hrho.2] : 0 ≤ 1 - rho)
  linarith

include Hu

/-- reals/BladeShiftedVariance.v `phi_m_nonneg`. -/
theorem phi_m_nonneg (l : ℝ) (Hl : 0 ≤ l) : 0 ≤ phi_m u rho s0 l0 l := by
  have h := lu_nonneg Hu
  have h1 := Lo_le_1 (lu u + l) (lu u + ((lu u + l) + (lu u + l))) rho (by linarith) (by linarith)
    Hrho
  have h2 : 0 ≤ deltam u rho l (sig s0 l0 l) / (1 - rho) :=
    div_nonneg (deltam_nonneg _ _ _ _ (sig_nonneg s0 l0 Hs0 l)) (by linarith [Hrho.2])
  have := neg_ln_nonneg (Lo (lu u + l) (lu u + ((lu u + l) + (lu u + l))) rho -
    deltam u rho l (sig s0 l0 l) / (1 - rho)) (by linarith)
  unfold phi_m DVm
  linarith

variable {rnd : ℝ → ℝ} (rnd_rel : ∀ x, |rnd x - x| ≤ u * |x|) {N : ℝ} (HN : 0 < N)

include rnd_rel HN

/-- reals/BladeShiftedVariance.v `alpha_sd_stable_mixed`. -/
theorem alpha_sd_stable_mixed (g lmax l : ℝ) (mh m : ℕ → ℝ) (Hl : 0 ≤ l) (Hlm : l ≤ lmax)
    (HLo : 0 < Lo (lu u + lmax) (lu u + ((lu u + lmax) + (lu u + lmax))) rho -
      deltam u rho lmax (sig s0 l0 lmax) / (1 - rho))
    (HI : Inv_sd N rho m) (HR : Rel_sd N s0 l0 l mh m) :
    rcl (phi_m u rho s0 l0 l) (alphah_sd rnd N g mh) (alpha_sd N g m) :=
  coefficient_rcl Hu rnd_rel g _ _ _ (variance_rcl_mixed Hu rnd_rel N rho l (sig s0 l0 l) mh m HN
    HI.1 HI.2 Hrho Hl (sig_nonneg s0 l0 Hs0 l) HR.2 HR.1
    (Lom_mono l0 Hrho Hs0 l lmax Hl Hlm HLo))

/-- reals/BladeShiftedVariance.v `Rel_sd_step`: `sig` grows only by the rounding factor, because it
is measured in units of `sqrt(N M_2)`, which the exact step scales like `M_1`. -/
theorem Rel_sd_step (g lmax l : ℝ) (mh m : ℕ → ℝ) (Hl : 0 ≤ l) (Hlm : l ≤ lmax)
    (HLo : 0 < Lo (lu u + lmax) (lu u + ((lu u + lmax) + (lu u + lmax))) rho -
      deltam u rho lmax (sig s0 l0 lmax) / (1 - rho))
    (HI : Inv_sd N rho m) (HR : Rel_sd N s0 l0 l mh m) :
    Rel_sd N s0 l0 (gstep u 2 (phi_m u rho s0 l0) l) (fstep rnd (alphah_sd rnd N g) mh)
      (estep (alpha_sd N g) m) := by
  have ha := alpha_sd_stable_mixed Hu l0 Hrho Hs0 rnd_rel HN g lmax l mh m Hl Hlm HLo HI HR
  have hp := phi_m_nonneg Hu l0 Hrho Hs0 l Hl
  have hlam := lu_nonneg Hu
  constructor
  · have p := fpow_rcl Hu rnd_rel _ _ _ 2 (by omega) hp ha
    refine rcl_mono _ _ _ _ (le_of_eq ?_)
      (rcl_rnd Hu rnd_rel _ _ _ (rcl_mul _ _ _ _ _ _ p HR.1))
    rw [gstep]
    norm_num
    ring
  · have s1 := mcl_step Hu rnd_rel _ _ _ _ _ _ _ 1 le_rfl hp HR.2 ha
    refine mcl_mono _ _ _ _ _ _ ?_ ?_ s1
    · rw [gstep]
      push_cast
      linarith
    · have hsq : √(N * estep (alpha_sd N g) m 2) = |alpha_sd N g m| * √(N * m 2) := by
        rw [estep, show N * (alpha_sd N g m ^ 2 * m 2) = alpha_sd N g m ^ 2 * (N * m 2) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
      rw [hsq, sig, sig, gstep, pow_one, Nat.cast_one, one_mul, one_mul]
      have x : exp (phi_m u rho s0 l0 l + lu u) * exp (l - l0) ≤
          exp (l + ((2 : ℕ) : ℝ) * (phi_m u rho s0 l0 l + lu u) - l0) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        push_cast
        linarith
      calc exp (phi_m u rho s0 l0 l + lu u) *
            (|alpha_sd N g m| * (s0 * exp (l - l0) * √(N * m 2)))
          = s0 * (exp (phi_m u rho s0 l0 l + lu u) * exp (l - l0)) *
            (|alpha_sd N g m| * √(N * m 2)) := by ring
        _ ≤ s0 * exp (l + ((2 : ℕ) : ℝ) * (phi_m u rho s0 l0 l + lu u) - l0) *
            (|alpha_sd N g m| * √(N * m 2)) := by gcongr

/-- reals/BladeShiftedVariance.v `renormalized_by_stddev_mixed`, the contract from a mixed seed:
`M_2` relative, `M_1` relative plus an absolute error `s0 sqrt(N M_2)`. -/
theorem renormalized_by_stddev_mixed {g : ℝ} (Hg : g ≠ 0) (beta : ℝ → (ℕ → ℝ) → ℝ) (lmax : ℝ)
    (mh : ℕ → ℝ) (c : ℝ) (xs : List ℝ) (T : ℕ)
    (HLo : 0 < Lo (lu u + lmax) (lu u + ((lu u + lmax) + (lu u + lmax))) rho -
      deltam u rho lmax (sig s0 l0 lmax) / (1 - rho)) (Hl0 : 0 ≤ l0)
    (HI : Inv_sd N rho (smv c xs)) (Hmax : grad u 2 (phi_m u rho s0 l0) l0 T ≤ lmax)
    (R2 : rcl l0 (mh 2) (smom c 2 xs))
    (M1 : mcl l0 (s0 * √(N * smom c 2 xs)) (mh 1) (smom c 1 xs)) :
    let st := piter (alpha_sd N g) beta T (c, xs)
    rcl (grad u 2 (phi_m u rho s0 l0) l0 T) (fiter rnd (alphah_sd rnd N g) T mh 2)
        (smom st.1 2 st.2) ∧
      mcl (grad u 2 (phi_m u rho s0 l0) l0 T)
        (sig s0 l0 (grad u 2 (phi_m u rho s0 l0) l0 T) * √(N * smom st.1 2 st.2))
        (fiter rnd (alphah_sd rnd N g) T mh 1) (smom st.1 1 st.2) := by
  intro st
  have hR : Rel_sd N s0 l0 l0 mh (smv c xs) := by
    refine ⟨R2, ?_⟩
    rw [sig, sub_self, Real.exp_zero, mul_one]
    exact M1
  have h := feedback_bound_rel Hu 2 (phi_m_nonneg Hu l0 Hrho Hs0) lmax (Inv_sd N rho)
    (Rel_sd N s0 l0)
    (fun l mh m Hl Hlm HI HR => Rel_sd_step Hu l0 Hrho Hs0 rnd_rel HN g lmax l mh m Hl Hlm HLo HI HR)
    (Inv_sd_step HN Hrho Hg) T l0 mh (smv c xs) Hl0 HI Hmax hR
  rw [Rel_sd, ← eiter_is_particles (alpha_sd N g) beta T c xs 2,
    ← eiter_is_particles (alpha_sd N g) beta T c xs 1] at h
  exact h

end StddevMixed

/-- reals/BladeShiftedVariance.v `seed_witness_rho_zero`: for the obstruction seed the true `M_1`
about the computed shift is 0, so the true `rho` is 0. -/
theorem seed_witness_rho_zero : Inv_sd 3 0 (smv 1 seed_xs) := by
  have h1 : smv 1 seed_xs 1 = 0 := seed_true_first_moment_zero
  refine ⟨?_, by rw [h1]; simp⟩
  norm_num [smv, smom, psum, seed_xs]

/-! ## Part F. The admission of `rho` at run time

The theorems need `M_1^2 ≤ rho N M_2` for the true moments. The program has only the float seed,
whose raw ratio can underestimate the true one; inflated, it cannot. -/

/-- reals/BladeShiftedVariance.v `rho_certified_upper`. -/
theorem rho_certified_upper (l1 l2 D N mh1 m1 mh2 m2 : ℝ) (HN : 0 < N) (Hmh2 : 0 < mh2)
    (H1 : mcl l1 D mh1 m1) (H2 : rcl l2 mh2 m2) :
    0 < m2 ∧ m1 * m1 ≤
      exp (2 * l1 + l2) * ((|mh1| + D) * (|mh1| + D) / (N * mh2)) * (N * m2) := by
  obtain ⟨t1, e, E1, B1, D1⟩ := H1
  obtain ⟨t2, E2, B2⟩ := H2
  have ht1 : 0 < t1 := (Real.exp_pos _).trans_le B1.1
  have ht2 : 0 < t2 := (Real.exp_pos _).trans_le B2.1
  have hm2 : 0 < m2 := pos_of_mul_pos_right (E2 ▸ Hmh2) ht2.le
  refine ⟨hm2, ?_⟩
  have hinv : 1 ≤ exp l1 * t1 := by
    rw [← exp_inv_pair l1]
    exact mul_le_mul_of_nonneg_left B1.1 (Real.exp_pos _).le
  have hm1t : |m1| * t1 ≤ |mh1| + D := by
    have h : |mh1 - e| ≤ |mh1| + |e| := abs_sub _ _
    rw [E1, add_sub_cancel_right, abs_mul, abs_of_pos ht1, ← E1] at h
    linarith
  have hm1 : |m1| ≤ exp l1 * (|mh1| + D) :=
    calc |m1| ≤ |m1| * (exp l1 * t1) := le_mul_of_one_le_right (abs_nonneg _) hinv
      _ = exp l1 * (|m1| * t1) := by ring
      _ ≤ exp l1 * (|mh1| + D) := mul_le_mul_of_nonneg_left hm1t (Real.exp_pos _).le
  have hm2b : mh2 ≤ exp l2 * m2 := E2 ▸ mul_le_mul_of_nonneg_right B2.2 hm2.le
  have e1 : exp (2 * l1 + l2) * ((|mh1| + D) * (|mh1| + D) / (N * mh2)) * (N * m2) =
      exp l1 * (|mh1| + D) * (exp l1 * (|mh1| + D)) * (exp l2 * m2 / mh2) := by
    rw [two_mul, Real.exp_add, Real.exp_add]
    field_simp
  calc m1 * m1 = |m1| * |m1| := (abs_mul_abs_self m1).symm
    _ ≤ exp l1 * (|mh1| + D) * (exp l1 * (|mh1| + D)) :=
      mul_le_mul hm1 hm1 (abs_nonneg _) ((abs_nonneg _).trans hm1)
    _ ≤ _ := le_mul_of_one_le_right (mul_self_nonneg _) ((one_le_div Hmh2).2 hm2b)
    _ = _ := e1.symm

/-- reals/BladeShiftedVariance.v `rho_certified_upper_rel`. -/
theorem rho_certified_upper_rel (l N mh1 m1 mh2 m2 : ℝ) (HN : 0 < N) (Hmh2 : 0 < mh2)
    (H1 : rcl l mh1 m1) (H2 : rcl l mh2 m2) :
    0 < m2 ∧ m1 * m1 ≤ exp (3 * l) * (mh1 * mh1 / (N * mh2)) * (N * m2) := by
  have h := rho_certified_upper l l 0 N mh1 m1 mh2 m2 HN Hmh2 (rcl_mcl _ _ _ H1) H2
  rwa [add_zero, abs_mul_abs_self, show 2 * l + l = 3 * l by ring] at h

/-- From a run-time ratio at most `rhoc`, the invariant of the true moments. -/
theorem admission_aux (N rhoc q m1 m2 : ℝ) (HN : 0 < N) (Hm2 : 0 < m2)
    (B : m1 * m1 ≤ q * (N * m2)) (Hchk : q ≤ rhoc) : m1 * m1 ≤ rhoc * (N * m2) :=
  B.trans (mul_le_mul_of_nonneg_right Hchk (by positivity))

/-- reals/BladeShiftedVariance.v `stddev_admission_sound`: a check on float data implies `Inv_sd`
for the true ensemble and the positive-`Lo` premise. -/
theorem stddev_admission_sound (u N l0 lmax rhoc : ℝ) (mh : ℕ → ℝ) (c : ℝ) (xs : List ℝ)
    (HN : 0 < N) (H1 : rcl l0 (mh 1) (smom c 1 xs)) (H2 : rcl l0 (mh 2) (smom c 2 xs))
    (Hmh : 0 < mh 2) (Hchk : exp (3 * l0) * (mh 1 * mh 1 / (N * mh 2)) ≤ rhoc) (Hlt : rhoc < 1)
    (HLo : 0 < Lo (lu u + lmax) (lu u + ((lu u + lmax) + (lu u + lmax))) rhoc) :
    Inv_sd N rhoc (smv c xs) ∧ (0 ≤ rhoc ∧ rhoc < 1) ∧
      0 < Lo (lu u + lmax) (lu u + ((lu u + lmax) + (lu u + lmax))) rhoc := by
  obtain ⟨hm2, B⟩ := rho_certified_upper_rel l0 N _ _ _ _ HN Hmh H1 H2
  have h0 : 0 ≤ exp (3 * l0) * (mh 1 * mh 1 / (N * mh 2)) :=
    mul_nonneg (Real.exp_pos _).le (div_nonneg (mul_self_nonneg _) (by positivity))
  exact ⟨⟨hm2, admission_aux N rhoc _ _ _ HN hm2 B Hchk⟩, ⟨h0.trans Hchk, Hlt⟩, HLo⟩

theorem forall_two (P : ℕ → Prop) (h1 : P 1) (h2 : P 2) (k : ℕ) (Hk1 : 1 ≤ k) (Hkr : k ≤ 2) :
    P k := by
  obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
  exacts [h1, h2]

/-- reals/BladeShiftedVariance.v `renormalized_by_stddev_admitted`. -/
theorem renormalized_by_stddev_admitted (u : ℝ) (rnd : ℝ → ℝ) (N g : ℝ)
    (beta : ℝ → (ℕ → ℝ) → ℝ) (lmax l0 rhoc : ℝ) (mh : ℕ → ℝ) (c : ℝ) (xs : List ℝ) (T : ℕ)
    (Hu : 0 ≤ u ∧ u < 1) (Hrnd : ∀ x, |rnd x - x| ≤ u * |x|) (HN : 0 < N) (Hg : g ≠ 0)
    (Hl0 : 0 ≤ l0) (H1 : rcl l0 (mh 1) (smom c 1 xs)) (H2 : rcl l0 (mh 2) (smom c 2 xs))
    (Hmh : 0 < mh 2) (Hchk : exp (3 * l0) * (mh 1 * mh 1 / (N * mh 2)) ≤ rhoc) (Hlt : rhoc < 1)
    (HLo : 0 < Lo (lu u + lmax) (lu u + ((lu u + lmax) + (lu u + lmax))) rhoc)
    (Hmax : grad u 2 (phi_sd u rhoc) l0 T ≤ lmax) (k : ℕ) (Hk1 : 1 ≤ k) (Hkr : k ≤ 2) :
    rcl (grad u 2 (phi_sd u rhoc) l0 T) (fiter rnd (alphah_sd rnd N g) T mh k)
      (smom (piter (alpha_sd N g) beta T (c, xs)).1 k
        (piter (alpha_sd N g) beta T (c, xs)).2) := by
  obtain ⟨HI, Hr, -⟩ := stddev_admission_sound u N l0 lmax rhoc mh c xs HN H1 H2 Hmh Hchk Hlt HLo
  exact renormalized_by_stddev_bound HN Hr Hu Hrnd Hg beta lmax l0 mh c xs T HLo Hl0 HI Hmax
    (forall_two _ H1 H2) k Hk1 Hkr

/-- reals/BladeShiftedVariance.v `renormalized_by_stddev_mixed_admitted`: the same from a mixed
`M_1` seed, the check also bounding `D` by `s0`. -/
theorem renormalized_by_stddev_mixed_admitted (u : ℝ) (rnd : ℝ → ℝ) (N g s0 : ℝ)
    (beta : ℝ → (ℕ → ℝ) → ℝ) (lmax l0 rhoc D : ℝ) (mh : ℕ → ℝ) (c : ℝ) (xs : List ℝ) (T : ℕ)
    (Hu : 0 ≤ u ∧ u < 1) (Hrnd : ∀ x, |rnd x - x| ≤ u * |x|) (HN : 0 < N) (Hg : g ≠ 0)
    (Hl0 : 0 ≤ l0) (Hs0 : 0 ≤ s0) (M1 : mcl l0 D (mh 1) (smom c 1 xs))
    (R2 : rcl l0 (mh 2) (smom c 2 xs)) (Hmh : 0 < mh 2)
    (Hchk : exp (3 * l0) * ((|mh 1| + D) * (|mh 1| + D) / (N * mh 2)) ≤ rhoc) (Hlt : rhoc < 1)
    (HD : D * D ≤ s0 * s0 * (N * mh 2 * exp (-l0)))
    (HLo : 0 < Lo (lu u + lmax) (lu u + ((lu u + lmax) + (lu u + lmax))) rhoc -
      deltam u rhoc lmax (sig s0 l0 lmax) / (1 - rhoc))
    (Hmax : grad u 2 (phi_m u rhoc s0 l0) l0 T ≤ lmax) :
    let st := piter (alpha_sd N g) beta T (c, xs)
    rcl (grad u 2 (phi_m u rhoc s0 l0) l0 T) (fiter rnd (alphah_sd rnd N g) T mh 2)
        (smom st.1 2 st.2) ∧
      mcl (grad u 2 (phi_m u rhoc s0 l0) l0 T)
        (sig s0 l0 (grad u 2 (phi_m u rhoc s0 l0) l0 T) * √(N * smom st.1 2 st.2))
        (fiter rnd (alphah_sd rnd N g) T mh 1) (smom st.1 1 st.2) := by
  obtain ⟨hm2, B⟩ := rho_certified_upper l0 l0 D N _ _ _ _ HN Hmh M1 R2
  rw [show 2 * l0 + l0 = 3 * l0 by ring] at B
  have hD0 := mcl_d_nonneg _ _ _ _ M1
  have hr0 : 0 ≤ exp (3 * l0) * ((|mh 1| + D) * (|mh 1| + D) / (N * mh 2)) := by positivity
  have HI : Inv_sd N rhoc (smv c xs) := ⟨hm2, admission_aux N rhoc _ _ _ HN hm2 B Hchk⟩
  -- `D ≤ s0 sqrt(N M_2)`: the true `M_2` is at least `exp (-l0) mh2`
  have hlow : mh 2 * exp (-l0) ≤ smom c 2 xs := by
    obtain ⟨t2, E2, -, C2⟩ := R2
    calc mh 2 * exp (-l0) = t2 * exp (-l0) * smom c 2 xs := by rw [E2]; ring
      _ ≤ exp l0 * exp (-l0) * smom c 2 xs := by gcongr
      _ = smom c 2 xs := by rw [exp_inv_pair, one_mul]
  have hs : D ≤ s0 * √(N * smom c 2 xs) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt (by positivity), sq, sq]
    refine HD.trans (mul_le_mul_of_nonneg_left ?_ (mul_self_nonneg _))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hlow HN.le
  exact renormalized_by_stddev_mixed Hu l0 ⟨hr0.trans Hchk, Hlt⟩ Hs0 Hrnd HN Hg beta lmax mh c xs
    T HLo Hl0 HI Hmax R2 (mcl_mono _ _ _ _ _ _ le_rfl hs M1)

/-! The `[0, 1]` witness (`c = 0`, `N = 2`, true `M_1 = M_2 = 1`, true `rho = 1/2`): the seeds
`1/2` and `2` are both within log-error `ln 2`; their raw ratio `1/16` is not an upper bound on the
true `rho`; the inflated one, `exp (3 ln 2) / 16 = 1/2`, is, and is tight. -/

/-- reals/BladeShiftedVariance.v `underestimating_m1_has_valid_log_radius`. -/
theorem underestimating_m1_has_valid_log_radius : rcl (rln 2) 2⁻¹ 1 := by
  refine ⟨2⁻¹, by ring, ?_, ?_⟩
  · rw [exp_neg_rln (by norm_num)]
  · rw [exp_rln (by norm_num)]
    norm_num

/-- reals/BladeShiftedVariance.v `overestimating_m2_has_valid_log_radius`. -/
theorem overestimating_m2_has_valid_log_radius : rcl (rln 2) 2 1 := by
  refine ⟨2, by ring, ?_, ?_⟩
  · rw [exp_neg_rln (by norm_num)]
    norm_num
  · rw [exp_rln (by norm_num)]

/-- reals/BladeShiftedVariance.v `uninflated_rho_fails_true_invariant`. -/
theorem uninflated_rho_fails_true_invariant :
    ¬ Inv_sd 2 (2⁻¹ * 2⁻¹ / (2 * 2)) (smv 0 [0, 1]) := by
  norm_num [Inv_sd, smv, smom, psum]

/-- reals/BladeShiftedVariance.v `inflated_rho_meets_true_invariant`. -/
theorem inflated_rho_meets_true_invariant :
    exp (3 * rln 2) * (2⁻¹ * 2⁻¹ / (2 * 2)) = 2⁻¹ ∧ Inv_sd 2 2⁻¹ (smv 0 [0, 1]) := by
  constructor
  · rw [show 3 * rln 2 = rln 2 + rln 2 + rln 2 by ring, Real.exp_add, Real.exp_add,
      exp_rln (by norm_num)]
    norm_num
  · norm_num [Inv_sd, smv, smom, psum]

/-! ## Part G. `N` is the particle count -/

theorem length_pos_real (xs : List ℝ) (Hne : xs ≠ []) : 0 < (xs.length : ℝ) :=
  Nat.cast_pos.2 (List.length_pos_iff.2 Hne)

/-- reals/BladeShiftedVariance.v `vex_is_population_variance`: `vex` at `N = |xs|` is the
population variance about the true mean, for every shift `c`. -/
theorem vex_is_population_variance (c : ℝ) (xs : List ℝ) (Hne : xs ≠ []) :
    vex (xs.length : ℝ) (smv c xs) =
      smom (psum 1 xs / (xs.length : ℝ)) 2 xs / (xs.length : ℝ) := by
  have h := (length_pos_real xs Hne).ne'
  simp only [vex, smv]
  rw [smom_2_expand, smom_2_expand, smom_1]
  field_simp
  ring

/-- reals/BladeShiftedVariance.v `renormalized_particles_bound`: the contract with `N` the particle
count, which the iteration keeps; so at every step the true system divides by its own population
standard deviation. -/
theorem renormalized_particles_bound (u : ℝ) (rnd : ℝ → ℝ) (g rho : ℝ)
    (beta : ℝ → (ℕ → ℝ) → ℝ) (lmax l0 : ℝ) (mh : ℕ → ℝ) (c : ℝ) (xs : List ℝ) (T : ℕ) :
    let N := (xs.length : ℝ)
    0 ≤ u ∧ u < 1 → (∀ x, |rnd x - x| ≤ u * |x|) → g ≠ 0 → 0 ≤ rho ∧ rho < 1 → xs ≠ [] →
    0 < Lo (lu u + lmax) (lu u + ((lu u + lmax) + (lu u + lmax))) rho → 0 ≤ l0 →
    Inv_sd N rho (smv c xs) → grad u 2 (phi_sd u rho) l0 T ≤ lmax →
    (∀ k, 1 ≤ k → k ≤ 2 → rcl l0 (mh k) (smom c k xs)) →
    let st := piter (alpha_sd N g) beta T (c, xs)
    (st.2.length : ℝ) = N ∧
      vex N (smv st.1 st.2) = smom (psum 1 st.2 / N) 2 st.2 / N ∧
      ∀ k, 1 ≤ k → k ≤ 2 →
        rcl (grad u 2 (phi_sd u rho) l0 T) (fiter rnd (alphah_sd rnd N g) T mh k)
          (smom st.1 k st.2) := by
  intro N Hu Hrnd Hg Hrho Hne HLo Hl0 HI Hmax Hm st
  have hL : st.2.length = xs.length := piter_length _ _ _ _ _
  have hN : 0 < N := length_pos_real xs Hne
  refine ⟨congrArg _ hL, ?_, renormalized_by_stddev_bound hN Hrho Hu Hrnd Hg beta lmax l0 mh c xs T
    HLo Hl0 HI Hmax Hm⟩
  have h := vex_is_population_variance st.1 st.2
    (List.length_pos_iff.1 (hL ▸ List.length_pos_iff.2 Hne))
  rwa [hL] at h

/-- reals/BladeShiftedVariance.v `renormalized_particles_admitted`: the same under the run-time
`rho` check of Part F. -/
theorem renormalized_particles_admitted (u : ℝ) (rnd : ℝ → ℝ) (g : ℝ) (beta : ℝ → (ℕ → ℝ) → ℝ)
    (lmax l0 rhoc : ℝ) (mh : ℕ → ℝ) (c : ℝ) (xs : List ℝ) (T : ℕ) :
    let N := (xs.length : ℝ)
    0 ≤ u ∧ u < 1 → (∀ x, |rnd x - x| ≤ u * |x|) → g ≠ 0 → xs ≠ [] → 0 ≤ l0 →
    rcl l0 (mh 1) (smom c 1 xs) → rcl l0 (mh 2) (smom c 2 xs) → 0 < mh 2 →
    exp (3 * l0) * (mh 1 * mh 1 / (N * mh 2)) ≤ rhoc → rhoc < 1 →
    0 < Lo (lu u + lmax) (lu u + ((lu u + lmax) + (lu u + lmax))) rhoc →
    grad u 2 (phi_sd u rhoc) l0 T ≤ lmax →
    let st := piter (alpha_sd N g) beta T (c, xs)
    (st.2.length : ℝ) = N ∧
      vex N (smv st.1 st.2) = smom (psum 1 st.2 / N) 2 st.2 / N ∧
      ∀ k, 1 ≤ k → k ≤ 2 →
        rcl (grad u 2 (phi_sd u rhoc) l0 T) (fiter rnd (alphah_sd rnd N g) T mh k)
          (smom st.1 k st.2) := by
  intro N Hu Hrnd Hg Hne Hl0 H1 H2 Hmh Hchk Hlt HLo Hmax
  obtain ⟨HI, Hr, -⟩ := stddev_admission_sound u N l0 lmax rhoc mh c xs (length_pos_real xs Hne) H1
    H2 Hmh Hchk Hlt HLo
  exact renormalized_particles_bound u rnd g rhoc beta lmax l0 mh c xs T Hu Hrnd Hg Hr Hne HLo Hl0
    HI Hmax (forall_two _ H1 H2)

end Blade.Reals.ShiftedVariance
