module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import BladeProofs.Binomial
public import BladeProofs.Summary
public import BladeProofs.MomentClosure
public import BladeProofs.ShiftedMoments
public import BladeProofs.Reals.RoundingBound

/-!
# reals/BladeShiftedRounding.v: the float contract for coefficients from the input

The reduced run on shifted sums is `M_k ← fl(fl(a^k) * M_k)`. From a start known to relative error
`e0`, after `|w|` steps the float `M_k` is within relative error `(1 + e0)(1 + u)^(k |w|) - 1` of
the true shifted sum (`shifted_moment_float_bound`): independent of `N`, of the spread and of any
condition number. Started at the mean, that is the true central moment
(`central_moment_float_bound`).

The standard model of rounded arithmetic is the hypothesis `rnd_rel` of each theorem that uses it.
The coefficients come from the input; `BladeShiftedFeedback.v` treats coefficients computed from
the summary.

Encoding: the section variables `u`, `rnd` are arguments; `Smom` is `ShiftedMoments.smom` at `ℝ`
and `Psum` is `MomentClosure.psum` at `ℝ`, whose powers and extents are `^` and the cast.
-/

@[expose] public noncomputable section

namespace Blade.Reals.ShiftedRounding

open Blade.MomentClosure Blade.ShiftedMoments

/-! ## Part A. Exact runs, driven by a word of coefficient pairs `(a_t, b_t)` -/

/-- reals/BladeShiftedRounding.v `prun`: the particles. -/
def prun : List (ℝ × ℝ) → List ℝ → List ℝ
  | [], xs => xs
  | (a, b) :: w', xs => prun w' (xs.map (aff a b))

/-- reals/BladeShiftedRounding.v `crun`: the shift. -/
def crun : List (ℝ × ℝ) → ℝ → ℝ
  | [], c => c
  | (a, b) :: w', c => crun w' (aff a b c)

/-- reals/BladeShiftedRounding.v `mex`: the exact reduced run of `M_k`. -/
def mex (k : ℕ) : List (ℝ × ℝ) → ℝ → ℝ
  | [], M => M
  | (a, _) :: w', M => mex k w' (a ^ k * M)

/-- reals/BladeShiftedRounding.v `mex_is_shifted_sum`: the exact reduced run is the shifted sum of
the true particle array about the propagated shift. -/
theorem mex_is_shifted_sum (k : ℕ) (w : List (ℝ × ℝ)) : ∀ (c : ℝ) (xs : List ℝ),
    smom (crun w c) k (prun w xs) = mex k w (smom c k xs) := by
  induction w with
  | nil => intro c xs; rfl
  | cons p w ih =>
    intro c xs
    obtain ⟨a, b⟩ := p
    rw [crun, prun, mex, ih, smom_aff]

/-- reals/BladeShiftedRounding.v `prun_length`. -/
theorem prun_length (w : List (ℝ × ℝ)) : ∀ xs : List ℝ, (prun w xs).length = xs.length := by
  induction w with
  | nil => intro xs; rfl
  | cons p w ih => intro xs; rw [prun, ih, List.length_map]

/-- reals/BladeShiftedRounding.v `crun_is_mean`: started at the mean, the propagated shift is the
mean at every step. -/
theorem crun_is_mean (w : List (ℝ × ℝ)) : ∀ (c : ℝ) (xs : List ℝ),
    psum 1 xs = (xs.length : ℝ) * c →
    psum 1 (prun w xs) = (xs.length : ℝ) * crun w c := by
  induction w with
  | nil => intro c xs H; exact H
  | cons p w ih =>
    intro c xs H
    obtain ⟨a, b⟩ := p
    have h := ih (aff a b c) (xs.map (aff a b))
      (by rw [List.length_map]; exact mean_tracked a b c xs H)
    rwa [List.length_map] at h

/-! ## Part B. Rounded arithmetic, the standard model as a hypothesis -/

/-- reals/BladeShiftedRounding.v `rc`: `xh` approximates `x` with relative error `e`. -/
def rc (e xh x : ℝ) : Prop := |xh - x| ≤ e * |x|

theorem rc_refl (e x : ℝ) (He : 0 ≤ e) : rc e x x := by
  rw [rc, sub_self, abs_zero]
  positivity

/-- reals/BladeShiftedRounding.v `Ee`: an initial error `e0`, then `n` roundings. -/
def Ee (u e0 : ℝ) (n : ℕ) : ℝ := (1 + e0) * (1 + u) ^ n - 1

/-- reals/BladeShiftedRounding.v `pow_ge1`. -/
theorem pow_ge1 (u : ℝ) (Hu : 0 ≤ u) (n : ℕ) : 1 ≤ (1 + u) ^ n := one_le_pow₀ (by linarith)

/-- reals/BladeShiftedRounding.v `Ee_nonneg`. -/
theorem Ee_nonneg (u : ℝ) (Hu : 0 ≤ u) (e0 : ℝ) (n : ℕ) (He : 0 ≤ e0) : 0 ≤ Ee u e0 n :=
  sub_nonneg.2 (one_le_mul_of_one_le_of_one_le (by linarith) (pow_ge1 u Hu n))

/-- reals/BladeShiftedRounding.v `rc_rnd`. -/
theorem rc_rnd (u : ℝ) (Hu : 0 ≤ u) (rnd : ℝ → ℝ) (rnd_rel : ∀ x, |rnd x - x| ≤ u * |x|)
    (e0 : ℝ) (n : ℕ) (xh x : ℝ) (_He : 0 ≤ e0) (H : rc (Ee u e0 n) xh x) :
    rc (Ee u e0 (n + 1)) (rnd xh) x := by
  have h := RoundingBound.rnd_step u Hu rnd rnd_rel xh x _ _ H le_rfl
  refine h.trans (le_of_eq ?_)
  unfold Ee
  ring

/-- reals/BladeShiftedRounding.v `rc_mul`. -/
theorem rc_mul (e1 e2 yh y zh z : ℝ) (H1 : 0 ≤ e1) (_H2 : 0 ≤ e2) (Hy : rc e1 yh y)
    (Hz : rc e2 zh z) : rc ((1 + e1) * (1 + e2) - 1) (yh * zh) (y * z) := by
  have t := abs_add_le ((yh - y) * zh) (y * (zh - z))
  rw [show (yh - y) * zh + y * (zh - z) = yh * zh - y * z by ring, abs_mul, abs_mul] at t
  have hzh : |zh| ≤ (1 + e2) * |z| := by
    have := abs_sub_abs_le_abs_sub zh z
    have := Hz
    unfold rc at this
    linarith
  have a : |yh - y| * |zh| ≤ e1 * |y| * ((1 + e2) * |z|) :=
    mul_le_mul Hy hzh (abs_nonneg _) (by positivity)
  have b : |y| * |zh - z| ≤ |y| * (e2 * |z|) := mul_le_mul_of_nonneg_left Hz (abs_nonneg _)
  rw [rc, abs_mul]
  linarith

/-- reals/BladeShiftedRounding.v `Ee_mul`. -/
theorem Ee_mul (u e0 : ℝ) (m n : ℕ) :
    (1 + Ee u 0 m) * (1 + Ee u e0 n) - 1 = Ee u e0 (m + n) := by
  unfold Ee
  rw [pow_add]
  ring

/-- reals/BladeShiftedRounding.v `fpow`: `a^k` by repeated multiplication, `k - 1` roundings. -/
def fpow (rnd : ℝ → ℝ) (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => a
  | k' + 2 => rnd (a * fpow rnd a (k' + 1))

/-- reals/BladeShiftedRounding.v `fpow_rc`. -/
theorem fpow_rc (u : ℝ) (Hu : 0 ≤ u) (rnd : ℝ → ℝ) (rnd_rel : ∀ x, |rnd x - x| ≤ u * |x|)
    (a : ℝ) (k : ℕ) : rc (Ee u 0 (k - 1)) (fpow rnd a k) (a ^ k) := by
  induction k with
  | zero => simp [rc, Ee, fpow]
  | succ k ih =>
    cases k with
    | zero => simp [rc, Ee, fpow]
    | succ k =>
      rw [fpow, show k + 1 + 1 - 1 = k + 1 by omega, pow_succ' a (k + 1)]
      refine rc_rnd u Hu rnd rnd_rel 0 k _ _ le_rfl ?_
      have h := rc_mul 0 (Ee u 0 k) a a _ _ le_rfl (Ee_nonneg u Hu 0 k le_rfl)
        (rc_refl 0 a le_rfl) ih
      rwa [show (1 + 0) * (1 + Ee u 0 k) - 1 = Ee u 0 k by ring] at h

/-- reals/BladeShiftedRounding.v `mfl`: the float reduced run, `M ← fl(fl(a^k) * M)`, `k`
roundings a step. -/
def mfl (rnd : ℝ → ℝ) (k : ℕ) : List (ℝ × ℝ) → ℝ → ℝ
  | [], M => M
  | (a, _) :: w', M => mfl rnd k w' (rnd (fpow rnd a k * M))

/-- reals/BladeShiftedRounding.v `mfl_rc`. -/
theorem mfl_rc (u : ℝ) (Hu : 0 ≤ u) (rnd : ℝ → ℝ) (rnd_rel : ∀ x, |rnd x - x| ≤ u * |x|)
    (k : ℕ) (w : List (ℝ × ℝ)) : ∀ (e0 : ℝ) (n : ℕ) (Mh M : ℝ), 1 ≤ k → 0 ≤ e0 →
    rc (Ee u e0 n) Mh M → rc (Ee u e0 (n + k * w.length)) (mfl rnd k w Mh) (mex k w M) := by
  induction w with
  | nil => intro e0 n Mh M _ _ H; exact H
  | cons p w ih =>
    intro e0 n Mh M Hk He H
    obtain ⟨a, b⟩ := p
    rw [mfl, mex, List.length_cons, show n + k * (w.length + 1) = n + k + k * w.length by ring]
    refine ih e0 (n + k) _ _ Hk He ?_
    rw [show n + k = k - 1 + n + 1 by omega]
    refine rc_rnd u Hu rnd rnd_rel e0 _ _ _ He ?_
    rw [← Ee_mul]
    exact rc_mul _ _ _ _ _ _ (Ee_nonneg u Hu 0 _ le_rfl) (Ee_nonneg u Hu e0 n He)
      (fpow_rc u Hu rnd rnd_rel a k) H

/-- reals/BladeShiftedRounding.v `shifted_moment_float_bound`, the float contract: the bound is
relative to the quantity itself. -/
theorem shifted_moment_float_bound (u : ℝ) (Hu : 0 ≤ u) (rnd : ℝ → ℝ)
    (rnd_rel : ∀ x, |rnd x - x| ≤ u * |x|) (k : ℕ) (w : List (ℝ × ℝ)) (c : ℝ) (xs : List ℝ)
    (Mh e0 : ℝ) (Hk : 1 ≤ k) (He : 0 ≤ e0) (H : rc e0 Mh (smom c k xs)) :
    rc ((1 + e0) * (1 + u) ^ (k * w.length) - 1) (mfl rnd k w Mh)
      (smom (crun w c) k (prun w xs)) := by
  rw [mex_is_shifted_sum]
  have b := mfl_rc u Hu rnd rnd_rel k w e0 0 Mh (smom c k xs) Hk He (by
    rwa [show Ee u e0 0 = e0 by rw [Ee, pow_zero]; ring])
  rwa [Nat.zero_add] at b

/-- reals/BladeShiftedRounding.v `central_moment_float_bound`: started at the mean, the bound is on
the true central moment, and the propagated shift is the true mean. -/
theorem central_moment_float_bound (u : ℝ) (Hu : 0 ≤ u) (rnd : ℝ → ℝ)
    (rnd_rel : ∀ x, |rnd x - x| ≤ u * |x|) (k : ℕ) (w : List (ℝ × ℝ)) (c : ℝ) (xs : List ℝ)
    (Mh e0 : ℝ) (Hk : 1 ≤ k) (He : 0 ≤ e0) (Hm : psum 1 xs = (xs.length : ℝ) * c)
    (H : rc e0 Mh (smom c k xs)) :
    rc ((1 + e0) * (1 + u) ^ (k * w.length) - 1) (mfl rnd k w Mh)
        (smom (crun w c) k (prun w xs)) ∧
      psum 1 (prun w xs) = ((prun w xs).length : ℝ) * crun w c := by
  refine ⟨shifted_moment_float_bound u Hu rnd rnd_rel k w c xs Mh e0 Hk He H, ?_⟩
  rw [prun_length]
  exact crun_is_mean w c xs Hm

/-- reals/BladeShiftedRounding.v `shifted_moment_gamma_bound`: the radius in its familiar form,
`n u / (1 - n u)` with `n = k |w|`. -/
theorem shifted_moment_gamma_bound (u : ℝ) (Hu : 0 ≤ u) (rnd : ℝ → ℝ)
    (rnd_rel : ∀ x, |rnd x - x| ≤ u * |x|) (k : ℕ) (w : List (ℝ × ℝ)) (c : ℝ) (xs : List ℝ)
    (Mh : ℝ) (Hk : 1 ≤ k) (Hg : ((k * w.length : ℕ) : ℝ) * u < 1) (HM : Mh = smom c k xs) :
    |mfl rnd k w Mh - smom (crun w c) k (prun w xs)| ≤
      ((k * w.length : ℕ) : ℝ) * u / (1 - ((k * w.length : ℕ) : ℝ) * u) *
        |smom (crun w c) k (prun w xs)| := by
  have b := shifted_moment_float_bound u Hu rnd rnd_rel k w c xs Mh 0 Hk le_rfl
    (HM ▸ rc_refl 0 _ le_rfl)
  rw [add_zero, one_mul] at b
  exact b.trans (mul_le_mul_of_nonneg_right (RoundingBound.g_le_gamma u Hu _ Hg) (abs_nonneg _))

end Blade.Reals.ShiftedRounding
