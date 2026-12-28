module

public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import BladeProofs.Basic

/-!
# reals/BladeRoundingBound.v: a finite-precision error theorem

The standard model of rounded arithmetic (every operation returns the exact result with relative
error at most `u`, no underflow, no overflow) is a hypothesis `rnd_rel` of each theorem that uses
it.

* `g_le_gamma`: `g n = (1 + u)^n - 1` is at most `n u / (1 - n u)`.
* `fsum_error`: recursive summation is within `g n * sum |x_i|` of the exact sum.
* `original_error`, `reduced_error`: the particle-wise fold of `a x_i + b` and the reduced form
  `a S + N b` each lie within `g (N + 2) * sum (|a| |x_i| + |b|)` of the exact value.
* `reduction_rounded_distance`: so the two programs differ by at most twice that.

Scope: rank one only (the `S` update). The bound does not say that the two programs are bitwise
equal; `BladeNumericContract.v` shows they are not.

Encoding: the section variables `u`, `rnd`, `a`, `b` are arguments, in that order. `Rsum` is
Mathlib's `List.sum`, the same right fold from 0.
-/

@[expose] public noncomputable section

namespace Blade.Reals.RoundingBound

/-- reals/BladeRoundingBound.v `g`: `(1 + u)^n - 1`, the growth of `n` nested rounded
operations. -/
def g (u : ℝ) (n : ℕ) : ℝ := (1 + u) ^ n - 1

/-- reals/BladeRoundingBound.v `g_S`. -/
theorem g_S (u : ℝ) (n : ℕ) : g u (n + 1) = (1 + u) * g u n + u := by
  unfold g; ring

/-- reals/BladeRoundingBound.v `g_nonneg`. -/
theorem g_nonneg (u : ℝ) (Hu : 0 ≤ u) (n : ℕ) : 0 ≤ g u n :=
  sub_nonneg.2 (one_le_pow₀ (by linarith))

/-- reals/BladeRoundingBound.v `g_le_S`. -/
theorem g_le_S (u : ℝ) (Hu : 0 ≤ u) (n : ℕ) : g u n ≤ g u (n + 1) :=
  sub_le_sub_right (pow_le_pow_right₀ (by linarith) n.le_succ) 1

/-- reals/BladeRoundingBound.v `g_mono`. -/
theorem g_mono (u : ℝ) (Hu : 0 ≤ u) (n k : ℕ) : g u n ≤ g u (n + k) :=
  sub_le_sub_right (pow_le_pow_right₀ (by linarith) (n.le_add_right k)) 1

/-- reals/BladeRoundingBound.v `g_1`. -/
theorem g_1 (u : ℝ) : g u 1 = u := by
  unfold g; ring

/-- reals/BladeRoundingBound.v `rnd_abs`. -/
theorem rnd_abs (u : ℝ) (rnd : ℝ → ℝ) (rnd_rel : ∀ x, |rnd x - x| ≤ u * |x|) (x : ℝ) :
    |rnd x| ≤ (1 + u) * |x| := by
  have h := rnd_rel x
  have t := abs_sub_abs_le_abs_sub (rnd x) x
  linarith

/-- reals/BladeRoundingBound.v `rnd_step`: one rounded operation applied to approximate
operands. -/
theorem rnd_step (u : ℝ) (Hu : 0 ≤ u) (rnd : ℝ → ℝ) (rnd_rel : ∀ x, |rnd x - x| ≤ u * |x|)
    (xh x e c : ℝ) (He : |xh - x| ≤ e) (Hc : |x| ≤ c) :
    |rnd xh - x| ≤ u * c + (1 + u) * e := by
  have t := abs_sub_le (rnd xh) xh x
  have hr := rnd_rel xh
  have hxh : |xh| ≤ c + e := by
    have := abs_sub_abs_le_abs_sub xh x
    linarith
  have := mul_le_mul_of_nonneg_left hxh Hu
  linarith

/-- reals/BladeRoundingBound.v `Rsum`. It is `List.sum`; the Rocq definition is the same right
fold. -/
abbrev Rsum (l : List ℝ) : ℝ := l.sum

/-- reals/BladeRoundingBound.v `Rasum`: the sum of the absolute values. -/
def Rasum (l : List ℝ) : ℝ := Rsum (l.map fun x => |x|)

/-- reals/BladeRoundingBound.v `fsum`: recursive summation, rounding each addition. -/
def fsum (rnd : ℝ → ℝ) : List ℝ → ℝ
  | [] => 0
  | x :: l => rnd (x + fsum rnd l)

theorem Rasum_cons (x : ℝ) (l : List ℝ) : Rasum (x :: l) = |x| + Rasum l := by
  simp [Rasum]

/-- reals/BladeRoundingBound.v `Rasum_nonneg`. -/
theorem Rasum_nonneg (l : List ℝ) : 0 ≤ Rasum l :=
  List.sum_nonneg (by simp)

/-- reals/BladeRoundingBound.v `Rsum_abs`. -/
theorem Rsum_abs (l : List ℝ) : |Rsum l| ≤ Rasum l := by
  induction l with
  | nil => simp [Rasum]
  | cons x l ih =>
    rw [Rasum_cons, Rsum, List.sum_cons]
    linarith [abs_add_le x l.sum]

/-- reals/BladeRoundingBound.v `fsum_error`: recursive summation, the classical bound. -/
theorem fsum_error (u : ℝ) (Hu : 0 ≤ u) (rnd : ℝ → ℝ) (rnd_rel : ∀ x, |rnd x - x| ≤ u * |x|)
    (l : List ℝ) : |fsum rnd l - Rsum l| ≤ g u l.length * Rasum l := by
  induction l with
  | nil => simp [fsum, Rasum]
  | cons x l ih =>
    have h2 : |x + Rsum l| ≤ |x| + Rasum l := by
      linarith [abs_add_le x (Rsum l), Rsum_abs l]
    have h1 : |x + fsum rnd l - (x + Rsum l)| ≤ g u l.length * Rasum l := by
      rwa [add_sub_add_left_eq_sub]
    have st := rnd_step u Hu rnd rnd_rel _ _ _ _ h1 h2
    have hg := g_nonneg u Hu l.length
    have : 0 ≤ (1 + u) * (g u l.length * |x|) := by positivity
    rw [Rasum_cons, List.length_cons, g_S, fsum, Rsum, List.sum_cons]
    simp only [Rsum] at st
    linarith

/-! The shared affine update and its sum, both ways. -/

/-- reals/BladeRoundingBound.v `cond`: the condition number `sum (|a| |x_i| + |b|)`. -/
def cond (a b : ℝ) (xs : List ℝ) : ℝ := Rsum (xs.map fun x => |a| * |x| + |b|)

/-- reals/BladeRoundingBound.v `exact`. -/
def «exact» (a b : ℝ) (xs : List ℝ) : ℝ := Rsum (xs.map fun x => a * x + b)

/-- reals/BladeRoundingBound.v `origf`, the original: update every particle, then fold. -/
def origf (rnd : ℝ → ℝ) (a b : ℝ) (xs : List ℝ) : ℝ :=
  fsum rnd (xs.map fun x => rnd (rnd (a * x) + b))

/-- reals/BladeRoundingBound.v `redf`, the reduced form: `S' = a S + N b`. -/
def redf (rnd : ℝ → ℝ) (a b : ℝ) (xs : List ℝ) : ℝ :=
  rnd (rnd (a * fsum rnd xs) + rnd ((xs.length : ℝ) * b))

theorem cond_cons (a b x : ℝ) (xs : List ℝ) :
    cond a b (x :: xs) = |a| * |x| + |b| + cond a b xs := by
  simp [cond]

theorem exact_cons (a b x : ℝ) (xs : List ℝ) :
    «exact» a b (x :: xs) = a * x + b + «exact» a b xs := by
  simp [«exact»]

/-- reals/BladeRoundingBound.v `cond_nonneg`. -/
theorem cond_nonneg (a b : ℝ) (xs : List ℝ) : 0 ≤ cond a b xs := by
  refine List.sum_nonneg fun y hy => ?_
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
  positivity

theorem abs_affine_le (a b x : ℝ) : |a * x + b| ≤ |a| * |x| + |b| :=
  abs_mul a x ▸ abs_add_le (a * x) b

/-- reals/BladeRoundingBound.v `exact_abs`. -/
theorem exact_abs (a b : ℝ) (xs : List ℝ) : |«exact» a b xs| ≤ cond a b xs := by
  induction xs with
  | nil => simp [«exact», cond]
  | cons x xs ih =>
    rw [exact_cons, cond_cons]
    linarith [abs_add_le (a * x + b) («exact» a b xs), abs_affine_le a b x]

/-- reals/BladeRoundingBound.v `exact_closed`. -/
theorem exact_closed (a b : ℝ) (xs : List ℝ) :
    «exact» a b xs = a * Rsum xs + (xs.length : ℝ) * b := by
  induction xs with
  | nil => simp [«exact»]
  | cons x xs ih =>
    rw [exact_cons, ih, Rsum, Rsum, List.sum_cons, List.length_cons]
    push_cast
    ring

/-- reals/BladeRoundingBound.v `cond_closed`. -/
theorem cond_closed (a b : ℝ) (xs : List ℝ) :
    cond a b xs = |a| * Rasum xs + (xs.length : ℝ) * |b| := by
  simp [cond, Rasum, List.sum_map_add, List.sum_map_mul_left]

/-- reals/BladeRoundingBound.v `term_error`. -/
theorem term_error (u : ℝ) (Hu : 0 ≤ u) (rnd : ℝ → ℝ) (rnd_rel : ∀ x, |rnd x - x| ≤ u * |x|)
    (a b x : ℝ) :
    |rnd (rnd (a * x) + b) - (a * x + b)| ≤ g u 2 * (|a| * |x| + |b|) := by
  have h1 : |rnd (a * x) + b - (a * x + b)| ≤ u * (|a| * |x|) := by
    rw [add_sub_add_right_eq_sub, ← abs_mul]
    exact rnd_rel _
  have st := rnd_step u Hu rnd rnd_rel _ _ _ _ h1 (abs_affine_le a b x)
  have : 0 ≤ (u + u ^ 2) * |b| := by positivity
  unfold g
  linarith

/-- reals/BladeRoundingBound.v `original_error`. -/
theorem original_error (u : ℝ) (Hu : 0 ≤ u) (rnd : ℝ → ℝ)
    (rnd_rel : ∀ x, |rnd x - x| ≤ u * |x|) (a b : ℝ) (xs : List ℝ) :
    |origf rnd a b xs - «exact» a b xs| ≤ g u (xs.length + 2) * cond a b xs := by
  induction xs with
  | nil => simp [origf, «exact», cond, fsum]
  | cons x xs ih =>
    have ht := term_error u Hu rnd rnd_rel a b x
    have ho : origf rnd a b (x :: xs) =
        rnd (rnd (rnd (a * x) + b) + origf rnd a b xs) := by simp [origf, fsum]
    have h1 : |rnd (rnd (a * x) + b) + origf rnd a b xs - (a * x + b + «exact» a b xs)| ≤
        g u 2 * (|a| * |x| + |b|) + g u (xs.length + 2) * cond a b xs := by
      rw [add_sub_add_comm]
      exact (abs_add_le _ _).trans (add_le_add ht ih)
    have h2 : |a * x + b + «exact» a b xs| ≤ |a| * |x| + |b| + cond a b xs :=
      (abs_add_le _ _).trans (add_le_add (abs_affine_le a b x) (exact_abs a b xs))
    have st := rnd_step u Hu rnd rnd_rel _ _ _ _ h1 h2
    have hm : g u 2 ≤ g u (xs.length + 2) := by
      rw [Nat.add_comm]; exact g_mono u Hu 2 _
    have hc : 0 ≤ |a| * |x| + |b| := by positivity
    have hk : (1 + u) * (g u 2 * (|a| * |x| + |b|)) ≤
        (1 + u) * (g u (xs.length + 2) * (|a| * |x| + |b|)) := by gcongr
    rw [ho, exact_cons, cond_cons, List.length_cons,
      show xs.length + 1 + 2 = xs.length + 2 + 1 by omega, g_S]
    linarith

/-- reals/BladeRoundingBound.v `reduced_error`. -/
theorem reduced_error (u : ℝ) (Hu : 0 ≤ u) (rnd : ℝ → ℝ)
    (rnd_rel : ∀ x, |rnd x - x| ≤ u * |x|) (a b : ℝ) (xs : List ℝ) :
    |redf rnd a b xs - «exact» a b xs| ≤ g u (xs.length + 2) * cond a b xs := by
  have hs := fsum_error u Hu rnd rnd_rel xs
  have hg := g_nonneg u Hu xs.length
  have p1 : |a * fsum rnd xs - a * Rsum xs| ≤ |a| * (g u xs.length * Rasum xs) := by
    rw [← mul_sub, abs_mul]; gcongr
  have p2 : |a * Rsum xs| ≤ |a| * Rasum xs := by
    rw [abs_mul]; gcongr; exact Rsum_abs xs
  have sp := rnd_step u Hu rnd rnd_rel _ _ _ _ p1 p2
  have sn := rnd_rel ((xs.length : ℝ) * b)
  rw [abs_mul, Nat.abs_cast] at sn
  have f1 : |rnd (a * fsum rnd xs) + rnd ((xs.length : ℝ) * b) -
      (a * Rsum xs + (xs.length : ℝ) * b)| ≤
      g u (xs.length + 1) * (|a| * Rasum xs + (xs.length : ℝ) * |b|) := by
    have t := abs_add_le (rnd (a * fsum rnd xs) - a * Rsum xs)
      (rnd ((xs.length : ℝ) * b) - (xs.length : ℝ) * b)
    have : 0 ≤ (1 + u) * (g u xs.length * ((xs.length : ℝ) * |b|)) := by positivity
    rw [add_sub_add_comm, g_S]
    linarith
  have f2 : |a * Rsum xs + (xs.length : ℝ) * b| ≤
      |a| * Rasum xs + (xs.length : ℝ) * |b| := by
    have t := abs_add_le (a * Rsum xs) ((xs.length : ℝ) * b)
    rw [abs_mul (xs.length : ℝ) b, Nat.abs_cast] at t
    linarith
  have sf := rnd_step u Hu rnd rnd_rel _ _ _ _ f1 f2
  rw [redf, exact_closed, cond_closed, g_S u (xs.length + 1)]
  linarith

/-- reals/BladeRoundingBound.v `reduction_rounded_distance`, the rounded contract: the two
programs sit inside the same error ball around the exact value, whose radius is the usual one for
a sum of `N + 2` rounded operations against the same condition number. -/
theorem reduction_rounded_distance (u : ℝ) (Hu : 0 ≤ u) (rnd : ℝ → ℝ)
    (rnd_rel : ∀ x, |rnd x - x| ≤ u * |x|) (a b : ℝ) (xs : List ℝ) :
    |origf rnd a b xs - redf rnd a b xs| ≤ 2 * g u (xs.length + 2) * cond a b xs := by
  have t := abs_sub_le (origf rnd a b xs) («exact» a b xs) (redf rnd a b xs)
  rw [abs_sub_comm («exact» a b xs)] at t
  linarith [original_error u Hu rnd rnd_rel a b xs, reduced_error u Hu rnd rnd_rel a b xs]

/-- reals/BladeRoundingBound.v `pow_le_gamma`: the familiar form of the radius,
`gamma_n = n u / (1 - n u)`. -/
theorem pow_le_gamma (u : ℝ) (Hu : 0 ≤ u) (n : ℕ) (Hn : (n : ℝ) * u < 1) :
    (1 + u) ^ n * (1 - (n : ℝ) * u) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at Hn ⊢
    have h := ih (by linarith)
    have hp : 0 ≤ (1 + u) ^ n := by positivity
    have hk : (1 + u) * (1 - ((n : ℝ) + 1) * u) ≤ 1 - (n : ℝ) * u := by
      have : 0 ≤ ((n : ℝ) + 1) * (u * u) := by positivity
      linarith
    calc (1 + u) ^ (n + 1) * (1 - ((n : ℝ) + 1) * u)
        = (1 + u) ^ n * ((1 + u) * (1 - ((n : ℝ) + 1) * u)) := by ring
      _ ≤ (1 + u) ^ n * (1 - (n : ℝ) * u) := by gcongr
      _ ≤ 1 := h

/-- reals/BladeRoundingBound.v `g_le_gamma`. -/
theorem g_le_gamma (u : ℝ) (Hu : 0 ≤ u) (n : ℕ) (Hn : (n : ℝ) * u < 1) :
    g u n ≤ (n : ℝ) * u / (1 - (n : ℝ) * u) := by
  have h := pow_le_gamma u Hu n Hn
  rw [le_div_iff₀ (by linarith), g]
  linarith

end Blade.Reals.RoundingBound
