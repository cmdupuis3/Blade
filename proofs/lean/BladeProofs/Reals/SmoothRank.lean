module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import BladeProofs.Binomial
public import BladeProofs.Summary
public import BladeProofs.MomentClosure
public import BladeProofs.RankBound
public import BladeProofs.Descartes
public import BladeProofs.RankDomain
public import BladeProofs.Prouhet

/-!
# reals/BladeSmoothRank.v: rank bounds against differentiable summaries

* `diff_at`: differentiability at a point, in two-point form, for functions of the first `n`
  coordinates of a sequence; `diff_at_unique`, `chain_rule`.
* `smooth_rank_bound` (P6): if `s` observations are reconstructed near `x` from `m < s` summary
  coordinates, everything differentiable at the point, the gradients of the observations are
  linearly dependent.
* `moment_summary_needs_r_smooth_coordinates` (P4a) and
  `squaring_needs_min_N_H_smooth_coordinates` (P7) over `ℝ`.
* `power_never_closes_R` (P8) over `ℝ`, against every update function.

Encoding. The reals are Mathlib's `ℝ`. `Rsumf f n` is `∑ i ∈ Finset.range n, f i`; `INR` and `IZR`
are the casts; the `let x := ...` of two statements is written out. `diff_at` is kept as the Rocq
file defines it, by epsilon and delta in the `ℓ¹` distance `dist` of the first `n` coordinates; it
is not replaced by `HasFDerivAt`, because a point here is a sequence `ℕ → ℝ` of which only `n`
coordinates move.
-/

@[expose] public noncomputable section

namespace Blade.Reals.SmoothRank

open Blade.MomentClosure Blade.RankBound Blade.Descartes Blade.RankDomain Blade.Prouhet

/-- reals/BladeSmoothRank.v `dot_bound`. -/
theorem dot_bound (a d : ℕ → ℝ) (n : ℕ) :
    |∑ i ∈ Finset.range n, a i * d i| ≤
      (∑ i ∈ Finset.range n, |a i|) * ∑ i ∈ Finset.range n, |d i| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun i => |d i|) (fun j _ => abs_nonneg (d j)) hi) (abs_nonneg _)

/-- reals/BladeSmoothRank.v `finite_delta`: finitely many positive radii have a common one. -/
theorem finite_delta (m : ℕ) (P : ℕ → ℝ → Prop)
    (hmono : ∀ j d d', P j d → 0 < d' → d' ≤ d → P j d')
    (h : ∀ j, j < m → ∃ d, 0 < d ∧ P j d) : ∃ d, 0 < d ∧ ∀ j, j < m → P j d := by
  induction m with
  | zero => exact ⟨1, one_pos, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ m ih =>
    obtain ⟨d1, hd1, h1⟩ := ih fun j hj => h j (by omega)
    obtain ⟨d2, hd2, h2⟩ := h m (by omega)
    refine ⟨min d1 d2, lt_min hd1 hd2, fun j hj => ?_⟩
    by_cases e : j = m
    · exact e ▸ hmono m d2 _ h2 (lt_min hd1 hd2) (min_le_right _ _)
    · exact hmono j d1 _ (h1 j (by omega)) (lt_min hd1 hd2) (min_le_left _ _)

/-! ## Differentiability at a point -/

/-- reals/BladeSmoothRank.v `dist`: the `ℓ¹` distance on the first `n` coordinates. -/
def dist (n : ℕ) (x y : ℕ → ℝ) : ℝ := ∑ i ∈ Finset.range n, |y i - x i|

/-- reals/BladeSmoothRank.v `dist_nonneg`. -/
theorem dist_nonneg (n : ℕ) (x y : ℕ → ℝ) : 0 ≤ dist n x y :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- reals/BladeSmoothRank.v `dist_refl`. -/
theorem dist_refl (n : ℕ) (x : ℕ → ℝ) : dist n x x = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [sub_self, abs_zero]

/-- reals/BladeSmoothRank.v `coord_le_dist`. -/
theorem coord_le_dist (n : ℕ) (x y : ℕ → ℝ) (i : ℕ) (hi : i < n) :
    |y i - x i| ≤ dist n x y :=
  Finset.single_le_sum (f := fun i => |y i - x i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.mpr hi)

/-- reals/BladeSmoothRank.v `diff_at`: `g` is differentiable at `x`, in dimension `n`, with
gradient `a`. -/
def diff_at (n : ℕ) (g : (ℕ → ℝ) → ℝ) (x a : ℕ → ℝ) : Prop :=
  ∀ eps, 0 < eps → ∃ delta, 0 < delta ∧
    ∀ y : ℕ → ℝ, (∀ i, n ≤ i → y i = x i) → dist n x y < delta →
      |g y - g x - ∑ i ∈ Finset.range n, a i * (y i - x i)| ≤ eps * dist n x y

/-- reals/BladeSmoothRank.v `diff_at_local`: agreement near the point is enough. -/
theorem diff_at_local (n : ℕ) (g g' : (ℕ → ℝ) → ℝ) (x a : ℕ → ℝ) (rho : ℝ) (hrho : 0 < rho)
    (heq : ∀ y : ℕ → ℝ, (∀ i, n ≤ i → y i = x i) → dist n x y < rho → g y = g' y)
    (hd : diff_at n g' x a) : diff_at n g x a := by
  intro eps heps
  obtain ⟨delta, hdelta, hb⟩ := hd eps heps
  refine ⟨min delta rho, lt_min hdelta hrho, fun y hy hdist => ?_⟩
  rw [heq y hy (hdist.trans_le (min_le_right _ _)),
    heq x (fun _ _ => rfl) (by rwa [dist_refl])]
  exact hb y hy (hdist.trans_le (min_le_left _ _))

/-- reals/BladeSmoothRank.v `diff_at_unique`: the gradient is unique. -/
theorem diff_at_unique (n : ℕ) (g : (ℕ → ℝ) → ℝ) (x a b : ℕ → ℝ) (ha : diff_at n g x a)
    (hb : diff_at n g x b) (i : ℕ) (hi : i < n) : a i = b i := by
  by_contra hne
  have he : 0 < |a i - b i| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨d1, hd1, h1⟩ := ha (|a i - b i| / 3) (by linarith)
  obtain ⟨d2, hd2, h2⟩ := hb (|a i - b i| / 3) (by linarith)
  have ht : 0 < min d1 d2 / 2 := by
    have := lt_min hd1 hd2
    linarith
  set t := min d1 d2 / 2 with ht'
  let y : ℕ → ℝ := fun j => if j = i then x j + t else x j
  have hyi : y i - x i = t := by simp [y]
  have hyj : ∀ j, j ≠ i → y j - x j = 0 := fun j hj => by simp [y, hj]
  have hy : ∀ j, n ≤ j → y j = x j := fun j hj => sub_eq_zero.mp (hyj j (by omega))
  have hdist : dist n x y = t := by
    rw [dist, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)
      fun j _ hj => by rw [hyj j hj, abs_zero], hyi, abs_of_pos ht]
  have hdot : ∀ c : ℕ → ℝ, ∑ j ∈ Finset.range n, c j * (y j - x j) = c i * t := fun c => by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)
      fun j _ hj => by rw [hyj j hj, mul_zero], hyi]
  have l1 : t < d1 := by
    have := min_le_left d1 d2
    linarith
  have l2 : t < d2 := by
    have := min_le_right d1 d2
    linarith
  have h1 := h1 y hy (hdist ▸ l1)
  have h2 := h2 y hy (hdist ▸ l2)
  rw [hdot, hdist, abs_le] at h1 h2
  have hd : |(a i - b i) * t| ≤ 2 * (|a i - b i| / 3 * t) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos ht] at hd
  have := mul_pos he ht
  linarith

/-! ## The chain rule at a point -/

/-- reals/BladeSmoothRank.v `trunc`: a reconstruction reads `m` summary coordinates; the rest read
zero. -/
def trunc (m : ℕ) (z : ℕ → ℝ) : ℕ → ℝ := fun j => if j < m then z j else 0

/-- reals/BladeSmoothRank.v `chain_rule`. -/
theorem chain_rule (N m : ℕ) (q : ℕ → (ℕ → ℝ) → ℝ) (Dq : ℕ → ℕ → ℝ) (Rr : (ℕ → ℝ) → ℝ)
    (a x : ℕ → ℝ) (hq : ∀ j, j < m → diff_at N (q j) x (Dq j))
    (hR : diff_at m Rr (trunc m fun j => q j x) a) :
    diff_at N (fun y => Rr (trunc m fun j => q j y)) x
      (fun l => ∑ j ∈ Finset.range m, a j * Dq j l) := by
  intro eps heps
  set Aa := ∑ j ∈ Finset.range m, |a j| with hAadef
  have hAa : 0 ≤ Aa := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨e1, he1, he1e⟩ : ∃ e1, 0 < e1 ∧ e1 * (Aa + 1) = eps / 2 :=
    ⟨eps / 2 / (Aa + 1), by positivity, by field_simp⟩
  set K := ∑ j ∈ Finset.range m, ((∑ l ∈ Finset.range N, |Dq j l|) + e1) with hKdef
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ =>
    add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) he1.le
  obtain ⟨e2, he2, he2e⟩ : ∃ e2, 0 < e2 ∧ e2 * (K + 1) = eps / 2 :=
    ⟨eps / 2 / (K + 1), by positivity, by field_simp⟩
  obtain ⟨dR, hdR, hRb⟩ := hR e2 he2
  obtain ⟨dq, hdq, hqb⟩ := finite_delta m
    (fun j d => ∀ y : ℕ → ℝ, (∀ i, N ≤ i → y i = x i) → dist N x y < d →
      |q j y - q j x - ∑ l ∈ Finset.range N, Dq j l * (y l - x l)| ≤ e1 * dist N x y)
    (fun j d d' hP _ hle y hy hlt => hP y hy (hlt.trans_le hle))
    (fun j hj => hq j hj e1 he1)
  obtain ⟨d2, hd2, hd2e⟩ : ∃ d2, 0 < d2 ∧ d2 * (K + 1) = dR :=
    ⟨dR / (K + 1), by positivity, by field_simp⟩
  refine ⟨min dq d2, lt_min hdq hd2, fun y hy hdist => ?_⟩
  have hD := dist_nonneg N x y
  have hDq := hdist.trans_le (min_le_left dq d2)
  have hD2 := hdist.trans_le (min_le_right dq d2)
  set D := dist N x y with hDdef
  set rem : ℕ → ℝ := fun j =>
    q j y - q j x - ∑ l ∈ Finset.range N, Dq j l * (y l - x l) with hremdef
  have hrem : ∀ j, j < m → |rem j| ≤ e1 * D := fun j hj => hqb j hj y hy hDq
  have hdqj : ∀ j, j < m →
      |q j y - q j x| ≤ ((∑ l ∈ Finset.range N, |Dq j l|) + e1) * D := by
    intro j hj
    have e : q j y - q j x = rem j + ∑ l ∈ Finset.range N, Dq j l * (y l - x l) := by
      simp only [hremdef]
      ring
    have h1 := abs_add_le (rem j) (∑ l ∈ Finset.range N, Dq j l * (y l - x l))
    have h2 := dot_bound (Dq j) (fun l => y l - x l) N
    have h3 := hrem j hj
    change _ ≤ (∑ l ∈ Finset.range N, |Dq j l|) * D at h2
    rw [e, add_mul]
    linarith
  have hz : ∀ j, j < m → (trunc m fun j => q j y) j - (trunc m fun j => q j x) j =
      q j y - q j x := fun j hj => by simp [trunc, hj]
  have hzz : dist m (trunc m fun j => q j x) (trunc m fun j => q j y) ≤ K * D := by
    rw [dist, hKdef, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [hz j (Finset.mem_range.mp hj)]
    exact hdqj j (Finset.mem_range.mp hj)
  have hlt : dist m (trunc m fun j => q j x) (trunc m fun j => q j y) < dR := by
    have : D * (K + 1) < d2 * (K + 1) := mul_lt_mul_of_pos_right hD2 (by linarith)
    linarith
  have hR1 := hRb (trunc m fun j => q j y)
    (fun j hj => by simp [trunc, Nat.not_lt.mpr hj]) hlt
  rw [Finset.sum_congr rfl fun j hj => by rw [hz j (Finset.mem_range.mp hj)]] at hR1
  have hswap : ∑ l ∈ Finset.range N, (∑ j ∈ Finset.range m, a j * Dq j l) * (y l - x l) =
      ∑ j ∈ Finset.range m, a j * ∑ l ∈ Finset.range N, Dq j l * (y l - x l) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => mul_assoc _ _ _
  have hS2e : ∑ j ∈ Finset.range m, a j * rem j =
      ∑ j ∈ Finset.range m, a j * (q j y - q j x) -
        ∑ j ∈ Finset.range m, a j * ∑ l ∈ Finset.range N, Dq j l * (y l - x l) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [hremdef]
      ring
  have hS2 : |∑ j ∈ Finset.range m, a j * rem j| ≤ Aa * (e1 * D) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [hAadef, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hrem j (Finset.mem_range.mp hj)) (abs_nonneg _)
  have hS1 := hR1.trans (mul_le_mul_of_nonneg_left hzz he2.le)
  rw [hswap]
  have hsplit : ∀ u v s t w : ℝ, s = t - w → u - v - w = (u - v - t) + s := by
    intro u v s t w h
    rw [h]
    ring
  rw [hsplit _ _ _ _ _ hS2e]
  refine (abs_add_le _ _).trans ?_
  have b1 : e2 * (K * D) + e2 * D = eps / 2 * D := by
    rw [← he2e]
    ring
  have b2 : Aa * (e1 * D) + e1 * D = eps / 2 * D := by
    rw [← he1e]
    ring
  have p1 := mul_nonneg he2.le hD
  have p2 := mul_nonneg he1.le hD
  linarith

/-- reals/BladeSmoothRank.v `smooth_rank_bound` (P6): the summary and the reconstructions need
only be differentiable at the point, and the factorization need only hold near it. -/
theorem smooth_rank_bound (N m s : ℕ) (q : ℕ → (ℕ → ℝ) → ℝ) (Dq : ℕ → ℕ → ℝ)
    (Rr : ℕ → (ℕ → ℝ) → ℝ) (a : ℕ → ℕ → ℝ) (O : ℕ → (ℕ → ℝ) → ℝ) (G : ℕ → ℕ → ℝ)
    (x : ℕ → ℝ) (rho : ℝ) (hms : m < s) (hrho : 0 < rho)
    (hq : ∀ j, j < m → diff_at N (q j) x (Dq j))
    (hR : ∀ i, i < s → diff_at m (Rr i) (trunc m fun j => q j x) (a i))
    (hO : ∀ i, i < s → diff_at N (O i) x (G i))
    (hfac : ∀ (i : ℕ) (y : ℕ → ℝ), i < s → (∀ l, N ≤ l → y l = x l) → dist N x y < rho →
      O i y = Rr i (trunc m fun j => q j y)) :
    ∃ lam : ℕ → ℝ, (∃ i, i < s ∧ lam i ≠ 0) ∧
      ∀ l, l < N → ∑ i ∈ Finset.range s, lam i * G i l = 0 := by
  refine factor_rows_dependent m s N a Dq G hms fun i l hi hl => ?_
  refine diff_at_unique N (O i) x (G i) (fun l0 => ∑ j ∈ Finset.range m, a i j * Dq j l0)
    (hO i hi) ?_ l hl
  exact diff_at_local N (O i) (fun y => Rr i (trunc m fun j => q j y)) x _ rho hrho
    (fun y hy hd => hfac i y hi hy hd) (chain_rule N m q Dq (Rr i) (a i) x hq (hR i hi))

/-! ## Power sums of real arrays are differentiable everywhere -/

/-- reals/BladeSmoothRank.v `Ppow`. -/
def Ppow (k N : ℕ) (y : ℕ → ℝ) : ℝ := ∑ i ∈ Finset.range N, y i ^ k

/-- reals/BladeSmoothRank.v `pow_two_point`. -/
theorem pow_two_point (x : ℝ) (k : ℕ) (eps : ℝ) (heps : 0 < eps) :
    ∃ d, 0 < d ∧ ∀ t, |t - x| < d →
      |t ^ (k + 1) - x ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * x ^ k * (t - x)| ≤ eps * |t - x| := by
  have h := (hasDerivAt_pow (k + 1) x).isLittleO.def heps
  obtain ⟨d, hd, hb⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨d, hd, fun t ht => ?_⟩
  have := hb (show Dist.dist t x < d by rwa [Real.dist_eq])
  simpa [Real.norm_eq_abs, mul_comm (t - x)] using this

/-- reals/BladeSmoothRank.v `Ppow_diff`. -/
theorem Ppow_diff (k N : ℕ) (x : ℕ → ℝ) :
    diff_at N (Ppow (k + 1) N) x (fun l => ((k + 1 : ℕ) : ℝ) * x l ^ k) := by
  intro eps heps
  obtain ⟨d, hd, hb⟩ := finite_delta N
    (fun i d => ∀ t, |t - x i| < d →
      |t ^ (k + 1) - x i ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * x i ^ k * (t - x i)| ≤
        eps * |t - x i|)
    (fun i d d' hP _ hle t ht => hP t (ht.trans_le hle))
    (fun i _ => pow_two_point (x i) k eps heps)
  refine ⟨d, hd, fun y _ hdist => ?_⟩
  rw [Ppow, Ppow, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [dist, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi := Finset.mem_range.mp hi
  exact hb i hi (y i) ((coord_le_dist N x y i hi).trans_lt hdist)

/-- reals/BladeSmoothRank.v `Ppow_diff'`. -/
theorem Ppow_diff' (K N : ℕ) (x : ℕ → ℝ) (hK : K ≠ 0) :
    diff_at N (Ppow K N) x (fun l => (K : ℝ) * x l ^ (K - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK
  exact Ppow_diff k N x

/-! ## The ranks, carried from the integers -/

/-- reals/BladeSmoothRank.v `real_left_kernel_transfer`: `left_kernel_transfer` at the cast
`ℤ → ℝ`. -/
theorem real_left_kernel_transfer (s : ℕ) (A : ℕ → ℕ → ℤ)
    (hleft : ∀ lam : ℕ → ℤ, (∀ l, l < s → ∑ i ∈ Finset.range s, lam i * A i l = 0) →
      ∀ i, i < s → lam i = 0) (lamK : ℕ → ℝ)
    (hK : ∀ l, l < s → ∑ i ∈ Finset.range s, lamK i * (A i l : ℝ) = 0) :
    ∀ i, i < s → lamK i = 0 :=
  left_kernel_transfer (fun z => (z : ℝ)) Int.cast_zero Int.cast_add Int.cast_mul
    (fun _ h => Int.cast_eq_zero.mp h) s A hleft lamK hK

/-- reals/BladeSmoothRank.v `moment_summary_needs_r_smooth_coordinates` (P4a over `ℝ`): the first
`r` power sums of `N ≥ r` reals are not carried by fewer than `r` summary coordinates, for any
summary and reconstructions differentiable at the point `(0, 1, 2, ...)`. -/
theorem moment_summary_needs_r_smooth_coordinates (r N m : ℕ) (hrN : r ≤ N) (hmr : m < r)
    (q : ℕ → (ℕ → ℝ) → ℝ) (Dq : ℕ → ℕ → ℝ) (Rr : ℕ → (ℕ → ℝ) → ℝ) (a : ℕ → ℕ → ℝ) (rho : ℝ)
    (hrho : 0 < rho) (hq : ∀ j, j < m → diff_at N (q j) (fun i => (i : ℝ)) (Dq j))
    (hR : ∀ k, k < r → diff_at m (Rr k) (trunc m fun j => q j fun i => (i : ℝ)) (a k)) :
    ¬∀ (k : ℕ) (y : ℕ → ℝ), k < r → (∀ l, N ≤ l → y l = (l : ℝ)) →
      dist N (fun i => (i : ℝ)) y < rho →
      Ppow (k + 1) N y = Rr k (trunc m fun j => q j y) := by
  intro hfac
  obtain ⟨lam, ⟨k0, hk0, hnz⟩, hdep⟩ := smooth_rank_bound N m r q Dq Rr a
    (fun k => Ppow (k + 1) N) (fun k l => ((k + 1 : ℕ) : ℝ) * (l : ℝ) ^ k) (fun i => (i : ℝ)) rho
    hmr hrho hq hR (fun k _ => Ppow_diff k N _) hfac
  refine hnz (real_left_kernel_transfer r (fun k l => ((k + 1 : ℕ) : ℤ) * (l : ℤ) ^ k) ?_ lam ?_
    k0 hk0)
  · intro lamZ hZ k hk
    have hc : lamZ k * ((k + 1 : ℕ) : ℤ) = 0 := by
      refine many_roots_fn r (fun j => lamZ j * ((j + 1 : ℕ) : ℤ)) (fun t => (t : ℤ))
        (fun t t' _ _ e => by exact_mod_cast e) (fun t ht => ?_) k hk
      rw [← hZ t ht]
      exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    exact (mul_eq_zero.mp hc).resolve_right (by exact_mod_cast Nat.succ_ne_zero k)
  · intro l hl
    rw [← hdep l (by omega)]
    exact Finset.sum_congr rfl fun k _ => by push_cast; ring

/-- reals/BladeSmoothRank.v `squaring_needs_min_N_H_smooth_coordinates` (P7 over `ℝ`): the sums
observed over `Hor` steps of squaring `N` reals need `min N Hor` summary coordinates. -/
theorem squaring_needs_min_N_H_smooth_coordinates (N Hor m : ℕ) (hm : m < min N Hor)
    (q : ℕ → (ℕ → ℝ) → ℝ) (Dq : ℕ → ℕ → ℝ) (Rr : ℕ → (ℕ → ℝ) → ℝ) (a : ℕ → ℕ → ℝ) (rho : ℝ)
    (hrho : 0 < rho)
    (hq : ∀ j, j < m → diff_at N (q j) (fun i => ((i + 1 : ℕ) : ℝ)) (Dq j))
    (hR : ∀ t, t < Hor →
      diff_at m (Rr t) (trunc m fun j => q j fun i => ((i + 1 : ℕ) : ℝ)) (a t)) :
    ¬∀ (t : ℕ) (y : ℕ → ℝ), t < Hor → (∀ l, N ≤ l → y l = ((l + 1 : ℕ) : ℝ)) →
      dist N (fun i => ((i + 1 : ℕ) : ℝ)) y < rho →
      Ppow (2 ^ t) N y = Rr t (trunc m fun j => q j y) := by
  intro hfac
  have hpow : ∀ k : ℕ, 0 < 2 ^ k := fun k => by positivity
  obtain ⟨lam, ⟨t0, ht0, hnz⟩, hdep⟩ := smooth_rank_bound N m (min N Hor) q Dq Rr a
    (fun t => Ppow (2 ^ t) N) (fun t l => ((2 ^ t : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ) ^ (2 ^ t - 1))
    (fun i => ((i + 1 : ℕ) : ℝ)) rho hm hrho hq (fun t ht => hR t (by omega))
    (fun t _ => Ppow_diff' (2 ^ t) N _ (hpow t).ne') (fun t y ht => hfac t y (by omega))
  refine hnz (real_left_kernel_transfer (min N Hor)
    (fun t l => ((2 ^ t : ℕ) : ℤ) * ((l + 1 : ℕ) : ℤ) ^ (2 ^ t - 1)) ?_ lam ?_ t0 ht0)
  · intro lamZ hZ t ht
    have hc : lamZ t * ((2 ^ t : ℕ) : ℤ) = 0 := by
      refine generalized_vandermonde (min N Hor) (fun k => lamZ k * ((2 ^ k : ℕ) : ℤ))
        (fun k => 2 ^ k - 1) (fun l => ((l + 1 : ℕ) : ℤ)) (fun k k' _ _ e => ?_)
        (fun l _ => by positivity) (fun l l' _ _ e => ?_) (fun l hl => ?_) t ht
      · have h1 := hpow k
        have h2 := hpow k'
        exact Nat.pow_right_injective le_rfl (by simp only at e ⊢; omega)
      · have : l + 1 = l' + 1 := by exact_mod_cast e
        omega
      · rw [← hZ l hl]
        exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
    exact (mul_eq_zero.mp hc).resolve_right (by exact_mod_cast (hpow t).ne')
  · intro l hl
    rw [← hdep l (by omega)]
    exact Finset.sum_congr rfl fun t _ => by push_cast; ring

/-- reals/BladeSmoothRank.v `power_never_closes_R` (P8 over `ℝ`): no function of the first `r`
power sums, continuous or not, closes `x ↦ x ^ d` from extent `2 ^ (d r - 1)` on. -/
theorem power_never_closes_R (d r N : ℕ) (hd : 2 ≤ d) (hr : 1 ≤ r) (hN : 2 ^ (d * r - 1) ≤ N)
    (G : Unit → List ℝ → List ℝ) :
    ¬∀ u y, y.length = N → qr r (y.map fun t => t ^ d) = G u (qr r y) :=
  power_never_closes d r N hd hr hN G

end Blade.Reals.SmoothRank
