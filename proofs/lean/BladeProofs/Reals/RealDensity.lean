module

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
public import BladeProofs.Newton
public import BladeProofs.Reals.SmoothRank
public import BladeProofs.Reals.RealCollision

/-!
# reals/BladeRealDensity.v: P8 with a polynomial leading coefficient

`BladeRealCollision.v` refuses closure at any array of distinct positive reals where the leading
coefficient `a_d` is nonzero. Such an array exists whenever `a_d` is a polynomial in the summary that
is not identically zero.

* `SP`, `SP_box`: a function of an environment that is a polynomial in each variable separately and
  nonzero somewhere is nonzero somewhere with its first `r` coordinates in any box.
* `ptab`, `phi`, `phi_psum`: the power sums of an array are `phi` of the coefficients of
  `prod (1 - x_i Y)`. `SP_phi`, `phi_onto`: `phi` is separately polynomial and onto.
* `perturbed_roots_multi`, `chamber_family`: the coefficient vectors of admissible arrays fill a box.
* `nonzero_at_admissible_array`, `closure_refused_R_polynomial`.

Encoding. `INR` is the cast, `Rsumf f n` is `∑ i ∈ Finset.range n, f i`, `Forall P l` is
`∀ c ∈ l, P c`, `seq 1 r` is `List.range' 1 r`. `SP` is kept as the Rocq file defines it, with
coefficient lists and `peval`, not `MvPolynomial`.
-/

@[expose] public noncomputable section

namespace Blade.Reals.RealDensity

open Blade.MomentClosure Blade.RankBound Blade.Prouhet Blade.Newton Blade.Reals.RealCollision

/-! ## Part A. Separately polynomial functions, and the identity theorem on a box -/

/-- reals/BladeRealDensity.v `upd`. -/
def upd (rho : ℕ → ℝ) (v : ℕ) (s : ℝ) : ℕ → ℝ := fun i => if i = v then s else rho i

/-- reals/BladeRealDensity.v `upd_same`. -/
theorem upd_same (rho : ℕ → ℝ) (v : ℕ) : upd rho v (rho v) = rho := by
  funext i
  rw [upd]
  split_ifs with h
  · rw [h]
  · rfl

/-- reals/BladeRealDensity.v `SP`: a polynomial in each variable separately. -/
def SP (g : (ℕ → ℝ) → ℝ) : Prop :=
  ∀ (v : ℕ) (rho : ℕ → ℝ), ∃ l : List ℝ, ∀ s, g (upd rho v s) = peval l s

/-- reals/BladeRealDensity.v `SP_const`. -/
theorem SP_const (c : ℝ) : SP fun _ => c := fun _ _ => ⟨[c], fun s => by simp [peval]⟩

/-- reals/BladeRealDensity.v `SP_proj`. -/
theorem SP_proj (i : ℕ) : SP fun rho => rho i := by
  intro v rho
  by_cases h : i = v
  · exact ⟨[0, 1], fun s => by simp [peval, upd, h]⟩
  · exact ⟨[rho i], fun s => by simp [peval, upd, h]⟩

/-- reals/BladeRealDensity.v `SP_add`. -/
theorem SP_add (g h : (ℕ → ℝ) → ℝ) (hg : SP g) (hh : SP h) : SP fun rho => g rho + h rho := by
  intro v rho
  obtain ⟨l1, h1⟩ := hg v rho
  obtain ⟨l2, h2⟩ := hh v rho
  exact ⟨padd l1 l2, fun s => by simp only [peval_padd, h1, h2]⟩

/-- reals/BladeRealDensity.v `SP_mul`. -/
theorem SP_mul (g h : (ℕ → ℝ) → ℝ) (hg : SP g) (hh : SP h) : SP fun rho => g rho * h rho := by
  intro v rho
  obtain ⟨l1, h1⟩ := hg v rho
  obtain ⟨l2, h2⟩ := hh v rho
  exact ⟨pmul l1 l2, fun s => by simp only [peval_pmul, h1, h2]⟩

/-- reals/BladeRealDensity.v `SP_sum`. -/
theorem SP_sum (g : ℕ → (ℕ → ℝ) → ℝ) (n : ℕ) (h : ∀ j, j < n → SP (g j)) :
    SP fun rho => ∑ j ∈ Finset.range n, g j rho := by
  induction n with
  | zero => simpa using SP_const 0
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact SP_add _ _ (ih fun j hj => h j (by omega)) (h n (by omega))

/-- reals/BladeRealDensity.v `SP_pev`. -/
theorem SP_pev (A : pexp ℝ) (h : ℕ → (ℕ → ℝ) → ℝ) (hh : ∀ i, SP (h i)) :
    SP fun rho => pev A fun i => h i rho := by
  induction A with
  | PVar i => exact hh i
  | PConst c => exact SP_const c
  | PAdd A1 A2 ih1 ih2 => exact SP_add _ _ ih1 ih2
  | PMul A1 A2 ih1 ih2 => exact SP_mul _ _ ih1 ih2

/-- reals/BladeRealDensity.v `peval_all_zero`. -/
theorem peval_all_zero (l : List ℝ) (s : ℝ) (h : ∀ c ∈ l, c = 0) : peval l s = 0 := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [peval, h c List.mem_cons_self, ih fun c hc => h c (List.mem_cons_of_mem _ hc), mul_zero,
      add_zero]

/-- reals/BladeRealDensity.v `list_root_dec`. -/
theorem list_root_dec (f : ℝ → ℝ) (rs : List ℝ) :
    (∃ a, a ∈ rs ∧ f a ≠ 0) ∨ ∀ a, a ∈ rs → f a = 0 := by
  by_cases h : ∃ a, a ∈ rs ∧ f a ≠ 0
  · exact Or.inl h
  · exact Or.inr fun a ha => by_contra fun hf => h ⟨a, ha, hf⟩

/-- reals/BladeRealDensity.v `univariate_nonroot`: a nonzero polynomial in one variable has a
non-root in any interval. -/
theorem univariate_nonroot (l : List ℝ) (lo hi : ℝ) (hlt : lo < hi) (h : ∃ s, peval l s ≠ 0) :
    ∃ s, (lo ≤ s ∧ s ≤ hi) ∧ peval l s ≠ 0 := by
  obtain ⟨s0, hs0⟩ := h
  have hn : (0 : ℝ) < ((l.length + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨dl, hdl, hdle⟩ : ∃ dl, 0 < dl ∧ dl * ((l.length + 1 : ℕ) : ℝ) = hi - lo :=
    ⟨(hi - lo) / ((l.length + 1 : ℕ) : ℝ), div_pos (by linarith) hn, div_mul_cancel₀ _ hn.ne'⟩
  rcases list_root_dec (fun s => peval l s) (lstN (fun i => lo + (i : ℝ) * dl) (l.length + 1)) with
    ⟨a, ha, hf⟩ | hall
  · obtain ⟨i, hi', rfl⟩ := lstN_In _ _ _ ha
    refine ⟨_, ⟨?_, ?_⟩, hf⟩
    · have : (0 : ℝ) ≤ (i : ℝ) * dl := by positivity
      linarith
    · have h1 : (i : ℝ) ≤ ((l.length + 1 : ℕ) : ℝ) := by exact_mod_cast hi'.le
      have h2 := mul_le_mul_of_nonneg_right h1 hdl.le
      linarith
  · refine absurd (peval_all_zero l s0 ?_) hs0
    refine many_roots (lstN (fun i => lo + (i : ℝ) * dl) (l.length + 1))
      (NoDup_lstN _ _ fun i j hij _ => ?_) l (by rw [lstN_length]; omega) hall
    have h1 : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    have h2 := mul_lt_mul_of_pos_right h1 hdl
    linarith

/-- reals/BladeRealDensity.v `SP_box`: the identity theorem on a box. -/
theorem SP_box (g : (ℕ → ℝ) → ℝ) (hg : SP g) (r : ℕ) (lo hi : ℕ → ℝ) (hbox : ∀ k, lo k < hi k)
    (z : ℕ → ℝ) (hz : g z ≠ 0) :
    ∃ z' : ℕ → ℝ, (∀ k, k < r → lo k ≤ z' k ∧ z' k ≤ hi k) ∧ (∀ k, r ≤ k → z' k = z k) ∧
      g z' ≠ 0 := by
  induction r with
  | zero => exact ⟨z, fun k hk => absurd hk (Nat.not_lt_zero k), fun _ _ => rfl, hz⟩
  | succ r ih =>
    obtain ⟨z1, hin, hout, hz1⟩ := ih
    obtain ⟨l, hl⟩ := hg r z1
    obtain ⟨s, hs, hne⟩ := univariate_nonroot l (lo r) (hi r) (hbox r)
      ⟨z1 r, by rwa [← hl, upd_same]⟩
    refine ⟨upd z1 r s, fun k hk => ?_, fun k hk => ?_, by rwa [hl]⟩
    · by_cases e : k = r
      · subst e
        simpa [upd] using hs
      · simpa [upd, e] using hin k (by omega)
    · have e : k ≠ r := by omega
      simpa [upd, e] using hout k (by omega)

/-- reals/BladeRealDensity.v `SP_ext`. -/
theorem SP_ext (g h : (ℕ → ℝ) → ℝ) (heq : ∀ rho, g rho = h rho) (hg : SP g) : SP h := by
  rwa [← funext heq]

/-- reals/BladeRealDensity.v `SP_opp`. -/
theorem SP_opp (g : (ℕ → ℝ) → ℝ) (hg : SP g) : SP fun rho => -g rho :=
  SP_ext (fun rho => -1 * g rho) _ (fun _ => neg_one_mul _) (SP_mul _ _ (SP_const (-1)) hg)

/-! ## Part B. The Newton map -/

/-- reals/BladeRealDensity.v `ptab`: `[p_n, .., p_1]` by Newton's recursion. -/
def ptab (c : ℕ → ℝ) : ℕ → List ℝ
  | 0 => []
  | n + 1 => -(∑ j ∈ Finset.range n, c (j + 1) * (ptab c n).getD j 0 +
      ((n + 1 : ℕ) : ℝ) * c (n + 1)) :: ptab c n

/-- reals/BladeRealDensity.v `phi`: the Newton map. -/
def phi (c : ℕ → ℝ) (k : ℕ) : ℝ := (ptab c k).getD 0 0

/-- reals/BladeRealDensity.v `ptab_nth`. -/
theorem ptab_nth (c : ℕ → ℝ) (n i : ℕ) (h1 : 1 ≤ i) (hn : i ≤ n) :
    (ptab c n).getD (n - i) 0 = phi c i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : i = n + 1
    · rw [e, Nat.sub_self, phi]
    · rw [show n + 1 - i = n - i + 1 by omega, ptab, List.getD_cons_succ]
      exact ih (by omega)

/-- reals/BladeRealDensity.v `ptab_ext`. -/
theorem ptab_ext (c c' : ℕ → ℝ) (n : ℕ) (h : ∀ j, 1 ≤ j → j ≤ n → c j = c' j) :
    ptab c n = ptab c' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ptab, ptab, ih fun j h1 h2 => h j h1 (by omega), h (n + 1) (by omega) le_rfl]
    congr 3
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.mp hj
    rw [h (j + 1) (by omega) (by omega)]

/-- reals/BladeRealDensity.v `phi_ext`. -/
theorem phi_ext (c c' : ℕ → ℝ) (k : ℕ) (h : ∀ j, 1 ≤ j → j ≤ k → c j = c' j) :
    phi c k = phi c' k := by rw [phi, phi, ptab_ext c c' k h]

/-- reals/BladeRealDensity.v `phi_S`. -/
theorem phi_S (c : ℕ → ℝ) (n : ℕ) :
    phi c (n + 1) = -(∑ j ∈ Finset.range n, c (j + 1) * phi c (n - j) +
      ((n + 1 : ℕ) : ℝ) * c (n + 1)) := by
  rw [phi, ptab, List.getD_cons_zero]
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_range.mp hj
  rw [← ptab_nth c n (n - j) (by omega) (by omega), show n - (n - j) = j by omega]

/-- reals/BladeRealDensity.v `phi_psum`: the power sums of an array are `phi` of its
coefficients. -/
theorem phi_psum (xs : List ℝ) (k : ℕ) (hk : 1 ≤ k) : phi (cf xs) k = psum k xs := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have nw := newton_identities xs (n + 1)
    rw [newton, Finset.sum_range_succ', cf_zero, Nat.sub_zero, one_mul] at nw
    have e : ∑ j ∈ Finset.range n, cf xs (j + 1) * phi (cf xs) (n - j) =
        ∑ j ∈ Finset.range n, cf xs (j + 1) * psum (n + 1 - (j + 1)) xs := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.mp hj
      rw [ih (n - j) (by omega) (by omega), Nat.add_sub_add_right]
    rw [phi_S, e]
    linarith

/-- reals/BladeRealDensity.v `SP_ptab`. -/
theorem SP_ptab (n i : ℕ) : SP fun c => (ptab c n).getD i 0 := by
  induction n generalizing i with
  | zero => simpa [ptab] using SP_const 0
  | succ n ih =>
    cases i with
    | zero =>
      simp only [ptab, List.getD_cons_zero]
      exact SP_opp _ (SP_add _ _ (SP_sum _ n fun j _ => SP_mul _ _ (SP_proj (j + 1)) (ih j))
        (SP_mul _ _ (SP_const _) (SP_proj (n + 1))))
    | succ i =>
      simp only [ptab, List.getD_cons_succ]
      exact ih i

/-- reals/BladeRealDensity.v `SP_phi`. -/
theorem SP_phi (k : ℕ) : SP fun c => phi c k := SP_ptab k 0

/-- reals/BladeRealDensity.v `phi_onto`: every target is `phi` of some coefficients. -/
theorem phi_onto (r : ℕ) (z : ℕ → ℝ) :
    ∃ c : ℕ → ℝ, ∀ k, 1 ≤ k → k ≤ r → phi c k = z k := by
  induction r with
  | zero => exact ⟨fun _ => 0, fun k h1 h2 => by omega⟩
  | succ r ih =>
    obtain ⟨c', hc'⟩ := ih
    set Sg := ∑ j ∈ Finset.range r, c' (j + 1) * phi c' (r - j) with hSg
    set s := -(z (r + 1) + Sg) / ((r + 1 : ℕ) : ℝ) with hs
    have hsame : ∀ j, j ≤ r → upd c' (r + 1) s j = c' j := fun j hj => by
      have : j ≠ r + 1 := by omega
      simp [upd, this]
    refine ⟨upd c' (r + 1) s, fun k h1 hk => ?_⟩
    by_cases e : k = r + 1
    · subst e
      have es : ∑ j ∈ Finset.range r, upd c' (r + 1) s (j + 1) * phi (upd c' (r + 1) s) (r - j) =
          Sg := Finset.sum_congr rfl fun j hj => by
        have := Finset.mem_range.mp hj
        rw [hsame (j + 1) (by omega), phi_ext _ c' (r - j) fun i _ hi => hsame i (by omega)]
      have hn : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have eu : upd c' (r + 1) s (r + 1) = s := by simp [upd]
      rw [phi_S, es, eu, hs, mul_div_cancel₀ _ hn]
      ring
    · rw [phi_ext _ c' k fun j _ hj => hsame j (by omega)]
      exact hc' k h1 (by omega)

/-! ## Part C. Bump the coefficients of `Y^1 .. Y^r` all at once -/

/-- reals/BladeRealDensity.v `bl`. -/
def bl (ts : ℕ → ℝ) (r : ℕ) : List ℝ := 0 :: (List.range' 1 r).map ts

/-- reals/BladeRealDensity.v `nth_bl`. -/
theorem nth_bl (ts : ℕ → ℝ) (r k : ℕ) (h1 : 1 ≤ k) (hr : k ≤ r) : (bl ts r).getD k 0 = ts k := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [bl, List.getD_cons_succ, List.getD_eq_getElem _ _ (by simp; omega)]
  simp [Nat.add_comm]

/-- reals/BladeRealDensity.v `bl_length`. -/
theorem bl_length (ts : ℕ → ℝ) (r : ℕ) : (bl ts r).length = r + 1 := by simp [bl]

/-- reals/BladeRealDensity.v `bl_small`. -/
theorem bl_small (ts : ℕ → ℝ) (r : ℕ) (eps : ℝ) (he : 0 ≤ eps) (h : ∀ k, |ts k| ≤ eps) :
    ∀ c ∈ bl ts r, |c| ≤ eps := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · rwa [abs_zero]
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
    exact h k

/-- reals/BladeRealDensity.v `ones`. -/
def ones (l : List ℝ) : List ℝ := l.map fun _ => 1

/-- reals/BladeRealDensity.v `ones_bl`. -/
theorem ones_bl (ts ts' : ℕ → ℝ) (r : ℕ) : ones (bl ts r) = ones (bl ts' r) := by
  simp [ones, bl]

/-- reals/BladeRealDensity.v `peval_abs_bound`. -/
theorem peval_abs_bound (l : List ℝ) (eps t : ℝ) (_he : 0 ≤ eps) (h : ∀ c ∈ l, |c| ≤ eps) :
    |peval l t| ≤ eps * peval (ones l) |t| := by
  induction l with
  | nil => simp [ones, peval]
  | cons c l ih =>
    have hi := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    have hc := h c List.mem_cons_self
    have h1 := abs_add_le c (t * peval l t)
    have h2 := mul_le_mul_of_nonneg_left hi (abs_nonneg t)
    rw [abs_mul] at h1
    change |c + t * peval l t| ≤ eps * (1 + |t| * peval (ones l) |t|)
    linarith

/-- reals/BladeRealDensity.v `perturbed_roots_multi`. -/
theorem perturbed_roots_multi (rt : ℕ → ℝ) (hpos : ∀ i, 0 < rt i)
    (hincr : ∀ i, rt i < rt (i + 1)) (N r : ℕ) (hN : 1 ≤ N) :
    ∃ eps, 0 < eps ∧ ∀ ts : ℕ → ℝ, (∀ k, |ts k| ≤ eps) →
      ∃ rho : ℕ → ℝ, (∀ j, j < N → tau rt j < rho j ∧ rho j < tau rt (j + 1)) ∧
        (∀ j, j < N → peval (padd (elist (lstN (xN rt) N)) (bl ts r)) (rho j) = 0) := by
  obtain ⟨beta, hbeta, hlow⟩ := finite_lower (N + 1) (fun j => |EN rt N (tau rt j)|)
    fun j hj => abs_pos.mpr (EN_tau_nonzero rt hpos hincr N j hN (by omega))
  obtain ⟨M, hM, hup⟩ := finite_upper (N + 1)
    fun j => peval (ones (bl (fun _ => 0) r)) |tau rt j|
  obtain ⟨eps, heps, hepse⟩ : ∃ eps, 0 < eps ∧ eps * (M + 1) = beta / 2 :=
    ⟨beta / 2 / (M + 1), by positivity, by field_simp⟩
  refine ⟨eps, heps, fun ts hts => ?_⟩
  have hEt : ∀ Y, peval (padd (elist (lstN (xN rt) N)) (bl ts r)) Y =
      EN rt N Y + peval (bl ts r) Y := fun Y => peval_padd _ _ Y
  have hpert : ∀ j, j ≤ N → |peval (bl ts r) (tau rt j)| ≤ beta / 2 := by
    intro j hj
    have hb := peval_abs_bound (bl ts r) eps (tau rt j) heps.le (bl_small ts r eps heps.le hts)
    rw [ones_bl ts (fun _ => 0) r] at hb
    have h1 := mul_le_mul_of_nonneg_left (hup j (by omega)) heps.le
    linarith
  obtain ⟨rho, hrho⟩ := finite_choice N (fun j z => (tau rt j < z ∧ z < tau rt (j + 1)) ∧
    peval (padd (elist (lstN (xN rt) N)) (bl ts r)) z = 0) fun j hj => by
      refine root_between _ (peval_continuous _) _ _
        (tau_le rt hpos hincr j (j + 1) (by omega)) ?_
      rw [hEt, hEt]
      exact sign_stable _ _ _ _ beta hbeta (hlow j (by omega)) (hlow (j + 1) (by omega))
        (hpert j (by omega)) (hpert (j + 1) (by omega)) (EN_sign_change rt hpos hincr N j hj)
  exact ⟨rho, fun j hj => (hrho j hj).1, fun j hj => (hrho j hj).2⟩

/-- reals/BladeRealDensity.v `lstN_ext`. -/
theorem lstN_ext (f g : ℕ → ℝ) (N : ℕ) (h : ∀ j, j < N → f j = g j) : lstN f N = lstN g N := by
  induction N with
  | zero => rfl
  | succ N ih => rw [lstN, lstN, h N (by omega), ih fun j hj => h j (by omega)]

/-- reals/BladeRealDensity.v `chamber_family`: the arrays whose coefficients `c_1 .. c_r` sit
within `eps` of the base ones are all admissible. -/
theorem chamber_family (rt : ℕ → ℝ) (hpos : ∀ i, 0 < rt i) (hincr : ∀ i, rt i < rt (i + 1))
    (N r : ℕ) (hN : 1 ≤ N) (hrN : r ≤ N) :
    ∃ eps, 0 < eps ∧ ∀ ts : ℕ → ℝ, (∀ k, |ts k| ≤ eps) →
      ∃ rt' : ℕ → ℝ, (∀ i, 0 < rt' i) ∧ (∀ i, rt' i < rt' (i + 1)) ∧
        ∀ k, 1 ≤ k → k ≤ r → cf (lstN (xN rt') N) k = cf (lstN (xN rt) N) k + ts k := by
  obtain ⟨eps, heps, hfam⟩ := perturbed_roots_multi rt hpos hincr N r hN
  refine ⟨eps, heps, fun ts hts => ?_⟩
  obtain ⟨rho, hint, hroot⟩ := hfam ts hts
  have hrpos : ∀ j, j < N → 0 < rho j := fun j hj =>
    (tau_pos rt hpos hincr j).trans (hint j hj).1
  have hrinc : ∀ i j, i < j → j < N → rho i < rho j := fun i j hij hj =>
    ((hint i (by omega)).2.trans_le (tau_le rt hpos hincr (i + 1) j (by omega))).trans
      (hint j hj).1
  let rt' : ℕ → ℝ := fun j => if j < N then rho j else rho (N - 1) + ((j - N + 1 : ℕ) : ℝ)
  have e1 : ∀ j, j < N → rt' j = rho j := fun j hj => ite_eq_left hj
  have e2 : ∀ j, ¬j < N → rt' j = rho (N - 1) + ((j - N + 1 : ℕ) : ℝ) := fun j hj =>
    ite_eq_right hj
  have hlast := hrpos (N - 1) (by omega)
  refine ⟨rt', fun i => ?_, fun i => ?_, fun k hk1 hkr => ?_⟩
  · by_cases h : i < N
    · rw [e1 i h]
      exact hrpos i h
    · rw [e2 i h]
      positivity
  · by_cases h : i < N
    · by_cases h' : i + 1 < N
      · rw [e1 i h, e1 _ h']
        exact hrinc i (i + 1) (by omega) h'
      · rw [e1 i h, e2 _ h', show i = N - 1 by omega]
        have : (0 : ℝ) < ((N - 1 + 1 - N + 1 : ℕ) : ℝ) := by positivity
        linarith
    · rw [e2 i h, e2 (i + 1) (by omega)]
      have : ((i - N + 1 : ℕ) : ℝ) < ((i + 1 - N + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : i - N + 1 < i + 1 - N + 1)
      linarith
  · have hys : lstN (xN rt') N = lstN (fun j => (rho j)⁻¹) N :=
      lstN_ext _ _ N fun j hj => by rw [xN, e1 j hj]
    rw [hys, cf, coefficients_from_values (elist (lstN (fun j => (rho j)⁻¹) N))
      (padd (elist (lstN (xN rt) N)) (bl ts r)) (0 :: lstN rho N) ?_ ?_ ?_ ?_ k, nth_padd,
      nth_bl ts r k hk1 hkr, cf]
    · refine List.nodup_cons.mpr ⟨fun hin => ?_, NoDup_lstN rho N hrinc⟩
      obtain ⟨j, hj, e⟩ := lstN_In rho N 0 hin
      exact (hrpos j hj).ne e
    · rw [elist_length, List.length_cons, lstN_length, lstN_length]
    · rw [padd_length, elist_length, bl_length, List.length_cons, lstN_length, lstN_length]
      omega
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [peval_elist_zero, peval_padd, peval_elist_zero, bl, peval]
        ring
      · obtain ⟨j, hj, rfl⟩ := lstN_In rho N a ha
        rw [hroot j hj]
        exact peval_elist_root _ (rho j)⁻¹ _ (In_lstN (fun j => (rho j)⁻¹) N j hj)
          (inv_mul_cancel₀ (hrpos j hj).ne')

/-! ## Part D. P8, negative half, with a polynomial leading coefficient -/

/-- reals/BladeRealDensity.v `nth_qr`. -/
theorem nth_qr (r : ℕ) (xs : List ℝ) (i : ℕ) :
    (qr r xs).getD i 0 = if i < r then psum (i + 1) xs else 0 := by
  rw [qr]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]
    simp [Nat.add_comm]
  · exact List.getD_eq_default _ _ (by simp; omega)

/-- reals/BladeRealDensity.v `nonzero_at_admissible_array`: a polynomial in the summary that is
nonzero somewhere is nonzero at the summary of an admissible array of any extent `N ≥ r`. -/
theorem nonzero_at_admissible_array (A : pexp ℝ) (r N : ℕ) (hN : 1 ≤ N) (hrN : r ≤ N)
    (h : ∃ z : List ℝ, z.length = r ∧ pev A (fun i => z.getD i 0) ≠ 0) :
    ∃ rt' : ℕ → ℝ, (∀ i, 0 < rt' i) ∧ (∀ i, rt' i < rt' (i + 1)) ∧
      pev A (fun i => (qr r (lstN (xN rt') N)).getD i 0) ≠ 0 := by
  obtain ⟨zl, hzl, hne⟩ := h
  obtain ⟨hpos, hincr⟩ := harmonic_roots
  set c0 := cf (lstN (xN fun i => ((i + 1 : ℕ) : ℝ)) N) with hc0
  obtain ⟨eps, heps, hfam⟩ := chamber_family _ hpos hincr N r hN hrN
  let Gf : (ℕ → ℝ) → ℝ := fun c => pev A fun i => if i < r then phi c (i + 1) else 0
  have hSP : SP Gf := SP_pev A (fun i c => if i < r then phi c (i + 1) else 0) fun i => by
    by_cases hi : i < r
    · simpa only [hi, ite_true] using SP_phi (i + 1)
    · simpa only [hi, ite_false] using SP_const 0
  obtain ⟨cs, hcs⟩ := phi_onto r fun k => zl.getD (k - 1) 0
  have hstart : Gf cs ≠ 0 := by
    have e : pev A (fun i => zl.getD i 0) = Gf cs := by
      refine pev_ext A _ _ fun i => ?_
      split_ifs with hi
      · rw [hcs (i + 1) (by omega) (by omega), Nat.add_sub_cancel]
      · exact List.getD_eq_default _ _ (by omega)
    rwa [← e]
  obtain ⟨c', hin, _, hc'⟩ := SP_box Gf hSP (r + 1) (fun k => c0 k - eps) (fun k => c0 k + eps)
    (fun k => by linarith) cs hstart
  have hts : ∀ k, |if k ≤ r then c' k - c0 k else 0| ≤ eps := by
    intro k
    split_ifs with hk
    · obtain ⟨h1, h2⟩ := hin k (by omega)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [abs_zero]
      exact heps.le
  obtain ⟨rt', hpos', hincr', hcf⟩ := hfam _ hts
  refine ⟨rt', hpos', hincr', ?_⟩
  have e : pev A (fun i => (qr r (lstN (xN rt') N)).getD i 0) = Gf c' := by
    refine pev_ext A _ _ fun i => ?_
    rw [nth_qr]
    split_ifs with hi
    · rw [← phi_psum _ (i + 1) (by omega)]
      refine phi_ext _ _ _ fun j hj1 hj2 => ?_
      rw [hcf j hj1 (by omega), ite_eq_left (by omega : j ≤ r)]
      ring
    · rfl
  rwa [e]

/-- reals/BladeRealDensity.v `closure_refused_R_polynomial` (P8, negative half): the leading
coefficient is a polynomial in the summary, not identically zero; `N ≥ d r`; no function of the
first `r` power sums, continuous or not, closes the update. The lower coefficients stay arbitrary
functions of the summary. -/
theorem closure_refused_R_polynomial (d r N : ℕ) (a : ℕ → List ℝ → ℝ) (A : pexp ℝ) (hd : 2 ≤ d)
    (hr : 1 ≤ r) (hN : d * r ≤ N)
    (ha : ∀ z : List ℝ, z.length = r → a d z = pev A fun i => z.getD i 0)
    (hnz : ∃ z : List ℝ, z.length = r ∧ pev A (fun i => z.getD i 0) ≠ 0)
    (G : Unit → List ℝ → List ℝ) :
    ¬∀ u y, y.length = N → qr r (Fgen d r a y) = G u (qr r y) := by
  obtain ⟨rt', hpos', hincr', hne⟩ := nonzero_at_admissible_array A r N (by nlinarith)
    (by nlinarith) hnz
  refine closure_refused_R_at_point rt' d r N a hpos' hincr' hd hr hN ?_ G
  rwa [ha _ (by simp [qr])]

end Blade.Reals.RealDensity
