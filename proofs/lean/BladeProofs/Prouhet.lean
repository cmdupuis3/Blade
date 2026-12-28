module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import BladeProofs.Binomial
public import BladeProofs.Summary
public import BladeProofs.MomentClosure

@[expose] public section

/-!
# BladeProuhet.v: P8's refusal against every update function

Closure of the power sums `q_r = (p_1 .. p_r)` under a degree-`d` update is refused by one pair of
arrays that agree on `p_0 .. p_(dr-1)` and disagree on `p_(dr)`. Prouhet's construction (1851)
gives such pairs.

* `aff_low`, `aff_top`: how differences of power sums move under an affine map.
* `pte`, `pte_spec`, `pte_length`: Prouhet's construction and its size `2^(m-1)`.
* `psum_Fgen`, `plpow_top`: `p_r` of the image is `sum_k c_k p_k`, and the top coefficient is
  `a_d^r`.
* `closure_refused_at_collision`: such a pair, where `a_d` does not vanish, refutes every update
  function. `closure_refused_prouhet`: every `d ≥ 2`, `r ≥ 1`, every extent `N ≥ 2^(dr-1)`.
* `power_never_closes`, `power_never_closes_Z`: the pure power `x ↦ x^d`.
* `closure_refused_orthogonal_array`: the threshold `N = d r`, where the ring has the roots of
  unity.

Encoding: the abstract integral domain of characteristic 0 is a `CommRing R` with
`NoZeroDivisors R` (`R_integral`), `Nontrivial R` (`R_nontrivial`) and `CharZero R` (`R_char0`),
each only where the Rocq theorem uses it; `rpow`, `ofnat`, `rsum` are the power, the cast and
`List.sum`; `repeat` is `List.replicate`; `unit` is `Unit`.
-/

namespace Blade.Prouhet

open Blade.Binomial Blade.Summary Blade.MomentClosure

section Prouhet

variable {R : Type} [CommRing R]

/-! ## Part A. Power-sum differences under an affine map -/

/-- BladeProuhet.v `Dp`: the difference of the `j`-th power sums of two arrays. -/
def Dp (j : ℕ) (A B : List R) : R := psum j A - psum j B

/-- BladeProuhet.v `D_zero_eq`. -/
theorem D_zero_eq (j : ℕ) (A B : List R) (H : Dp j A B = 0) : psum j A = psum j B :=
  sub_eq_zero.1 H

/-- BladeProuhet.v `aff_low`: below the first disagreement an affine map scales the
difference. -/
theorem aff_low (a b : R) (n : ℕ) (A B : List R) (Hlow : ∀ j, j < n → Dp j A B = 0) :
    Dp n (A.map (aff a b)) (B.map (aff a b)) = a ^ n * Dp n A B := by
  have e : ((List.range' 0 n).map fun j => (C n j : R) * a ^ j * b ^ (n - j) * psum j A) =
      (List.range' 0 n).map fun j => (C n j : R) * a ^ j * b ^ (n - j) * psum j B := by
    refine List.map_congr_left fun j hj => ?_
    rw [D_zero_eq j A B (Hlow j (by simpa using hj))]
  rw [Dp, Dp, affine_moment_tower_closed, affine_moment_tower_closed, List.range'_1_concat]
  simp only [List.map_append, List.sum_append, e, List.map_singleton, List.sum_singleton,
    Nat.zero_add, C, Nat.choose_self, Nat.sub_self]
  push_cast
  ring

/-- BladeProuhet.v `aff_top`: one step above the first disagreement the map's offset enters, with
the binomial coefficient `C(k+1, k) = k + 1`. -/
theorem aff_top (a b : R) (k : ℕ) (A B : List R) (Hlow : ∀ j, j < k → Dp j A B = 0) :
    Dp (k + 1) (A.map (aff a b)) (B.map (aff a b)) =
      a ^ (k + 1) * Dp (k + 1) A B + ((k + 1 : ℕ) : R) * a ^ k * b * Dp k A B := by
  have e : ((List.range' 0 k).map fun j =>
        (C (k + 1) j : R) * a ^ j * b ^ (k + 1 - j) * psum j A) =
      (List.range' 0 k).map fun j => (C (k + 1) j : R) * a ^ j * b ^ (k + 1 - j) * psum j B := by
    refine List.map_congr_left fun j hj => ?_
    rw [D_zero_eq j A B (Hlow j (by simpa using hj))]
  rw [Dp, Dp, Dp, affine_moment_tower_closed, affine_moment_tower_closed, List.range'_1_concat,
    List.range'_1_concat]
  simp only [List.map_append, List.sum_append, e, List.map_singleton, List.sum_singleton,
    Nat.zero_add, C, Nat.choose_self, Nat.choose_succ_self_right, Nat.sub_self,
    Nat.add_sub_cancel_left]
  push_cast
  ring

/-- BladeProuhet.v `D_app`. -/
theorem D_app (j : ℕ) (A B A' B' : List R) :
    Dp j (A ++ A') (B ++ B') = Dp j A B + Dp j A' B' := by
  rw [Dp, Dp, Dp, psum_app, psum_app]
  ring

/-- BladeProuhet.v `D_refl`. -/
theorem D_refl (j : ℕ) (A : List R) : Dp j A A = 0 := sub_self _

/-- BladeProuhet.v `D_swap`. -/
theorem D_swap (j : ℕ) (A B : List R) : Dp j B A = -Dp j A B := (neg_sub _ _).symm

/-! ## Part B. Prouhet's construction -/

/-- BladeProuhet.v `shift1`: `x ↦ x + 1`. -/
def shift1 (xs : List R) : List R := xs.map (aff 1 1)

/-- BladeProuhet.v `pte`: from a pair that agrees on `p_0 .. p_(m-1)` and disagrees on `p_m`,
shifting and crossing gives a pair that agrees one further. -/
def pte : ℕ → List R × List R
  | 0 => ([0], [])
  | m' + 1 => ((pte m').1 ++ shift1 (pte m').2, (pte m').2 ++ shift1 (pte m').1)

/-- One crossing step: the pair agrees one further, and the next difference is `-(m+1)` times the
old one. -/
theorem cross_step (m : ℕ) (A B : List R) (Hlow : ∀ j, j < m → Dp j A B = 0) :
    (∀ j, j < m + 1 → Dp j (A ++ shift1 B) (B ++ shift1 A) = 0) ∧
      Dp (m + 1) (A ++ shift1 B) (B ++ shift1 A) = -(((m + 1 : ℕ) : R) * Dp m A B) := by
  constructor
  · intro j hj
    rw [D_app, D_swap j (shift1 A) (shift1 B), shift1, shift1,
      aff_low 1 1 j A B fun i hi => Hlow i (by omega)]
    ring
  · rw [D_app, D_swap (m + 1) (shift1 A) (shift1 B), shift1, shift1, aff_top 1 1 m A B Hlow]
    ring

/-- BladeProuhet.v `pte_spec`. -/
theorem pte_spec [NoZeroDivisors R] [Nontrivial R] [CharZero R] (m : ℕ) :
    (∀ j, j < m → Dp j (pte m : List R × List R).1 (pte m).2 = 0) ∧
      Dp m (pte m : List R × List R).1 (pte m).2 ≠ 0 := by
  induction m with
  | zero => exact ⟨fun j hj => absurd hj (by omega), by simp [Dp, psum, pte]⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := cross_step m (pte m).1 (pte m).2 ih.1
    refine ⟨h1, ?_⟩
    rw [pte, h2, neg_ne_zero]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) ih.2

/-- BladeProuhet.v `pte_length`. -/
theorem pte_length (m : ℕ) :
    (pte (m + 1) : List R × List R).1.length = 2 ^ m ∧
      (pte (m + 1) : List R × List R).2.length = 2 ^ m := by
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    rw [pte]
    simp only [shift1, List.length_append, List.length_map, ih.1, ih.2, pow_succ]
    omega

/-! ## Part C. The expansion of `p_r` of the image -/

/-- BladeProuhet.v `pmul`. -/
def pmul : List R → List R → List R
  | [], _ => []
  | c :: l1', l2 => padd (pscale c l2) (0 :: pmul l1' l2)

/-- BladeProuhet.v `peval_pmul`. -/
theorem peval_pmul (l1 l2 : List R) (x : R) : peval (pmul l1 l2) x = peval l1 x * peval l2 x := by
  induction l1 with
  | nil => simp [pmul, peval]
  | cons c l1 ih =>
    rw [pmul, peval_padd, peval_pscale, peval, ih, peval]
    ring

/-- BladeProuhet.v `pmul_length`. -/
theorem pmul_length (l1 : List R) : ∀ (l2 : List R) (n1 n2 : ℕ), l1.length = n1 + 1 →
    l2.length = n2 + 1 → (pmul l1 l2).length = n1 + n2 + 1 := by
  induction l1 with
  | nil => intro l2 n1 n2 H1 _; simp at H1
  | cons c l1 ih =>
    intro l2 n1 n2 H1 H2
    rw [pmul, padd_length, pscale, List.length_map, H2, List.length_cons]
    rw [List.length_cons] at H1
    cases l1 with
    | nil =>
      simp only [pmul, List.length_nil] at H1 ⊢
      omega
    | cons c' l1' =>
      obtain ⟨n1', rfl⟩ : ∃ i, n1 = i + 1 := ⟨n1 - 1, by rw [List.length_cons] at H1; omega⟩
      rw [ih l2 n1' n2 (by omega) H2]
      omega

/-- BladeProuhet.v `nth_single_zero`. -/
theorem nth_single_zero (j : ℕ) : [(0 : R)].getD j 0 = 0 := by
  cases j <;> rfl

/-- BladeProuhet.v `pmul_top`. -/
theorem pmul_top (l1 : List R) : ∀ (l2 : List R) (n1 n2 : ℕ), l1.length = n1 + 1 →
    l2.length = n2 + 1 → (pmul l1 l2).getD (n1 + n2) 0 = l1.getD n1 0 * l2.getD n2 0 := by
  induction l1 with
  | nil => intro l2 n1 n2 H1 _; simp at H1
  | cons c l1 ih =>
    intro l2 n1 n2 H1 H2
    rw [pmul, nth_padd, nth_pscale]
    rw [List.length_cons] at H1
    cases l1 with
    | nil =>
      obtain rfl : n1 = 0 := by simpa using H1.symm
      rw [pmul, nth_single_zero, Nat.zero_add, List.getD_cons_zero, add_zero]
    | cons c' l1' =>
      obtain ⟨n1', rfl⟩ : ∃ i, n1 = i + 1 := ⟨n1 - 1, by rw [List.length_cons] at H1; omega⟩
      rw [show n1' + 1 + n2 = n1' + n2 + 1 by omega, List.getD_cons_succ, List.getD_cons_succ,
        ih l2 n1' n2 (by omega) H2, List.getD_eq_default l2 _ (by omega), mul_zero, zero_add]

/-- BladeProuhet.v `plpow`. -/
def plpow (l : List R) : ℕ → List R
  | 0 => [1]
  | k' + 1 => pmul l (plpow l k')

/-- BladeProuhet.v `peval_plpow`. -/
theorem peval_plpow (l : List R) (k : ℕ) (x : R) : peval (plpow l k) x = peval l x ^ k := by
  induction k with
  | zero => simp [plpow, peval]
  | succ k ih => rw [plpow, peval_pmul, ih, pow_succ']

/-- BladeProuhet.v `plpow_length`. -/
theorem plpow_length (l : List R) (d k : ℕ) (Hl : l.length = d + 1) :
    (plpow l k).length = d * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [plpow, pmul_length l (plpow l k) d (d * k) Hl ih, Nat.mul_succ]
    omega

/-- BladeProuhet.v `plpow_top`. -/
theorem plpow_top (l : List R) (d k : ℕ) (Hl : l.length = d + 1) :
    (plpow l k).getD (d * k) 0 = l.getD d 0 ^ k := by
  induction k with
  | zero => simp [plpow]
  | succ k ih =>
    rw [plpow, Nat.mul_succ, Nat.add_comm, pmul_top l _ d (d * k) Hl (plpow_length l d k Hl), ih,
      pow_succ']

/-- BladeProuhet.v `mdot_diff`: two arrays that agree on `p_k0 .. p_(k0+n-1)` are told apart by a
polynomial of degree `n` only through its top coefficient. -/
theorem mdot_diff (l : List R) : ∀ (k0 n : ℕ) (x x' : List R),
    (∀ k, k < n → psum (k0 + k) x = psum (k0 + k) x') → l.length ≤ n + 1 →
    mdot l k0 x - mdot l k0 x' = l.getD n 0 * (psum (k0 + n) x - psum (k0 + n) x') := by
  induction l with
  | nil => intro k0 n x x' _ _; simp [mdot]
  | cons c l ih =>
    intro k0 n x x' Heq Hlen
    rw [List.length_cons] at Hlen
    rw [mdot, mdot]
    cases n with
    | zero =>
      obtain rfl : l = [] := List.length_eq_zero_iff.1 (by omega)
      rw [mdot, mdot, List.getD_cons_zero, Nat.add_zero]
      ring
    | succ n =>
      have e0 : psum k0 x = psum k0 x' := Heq 0 (by omega)
      have h := ih (k0 + 1) n x x' (fun k hk => by
        rw [show k0 + 1 + k = k0 + (k + 1) by omega]
        exact Heq (k + 1) (by omega)) (by omega)
      rw [e0, List.getD_cons_succ, show k0 + (n + 1) = k0 + 1 + n by omega, ← h]
      ring

/-- BladeProuhet.v `coefs`: the coefficients of the update `x_i' = sum_(j ≤ d) a_j(q_r x) x_i^j`,
the `a_j` arbitrary functions of the summary. -/
def coefs (d r : ℕ) (a : ℕ → List R → R) (x : List R) : List R :=
  (List.range' 0 (d + 1)).map fun j => a j (qr r x)

/-- BladeProuhet.v `Fgen`. -/
def Fgen (d r : ℕ) (a : ℕ → List R → R) (x : List R) : List R :=
  x.map fun t => peval (coefs d r a x) t

/-- BladeProuhet.v `coefs_length`. -/
theorem coefs_length (d r : ℕ) (a : ℕ → List R → R) (x : List R) :
    (coefs d r a x).length = d + 1 := by
  simp [coefs]

/-- BladeProuhet.v `coefs_top`. -/
theorem coefs_top (d r : ℕ) (a : ℕ → List R → R) (x : List R) :
    (coefs d r a x).getD d 0 = a d (qr r x) := by
  rw [coefs, nth_map_lt _ _ d 0 0 (by simp), List.getD_eq_getElem _ _ (by simp)]
  simp

/-- BladeProuhet.v `psum_Fgen`. -/
theorem psum_Fgen (d r : ℕ) (a : ℕ → List R → R) (x : List R) :
    psum r (Fgen d r a x) = mdot (plpow (coefs d r a x) r) 0 x := by
  rw [← rsum_peval, psum, Fgen, List.map_map]
  refine congrArg _ (List.map_congr_left fun t _ => ?_)
  rw [Function.comp_apply, peval_plpow, pow_zero, one_mul]

/-- BladeProuhet.v `Fgen_length`. -/
theorem Fgen_length (d r : ℕ) (a : ℕ → List R → R) (x : List R) :
    (Fgen d r a x).length = x.length := List.length_map ..

/-- The summary of two arrays that agree on `p_1 .. p_r` is the same. -/
theorem qr_congr (r : ℕ) (x x' : List R)
    (h : ∀ k, 1 ≤ k → k ≤ r → psum k x = psum k x') : qr r x = qr r x' := by
  refine List.map_congr_left fun k hk => ?_
  rw [List.mem_range'_1] at hk
  exact h k (by omega) (by omega)

/-- The last coordinate of the summary is `p_r`. -/
theorem psum_of_qr_eq (r : ℕ) (Hr : 1 ≤ r) (x x' : List R) (h : qr r x = qr r x') :
    psum r x = psum r x' := by
  rw [← mom_qr r x.length x r rfl le_rfl, ← mom_qr r x'.length x' r rfl le_rfl, h]
  obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
  rfl

/-- BladeProuhet.v `closure_refused_at_collision`: the refusal at a collision. Any two arrays that
agree on `p_0 .. p_(dr-1)`, disagree on `p_(dr)`, and sit where the leading coefficient is nonzero
refute every update function of the first `r` power sums. -/
theorem closure_refused_at_collision [NoZeroDivisors R] [Nontrivial R] (d r N : ℕ)
    (a : ℕ → List R → R) (x x' : List R) (Hd : 2 ≤ d) (Hr : 1 ≤ r) (Hx : x.length = N)
    (Hx' : x'.length = N) (Heq : ∀ k, k < d * r → psum k x = psum k x')
    (Hne : psum (d * r) x ≠ psum (d * r) x') (Hlead : a d (qr r x) ≠ 0)
    (G : Unit → List R → List R) :
    ¬ ∀ u y, y.length = N → qr r (Fgen d r a y) = G u (qr r y) := by
  have hrm : r < d * r := by nlinarith
  have hq : qr r x = qr r x' := qr_congr r x x' fun k _ hk => Heq k (by omega)
  refine collision_refutes_update (F := fun _ y => Fgen d r a y) (q := qr r)
    (Adm := fun y => y.length = N) () x x' Hx Hx' hq (fun E => ?_) G
  have E := psum_of_qr_eq r Hr _ _ E
  have hc : coefs d r a x' = coefs d r a x := by rw [coefs, coefs, hq]
  rw [psum_Fgen, psum_Fgen, hc] at E
  have h := mdot_diff (plpow (coefs d r a x) r) 0 (d * r) x x'
    (fun k hk => by simpa using Heq k hk) (plpow_length _ d r (coefs_length d r a x)).le
  rw [E, sub_self, plpow_top _ d r (coefs_length d r a x), coefs_top, Nat.zero_add] at h
  exact mul_ne_zero (pow_ne_zero r Hlead) (sub_ne_zero.2 Hne) h.symm

/-- BladeProuhet.v `pte_x`: a Prouhet array, padded with a common tail to any extent. -/
def pte_x (m N : ℕ) : List R := (pte m).1 ++ List.replicate (N - 2 ^ (m - 1)) 0

/-- BladeProuhet.v `pte_x'`. -/
def pte_x' (m N : ℕ) : List R := (pte m).2 ++ List.replicate (N - 2 ^ (m - 1)) 0

/-- The padded pair: extents, agreement below `m`, disagreement at `m`. -/
theorem pte_x_spec [NoZeroDivisors R] [Nontrivial R] [CharZero R] (m N : ℕ) (Hm : 1 ≤ m)
    (HN : 2 ^ (m - 1) ≤ N) :
    (pte_x m N : List R).length = N ∧ (pte_x' m N : List R).length = N ∧
      (∀ k, k < m → psum k (pte_x m N : List R) = psum k (pte_x' m N)) ∧
      psum m (pte_x m N : List R) ≠ psum m (pte_x' m N) := by
  obtain ⟨m', rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  obtain ⟨L1, L2⟩ := pte_length (R := R) m'
  obtain ⟨Hlow, Htop⟩ := pte_spec (R := R) (m' + 1)
  rw [Nat.add_sub_cancel] at HN
  have hD : ∀ k, Dp k (pte_x (m' + 1) N : List R) (pte_x' (m' + 1) N) =
      Dp k (pte (m' + 1)).1 (pte (m' + 1)).2 := by
    intro k
    rw [pte_x, pte_x', D_app, D_refl, add_zero]
  refine ⟨?_, ?_, fun k hk => D_zero_eq _ _ _ ((hD k).trans (Hlow k hk)), fun E => Htop ?_⟩
  · rw [pte_x, List.length_append, List.length_replicate, L1, Nat.add_sub_cancel]
    omega
  · rw [pte_x', List.length_append, List.length_replicate, L2, Nat.add_sub_cancel]
    omega
  · rw [← hD, Dp, E, sub_self]

/-- BladeProuhet.v `closure_refused_prouhet`: P8's refusal against every update function, every
`d ≥ 2`, `r ≥ 1`, for the general fragment, wherever the leading coefficient does not vanish at
the Prouhet point. -/
theorem closure_refused_prouhet [NoZeroDivisors R] [Nontrivial R] [CharZero R] (d r N : ℕ)
    (a : ℕ → List R → R) (Hd : 2 ≤ d) (Hr : 1 ≤ r) (HN : 2 ^ (d * r - 1) ≤ N)
    (Hlead : a d (qr r (pte_x (d * r) N)) ≠ 0) (G : Unit → List R → List R) :
    ¬ ∀ u y, y.length = N → qr r (Fgen d r a y) = G u (qr r y) := by
  obtain ⟨h1, h2, h3, h4⟩ := pte_x_spec (R := R) (d * r) N (by nlinarith) HN
  exact closure_refused_at_collision d r N a _ _ Hd Hr h1 h2 h3 h4 Hlead G

/-- BladeProuhet.v `closure_refused_nowhere_zero_lead`. -/
theorem closure_refused_nowhere_zero_lead [NoZeroDivisors R] [Nontrivial R] [CharZero R]
    (d r N : ℕ) (a : ℕ → List R → R) (Hd : 2 ≤ d) (Hr : 1 ≤ r) (HN : 2 ^ (d * r - 1) ≤ N)
    (Hlead : ∀ z, a d z ≠ 0) (G : Unit → List R → List R) :
    ¬ ∀ u y, y.length = N → qr r (Fgen d r a y) = G u (qr r y) :=
  closure_refused_prouhet d r N a Hd Hr HN (Hlead _) G

/-- BladeProuhet.v `pure`: the pure power `x ↦ x^d`, as coefficients. -/
def pure (d : ℕ) : ℕ → List R → R := fun j _ => if j = d then 1 else 0

/-- BladeProuhet.v `peval_monomial`. -/
theorem peval_monomial (d : ℕ) : ∀ (k : ℕ) (t : R),
    peval ((List.range' k (d + 1)).map fun j => if j = k + d then 1 else 0) t = t ^ d := by
  induction d with
  | zero => intro k t; simp [peval]
  | succ d ih =>
    intro k t
    have h := ih (k + 1) t
    rw [show k + 1 + d = k + (d + 1) by omega] at h
    rw [List.range'_succ, List.map_cons, peval, h, ite_eq_right (by omega), zero_add, pow_succ']

/-- BladeProuhet.v `Fgen_pure`. -/
theorem Fgen_pure (d r : ℕ) (x : List R) : Fgen d r (pure d) x = x.map fun t => t ^ d := by
  refine List.map_congr_left fun t _ => ?_
  have h := peval_monomial d 0 t
  rw [Nat.zero_add] at h
  exact h

/-- BladeProuhet.v `power_never_closes`: P8's refusal for `x ↦ x^d` against every update function
of the first `r` power sums, every extent from `2^(dr-1)` on. -/
theorem power_never_closes [NoZeroDivisors R] [Nontrivial R] [CharZero R] (d r N : ℕ)
    (Hd : 2 ≤ d) (Hr : 1 ≤ r) (HN : 2 ^ (d * r - 1) ≤ N) (G : Unit → List R → List R) :
    ¬ ∀ u y, y.length = N → qr r (y.map fun t => t ^ d) = G u (qr r y) := by
  have h := closure_refused_nowhere_zero_lead (R := R) d r N (pure d) Hd Hr HN
    (fun z => by simp [pure]) G
  simpa only [Fgen_pure] using h

/-- BladeProuhet.v `power_refused_at_collision`: the same from any collision pair. -/
theorem power_refused_at_collision [NoZeroDivisors R] [Nontrivial R] (d r N : ℕ)
    (x x' : List R) (Hd : 2 ≤ d) (Hr : 1 ≤ r) (Hx : x.length = N) (Hx' : x'.length = N)
    (Heq : ∀ k, k < d * r → psum k x = psum k x') (Hne : psum (d * r) x ≠ psum (d * r) x')
    (G : Unit → List R → List R) :
    ¬ ∀ u y, y.length = N → qr r (y.map fun t => t ^ d) = G u (qr r y) := by
  have h := closure_refused_at_collision d r N (pure d) x x' Hd Hr Hx Hx' Heq Hne
    (by simp [pure]) G
  simpa only [Fgen_pure] using h

/-! ## Part D. The threshold `N = d r` where the ring has the roots of unity -/

/-- BladeProuhet.v `closure_refused_orthogonal_array`: an array whose first `dr - 1` power sums
vanish and whose `(dr)`-th does not, scaled by any `s` with `s^(dr) ≠ 1`, collides with itself. -/
theorem closure_refused_orthogonal_array [NoZeroDivisors R] [Nontrivial R] (d r : ℕ)
    (a : ℕ → List R → R) (Zs : List R) (s : R) (Hd : 2 ≤ d) (Hr : 1 ≤ r)
    (Horth : ∀ k, 0 < k ∧ k < d * r → psum k Zs = 0) (Htop : psum (d * r) Zs ≠ 0)
    (Hs : s ^ (d * r) ≠ 1) (Hlead : a d (qr r Zs) ≠ 0) (G : Unit → List R → List R) :
    ¬ ∀ u y, y.length = Zs.length → qr r (Fgen d r a y) = G u (qr r y) := by
  refine closure_refused_at_collision d r Zs.length a Zs (Zs.map fun x => s * x) Hd Hr rfl
    (List.length_map ..) (fun k hk => ?_) (fun E => ?_) Hlead G
  · rcases Nat.eq_zero_or_pos k with rfl | h0
    · rw [psum_0, psum_0, List.length_map]
    · rw [psum_scale, Horth k ⟨h0, hk⟩, mul_zero]
  · rw [psum_scale] at E
    exact Hs (mul_right_cancel₀ Htop (E.symm.trans (one_mul _).symm))

end Prouhet

/-! ## Part E. Closed instances over `ℤ` -/

/-- BladeProuhet.v `power_never_closes_Z`: P8 over the integers, against every update
function. -/
theorem power_never_closes_Z (d r N : ℕ) (Hd : 2 ≤ d) (Hr : 1 ≤ r) (HN : 2 ^ (d * r - 1) ≤ N)
    (G : Unit → List ℤ → List ℤ) :
    ¬ ∀ u y, y.length = N → qr r (y.map fun t => t ^ d) = G u (qr r y) :=
  power_never_closes d r N Hd Hr HN G

/-- BladeProuhet.v `prouhet_pair_3`: sums 6 and 6, squares 12 and 12, cubes 24 and 30. -/
theorem prouhet_pair_3 : (pte 3 : List ℤ × List ℤ) = ([0, 2, 2, 2], [1, 1, 1, 3]) := by decide

/-- BladeProuhet.v `square_vs_sum_at_threshold`: the threshold `N = d r` attained over `ℤ` at
`d = 2`, `r = 1`: the square roots of unity `(1, -1)` against their double. -/
theorem square_vs_sum_at_threshold (G : Unit → List ℤ → List ℤ) :
    ¬ ∀ u y, y.length = 2 → qr 1 (Fgen 2 1 (pure 2) y) = G u (qr 1 y) := by
  refine closure_refused_orthogonal_array 2 1 (pure 2) [1, -1] 2 le_rfl le_rfl (fun k hk => ?_)
    (by decide) (by decide) (by decide) G
  obtain rfl : k = 1 := by omega
  decide

end Blade.Prouhet
