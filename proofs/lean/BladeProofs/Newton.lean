module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import BladeProofs.Binomial
public import BladeProofs.Summary
public import BladeProofs.MomentClosure
public import BladeProofs.RankBound
public import BladeProofs.RankDomain

@[expose] public section

/-!
# BladeNewton.v: Newton's identities and what they buy

`E(Y) = prod_i (1 - x_i Y)` as a coefficient list, with coefficients `c_j`. Newton's identities
`sum_(j<k) c_j p_(k-j) + k c_k = 0` hold for every `k` over any commutative ring. So the top `m`
coefficients determine `p_1 .. p_(m-1)`, and `p_m` moves with `c_m` at rate `-m`: when `E(xs)` with
its `m`-th coefficient moved by `t ≠ 0` is again some `E(ys)`, the two arrays agree on
`p_0 .. p_(m-1)` and differ on `p_m`.

Encoding. The abstract ring is `[CommRing R]`; `R_integral` is `[NoZeroDivisors R]` and `R_char0` is
`[CharZero R]`. `ksumf f n` is `∑ i ∈ Finset.range n, f i`. `kquot` is `quot` of
`BladeProofs.RankBound`,
which has the same recursion and is stated there over any commutative ring. `cf_eq_esymm` ties the
coefficients to Mathlib's elementary symmetric functions `Multiset.esymm`. Mathlib's own Newton
identities (`MvPolynomial.sum_antidiagonal_card_esymm_psum_eq_zero`) are about polynomials in a
`Fintype` of variables; the ones here are about lists and are proved from the Rocq recursion.
-/

namespace Blade.Newton

open Blade.MomentClosure Blade.RankBound

section Newton

variable {R : Type} [CommRing R]

/-! ## Part A. The polynomial `prod_i (1 - x_i Y)` as a coefficient list -/

/-- BladeNewton.v `elist`. -/
def elist : List R → List R
  | [] => [1]
  | x :: xs' => padd (elist xs') (0 :: pscale (-x) (elist xs'))

/-- BladeNewton.v `cf`. -/
def cf (xs : List R) (j : ℕ) : R := (elist xs).getD j 0

/-- BladeNewton.v `sh`. -/
def sh (c : ℕ → R) : ℕ → R
  | 0 => 0
  | j' + 1 => c j'

/-- BladeNewton.v `cf_cons`. -/
theorem cf_cons (x : R) (xs : List R) (j : ℕ) : cf (x :: xs) j = cf xs j - x * sh (cf xs) j := by
  rw [cf, elist, nth_padd]
  cases j with
  | zero => simp [cf, sh]
  | succ j => rw [List.getD_cons_succ, nth_pscale, sh, cf, cf]; ring

/-- BladeNewton.v `cf_zero`. -/
theorem cf_zero (xs : List R) : cf xs 0 = 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [cf_cons, ih, sh, mul_zero, sub_zero]

/-- Not in the Rocq file: the coefficients are the signed elementary symmetric functions. -/
theorem cf_eq_esymm (xs : List R) : ∀ j : ℕ,
    cf xs j = (-1) ^ j * (xs : Multiset R).esymm j := by
  induction xs with
  | nil =>
    intro j
    cases j with
    | zero => simp [cf, elist, Multiset.esymm]
    | succ j =>
      rw [Multiset.coe_nil, Multiset.esymm, Multiset.powersetCard_eq_empty (j + 1) (by simp)]
      simp [cf, elist]
  | cons x xs ih =>
    intro j
    rw [cf_cons]
    cases j with
    | zero => simp [sh, ih, Multiset.esymm]
    | succ j =>
      have h : ((x :: xs : List R) : Multiset R).esymm (j + 1) =
          (xs : Multiset R).esymm (j + 1) + x * (xs : Multiset R).esymm j := by
        rw [← Multiset.cons_coe, Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add,
          Multiset.sum_add, Multiset.map_map, Multiset.esymm, Multiset.esymm,
          ← Multiset.sum_map_mul_left]
        simp
      rw [h, sh, ih, ih]
      ring

/-- BladeNewton.v `elist_length`. -/
theorem elist_length (xs : List R) : (elist xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [elist, padd_length, pscale, ih]

/-- BladeNewton.v `peval_elist_cons`. -/
theorem peval_elist_cons (x : R) (xs : List R) (Y : R) :
    peval (elist (x :: xs)) Y = peval (elist xs) Y * (1 - x * Y) := by
  rw [elist, peval_padd, peval, peval_pscale]
  ring

/-- BladeNewton.v `peval_elist_zero`. -/
theorem peval_elist_zero (xs : List R) : peval (elist xs) 0 = 1 := by
  induction xs with
  | nil => simp [elist, peval]
  | cons x xs ih => rw [peval_elist_cons, ih]; ring

/-- BladeNewton.v `peval_elist_root`. -/
theorem peval_elist_root (xs : List R) (x rho : R) (hin : x ∈ xs) (hx : x * rho = 1) :
    peval (elist xs) rho = 0 := by
  induction xs with
  | nil => simp at hin
  | cons y xs ih =>
    rw [peval_elist_cons]
    rcases List.mem_cons.mp hin with rfl | h
    · rw [hx, sub_self, mul_zero]
    · rw [ih h, zero_mul]

/-! ## Part B. Newton's identities -/

/-- BladeNewton.v `newton`. -/
def newton (c p : ℕ → R) (k : ℕ) : R := ∑ j ∈ Finset.range k, c j * p (k - j) + (k : R) * c k

/-- BladeNewton.v `shift_sum`. -/
theorem shift_sum (c g : ℕ → R) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), sh c j * g (k + 1 - j) =
      ∑ i ∈ Finset.range k, c i * g (k - i) := by
  rw [Finset.sum_range_succ', sh, zero_mul, add_zero]
  exact Finset.sum_congr rfl fun i _ => by rw [sh, Nat.add_sub_add_right]

/-- BladeNewton.v `newton_cons`: adding a root `x` sends `N(k + 1)` to `N(k + 1) - x N(k)`. -/
theorem newton_cons (x : R) (c p : ℕ → R) (k : ℕ) :
    newton (fun j => c j - x * sh c j) (fun i => x ^ i + p i) (k + 1) =
      newton c p (k + 1) - x * newton c p k := by
  have e : ∀ j ∈ Finset.range (k + 1),
      (c j - x * sh c j) * (x ^ (k + 1 - j) + p (k + 1 - j)) =
        c j * p (k + 1 - j) + c j * x ^ (k + 1 - j) - x * (sh c j * p (k + 1 - j)) -
          x * (sh c j * x ^ (k + 1 - j)) := fun j _ => by ring
  have e2 : ∑ j ∈ Finset.range (k + 1), c j * x ^ (k + 1 - j) =
      x * ∑ i ∈ Finset.range k, c i * x ^ (k - i) + c k * x := by
    rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, pow_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [show k + 1 - j = k - j + 1 by omega, pow_succ]
    ring
  simp only [newton]
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, shift_sum c p k,
    shift_sum c (fun i => x ^ i) k, e2, sh]
  push_cast
  ring

/-- BladeNewton.v `newton_ext`. -/
theorem newton_ext (c c' p p' : ℕ → R) (k : ℕ) (hc : ∀ j, j ≤ k → c j = c' j)
    (hp : ∀ i, 1 ≤ i → i ≤ k → p i = p' i) : newton c p k = newton c' p' k := by
  rw [newton, newton, hc k le_rfl]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [hc j hj.le, hp (k - j) (by omega) (by omega)]

/-- BladeNewton.v `newton_identities`. -/
theorem newton_identities (xs : List R) : ∀ k : ℕ, newton (cf xs) (fun i => psum i xs) k = 0 := by
  induction xs with
  | nil =>
    intro k
    cases k with
    | zero => simp [newton]
    | succ k => simp [newton, psum, cf, elist]
  | cons x xs ih =>
    intro k
    cases k with
    | zero => simp [newton]
    | succ k =>
      rw [newton_ext _ (fun j => cf xs j - x * sh (cf xs) j) _ (fun i => x ^ i + psum i xs) _
        (fun j _ => cf_cons x xs j) fun i _ _ => psum_cons i x xs, newton_cons, ih, ih,
        mul_zero, sub_zero]

/-- BladeNewton.v `newton_difference`: the top `m` coefficients determine `p_1 .. p_(m-1)`, and
`p_m`
moves with `c_m` at rate `-m`. -/
theorem newton_difference (xs ys : List R) (m : ℕ) (hc : ∀ j, j < m → cf xs j = cf ys j) (k : ℕ)
    (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    psum k xs - psum k ys = -((k : R) * (cf xs k - cf ys k)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have nx := newton_identities xs (k + 1)
    have ny := newton_identities ys (k + 1)
    rw [newton, Finset.sum_range_succ', cf_zero, Nat.sub_zero, one_mul] at nx ny
    have e : ∑ i ∈ Finset.range k, cf xs (i + 1) * psum (k + 1 - (i + 1)) xs =
        ∑ i ∈ Finset.range k, cf ys (i + 1) * psum (k + 1 - (i + 1)) ys := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [hc (i + 1) (by omega), Nat.add_sub_add_right]
      have h := ih (k - i) (by omega) (by omega) (by omega)
      rw [hc (k - i) (by omega), sub_self, mul_zero, neg_zero, sub_eq_zero] at h
      rw [h]
    rw [e] at nx
    linear_combination nx - ny

/-! ## Part C. Coefficients from values -/

/-- BladeNewton.v `coefficients_from_values`: two coefficient lists that agree as functions at
enough
distinct points agree coefficient by coefficient. -/
theorem coefficients_from_values [NoZeroDivisors R] (l1 l2 rs : List R) (hnd : rs.Nodup)
    (h1 : l1.length ≤ rs.length) (h2 : l2.length ≤ rs.length)
    (hv : ∀ a, a ∈ rs → peval l1 a = peval l2 a) (j : ℕ) : l1.getD j 0 = l2.getD j 0 := by
  have hF := many_roots rs hnd (padd l1 (pscale (-1) l2))
    (by rw [padd_length, pscale, List.length_map]; exact max_le h1 h2)
    fun a ha => by rw [peval_padd, peval_pscale, hv a ha]; ring
  have hj : (padd l1 (pscale (-1) l2)).getD j 0 = 0 := by
    rcases Nat.lt_or_ge j (padd l1 (pscale (-1) l2)).length with h | h
    · rw [List.getD_eq_getElem _ _ h]
      exact hF _ (List.getElem_mem h)
    · exact List.getD_eq_default _ _ h
  rw [nth_padd, nth_pscale] at hj
  linear_combination hj

/-! ## Part D. One coefficient moved by `t` -/

/-- BladeNewton.v `bump`. -/
def bump (m : ℕ) (t : R) (l : List R) : List R := padd l (List.replicate m 0 ++ [t])

/-- BladeNewton.v `peval_spike`. -/
theorem peval_spike (m : ℕ) (t Y : R) : peval (List.replicate m 0 ++ [t]) Y = t * Y ^ m := by
  induction m with
  | zero => simp [peval]
  | succ m ih => rw [List.replicate_succ, List.cons_append, peval, ih]; ring

/-- BladeNewton.v `nth_spike`. -/
theorem nth_spike (m : ℕ) (t : R) : ∀ j : ℕ,
    (List.replicate m 0 ++ [t]).getD j 0 = if j = m then t else 0 := by
  induction m with
  | zero => intro j; cases j <;> simp
  | succ m ih =>
    intro j
    cases j with
    | zero => simp [List.replicate_succ]
    | succ j => rw [List.replicate_succ, List.cons_append, List.getD_cons_succ, ih]; simp

/-- BladeNewton.v `peval_bump`. -/
theorem peval_bump (m : ℕ) (t : R) (l : List R) (Y : R) :
    peval (bump m t l) Y = peval l Y + t * Y ^ m := by
  rw [bump, peval_padd, peval_spike]

/-- BladeNewton.v `nth_bump`. -/
theorem nth_bump (m : ℕ) (t : R) (l : List R) (j : ℕ) :
    (bump m t l).getD j 0 = l.getD j 0 + if j = m then t else 0 := by
  rw [bump, nth_padd, nth_spike]

/-- BladeNewton.v `bump_length`. -/
theorem bump_length (m : ℕ) (t : R) (l : List R) (hm : m < l.length) :
    (bump m t l).length = l.length := by
  rw [bump, padd_length, List.length_append, List.length_replicate, List.length_singleton]
  omega

/-- BladeNewton.v `ideal_pair_from_bump`: an ideal pair of a common extent. -/
theorem ideal_pair_from_bump [NoZeroDivisors R] [CharZero R]
    (xs ys : List R) (m : ℕ) (t : R) (hm : 1 ≤ m) (hlen : xs.length = ys.length) (ht : t ≠ 0)
    (hco : ∀ j, (elist ys).getD j 0 = (bump m t (elist xs)).getD j 0) :
    (∀ k, k < m → psum k xs = psum k ys) ∧ psum m xs ≠ psum m ys := by
  have hcf : ∀ j, cf ys j = cf xs j + if j = m then t else 0 := fun j => by
    rw [cf, hco, nth_bump, cf]
  have hlow : ∀ j, j < m → cf xs j = cf ys j := fun j hj => by
    rw [hcf, ite_eq_right hj.ne, add_zero]
  constructor
  · intro k hk
    cases k with
    | zero => rw [psum_0, psum_0, hlen]
    | succ k =>
      have hd := newton_difference xs ys m hlow (k + 1) (by omega) (by omega)
      rwa [hlow (k + 1) hk, sub_self, mul_zero, neg_zero, sub_eq_zero] at hd
  · intro e
    have hd := newton_difference xs ys m hlow m hm le_rfl
    rw [hcf m, ite_eq_left rfl, e, sub_self] at hd
    have hz : (m : R) * t = 0 := by linear_combination -hd
    exact (mul_eq_zero.mp hz).elim (Nat.cast_ne_zero.mpr (by omega)) ht

end Newton

end Blade.Newton
