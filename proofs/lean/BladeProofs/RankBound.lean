module

public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.FiniteType
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import BladeProofs.Binomial
public import BladeProofs.Summary
public import BladeProofs.MomentClosure

@[expose] public section

/-!
# BladeRankBound.v: exact recurrence reduction, the lower bounds at every size

If `s` observations factor, as identities over the dual numbers, through `m < s` polynomial summary
coordinates, their formal differentials are linearly dependent at every point, by rows and by
columns. So the first `r` power sums need `r` polynomial coordinates, the sums observed over a run
of
squarings need `min N Hor`, and the least observable algebra of `F (x, y) = (x y, y)` is not
finitely
generated.

Encoding.
- `zsumf f n` is `∑ i ∈ Finset.range n, f i` (`Finset.sum_range_succ` is its recursion). The lemmas
  on sums that Mathlib has are cited in the ledger.
- `zD`, `zqenvD`, `zpevD` and `pevDZ` are `D`, `qenvD` and `pevD` at `ℤ`; `zpeval` is `peval`;
  `zpow`
  is the power with a natural exponent.
- The linear algebra (`zsumf_skip`, `zfind_nonzero`, `elimination_identity`,
  `homogeneous_has_solution`) is stated over any nontrivial commutative ring, so that it also serves
  `BladeRankDomain.v`. The proof of `homogeneous_has_solution` is Mathlib's strong rank condition,
  not elimination. `quot` and `many_roots` are stated over any commutative ring (without zero
  divisors), so that they also serve `BladeNewton.v`.
- `Forall (fun c => c = 0) l` is `∀ c ∈ l, c = 0`; `fold_right Nat.max O l` is `l.foldr max 0`.
-/

namespace Blade.RankBound

open Blade.Summary Blade.MomentClosure

/-! ## Part A. Finite sums, and one fact of linear algebra -/

/-- BladeRankBound.v `skip`: the `k`-th index different from `p`. -/
def skip (p k : ℕ) : ℕ := if k < p then k else k + 1

/-- BladeRankBound.v `unskip`. -/
def unskip (p l : ℕ) : ℕ := if l < p then l else l.pred

/-- BladeRankBound.v `skip_neq`. -/
theorem skip_neq (p k : ℕ) : skip p k ≠ p := by
  unfold skip
  split <;> omega

/-- BladeRankBound.v `unskip_skip`. -/
theorem unskip_skip (p k : ℕ) : unskip p (skip p k) = k := by
  unfold skip unskip
  split
  · rfl
  · rw [ite_eq_right (by omega), Nat.pred_succ]

/-- BladeRankBound.v `skip_lt`. -/
theorem skip_lt (p k n : ℕ) (h : k < n) : skip p k < n + 1 := by
  unfold skip
  split <;> omega

/-- BladeRankBound.v `zsumf_skip`: one index peeled out of the middle. -/
theorem zsumf_skip {M : Type} [AddCommMonoid M] (f : ℕ → M) (n p : ℕ) (hp : p ≤ n) :
    ∑ i ∈ Finset.range (n + 1), f i = f p + ∑ k ∈ Finset.range n, f (skip p k) := by
  rw [Finset.sum_range, Fin.sum_univ_succAbove _ (⟨p, by omega⟩ : Fin (n + 1)), Finset.sum_range]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp only [Fin.succAbove, skip, Fin.lt_def, Fin.val_castSucc]
  split <;> rfl

/-- BladeRankBound.v `zfind_nonzero`. -/
theorem zfind_nonzero {M : Type} [Zero M] (f : ℕ → M) (n : ℕ) :
    (∀ l, l < n → f l = 0) ∨ ∃ l, l < n ∧ f l ≠ 0 := by
  by_cases h : ∀ l, l < n → f l = 0
  · exact Or.inl h
  · right
    simpa using h

/-- BladeRankBound.v `elimination_identity`: with pivot `b m p`, the combined solution satisfies row
`j` exactly when `u'` satisfies the reduced row. -/
theorem elimination_identity {K : Type} [CommRing K] (b : ℕ → ℕ → K) (m p s : ℕ) (u' : ℕ → K)
    (j : ℕ) (hp : p ≤ s) :
    let u := fun l => if l = p then -∑ k ∈ Finset.range s, b m (skip p k) * u' k
      else b m p * u' (unskip p l)
    ∑ l ∈ Finset.range (s + 1), b j l * u l =
      ∑ k ∈ Finset.range s, (b m p * b j (skip p k) - b j p * b m (skip p k)) * u' k := by
  intro u
  rw [zsumf_skip _ s p hp]
  simp only [u, ite_true, skip_neq, ite_false, unskip_skip]
  rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- BladeRankBound.v `homogeneous_has_solution`: a homogeneous system with more unknowns than
equations has a nonzero solution. -/
theorem homogeneous_has_solution {K : Type} [CommRing K] [Nontrivial K] (m s : ℕ)
    (b : ℕ → ℕ → K) (hms : m < s) :
    ∃ u : ℕ → K, (∃ l, l < s ∧ u l ≠ 0) ∧
      ∀ j, j < m → ∑ l ∈ Finset.range s, b j l * u l = 0 := by
  let M : Matrix (Fin m) (Fin s) K := fun j l => b j l
  have hni : ¬ Function.Injective M.mulVecLin := fun h =>
    absurd (le_of_fin_injective K M.mulVecLin h) (by omega)
  rw [← LinearMap.ker_eq_bot, ← ne_eq, Submodule.ne_bot_iff] at hni
  obtain ⟨v, hv, hv0⟩ := hni
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hv0
  refine ⟨fun i => if h : i < s then v ⟨i, h⟩ else 0, ⟨l, l.2, by simpa using hl⟩,
    fun j hj => ?_⟩
  have h := congrFun hv ⟨j, hj⟩
  rw [Finset.sum_range]
  simpa [Matrix.mulVec, dotProduct, M] using h

/-! ## Part B. The rank bound at every size -/

/-- BladeRankBound.v `factors_through`: `s` observations `O i` are carried by `m` coordinates `q j`
with reconstructions `Rr i`. -/
def factors_through (m s : ℕ) (q O Rr : ℕ → pexp ℤ) : Prop :=
  ∀ i, i < s → ∀ rho, pevD (O i) rho = pevD (Rr i) (qenvD m q rho)

/-- BladeRankBound.v `rcoef`. -/
def rcoef (m : ℕ) (q Rr : ℕ → pexp ℤ) (x : ℕ → ℤ) (i j : ℕ) : ℤ :=
  (pevD (Rr i) (lift (qval m q x) (unitR j))).snd

/-- BladeRankBound.v `zD_factor`. -/
theorem zD_factor (m s : ℕ) (q O Rr : ℕ → pexp ℤ) (h : factors_through m s q O Rr) (i : ℕ)
    (hi : i < s) (x v : ℕ → ℤ) :
    D (O i) x v = ∑ j ∈ Finset.range m, D (q j) x v * rcoef m q Rr x i j := by
  rw [D_factor m q (O i) (Rr i) (h i hi) x v, sum_map_range']
  rfl

/-- BladeRankBound.v `poly_rank_bound_rows`: one nonzero integer combination of the differentials
vanishes along every direction. -/
theorem poly_rank_bound_rows (m s : ℕ) (q O Rr : ℕ → pexp ℤ) (hms : m < s)
    (h : factors_through m s q O Rr) (x : ℕ → ℤ) :
    ∃ lam : ℕ → ℤ, (∃ i, i < s ∧ lam i ≠ 0) ∧
      ∀ v, ∑ i ∈ Finset.range s, lam i * D (O i) x v = 0 := by
  obtain ⟨lam, hnz, hsol⟩ := homogeneous_has_solution m s (fun j i => rcoef m q Rr x i j) hms
  refine ⟨lam, hnz, fun v => ?_⟩
  have e : ∀ i ∈ Finset.range s, lam i * D (O i) x v =
      ∑ j ∈ Finset.range m, D (q j) x v * (rcoef m q Rr x i j * lam i) := fun i hi => by
    rw [zD_factor m s q O Rr h i (Finset.mem_range.mp hi), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [← Finset.mul_sum, hsol j (Finset.mem_range.mp hj), mul_zero]

/-- BladeRankBound.v `poly_rank_bound_cols`: along any `s` directions, one nonzero combination of
the directions is invisible to every observation. -/
theorem poly_rank_bound_cols (m s : ℕ) (q O Rr : ℕ → pexp ℤ) (hms : m < s)
    (h : factors_through m s q O Rr) (x : ℕ → ℤ) (V : ℕ → ℕ → ℤ) :
    ∃ u : ℕ → ℤ, (∃ l, l < s ∧ u l ≠ 0) ∧
      ∀ i, i < s → ∑ l ∈ Finset.range s, D (O i) x (V l) * u l = 0 := by
  obtain ⟨u, hnz, hsol⟩ := homogeneous_has_solution m s (fun j l => D (q j) x (V l)) hms
  refine ⟨u, hnz, fun i hi => ?_⟩
  have e : ∀ l ∈ Finset.range s, D (O i) x (V l) * u l =
      ∑ j ∈ Finset.range m, rcoef m q Rr x i j * (D (q j) x (V l) * u l) := fun l _ => by
    rw [zD_factor m s q O Rr h i hi, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [← Finset.mul_sum, hsol j (Finset.mem_range.mp hj), mul_zero]

/-- BladeRankBound.v `poly_rank_certificate`: a point and `s` directions along which the integer
matrix of differentials has trivial kernel refute every `m < s`. -/
theorem poly_rank_certificate (m s : ℕ) (O : ℕ → pexp ℤ) (x : ℕ → ℤ) (V : ℕ → ℕ → ℤ)
    (hinj : ∀ u : ℕ → ℤ,
      (∀ i, i < s → ∑ l ∈ Finset.range s, D (O i) x (V l) * u l = 0) → ∀ l, l < s → u l = 0)
    (hms : m < s) (q Rr : ℕ → pexp ℤ) : ¬ factors_through m s q O Rr := by
  intro h
  obtain ⟨u, ⟨l, hl, hnz⟩, hsol⟩ := poly_rank_bound_cols m s q O Rr hms h x V
  exact hnz (hinj u hsol l hl)

/-! ## Part C. A polynomial with more roots than coefficients is zero -/

/-- BladeRankBound.v `quot`: the quotient by `X - al` in Horner form. -/
def quot {R : Type} [CommRing R] (al : R) : List R → List R
  | [] => []
  | _ :: l' => match l' with
    | [] => []
    | _ :: _ => peval l' al :: quot al l'

/-- BladeRankBound.v `quot_length`. -/
theorem quot_length {R : Type} [CommRing R] (al : R) (l : List R) :
    (quot al l).length = l.length - 1 := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    cases l with
    | nil => rfl
    | cons c' l' => rw [quot, List.length_cons, ih]; simp

/-- BladeRankBound.v `quot_identity`. -/
theorem quot_identity {R : Type} [CommRing R] (al : R) (l : List R) (x : R) :
    peval l x - peval l al = (x - al) * peval (quot al l) x := by
  induction l with
  | nil => simp [quot, peval]
  | cons c l ih =>
    cases l with
    | nil => simp [quot, peval]
    | cons c' l' =>
      show c + x * peval (c' :: l') x - (c + al * peval (c' :: l') al) =
        (x - al) * (peval (c' :: l') al + x * peval (quot al (c' :: l')) x)
      linear_combination x * ih

/-- BladeRankBound.v `quot_zero`. -/
theorem quot_zero {R : Type} [CommRing R] (al : R) (l : List R) (hq : ∀ c ∈ quot al l, c = 0)
    (he : peval l al = 0) : ∀ c ∈ l, c = 0 := by
  induction l with
  | nil => simp
  | cons c l ih =>
    cases l with
    | nil => simpa [peval] using he
    | cons c' l' =>
      rw [quot] at hq
      have h0 : peval (c' :: l') al = 0 := hq _ List.mem_cons_self
      rw [peval, h0, mul_zero, add_zero] at he
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact he
      · exact ih (fun e he' => hq e (List.mem_cons_of_mem _ he')) h0 d hd

/-- BladeRankBound.v `many_roots`: a polynomial with at least as many distinct roots as coefficients
is zero. -/
theorem many_roots {R : Type} [CommRing R] [NoZeroDivisors R] (rs : List R) (hnd : rs.Nodup) :
    ∀ l : List R, l.length ≤ rs.length → (∀ a, a ∈ rs → peval l a = 0) → ∀ c ∈ l, c = 0 := by
  induction rs with
  | nil => intro l hlen _; simp [List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)]
  | cons al rs ih =>
    intro l hlen hroots
    obtain ⟨hnin, hnd'⟩ := List.nodup_cons.mp hnd
    refine quot_zero al l (ih hnd' _ ?_ fun a ha => ?_) (hroots al List.mem_cons_self)
    · rw [quot_length]
      rw [List.length_cons] at hlen
      omega
    · have e := quot_identity al l a
      rw [hroots a (List.mem_cons_of_mem _ ha), hroots al List.mem_cons_self, sub_zero,
        eq_comm, mul_eq_zero, sub_eq_zero] at e
      exact e.resolve_left fun h => hnin (h ▸ ha)

/-- BladeRankBound.v `zsumf_peval`. -/
theorem zsumf_peval {R : Type} [CommRing R] (c : ℕ → R) (a : R) (s : ℕ) : ∀ k : ℕ,
    ∑ i ∈ Finset.range s, c (k + i) * a ^ i = peval ((List.range' k s).map c) a := by
  induction s with
  | zero => intro k; rfl
  | succ s ih =>
    intro k
    rw [Finset.sum_range_succ', List.range'_succ, List.map_cons, peval, ← ih (k + 1),
      Finset.mul_sum, add_comm]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [show k + (i + 1) = k + 1 + i by omega]
      ring

/-- BladeRankBound.v `many_roots_fn`: coefficients and nodes as functions. -/
theorem many_roots_fn {R : Type} [CommRing R] [NoZeroDivisors R] (s : ℕ) (c a : ℕ → R)
    (hinj : ∀ t t', t < s → t' < s → a t = a t' → t = t')
    (hroots : ∀ t, t < s → ∑ i ∈ Finset.range s, c i * a t ^ i = 0) (i : ℕ) (hi : i < s) :
    c i = 0 := by
  have hF : ∀ z ∈ (List.range' 0 s).map c, z = 0 := by
    refine many_roots ((List.range' 0 s).map a) ?_ _ (by simp) fun al hal => ?_
    · refine List.Nodup.map_on (fun t ht t' ht' => ?_) List.nodup_range'
      rw [List.mem_range'_1] at ht ht'
      exact hinj t t' (by omega) (by omega)
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hal
      rw [List.mem_range'_1] at ht
      rw [← zsumf_peval]
      simpa using hroots t (by omega)
  exact hF _ (List.mem_map_of_mem (List.mem_range'_1.mpr ⟨by omega, by omega⟩))

/-! ## Part D. The two bounds, at every size -/

/-- BladeRankBound.v `pPn`: `p_k` on the first `n` variables. -/
def pPn : ℕ → ℕ → pexp ℤ
  | 0, _ => .PConst 0
  | n' + 1, k => .PAdd (pPn n' k) (ppow (.PVar n') k)

/-- BladeRankBound.v `pevDZ_ppow`. -/
theorem pevDZ_ppow (e : pexp ℤ) (k : ℕ) (rho : ℕ → DualNumber ℤ) :
    pevD (ppow e k) rho = pevD e rho ^ k := by
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih => rw [ppow, pevD, ih, pow_succ']

/-- BladeRankBound.v `pevDZ_ppow_var`. -/
theorem pevDZ_ppow_var (i k : ℕ) (rho : ℕ → DualNumber ℤ) :
    pevD (ppow (.PVar i) k) rho = rho i ^ k := pevDZ_ppow _ k rho

/-- BladeRankBound.v `zD_ppow_var`. -/
theorem zD_ppow_var (i k : ℕ) (x v : ℕ → ℤ) :
    D (ppow (.PVar i) (k + 1)) x v = ((k + 1 : ℕ) : ℤ) * x i ^ k * v i := by
  rw [D, pevDZ_ppow_var, lift, rpow_dual, snd_dmk]

/-- BladeRankBound.v `zD_pPn`. -/
theorem zD_pPn (n k : ℕ) (x v : ℕ → ℤ) :
    D (pPn n (k + 1)) x v = ∑ i ∈ Finset.range n, ((k + 1 : ℕ) : ℤ) * x i ^ k * v i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih, ← zD_ppow_var]; rfl

/-- BladeRankBound.v `zD_pPn_unit`. -/
theorem zD_pPn_unit (n k : ℕ) (x : ℕ → ℤ) (l : ℕ) (c : ℤ) (hl : l < n) :
    D (pPn n (k + 1)) x (fun i => if i = l then c else 0) =
      ((k + 1 : ℕ) : ℤ) * x l ^ k * c := by
  rw [zD_pPn, Finset.sum_eq_single_of_mem l (Finset.mem_range.mpr hl)
    fun i _ hne => by rw [ite_eq_right hne, mul_zero], ite_eq_left rfl]

/-- BladeRankBound.v `moment_summary_needs_r_coordinates`: the first `r` power sums of `N ≥ r`
particles are not carried by fewer than `r` polynomial summary coordinates. -/
theorem moment_summary_needs_r_coordinates (r N m : ℕ) (hrN : r ≤ N) (hmr : m < r)
    (q Rr : ℕ → pexp ℤ) : ¬ factors_through m r q (fun k => pPn N (k + 1)) Rr := by
  intro hf
  obtain ⟨lam, ⟨k0, hk0, hnz⟩, hdep⟩ :=
    poly_rank_bound_rows m r q _ Rr hmr hf fun i => (i : ℤ)
  apply hnz
  have hc := many_roots_fn r (fun k => lam k * ((k + 1 : ℕ) : ℤ)) (fun t => (t : ℤ))
    (fun t t' _ _ e => Int.ofNat.inj e) (fun t ht => ?_) k0 hk0
  · exact (mul_eq_zero.mp hc).resolve_right (by omega)
  · rw [← hdep fun i => if i = t then 1 else 0]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [zD_pPn_unit N k _ t 1 (by omega)]
    ring

/-- BladeRankBound.v `squaring_needs_min_N_H_coordinates`: the sums observed at steps
`0 .. Hor - 1` of squaring `N` particles are not carried by fewer than `min N Hor` polynomial
coordinates. -/
theorem squaring_needs_min_N_H_coordinates (N Hor m : ℕ) (hm : m < min N Hor)
    (q Rr : ℕ → pexp ℤ) : ¬ factors_through m Hor q (fun t => pPn N (2 ^ t)) Rr := by
  intro hf
  refine poly_rank_certificate m (min N Hor) (fun t => pPn N (2 ^ t)) (fun i => 2 ^ i)
    (fun l i => if i = l then 2 ^ l else 0) (fun u hu => ?_) hm q Rr
    fun i hi => hf i (by omega)
  refine many_roots_fn _ u (fun t => 2 ^ 2 ^ t) (fun t t' _ _ e => ?_) fun t ht => ?_
  · have e1 : (2 : ℕ) ^ 2 ^ t = 2 ^ 2 ^ t' := by exact_mod_cast e
    exact Nat.pow_right_injective le_rfl (Nat.pow_right_injective le_rfl e1)
  · have h := hu t ht
    obtain ⟨K, hK⟩ : ∃ K, 2 ^ t = K + 1 := ⟨2 ^ t - 1, by have := Nat.two_pow_pos t; omega⟩
    simp only [hK] at h ⊢
    have e : ∀ l ∈ Finset.range (min N Hor),
        D (pPn N (K + 1)) (fun i => 2 ^ i) (fun i => if i = l then 2 ^ l else 0) * u l =
          ((K + 1 : ℕ) : ℤ) * (u l * ((2 : ℤ) ^ (K + 1)) ^ l) := fun l hl => by
      rw [Finset.mem_range] at hl
      rw [zD_pPn_unit N K _ l _ (by omega)]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, mul_eq_zero] at h
    exact h.resolve_left (by omega)

/-! ## Part E. P10 to the end, and the refusal of `x ↦ x^d` uniformly in the degree -/

/-- BladeRankBound.v `maxvar`. -/
def maxvar : pexp ℤ → ℕ
  | .PVar i => i
  | .PConst _ => 0
  | .PAdd a b => max (maxvar a) (maxvar b)
  | .PMul a b => max (maxvar a) (maxvar b)

/-- BladeRankBound.v `pevDZ_agree`. -/
theorem pevDZ_agree (e : pexp ℤ) (rho rho' : ℕ → DualNumber ℤ)
    (h : ∀ k, k ≤ maxvar e → rho k = rho' k) : pevD e rho = pevD e rho' := by
  induction e with
  | PVar i => exact h i le_rfl
  | PConst c => rfl
  | PAdd e1 e2 ih1 ih2 =>
    rw [pevD, pevD, ih1 fun k hk => h k (le_max_of_le_left hk),
      ih2 fun k hk => h k (le_max_of_le_right hk)]
  | PMul e1 e2 ih1 ih2 =>
    rw [pevD, pevD, ih1 fun k hk => h k (le_max_of_le_left hk),
      ih2 fun k hk => h k (le_max_of_le_right hk)]

/-- BladeRankBound.v `pevDZ_subst`. -/
theorem pevDZ_subst (sigma : ℕ → pexp ℤ) (e : pexp ℤ) (rho : ℕ → DualNumber ℤ) :
    pevD (psubst sigma e) rho = pevD e fun i => pevD (sigma i) rho := by
  induction e with
  | PVar i => rfl
  | PConst c => rfl
  | PAdd e1 e2 ih1 ih2 => simp only [psubst, pevD, ih1, ih2]
  | PMul e1 e2 ih1 ih2 => simp only [psubst, pevD, ih1, ih2]

/-- BladeRankBound.v `maxvar_subst`. -/
theorem maxvar_subst (sigma : ℕ → pexp ℤ) (B : ℕ) (e : pexp ℤ)
    (h : ∀ i, maxvar (sigma i) ≤ B) : maxvar (psubst sigma e) ≤ B := by
  induction e with
  | PVar i => exact h i
  | PConst c => exact Nat.zero_le B
  | PAdd e1 e2 ih1 ih2 => exact max_le ih1 ih2
  | PMul e1 e2 ih1 ih2 => exact max_le ih1 ih2

/-- BladeRankBound.v `maxvar_nth`. -/
theorem maxvar_nth (es : List (pexp ℤ)) : ∀ i : ℕ,
    maxvar (es.getD i (.PConst 0)) ≤ (es.map maxvar).foldr max 0 := by
  induction es with
  | nil => intro i; exact Nat.zero_le _
  | cons e es ih =>
    intro i
    cases i with
    | zero => exact le_max_left _ _
    | succ i => exact le_max_of_le_right (ih i)

/-- BladeRankBound.v `gfull`: every observable, untruncated. -/
def gfull (x y : DualNumber ℤ) : ℕ → DualNumber ℤ := fun k => x * y ^ k

/-- BladeRankBound.v `p10_not_finitely_generated`: given any finite list of elements of the least
observable algebra, some observable is not a polynomial in them. -/
theorem p10_not_finitely_generated (es : List (pexp ℤ)) :
    ∃ M : ℕ, ∀ E : pexp ℤ,
      ¬ ∀ x y : DualNumber ℤ,
        pevD E (fun i => pevD (es.getD i (.PConst 0)) (gfull x y)) = gfull x y M := by
  refine ⟨(es.map maxvar).foldr max 0 + 1, fun E h => ?_⟩
  refine p10_next_observable_is_new ((es.map maxvar).foldr max 0)
    (psubst (fun i => es.getD i (.PConst 0)) E) fun x y => ?_
  rw [pevDZ_agree _ _ (gfull x y), pevDZ_subst]
  · exact h x y
  · intro k hk
    have hb := maxvar_subst (fun i => es.getD i (.PConst 0)) _ E (maxvar_nth es)
    rw [genv, ite_eq_left (by omega)]
    rfl

/-- BladeRankBound.v `zpow_dominance`. -/
theorem zpow_dominance (k : ℕ) (hk : 3 ≤ k) : (1 : ℤ) + 5 ^ k + 6 ^ k < 7 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    have h5 : (0 : ℤ) < 5 ^ k := by positivity
    have h6 : (0 : ℤ) < 6 ^ k := by positivity
    rw [pow_succ, pow_succ, pow_succ]
    omega

/-- BladeRankBound.v `zq2_pow3`. -/
theorem zq2_pow3 (d : ℕ) (a b c : ℤ) :
    psum 2 ([a, b, c].map fun x => x ^ d) = a ^ (d + d) + b ^ (d + d) + c ^ (d + d) := by
  simp only [psum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_two, ← pow_add]
  ring

/-- BladeRankBound.v `power_not_closed_SQ`: `x ↦ x^d` admits no update of `(S, Q)`, for every
`d ≥ 2` and every extent `N ≥ 3`, positive arrays included. -/
theorem power_not_closed_SQ (d N : ℕ) (hd : 2 ≤ d) (hN : 3 ≤ N) (G : Unit → ℤ × ℤ → ℤ × ℤ) :
    ¬ ∀ u xs, pos_adm N xs → zq2 (powmap d u xs) = G u (zq2 xs) := by
  refine collision_refutes_update (F := powmap d) (q := zq2) (Adm := pos_adm N) ()
    ([1, 5, 6] ++ (List.range' 8 (N - 3)).map fun n : ℕ => (n : ℤ))
    ([2, 3, 7] ++ (List.range' 8 (N - 3)).map fun n : ℕ => (n : ℤ))
    ⟨by simp; omega, collision_tail_positive _ _ _ _ (by decide) (by decide) (by decide)⟩
    ⟨by simp; omega, collision_tail_positive _ _ _ _ (by decide) (by decide) (by decide)⟩ ?_ ?_ G
  · simp only [zq2, psum_app]
    rfl
  · intro h
    simp only [zq2, powmap, List.map_append, psum_app, Prod.mk.injEq] at h
    have h := add_right_cancel h.2
    rw [zq2_pow3, zq2_pow3, one_pow] at h
    have h7 := zpow_dominance (d + d) (by omega)
    have h2 : (0 : ℤ) < 2 ^ (d + d) := by positivity
    have h3 : (0 : ℤ) < 3 ^ (d + d) := by positivity
    omega

/-! ## Part F. The refusal of `x ↦ x^d` against polynomial updates, for every `d ≥ 2`, `r ≥ 1` -/

/-- BladeRankBound.v `pPnF`: `p_r` of the image array, as written. -/
def pPnF : ℕ → ℕ → ℕ → pexp ℤ
  | 0, _, _ => .PConst 0
  | n' + 1, d, r => .PAdd (pPnF n' d r) (ppow (ppow (.PVar n') d) r)

/-- BladeRankBound.v `pevDZ_pPnF`: it is `p_(d r)`, over the dual numbers too. -/
theorem pevDZ_pPnF (n d r : ℕ) (rho : ℕ → DualNumber ℤ) :
    pevD (pPnF n d r) rho = pevD (pPn n (d * r)) rho := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pPnF, pPn, pevD, pevD, ih, pevDZ_ppow, pevDZ_ppow, pevDZ_ppow, pow_mul]

/-- BladeRankBound.v `zsumf_trunc`. -/
theorem zsumf_trunc (f : ℕ → ℤ) (r s : ℕ) (hrs : r ≤ s) :
    ∑ j ∈ Finset.range s, (if j < r then f j else 0) = ∑ j ∈ Finset.range r, f j := by
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- BladeRankBound.v `power_not_poly_closed`: `x ↦ x^d` admits no polynomial update of
`p_1 .. p_r`, for `N ≥ d r`. -/
theorem power_not_poly_closed (d r N : ℕ) (hd : 2 ≤ d) (hr : 1 ≤ r) (hN : d * r ≤ N)
    (G : pexp ℤ) :
    ¬ ∀ rho, pevD (pPnF N d r) rho = pevD G (qenvD r (fun k => pPn N (k + 1)) rho) := by
  intro hG
  have hrK : 2 * r ≤ d * r := Nat.mul_le_mul_right r hd
  obtain ⟨K, hK⟩ : ∃ K, d * r = K + 1 := ⟨d * r - 1, by omega⟩
  have hf : factors_through r (r + 1) (fun k => pPn N (k + 1))
      (fun i => if i < r then pPn N (i + 1) else pPn N (d * r))
      (fun i => if i < r then .PVar i else G) := by
    intro i hi rho
    by_cases h : i < r
    · simp only [h, ite_true, pevD, qenvD]
    · simp only [h, ite_false]
      rw [← hG, pevDZ_pPnF]
  obtain ⟨lam, ⟨i0, hi0, hnz⟩, hdep⟩ :=
    poly_rank_bound_rows r (r + 1) _ _ _ (Nat.lt_succ_self r) hf fun i => (i : ℤ)
  have hc := many_roots_fn (K + 1)
    (fun j => (if j < r then lam j * ((j + 1 : ℕ) : ℤ) else 0) +
      if j = K then lam r * ((K + 1 : ℕ) : ℤ) else 0)
    (fun t => (t : ℤ)) (fun t t' _ _ e => Int.ofNat.inj e) (fun t ht => ?_)
  · apply hnz
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi0 with h | rfl
    · have h1 := hc i0 (by omega)
      simp only [h, ite_true, show i0 ≠ K by omega, ite_false, add_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_right (by omega)
    · have h1 := hc K (Nat.lt_succ_self K)
      simp only [show ¬ K < i0 by omega, ite_true, ite_false, zero_add] at h1
      exact (mul_eq_zero.mp h1).resolve_right (by omega)
  · refine Eq.trans ?_ (hdep fun i => if i = t then 1 else 0)
    rw [Finset.sum_range_succ (n := r)]
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    rw [zsumf_trunc _ r (K + 1) (by omega), Finset.sum_ite_eq' (Finset.range (K + 1)) K,
      ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_self K))]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [ite_eq_left (Finset.mem_range.mp hi), zD_pPn_unit N i _ t 1 (by omega)]
      ring
    · rw [ite_eq_right (lt_irrefl r), hK, zD_pPn_unit N K _ t 1 (by omega)]
      ring

end Blade.RankBound
