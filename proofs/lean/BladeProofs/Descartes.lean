module

public import Mathlib.Data.List.SignVariations
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Tactic.Ring
public import BladeProofs.Binomial
public import BladeProofs.Summary
public import BladeProofs.MomentClosure
public import BladeProofs.RankBound

@[expose] public section

/-!
# BladeDescartes.v: Descartes' rule of signs, and full rank at every point

Multiplying by `X - a` with `a > 0` adds at least one sign variation to the coefficients, so a
nonzero integer polynomial has at most as many distinct positive roots as sign variations, and a
polynomial with at most `s` nonzero monomials and `s` distinct positive roots is zero. So a
generalized Vandermonde matrix with distinct positive nodes and distinct exponents is nonsingular on
both sides, and the differentials of the sums observed over `min N Hor` squarings are independent
wherever the coordinates are distinct and positive.

Encoding. `opp`, `var_from`, `V`, `mulxc`, `nnz`, `dcoef` and `nmaxf` keep the Rocq recursions, on
coefficient lists with the constant term first. `V_eq_signVariations` ties `V` to Mathlib's
`List.signVariations`. Mathlib's own rule of signs (`Polynomial.roots_countP_pos_le_signVariations`)
is about `Polynomial.coeffList`, which has the leading coefficient first; the bound here is proved
from the Rocq scan. `zsumf f n` is `∑ i ∈ Finset.range n, f i`, `zpeval` is `peval` and `zD` is `D`.
-/

namespace Blade.Descartes

open Blade.Summary Blade.MomentClosure Blade.RankBound

/-! ## Part A. Sign variations, and the one step of the rule -/

/-- BladeDescartes.v `opp`: strictly opposite signs. -/
def opp (s c : ℤ) : Bool := (decide (s < 0) && decide (0 < c)) || (decide (0 < s) && decide (c < 0))

/-- BladeDescartes.v `opp_true`. -/
theorem opp_true (s c : ℤ) : opp s c = true ↔ (s < 0 ∧ 0 < c) ∨ (0 < s ∧ c < 0) := by
  simp [opp]

/-- BladeDescartes.v `opp_false`. -/
theorem opp_false (s c : ℤ) : opp s c = false ↔ ¬ ((s < 0 ∧ 0 < c) ∨ (0 < s ∧ c < 0)) := by
  rw [← opp_true, Bool.not_eq_true]

/-- BladeDescartes.v `opp_zero_l`. -/
theorem opp_zero_l (c : ℤ) : opp 0 c = false := rfl

/-- BladeDescartes.v `var_from`: the sign variations of a coefficient list, zeros skipped; `s` is
the
last nonzero coefficient seen, and 0 if there was none. -/
def var_from (s : ℤ) : List ℤ → ℕ
  | [] => 0
  | c :: l' => if c = 0 then var_from s l'
    else if opp s c then var_from c l' + 1 else var_from c l'

/-- BladeDescartes.v `V`. -/
def V (l : List ℤ) : ℕ := var_from 0 l

/-- Not in the Rocq file: `var_from` after a nonzero coefficient, by Mathlib's sign variations. -/
theorem var_from_eq_signVariations (l : List ℤ) : ∀ s : ℤ, s ≠ 0 →
    var_from s l = (s :: l).signVariations := by
  induction l with
  | nil => intro s _; simp [var_from]
  | cons c l ih =>
    intro s hs
    by_cases hc : c = 0
    · rw [var_from, ite_eq_left hc, hc, List.signVariations_cons_zero_cons, ih s hs]
    · rw [var_from, ite_eq_right hc, List.signVariations_cons_cons_of_ne_zero l hs hc, ih c hc]
      rcases lt_or_gt_of_ne hs with h1 | h1 <;> rcases lt_or_gt_of_ne hc with h2 | h2 <;>
        simp [opp, h1, h2, h1.le, h2.le]

/-- Not in the Rocq file: `V` is Mathlib's `List.signVariations`. -/
theorem V_eq_signVariations (l : List ℤ) : V l = l.signVariations := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    by_cases hc : c = 0
    · rw [V, var_from, ite_eq_left hc, hc, List.signVariations_zero_cons]
      exact ih
    · rw [V, var_from, ite_eq_right hc, opp_zero_l, var_from_eq_signVariations l c hc]
      rfl

/-- BladeDescartes.v `mulxc_aux`: the coefficients of `(X - a) W`; `prev` is the coefficient of `W`
one degree down. -/
def mulxc_aux (a prev : ℤ) : List ℤ → List ℤ
  | [] => [prev]
  | w :: W' => (prev - a * w) :: mulxc_aux a w W'

/-- BladeDescartes.v `mulxc`. -/
def mulxc (a : ℤ) (W : List ℤ) : List ℤ := mulxc_aux a 0 W

/-- BladeDescartes.v `descartes_step`: scan `W` and `(X - a) W` together from the low end. The
product is either ahead (its last sign agrees with that of `W` and it is one variation up) or tied
(its last sign is opposite, and the pending coefficient settles it). -/
theorem descartes_step (a : ℤ) (ha : 0 < a) (W : List ℤ) : ∀ prev sW sP : ℤ,
    ((((0 < sP ∧ 0 < sW) ∨ (sP < 0 ∧ sW < 0)) →
        (prev = 0 ∨ (0 < prev ∧ 0 < sW) ∨ (prev < 0 ∧ sW < 0)) →
        var_from sW W ≤ var_from sP (mulxc_aux a prev W)) ∧
      (((0 < sP ∧ sW < 0) ∨ (sP < 0 ∧ 0 < sW)) →
        ((0 < prev ∧ 0 < sW) ∨ (prev < 0 ∧ sW < 0)) →
        var_from sW W + 1 ≤ var_from sP (mulxc_aux a prev W))) := by
  induction W with
  | nil =>
    intro prev sW sP
    refine ⟨fun _ _ => Nat.zero_le _, fun h1 h2 => ?_⟩
    have h0 : prev ≠ 0 := by omega
    have h3 : opp sP prev = true := by rw [opp_true]; omega
    simp [var_from, mulxc_aux, h0, h3]
  | cons w W ih =>
    intro prev sW sP
    have hp : 0 < w → 0 < a * w := fun h => mul_pos ha h
    have hn : w < 0 → a * w < 0 := fun h => mul_neg_of_pos_of_neg ha h
    have hz : w = 0 → a * w = 0 := fun h => by rw [h, mul_zero]
    simp only [var_from, mulxc_aux]
    generalize a * w = aw at hp hn hz
    have i1 := ih w sW sP
    have i2 := ih w sW (prev - aw)
    have i3 := ih w w sP
    have i4 := ih w w (prev - aw)
    have o1 := opp_true sW w
    have o2 := opp_true sP (prev - aw)
    generalize var_from sW W = v1 at *
    generalize var_from w W = v2 at *
    generalize var_from sP (mulxc_aux a w W) = v3 at *
    generalize var_from (prev - aw) (mulxc_aux a w W) = v4 at *
    clear ih
    generalize opp sW w = b1 at *
    generalize opp sP (prev - aw) = b2 at *
    generalize hpe : prev - aw = p at *
    constructor <;> intro h1 h2 <;> grind

/-- BladeDescartes.v `descartes_start`: before `W` has shown a nonzero coefficient both scans are
idle. -/
theorem descartes_start (a : ℤ) (ha : 0 < a) (W : List ℤ) (hnz : ¬ ∀ c ∈ W, c = 0) :
    var_from 0 W + 1 ≤ var_from 0 (mulxc_aux a 0 W) := by
  induction W with
  | nil => simp at hnz
  | cons w W ih =>
    by_cases hw : w = 0
    · subst hw
      have h : ¬ ∀ c ∈ W, c = 0 := fun hF => hnz fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hc
        · rfl
        · exact hF c hc
      simpa [var_from, mulxc_aux] using ih h
    · have hne : a * w ≠ 0 := mul_ne_zero ha.ne' hw
      have hs := (descartes_step a ha W w w (0 - a * w)).2 (by
        rcases lt_or_gt_of_ne hw with h | h
        · have := mul_neg_of_pos_of_neg ha h
          exact Or.inl ⟨by omega, h⟩
        · have := mul_pos ha h
          exact Or.inr ⟨by omega, h⟩) (by omega)
      simpa [var_from, mulxc_aux, hw, ha.ne', opp_zero_l] using hs

/-- BladeDescartes.v `mulxc_adds_a_variation`. -/
theorem mulxc_adds_a_variation (a : ℤ) (W : List ℤ) (ha : 0 < a) (hnz : ¬ ∀ c ∈ W, c = 0) :
    V W + 1 ≤ V (mulxc a W) := descartes_start a ha W hnz

/-! ## Part B. Descartes' bound -/

/-- BladeDescartes.v `mulxc_quot_tail`. -/
theorem mulxc_quot_tail (a : ℤ) (l : List ℤ) (hl : l ≠ []) :
    mulxc_aux a (peval l a) (quot a l) = l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons c l ih =>
    cases l with
    | nil => simp [quot, mulxc_aux, peval]
    | cons c' l' =>
      rw [quot, mulxc_aux, ih (by simp)]
      congr 1
      exact add_sub_cancel_right c _

/-- BladeDescartes.v `mulxc_quot`: the Horner quotient is the cofactor of `X - a`. -/
theorem mulxc_quot (a : ℤ) (l : List ℤ) (hl : l ≠ []) (h0 : peval l a = 0) :
    mulxc a (quot a l) = l := by
  rw [mulxc, ← h0]
  exact mulxc_quot_tail a l hl

/-- BladeDescartes.v `descartes_bound`: a nonzero polynomial has at most `V` distinct positive
roots. -/
theorem descartes_bound (rs : List ℤ) (hnd : rs.Nodup) (hpos : ∀ a, a ∈ rs → 0 < a) :
    ∀ l : List ℤ, (¬ ∀ c ∈ l, c = 0) → (∀ a, a ∈ rs → peval l a = 0) → rs.length ≤ V l := by
  induction rs with
  | nil => intro l _ _; exact Nat.zero_le _
  | cons a rs ih =>
    intro l hnz hroots
    obtain ⟨hnin, hnd'⟩ := List.nodup_cons.mp hnd
    have hl : l ≠ [] := by
      rintro rfl
      simp at hnz
    have ha0 : peval l a = 0 := hroots a List.mem_cons_self
    have hW : ¬ ∀ c ∈ quot a l, c = 0 := fun hF => hnz (quot_zero a l hF ha0)
    have h1 := ih hnd' (fun b hb => hpos b (List.mem_cons_of_mem _ hb)) (quot a l) hW
      fun b hb => by
        have e := quot_identity a l b
        rw [hroots b (List.mem_cons_of_mem _ hb), ha0, sub_zero, eq_comm, mul_eq_zero,
          sub_eq_zero] at e
        exact e.resolve_left fun h => hnin (h ▸ hb)
    have h2 := mulxc_adds_a_variation a (quot a l) (hpos a List.mem_cons_self) hW
    rw [mulxc_quot a l hl ha0] at h2
    rw [List.length_cons]
    omega

/-- BladeDescartes.v `nnz`: the number of nonzero coefficients. -/
def nnz : List ℤ → ℕ
  | [] => 0
  | c :: l' => if c = 0 then nnz l' else nnz l' + 1

/-- BladeDescartes.v `var_from_le_nnz`. -/
theorem var_from_le_nnz (l : List ℤ) : ∀ s : ℤ, var_from s l ≤ nnz l := by
  induction l with
  | nil => intro s; exact le_rfl
  | cons c l ih =>
    intro s
    have h := ih c
    rw [var_from, nnz]
    split
    · exact ih s
    · split <;> omega

/-- BladeDescartes.v `V_lt_nnz`. -/
theorem V_lt_nnz (l : List ℤ) : nnz l = 0 ∨ V l + 1 ≤ nnz l := by
  induction l with
  | nil => exact Or.inl rfl
  | cons c l ih =>
    have h := var_from_le_nnz l c
    rw [V, var_from, nnz]
    split
    · exact ih
    · right
      simpa [opp_zero_l] using h

/-- BladeDescartes.v `nnz_zero`. -/
theorem nnz_zero (l : List ℤ) (h : nnz l = 0) : ∀ c ∈ l, c = 0 := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [nnz] at h
    split at h
    · next hc =>
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hc
      · exact ih h d hd
    · omega

/-- BladeDescartes.v `zero_nnz`. -/
theorem zero_nnz (l : List ℤ) (h : ∀ c ∈ l, c = 0) : nnz l = 0 := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [nnz, ite_eq_left (h c List.mem_cons_self)]
    exact ih fun d hd => h d (List.mem_cons_of_mem _ hd)

/-- BladeDescartes.v `sparse_roots`: a polynomial with at most `s` nonzero monomials and `s`
distinct
positive roots is zero. -/
theorem sparse_roots (rs l : List ℤ) (hnd : rs.Nodup) (hpos : ∀ a, a ∈ rs → 0 < a)
    (hroots : ∀ a, a ∈ rs → peval l a = 0) (hn : nnz l ≤ rs.length) : ∀ c ∈ l, c = 0 := by
  by_contra hnz
  have h1 := descartes_bound rs hnd hpos l hnz hroots
  rcases V_lt_nnz l with h | h
  · exact hnz (nnz_zero l h)
  · omega

/-! ## Part C. Generalized Vandermonde matrices -/

/-- BladeDescartes.v `dcoef`: the dense coefficient of `X^j` in `sum_(t<s) c_t X^(E t)`. -/
def dcoef (c : ℕ → ℤ) (E : ℕ → ℕ) (s j : ℕ) : ℤ :=
  ∑ t ∈ Finset.range s, if E t = j then c t else 0

/-- BladeDescartes.v `nmaxf`. -/
def nmaxf (E : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | s' + 1 => max (nmaxf E s') (E s')

/-- BladeDescartes.v `nmaxf_bound`. -/
theorem nmaxf_bound (E : ℕ → ℕ) (s t : ℕ) (ht : t < s) : E t ≤ nmaxf E s := by
  induction s with
  | zero => omega
  | succ s ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | rfl
    · exact le_max_of_le_left (ih h)
    · exact le_max_right _ _

/-- BladeDescartes.v `sparse_eval`. -/
theorem sparse_eval (c : ℕ → ℤ) (E : ℕ → ℕ) (s n : ℕ) (x : ℤ) (hb : ∀ t, t < s → E t < n) :
    ∑ j ∈ Finset.range n, dcoef c E s j * x ^ j = ∑ t ∈ Finset.range s, c t * x ^ E t := by
  simp only [dcoef, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.sum_eq_single_of_mem (E t)
    (Finset.mem_range.mpr (hb t (Finset.mem_range.mp ht)))
    fun j _ hne => by rw [ite_eq_right hne.symm, zero_mul], ite_eq_left rfl]

/-- BladeDescartes.v `dcoef_at`. -/
theorem dcoef_at (c : ℕ → ℤ) (E : ℕ → ℕ) (s t : ℕ) (ht : t < s)
    (hinj : ∀ t1 t2, t1 < s → t2 < s → E t1 = E t2 → t1 = t2) : dcoef c E s (E t) = c t := by
  rw [dcoef, Finset.sum_eq_single_of_mem t (Finset.mem_range.mpr ht)
    fun i hi hne => ite_eq_right fun e => hne (hinj i t (Finset.mem_range.mp hi) ht e),
    ite_eq_left rfl]

/-- BladeDescartes.v `nnz_map_add`. -/
theorem nnz_map_add (f g : ℕ → ℤ) (L : List ℕ) :
    nnz (L.map fun j => f j + g j) ≤ nnz (L.map f) + nnz (L.map g) := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons j L ih =>
    simp only [List.map_cons, nnz]
    split <;> split <;> split <;> omega

/-- BladeDescartes.v `nnz_spike_out`. -/
theorem nnz_spike_out (e : ℕ) (v : ℤ) (L : List ℕ) (hn : e ∉ L) :
    nnz (L.map fun j => if e = j then v else 0) = 0 := by
  refine zero_nnz _ fun c hc => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
  refine ite_eq_right ?_
  rintro rfl
  exact hn hj

/-- BladeDescartes.v `nnz_spike`. -/
theorem nnz_spike (e : ℕ) (v : ℤ) (L : List ℕ) (hnd : L.Nodup) :
    nnz (L.map fun j => if e = j then v else 0) ≤ 1 := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons j L ih =>
    obtain ⟨hnin, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, nnz]
    by_cases h : e = j
    · subst h
      simp only [ite_true, nnz_spike_out e v L hnin]
      split <;> omega
    · rw [ite_eq_right h, ite_eq_left rfl]
      exact ih hnd'

/-- BladeDescartes.v `nnz_dcoef`. -/
theorem nnz_dcoef (c : ℕ → ℤ) (E : ℕ → ℕ) (s : ℕ) (L : List ℕ) (hnd : L.Nodup) :
    nnz (L.map (dcoef c E s)) ≤ s := by
  induction s with
  | zero =>
    refine (zero_nnz _ fun d hd => ?_).le
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hd
    rfl
  | succ s ih =>
    have h1 := nnz_map_add (dcoef c E s) (fun j => if E s = j then c s else 0) L
    have h2 := nnz_spike (E s) (c s) L hnd
    have e : dcoef c E (s + 1) = fun j => dcoef c E s j + if E s = j then c s else 0 := by
      funext j
      exact Finset.sum_range_succ _ _
    rw [e]
    omega

/-- BladeDescartes.v `generalized_vandermonde`: a sparse polynomial that vanishes at every node is
zero; the exponents need only be distinct. -/
theorem generalized_vandermonde (s : ℕ) (c : ℕ → ℤ) (E : ℕ → ℕ) (x : ℕ → ℤ)
    (hE : ∀ t t', t < s → t' < s → E t = E t' → t = t') (hpos : ∀ l, l < s → 0 < x l)
    (hx : ∀ l l', l < s → l' < s → x l = x l' → l = l')
    (hroots : ∀ l, l < s → ∑ t ∈ Finset.range s, c t * x l ^ E t = 0) (t : ℕ) (ht : t < s) :
    c t = 0 := by
  have hb : ∀ t0, t0 < s → E t0 < nmaxf E s + 1 := fun t0 h0 =>
    Nat.lt_succ_of_le (nmaxf_bound E s t0 h0)
  have hF : ∀ z ∈ (List.range' 0 (nmaxf E s + 1)).map (dcoef c E s), z = 0 := by
    refine sparse_roots ((List.range' 0 s).map x) _ ?_ (fun a ha => ?_) (fun a ha => ?_) ?_
    · refine List.Nodup.map_on (fun l hl l' hl' => ?_) List.nodup_range'
      rw [List.mem_range'_1] at hl hl'
      exact hx l l' (by omega) (by omega)
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha
      rw [List.mem_range'_1] at hl
      exact hpos l (by omega)
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha
      rw [List.mem_range'_1] at hl
      rw [← zsumf_peval]
      simp only [Nat.zero_add]
      rw [sparse_eval c E s _ (x l) hb]
      exact hroots l (by omega)
    · rw [List.length_map, List.length_range']
      exact nnz_dcoef c E s _ List.nodup_range'
  rw [← dcoef_at c E s t ht hE]
  exact hF _ (List.mem_map_of_mem (List.mem_range'_1.mpr ⟨Nat.zero_le _, by
    have := hb t ht
    omega⟩))

/-- BladeDescartes.v `skip_unskip`. -/
theorem skip_unskip (p l : ℕ) (hne : l ≠ p) : skip p (unskip p l) = l := by
  unfold skip unskip
  simp only [Nat.pred_eq_sub_one]
  split_ifs <;> omega

/-- BladeDescartes.v `square_kernel_transpose`: a square integer matrix with a nonzero left kernel
vector has a nonzero right one. -/
theorem square_kernel_transpose (s : ℕ) (M : ℕ → ℕ → ℤ) (u : ℕ → ℤ)
    (hu : ∃ l0, l0 < s ∧ u l0 ≠ 0)
    (hleft : ∀ t, t < s → ∑ l ∈ Finset.range s, u l * M l t = 0) :
    ∃ c : ℕ → ℤ, (∃ t, t < s ∧ c t ≠ 0) ∧
      ∀ l, l < s → ∑ t ∈ Finset.range s, M l t * c t = 0 := by
  let A : Matrix (Fin s) (Fin s) ℤ := fun i j => M i j
  obtain ⟨l0, hl0, hu0⟩ := hu
  have hv : ∃ v ≠ 0, Matrix.vecMul v A = 0 := by
    refine ⟨fun i => u i, fun h => hu0 (congrFun h ⟨l0, hl0⟩), ?_⟩
    funext t
    have h := hleft t t.2
    rw [Finset.sum_range] at h
    exact h
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    (Matrix.exists_vecMul_eq_zero_iff.mp hv)
  obtain ⟨t, ht⟩ := Function.ne_iff.mp hv0
  refine ⟨fun i => if h : i < s then v ⟨i, h⟩ else 0, ⟨t, t.2, by simpa using ht⟩,
    fun l hl => ?_⟩
  have h := congrFun hv ⟨l, hl⟩
  rw [Finset.sum_range]
  simpa [Matrix.mulVec, dotProduct, A] using h

/-- BladeDescartes.v `generalized_vandermonde_transpose`: the matrix is nonsingular on the other
side too. -/
theorem generalized_vandermonde_transpose (s : ℕ) (u : ℕ → ℤ) (E : ℕ → ℕ) (x : ℕ → ℤ)
    (hE : ∀ t t', t < s → t' < s → E t = E t' → t = t') (hpos : ∀ l, l < s → 0 < x l)
    (hx : ∀ l l', l < s → l' < s → x l = x l' → l = l')
    (hcols : ∀ t, t < s → ∑ l ∈ Finset.range s, u l * x l ^ E t = 0) :
    ∀ l, l < s → u l = 0 := by
  rcases zfind_nonzero u s with hz | hnz
  · exact hz
  · exfalso
    obtain ⟨c, ⟨t, ht, hct⟩, hc⟩ :=
      square_kernel_transpose s (fun l t => x l ^ E t) u hnz hcols
    refine hct (generalized_vandermonde s c E x hE hpos hx (fun l hl => ?_) t ht)
    rw [← hc l hl]
    exact Finset.sum_congr rfl fun t0 _ => mul_comm _ _

/-! ## Part D. Full rank at every point -/

/-- BladeDescartes.v `zD_pPn_unit'`. -/
theorem zD_pPn_unit' (n K : ℕ) (x : ℕ → ℤ) (l : ℕ) (c : ℤ) (hl : l < n) (hK : K ≠ 0) :
    D (pPn n K) x (fun i => if i = l then c else 0) = (K : ℤ) * x l ^ (K - 1) * c := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK
  exact zD_pPn_unit n K x l c hl

/-- BladeDescartes.v `squaring_jacobian_full_rank`: wherever the coordinates are distinct and
positive, the differentials of the sums observed over `min N Hor` steps of squaring are linearly
independent. -/
theorem squaring_jacobian_full_rank (N Hor : ℕ) (x : ℕ → ℤ) (hpos : ∀ i, i < N → 0 < x i)
    (hx : ∀ i i', i < N → i' < N → x i = x i' → i = i') (lam : ℕ → ℤ)
    (hdep : ∀ v, ∑ t ∈ Finset.range (min N Hor), lam t * D (pPn N (2 ^ t)) x v = 0) (t : ℕ)
    (ht : t < min N Hor) : lam t = 0 := by
  have hc := generalized_vandermonde (min N Hor) (fun k => lam k * ((2 ^ k : ℕ) : ℤ))
    (fun k => 2 ^ k - 1) x (fun k k' _ _ e => ?_) (fun l hl => hpos l (by omega))
    (fun l l' hl hl' => hx l l' (by omega) (by omega)) (fun l hl => ?_) t ht
  · exact (mul_eq_zero.mp hc).resolve_right (by have := Nat.two_pow_pos t; omega)
  · have h1 := Nat.two_pow_pos k
    have h2 := Nat.two_pow_pos k'
    exact Nat.pow_right_injective le_rfl (show 2 ^ k = 2 ^ k' by omega)
  · refine Eq.trans ?_ (hdep fun i => if i = l then 1 else 0)
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [zD_pPn_unit' N _ x l 1 (by omega) (Nat.two_pow_pos k).ne']
    ring

/-- BladeDescartes.v `moment_jacobian_full_rank`: wherever the coordinates are distinct, the
differentials of `p_1 .. p_r` are linearly independent. -/
theorem moment_jacobian_full_rank (r N : ℕ) (x : ℕ → ℤ) (hrN : r ≤ N)
    (hx : ∀ i i', i < r → i' < r → x i = x i' → i = i') (lam : ℕ → ℤ)
    (hdep : ∀ v, ∑ k ∈ Finset.range r, lam k * D (pPn N (k + 1)) x v = 0) (k : ℕ) (hk : k < r) :
    lam k = 0 := by
  have hc := many_roots_fn r (fun j => lam j * ((j + 1 : ℕ) : ℤ)) x hx (fun t ht => ?_) k hk
  · exact (mul_eq_zero.mp hc).resolve_right (by omega)
  · refine Eq.trans ?_ (hdep fun i => if i = t then 1 else 0)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [zD_pPn_unit N j x t 1 (by omega)]
    ring

end Blade.Descartes
