module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import BladeProofs.Binomial
public import BladeProofs.Summary

@[expose] public section

/-!
# BladeMomentClosure.v: exact recurrence reduction, the algebra

Which summaries of a particle update with shared coefficients close, which provably do not, and
derivatives without analysis. Power sums `p_0 .. p_r` are a certified summary of
`x ↦ alpha * x + beta` for every extent and every choice of `alpha`, `beta` from the input and the
current summary. At the dual numbers the same theorems are statements about tangents. In the other
direction, one collision refutes every update function, and a vanishing formal Jacobian minor
refutes every polynomial encoding with too few coordinates.

Encoding.
- The abstract ring (`ring_theory` on a carrier) is a `CommRing R`. The `Z` instances (`zpevD`,
  `zpsum`, `zpow`, `zrsum`) are the generic functions at `ℤ`.
- `rsum l` is `l.sum`, `rpow x k` is `x ^ k` and `ofnat n` is the cast `(n : R)`: each satisfies the
  recursion of the Rocq definition (`List.sum_cons`, `pow_succ'`, `Nat.cast_succ`).
- The dual numbers `R * R` with `d0 d1 dadd dmul dsub dopp` are Mathlib's `DualNumber R`; the pair
  `(a, b)` is `dmk a b`. `dual_mul` checks that Mathlib's product is the Rocq one.
- `pexp` with `pev` and `pevD` are kept; `pev_eq_eval` and `pevD_eq_aeval` say that they are the
  evaluations of a Mathlib `MvPolynomial ℕ R`.
- `Forall P l` is `∀ x ∈ l, P x`; triples associate to the right.
-/

namespace Blade.MomentClosure

open Blade.Binomial Blade.Summary

/-- Not in the Rocq file: a sum over `seq 0 n` is a sum over `Finset.range n`. -/
theorem sum_map_range' {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range' 0 n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range'_1_concat, ih, Finset.sum_range_succ]

/-! ## Part A. Finite-sum algebra over a commutative ring -/

section Moments

variable {R : Type} [CommRing R]

/-- BladeMomentClosure.v `psum`: the `k`-th power sum. `p_0` is the extent, read in `R`. -/
def psum (k : ℕ) (xs : List R) : R := (xs.map fun x => x ^ k).sum

/-- BladeMomentClosure.v `psum_cons`. -/
theorem psum_cons (k : ℕ) (x : R) (xs : List R) : psum k (x :: xs) = x ^ k + psum k xs := by
  simp [psum]

/-- BladeMomentClosure.v `psum_app`. -/
theorem psum_app (k : ℕ) (xs ys : List R) : psum k (xs ++ ys) = psum k xs + psum k ys := by
  simp [psum]

/-- BladeMomentClosure.v `psum_0`. -/
theorem psum_0 (xs : List R) : psum 0 xs = (xs.length : R) := by
  simp [psum]

omit [CommRing R] in
/-- BladeMomentClosure.v `nth_map_lt`. -/
theorem nth_map_lt {A : Type} (f : A → R) (l : List A) (j : ℕ) (d : R) (d' : A)
    (hj : j < l.length) : (l.map f).getD j d = f (l.getD j d') := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj, List.getElem_map]

/-- BladeMomentClosure.v `aff`: the affine update of one particle, with shared coefficients. -/
def aff (a b x : R) : R := a * x + b

/-- BladeMomentClosure.v `affine_sum_closed`. -/
theorem affine_sum_closed (a b : R) (xs : List R) :
    psum 1 (xs.map (aff a b)) = a * psum 1 xs + (xs.length : R) * b := by
  induction xs with
  | nil => simp [psum]
  | cons x xs ih =>
    rw [List.map_cons, psum_cons, ih, psum_cons, aff, List.length_cons]
    push_cast
    ring

/-- BladeMomentClosure.v `affine_square_sum_closed`. -/
theorem affine_square_sum_closed (a b : R) (xs : List R) :
    psum 2 (xs.map (aff a b)) =
      a * a * psum 2 xs + (1 + 1) * a * b * psum 1 xs + (xs.length : R) * b * b := by
  induction xs with
  | nil => simp [psum]
  | cons x xs ih =>
    rw [List.map_cons, psum_cons, ih, psum_cons, psum_cons, aff, List.length_cons]
    push_cast
    ring

/-- BladeMomentClosure.v `padd`: the sum of two coefficient lists. -/
def padd : List R → List R → List R
  | [], l2 => l2
  | x :: l1', [] => x :: l1'
  | x :: l1', y :: l2' => (x + y) :: padd l1' l2'

/-- BladeMomentClosure.v `pscale`. -/
def pscale (c : R) (l : List R) : List R := l.map fun x => c * x

/-- BladeMomentClosure.v `peval`: Horner evaluation, constant coefficient first. -/
def peval : List R → R → R
  | [], _ => 0
  | c :: l', x => c + x * peval l' x

/-- BladeMomentClosure.v `peval_padd`. -/
theorem peval_padd (l1 : List R) : ∀ (l2 : List R) (x : R),
    peval (padd l1 l2) x = peval l1 x + peval l2 x := by
  induction l1 with
  | nil => intro l2 x; simp [padd, peval]
  | cons a l1 ih =>
    intro l2 x
    cases l2 with
    | nil => simp [padd, peval]
    | cons b l2 => simp only [padd, peval, ih]; ring

/-- BladeMomentClosure.v `peval_pscale`. -/
theorem peval_pscale (c : R) (l : List R) (x : R) : peval (pscale c l) x = c * peval l x := by
  induction l with
  | nil => simp [pscale, peval]
  | cons a l ih =>
    simp only [pscale] at ih
    simp only [pscale, List.map_cons, peval, ih]
    ring

/-- BladeMomentClosure.v `bcl`: the coefficient list of `(a X + b)^k`. -/
def bcl (a b : R) : ℕ → List R
  | 0 => [1]
  | k' + 1 => padd (pscale b (bcl a b k')) (0 :: pscale a (bcl a b k'))

/-- BladeMomentClosure.v `peval_bcl`. -/
theorem peval_bcl (a b : R) (k : ℕ) (x : R) : peval (bcl a b k) x = (a * x + b) ^ k := by
  induction k with
  | zero => simp [bcl, peval]
  | succ k ih =>
    simp only [bcl, peval_padd, peval, peval_pscale, ih]
    ring

/-- BladeMomentClosure.v `padd_length`. -/
theorem padd_length (l1 : List R) : ∀ l2 : List R,
    (padd l1 l2).length = max l1.length l2.length := by
  induction l1 with
  | nil => intro l2; simp [padd]
  | cons a l1 ih =>
    intro l2
    cases l2 with
    | nil => simp [padd]
    | cons b l2 => simp [padd, ih]

/-- BladeMomentClosure.v `bcl_length`. -/
theorem bcl_length (a b : R) (k : ℕ) : (bcl a b k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [bcl, padd_length, pscale, ih]

/-- BladeMomentClosure.v `nth_padd`. -/
theorem nth_padd (l1 : List R) : ∀ (l2 : List R) (j : ℕ),
    (padd l1 l2).getD j 0 = l1.getD j 0 + l2.getD j 0 := by
  induction l1 with
  | nil => intro l2 j; simp [padd]
  | cons a l1 ih =>
    intro l2 j
    cases l2 with
    | nil => simp [padd]
    | cons b l2 =>
      cases j with
      | zero => simp [padd]
      | succ j => simp only [padd, List.getD_cons_succ, ih]

/-- BladeMomentClosure.v `nth_pscale`. -/
theorem nth_pscale (c : R) (l : List R) (j : ℕ) :
    (pscale c l).getD j 0 = c * l.getD j 0 := by
  have h := List.getD_map (n := j) l (0 : R) (fun x => c * x)
  rwa [mul_zero] at h

/-- BladeMomentClosure.v `bcl_binomial`: the coefficients are the binomial ones. -/
theorem bcl_binomial (a b : R) (k : ℕ) : ∀ j : ℕ,
    (bcl a b k).getD j 0 = (C k j : R) * a ^ j * b ^ (k - j) := by
  induction k with
  | zero => intro j; cases j <;> simp [bcl, C]
  | succ k ih =>
    intro j
    rw [bcl, nth_padd, nth_pscale]
    cases j with
    | zero => rw [ih]; simp [C, pow_succ']
    | succ j =>
      rw [List.getD_cons_succ, nth_pscale, ih, ih, C, C, C, Nat.choose_succ_succ',
        Nat.add_sub_add_right]
      rcases Nat.lt_or_ge j k with h | h
      · rw [show k - j = k - (j + 1) + 1 by omega]
        push_cast
        ring
      · rw [Nat.choose_eq_zero_of_lt (show k < j + 1 by omega)]
        push_cast
        ring

/-- BladeMomentClosure.v `mdot`: coefficients of `X^j` become coefficients of the moment
`p_(k0+j)`. -/
def mdot : List R → ℕ → List R → R
  | [], _, _ => 0
  | c :: l', k0, xs => c * psum k0 xs + mdot l' (k0 + 1) xs

/-- BladeMomentClosure.v `rsum_peval_step`. -/
theorem rsum_peval_step (c : R) (l : List R) (k0 : ℕ) (xs : List R) :
    (xs.map fun x => x ^ k0 * (c + x * peval l x)).sum =
      c * (xs.map fun x => x ^ k0).sum + (xs.map fun x => x ^ (k0 + 1) * peval l x).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- BladeMomentClosure.v `rsum_peval`. -/
theorem rsum_peval (l : List R) : ∀ (k0 : ℕ) (xs : List R),
    (xs.map fun x => x ^ k0 * peval l x).sum = mdot l k0 xs := by
  induction l with
  | nil => intro k0 xs; simp [peval, mdot]
  | cons c l ih => intro k0 xs; simp only [peval, mdot]; rw [← ih, rsum_peval_step]; rfl

/-- BladeMomentClosure.v `mdot_seq`. -/
theorem mdot_seq (l : List R) : ∀ (k0 : ℕ) (xs : List R),
    mdot l k0 xs =
      ((List.range' 0 l.length).map fun j => l.getD j 0 * psum (k0 + j) xs).sum := by
  induction l with
  | nil => intro k0 xs; rfl
  | cons c l ih =>
    intro k0 xs
    rw [mdot, ih, sum_map_range', sum_map_range', List.length_cons, Finset.sum_range_succ',
      add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [Nat.add_right_comm, Nat.add_assoc]

/-- BladeMomentClosure.v `affine_moment_tower_closed`: every power sum of the updated array is a
combination of the power sums of the array, at every `k` and every extent. -/
theorem affine_moment_tower_closed (a b : R) (k : ℕ) (xs : List R) :
    psum k (xs.map (aff a b)) =
      ((List.range' 0 (k + 1)).map fun j =>
        (C k j : R) * a ^ j * b ^ (k - j) * psum j xs).sum := by
  have h : psum k (xs.map (aff a b)) = (xs.map fun x => x ^ 0 * peval (bcl a b k) x).sum := by
    rw [psum, List.map_map]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    simp [peval_bcl, aff]
  rw [h, rsum_peval, mdot_seq, bcl_length]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  rw [bcl_binomial, Nat.zero_add]

/-- BladeMomentClosure.v `psum_scale`. -/
theorem psum_scale (c : R) (k : ℕ) (xs : List R) :
    psum k (xs.map fun x => c * x) = c ^ k * psum k xs := by
  induction xs with
  | nil => simp [psum]
  | cons x xs ih => rw [List.map_cons, psum_cons, ih, psum_cons, mul_pow]; ring

/-- BladeMomentClosure.v `affine_update_unit_covariant`: rescale `x` and `b` by `c`, keep `a`
dimensionless, and `p_k` rescales by `c^k`. -/
theorem affine_update_unit_covariant (c a b : R) (k : ℕ) (xs : List R) :
    psum k ((xs.map fun x => c * x).map (aff a (c * b))) =
      c ^ k * psum k (xs.map (aff a b)) := by
  rw [← psum_scale, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp, aff]
  ring

/-- BladeMomentClosure.v `rpow_square`. -/
theorem rpow_square (x : R) (k : ℕ) : (x * x) ^ k = x ^ (2 * k) := by
  rw [← pow_two, pow_mul]

/-- BladeMomentClosure.v `psum_square`. -/
theorem psum_square (k : ℕ) (xs : List R) :
    psum k (xs.map fun x => x * x) = psum (2 * k) xs := by
  rw [psum, List.map_map, psum]
  congr 1
  exact List.map_congr_left fun x _ => rpow_square x k

/-- BladeMomentClosure.v `squaring_observes_dyadic_moments`: the sum observed after `t` squarings is
the moment `p_(2^t)`. -/
theorem squaring_observes_dyadic_moments (t : ℕ) : ∀ xs : List R,
    psum 1 (run (fun (_ : Unit) (l : List R) => l.map fun x => x * x) (List.replicate t ()) xs) =
      psum (2 ^ t) xs := by
  induction t with
  | zero => intro xs; rfl
  | succ t ih => intro xs; rw [List.replicate_succ, run_cons, ih, psum_square, pow_succ']

/-! ### The certificate

The coefficients are arbitrary functions of the input and the current summary, shared by every
particle; the extent `N` is a parameter of the reduced update. -/

section MomentReduction

variable {U : Type} (r N : ℕ) (alpha beta : U → List R → R)

/-- BladeMomentClosure.v `qr`: the power sums `p_1 .. p_r`. -/
def qr (xs : List R) : List R := (List.range' 1 r).map fun k => psum k xs

/-- BladeMomentClosure.v `Fm`: the particle update. -/
def Fm (u : U) (xs : List R) : List R :=
  xs.map (aff (alpha u (qr r xs)) (beta u (qr r xs)))

/-- BladeMomentClosure.v `mom`: the `j`-th moment read from a summary. -/
def mom (z : List R) : ℕ → R
  | 0 => (N : R)
  | j' + 1 => z.getD j' 0

/-- BladeMomentClosure.v `Gm`: the reduced update. -/
def Gm (u : U) (z : List R) : List R :=
  (List.range' 1 r).map fun k =>
    ((List.range' 0 (k + 1)).map fun j =>
      (C k j : R) * alpha u z ^ j * beta u z ^ (k - j) * mom N z j).sum

/-- BladeMomentClosure.v `mom_qr`. -/
theorem mom_qr (xs : List R) (j : ℕ) (hN : xs.length = N) (hj : j ≤ r) :
    mom N (qr r xs) j = psum j xs := by
  cases j with
  | zero => rw [mom, psum_0, hN]
  | succ j =>
    rw [mom, qr, nth_map_lt _ _ _ _ 0 (by simpa using hj),
      List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_range']
    congr 1
    omega

/-- BladeMomentClosure.v `moment_step_closed`. -/
theorem moment_step_closed (u : U) (xs : List R) (hN : xs.length = N) :
    qr r (Fm r alpha beta u xs) = Gm r N alpha beta u (qr r xs) := by
  rw [Gm]
  conv_lhs => rw [qr]
  refine List.map_congr_left fun k hk => ?_
  rw [Fm, affine_moment_tower_closed]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range'_1] at hk hj
  rw [mom_qr r N xs j hN (by omega)]

/-- BladeMomentClosure.v `moment_certificate`. -/
theorem moment_certificate {Y : Type} (hb : List R → Y) :
    certificate (Fm r alpha beta) (qr r) (fun xs => hb (qr r xs)) (fun xs => xs.length = N)
      (Gm r N alpha beta) hb :=
  ⟨fun u xs hN => by simpa [Fm] using hN, fun u xs hN => moment_step_closed r N alpha beta u xs hN,
    fun _ _ => rfl⟩

/-- BladeMomentClosure.v `moment_reduction_sound`: every prefix observation of every finite
execution, at every extent, with `r` summary coordinates. -/
theorem moment_reduction_sound {Y : Type} (hb : List R → Y) (w : List U) (xs : List R)
    (hN : xs.length = N) :
    trace (Fm r alpha beta) (fun xs => hb (qr r xs)) w xs =
      trace (Gm r N alpha beta) hb w (qr r xs) :=
  summary_trace_sound (moment_certificate r N alpha beta hb) w xs hN

end MomentReduction

/-! ### A tree that denotes a finite sequence, summarized by extent, sum and sum of squares -/

/-- BladeMomentClosure.v `sexp`. -/
inductive sexp (R : Type) : Type
  | Single : R → sexp R
  | Cat : sexp R → sexp R → sexp R
  | Aff : R → R → sexp R → sexp R

/-- BladeMomentClosure.v `den`. -/
def den : sexp R → List R
  | .Single x => [x]
  | .Cat e1 e2 => den e1 ++ den e2
  | .Aff a b e' => (den e').map (aff a b)

/-- BladeMomentClosure.v `summ`. -/
def summ : sexp R → R × R × R
  | .Single x => (1, x, x * x)
  | .Cat e1 e2 =>
    let (n1, s1, t1) := summ e1
    let (n2, s2, t2) := summ e2
    (n1 + n2, s1 + s2, t1 + t2)
  | .Aff a b e' =>
    let (n, s, t) := summ e'
    (n, a * s + n * b, a * a * t + (1 + 1) * a * b * s + n * b * b)

/-- BladeMomentClosure.v `tree_summary_sound`. -/
theorem tree_summary_sound (e : sexp R) :
    summ e = (((den e).length : R), psum 1 (den e), psum 2 (den e)) := by
  induction e with
  | Single x => simp [summ, den, psum, pow_two]
  | Cat e1 e2 ih1 ih2 => simp [summ, den, ih1, ih2, psum_app]
  | Aff a b e ih =>
    simp only [summ, den, ih, affine_sum_closed, affine_square_sum_closed, List.length_map]

/-! ### Polynomial summaries -/

/-- BladeMomentClosure.v `pexp`: polynomial expressions. -/
inductive pexp (R : Type) : Type
  | PVar : ℕ → pexp R
  | PConst : R → pexp R
  | PAdd : pexp R → pexp R → pexp R
  | PMul : pexp R → pexp R → pexp R

/-- BladeMomentClosure.v `pev`. -/
def pev : pexp R → (ℕ → R) → R
  | .PVar i, rho => rho i
  | .PConst c, _ => c
  | .PAdd e1 e2, rho => pev e1 rho + pev e2 rho
  | .PMul e1 e2, rho => pev e1 rho * pev e2 rho

/-- Not in the Rocq file: the Mathlib polynomial an expression denotes. -/
noncomputable def toMv : pexp R → MvPolynomial ℕ R
  | .PVar i => MvPolynomial.X i
  | .PConst c => MvPolynomial.C c
  | .PAdd e1 e2 => toMv e1 + toMv e2
  | .PMul e1 e2 => toMv e1 * toMv e2

/-- Not in the Rocq file: `pev` is evaluation of the denoted polynomial. -/
theorem pev_eq_eval (e : pexp R) (rho : ℕ → R) : pev e rho = MvPolynomial.eval rho (toMv e) := by
  induction e with
  | PVar i => simp [pev, toMv]
  | PConst c => simp [pev, toMv]
  | PAdd e1 e2 ih1 ih2 => simp [pev, toMv, ih1, ih2]
  | PMul e1 e2 ih1 ih2 => simp [pev, toMv, ih1, ih2]

/-- BladeMomentClosure.v `psubst`. -/
def psubst (sigma : ℕ → pexp R) : pexp R → pexp R
  | .PVar i => sigma i
  | .PConst c => .PConst c
  | .PAdd e1 e2 => .PAdd (psubst sigma e1) (psubst sigma e2)
  | .PMul e1 e2 => .PMul (psubst sigma e1) (psubst sigma e2)

/-- BladeMomentClosure.v `pev_ext`. -/
theorem pev_ext (e : pexp R) (rho rho' : ℕ → R) (h : ∀ i, rho i = rho' i) :
    pev e rho = pev e rho' := by
  rw [funext h]

/-- BladeMomentClosure.v `pev_subst`. -/
theorem pev_subst (sigma : ℕ → pexp R) (e : pexp R) (rho : ℕ → R) :
    pev (psubst sigma e) rho = pev e fun i => pev (sigma i) rho := by
  induction e with
  | PVar i => rfl
  | PConst c => rfl
  | PAdd e1 e2 ih1 ih2 => simp only [psubst, pev, ih1, ih2]
  | PMul e1 e2 ih1 ih2 => simp only [psubst, pev, ih1, ih2]

/-- BladeMomentClosure.v `pstep`: a polynomial update. -/
def pstep (Fs : ℕ → pexp R) (rho : ℕ → R) : ℕ → R := fun i => pev (Fs i) rho

/-- BladeMomentClosure.v `qenv`: the values of a family of polynomial generators. -/
def qenv (qs : ℕ → pexp R) (rho : ℕ → R) : ℕ → R := fun j => pev (qs j) rho

/-- BladeMomentClosure.v `generators_closed_algebra_closed`: when the update sends every generator
into the generated algebra, it sends the whole algebra into itself. -/
theorem generators_closed_algebra_closed (Fs qs gs : ℕ → pexp R)
    (h : ∀ j rho, pev (qs j) (pstep Fs rho) = pev (gs j) (qenv qs rho)) (e : pexp R)
    (rho : ℕ → R) : pev e (qenv qs (pstep Fs rho)) = pev (psubst gs e) (qenv qs rho) := by
  rw [pev_subst]
  exact pev_ext e _ _ fun j => h j rho

/-- BladeMomentClosure.v `lenv`. -/
def lenv (z : List R) : ℕ → R := fun i => z.getD i 0

/-- BladeMomentClosure.v `qlist`. -/
def qlist (m : ℕ) (qs : ℕ → pexp R) (rho : ℕ → R) : List R :=
  (List.range' 0 m).map fun j => pev (qs j) rho

/-- BladeMomentClosure.v `Glist`. -/
def Glist (m : ℕ) (gs : ℕ → pexp R) (z : List R) : List R :=
  (List.range' 0 m).map fun j => pev (gs j) (lenv z)

/-- BladeMomentClosure.v `poly_certificate_sound`: supplied expressions for the update and the
observation are a certificate once the identities are checked. -/
theorem poly_certificate_sound (m : ℕ) (Fs qs gs : ℕ → pexp R) (ho hbe : pexp R)
    (hG : ∀ (j : ℕ) (rho : ℕ → R), j < m →
      pev (qs j) (pstep Fs rho) = pev (gs j) (lenv (qlist m qs rho)))
    (hh : ∀ rho : ℕ → R, pev ho rho = pev hbe (lenv (qlist m qs rho))) :
    certificate (fun (_ : Unit) rho => pstep Fs rho) (qlist m qs) (fun rho => pev ho rho)
      (fun _ => True) (fun _ z => Glist m gs z) (fun z => pev hbe (lenv z)) := by
  refine ⟨fun _ _ _ => trivial, fun _ rho _ => ?_, fun rho _ => hh rho⟩
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range'_1] at hj
  exact hG j rho (by omega)

/-- BladeMomentClosure.v `p10F`. -/
def p10F (p : R × R) : R × R := (p.1 * p.2, p.2)

/-- BladeMomentClosure.v `p10_trajectory`. -/
theorem p10_trajectory (t : ℕ) (x y : R) : p10F^[t] (x, y) = (x * y ^ t, y) := by
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply', ih, p10F, pow_succ, mul_assoc]

end Moments

/-! ## Part B. Derivatives without analysis: the dual numbers -/

section Dual

variable {R : Type} [CommRing R]

/-- The dual number with value `a` and tangent `b`; the pair `(a, b)` of the Rocq file. -/
def dmk (a b : R) : DualNumber R := (a, b)

omit [CommRing R] in
@[simp] theorem fst_dmk (a b : R) : (dmk a b).fst = a := rfl

omit [CommRing R] in
@[simp] theorem snd_dmk (a b : R) : (dmk a b).snd = b := rfl

/-- The other operations of Mathlib's `DualNumber R` are BladeMomentClosure.v's `d0`, `d1`, `dadd`,
`dsub` and `dopp`. -/
theorem dual_ops :
    (0 : DualNumber R) = dmk 0 0 ∧ (1 : DualNumber R) = dmk 1 0 ∧
      (∀ p q : DualNumber R, p + q = dmk (p.fst + q.fst) (p.snd + q.snd)) ∧
      (∀ p q : DualNumber R, p - q = dmk (p.fst - q.fst) (p.snd - q.snd)) ∧
      ∀ p : DualNumber R, -p = dmk (-p.fst) (-p.snd) :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- Not in the Rocq file: Mathlib's product of dual numbers is `dmul`. -/
theorem dual_mul (p q : DualNumber R) :
    p * q = dmk (p.fst * q.fst) (p.fst * q.snd + p.snd * q.fst) :=
  TrivSqZeroExt.ext (by simp) (by simp)

/-- BladeMomentClosure.v `rpow_dual`: the power rule, as an identity of dual numbers. -/
theorem rpow_dual (x v : R) (k : ℕ) :
    dmk x v ^ (k + 1) = dmk (x ^ (k + 1)) (((k + 1 : ℕ) : R) * x ^ k * v) := by
  refine TrivSqZeroExt.ext (by simp) ?_
  rw [TrivSqZeroExt.snd_pow]
  simp [mul_assoc]

/-- BladeMomentClosure.v `dual_psum`: the tangent of `p_(k+1)` at `x` along `v` is
`(k+1) * sum_i x_i^k v_i`. -/
theorem dual_psum (k : ℕ) (xs : List (DualNumber R)) :
    psum (k + 1) xs = dmk (psum (k + 1) (xs.map fun p => p.fst))
      (((k + 1 : ℕ) : R) * (xs.map fun p => p.fst ^ k * p.snd).sum) := by
  induction xs with
  | nil => exact TrivSqZeroExt.ext (by simp [psum]) (by simp [psum])
  | cons p xs ih =>
    have hp : p = dmk p.fst p.snd := rfl
    rw [psum_cons, ih, hp, rpow_dual]
    refine TrivSqZeroExt.ext (by simp [psum_cons]) ?_
    simp only [TrivSqZeroExt.snd_add, snd_dmk, fst_dmk, List.map_cons, List.sum_cons]
    ring

/-- BladeMomentClosure.v `pullback_SQ`: the cotangent pullback for `(S, Q)`, paired against any
tangent. -/
theorem pullback_SQ (lamS lamQ : R) (xs : List (DualNumber R)) :
    lamS * (psum 1 xs).snd + lamQ * (psum 2 xs).snd =
      (xs.map fun p => (lamS + (1 + 1) * p.fst * lamQ) * p.snd).sum := by
  rw [dual_psum 0, dual_psum 1, snd_dmk, snd_dmk]
  induction xs with
  | nil => simp
  | cons p xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    push_cast
    ring

/-- BladeMomentClosure.v `moment_tangent_sound`: pushing values and tangents through the particle
system and summarizing equals summarizing and pushing through the reduced system. It is
`moment_reduction_sound` at the dual numbers. -/
theorem moment_tangent_sound {U Y : Type} (r N : ℕ)
    (alphaD betaD : U → List (DualNumber R) → DualNumber R) (hb : List (DualNumber R) → Y)
    (w : List U) (xs : List (DualNumber R)) (hN : xs.length = N) :
    trace (Fm r alphaD betaD) (fun l => hb (qr r l)) w xs =
      trace (Gm r N alphaD betaD) hb w (qr r xs) :=
  moment_reduction_sound r N alphaD betaD hb w xs hN

/-! ### A rank bound against polynomial encodings -/

/-- BladeMomentClosure.v `pevD`: evaluation in the dual numbers. The tangent part is the formal
directional derivative. -/
def pevD : pexp R → (ℕ → DualNumber R) → DualNumber R
  | .PVar i, rho => rho i
  | .PConst c, _ => dmk c 0
  | .PAdd e1 e2, rho => pevD e1 rho + pevD e2 rho
  | .PMul e1 e2, rho => pevD e1 rho * pevD e2 rho

/-- Not in the Rocq file: `pevD` is evaluation of the denoted polynomial at dual numbers. -/
theorem pevD_eq_aeval (e : pexp R) (rho : ℕ → DualNumber R) :
    pevD e rho = MvPolynomial.aeval rho (toMv e) := by
  induction e with
  | PVar i => simp [pevD, toMv]
  | PConst c => simp only [pevD, toMv, MvPolynomial.aeval_C]; rfl
  | PAdd e1 e2 ih1 ih2 => simp [pevD, toMv, ih1, ih2]
  | PMul e1 e2 ih1 ih2 => simp [pevD, toMv, ih1, ih2]

/-- BladeMomentClosure.v `pevD_ext`. -/
theorem pevD_ext (e : pexp R) (rho rho' : ℕ → DualNumber R) (h : ∀ i, rho i = rho' i) :
    pevD e rho = pevD e rho' := by
  rw [funext h]

/-- BladeMomentClosure.v `pevD_fst`. -/
theorem pevD_fst (e : pexp R) (rho : ℕ → DualNumber R) :
    (pevD e rho).fst = pev e fun i => (rho i).fst := by
  induction e with
  | PVar i => rfl
  | PConst c => rfl
  | PAdd e1 e2 ih1 ih2 => simp only [pevD, pev, TrivSqZeroExt.fst_add, ih1, ih2]
  | PMul e1 e2 ih1 ih2 => simp only [pevD, pev, TrivSqZeroExt.fst_mul, ih1, ih2]

/-- BladeMomentClosure.v `lift`. -/
def lift (x v : ℕ → R) : ℕ → DualNumber R := fun i => dmk (x i) (v i)

/-- BladeMomentClosure.v `D`: the formal derivative of `e` at `x` along `v`. -/
def D (e : pexp R) (x v : ℕ → R) : R := (pevD e (lift x v)).snd

/-- BladeMomentClosure.v `pevD_fst_lift`. -/
theorem pevD_fst_lift (e : pexp R) (x v : ℕ → R) : (pevD e (lift x v)).fst = pev e x :=
  pevD_fst e _

/-- BladeMomentClosure.v `env2`. -/
def env2 {T : Type} (z1 z2 : T) : ℕ → T
  | 0 => z1
  | _ + 1 => z2

/-- BladeMomentClosure.v `pevD_fst_env2`. -/
theorem pevD_fst_env2 (e : pexp R) (z1 t1 z2 t2 : R) :
    (pevD e (env2 (dmk z1 t1) (dmk z2 t2))).fst = pev e (env2 z1 z2) := by
  rw [pevD_fst]
  exact pev_ext e _ _ fun i => by cases i <;> rfl

/-- BladeMomentClosure.v `pevD_lin2`: the tangent of a two-variable expression is linear in the two
incoming tangents. -/
theorem pevD_lin2 (e : pexp R) (z1 z2 t1 t2 : R) :
    (pevD e (env2 (dmk z1 t1) (dmk z2 t2))).snd =
      t1 * (pevD e (env2 (dmk z1 1) (dmk z2 0))).snd +
        t2 * (pevD e (env2 (dmk z1 0) (dmk z2 1))).snd := by
  induction e with
  | PVar i => cases i <;> simp [pevD, env2]
  | PConst c => simp [pevD]
  | PAdd e1 e2 ih1 ih2 => simp only [pevD, TrivSqZeroExt.snd_add, ih1, ih2]; ring
  | PMul e1 e2 ih1 ih2 => simp only [pevD, DualNumber.snd_mul, ih1, ih2, pevD_fst_env2]; ring

/-- BladeMomentClosure.v `D_factor2`. -/
theorem D_factor2 (O Rr q1 q2 : pexp R)
    (h : ∀ rho, pevD O rho = pevD Rr (env2 (pevD q1 rho) (pevD q2 rho))) (x v : ℕ → R) :
    D O x v =
      D q1 x v * (pevD Rr (env2 (dmk (pev q1 x) 1) (dmk (pev q2 x) 0))).snd +
        D q2 x v * (pevD Rr (env2 (dmk (pev q1 x) 0) (dmk (pev q2 x) 1))).snd := by
  have h1 : pevD q1 (lift x v) = dmk (pev q1 x) (D q1 x v) :=
    TrivSqZeroExt.ext (pevD_fst_lift q1 x v) rfl
  have h2 : pevD q2 (lift x v) = dmk (pev q2 x) (D q2 x v) :=
    TrivSqZeroExt.ext (pevD_fst_lift q2 x v) rfl
  rw [D, h, h1, h2, pevD_lin2]

/-- BladeMomentClosure.v `det3`. -/
def det3 (a1 a2 a3 b1 b2 b3 c1 c2 c3 : R) : R :=
  a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)

/-- Not in the Rocq file: `det3` is Mathlib's determinant. -/
theorem det3_eq_det (a1 a2 a3 b1 b2 b3 c1 c2 c3 : R) :
    det3 a1 a2 a3 b1 b2 b3 c1 c2 c3 = !![a1, a2, a3; b1, b2, b3; c1, c2, c3].det := by
  rw [Matrix.det_fin_three]
  simp [det3]
  ring

/-- BladeMomentClosure.v `poly_rank_bound_2_3`: three observations carried by two polynomial summary
coordinates have a vanishing `3 × 3` formal Jacobian minor. -/
theorem poly_rank_bound_2_3 (q1 q2 O1 O2 O3 R1 R2 R3 : pexp R)
    (h1 : ∀ rho, pevD O1 rho = pevD R1 (env2 (pevD q1 rho) (pevD q2 rho)))
    (h2 : ∀ rho, pevD O2 rho = pevD R2 (env2 (pevD q1 rho) (pevD q2 rho)))
    (h3 : ∀ rho, pevD O3 rho = pevD R3 (env2 (pevD q1 rho) (pevD q2 rho)))
    (x va vb vc : ℕ → R) :
    det3 (D O1 x va) (D O1 x vb) (D O1 x vc) (D O2 x va) (D O2 x vb) (D O2 x vc)
      (D O3 x va) (D O3 x vb) (D O3 x vc) = 0 := by
  simp only [D_factor2 O1 R1 q1 q2 h1, D_factor2 O2 R2 q1 q2 h2, D_factor2 O3 R3 q1 q2 h3, det3]
  ring

/-- BladeMomentClosure.v `poly_rank_bound_1_2`. -/
theorem poly_rank_bound_1_2 (q O1 O2 R1 R2 : pexp R)
    (h1 : ∀ rho, pevD O1 rho = pevD R1 fun _ => pevD q rho)
    (h2 : ∀ rho, pevD O2 rho = pevD R2 fun _ => pevD q rho) (x va vb : ℕ → R) :
    D O1 x va * D O2 x vb - D O1 x vb * D O2 x va = 0 := by
  have E (p : DualNumber R) : (fun _ : ℕ => p) = env2 p p := by
    funext i
    cases i <;> rfl
  simp only [E] at h1 h2
  simp only [D_factor2 O1 R1 q q h1, D_factor2 O2 R2 q q h2]
  ring

/-! ### The tangent of an expression is linear in the incoming tangents at any base point -/

/-- BladeMomentClosure.v `lift_linear`. -/
theorem lift_linear (e : pexp R) (x : ℕ → R) (a : R) (s : ℕ → R) (b : R) (t : ℕ → R) :
    (pevD e (lift x fun k => a * s k + b * t k)).snd =
      a * (pevD e (lift x s)).snd + b * (pevD e (lift x t)).snd := by
  induction e with
  | PVar i => rfl
  | PConst c => simp [pevD]
  | PAdd e1 e2 ih1 ih2 => simp only [pevD, TrivSqZeroExt.snd_add, ih1, ih2]; ring
  | PMul e1 e2 ih1 ih2 => simp only [pevD, DualNumber.snd_mul, ih1, ih2, pevD_fst_lift]; ring

/-- BladeMomentClosure.v `lift_zero`. -/
theorem lift_zero (e : pexp R) (x : ℕ → R) : (pevD e (lift x fun _ => 0)).snd = 0 := by
  have h := lift_linear e x 0 (fun _ => 0) 0 fun _ => 0
  simpa using h

/-- BladeMomentClosure.v `unitR`. -/
def unitR (j : ℕ) : ℕ → R := fun i => if i = j then 1 else 0

/-- BladeMomentClosure.v `truncm`. -/
def truncm (m : ℕ) (t : ℕ → R) : ℕ → R := fun k => if k < m then t k else 0

/-- BladeMomentClosure.v `lift_basis`. -/
theorem lift_basis (e : pexp R) (x t : ℕ → R) (m : ℕ) :
    (pevD e (lift x (truncm m t))).snd =
      ((List.range' 0 m).map fun k => t k * (pevD e (lift x (unitR k))).snd).sum := by
  rw [sum_map_range']
  induction m with
  | zero =>
    have h : truncm 0 t = fun _ => 0 := by
      funext k
      simp [truncm]
    rw [h, lift_zero, Finset.sum_range_zero]
  | succ m ih =>
    have h : truncm (m + 1) t = fun k => 1 * truncm m t k + t m * unitR m k := by
      funext k
      simp only [truncm, unitR]
      rcases Nat.lt_trichotomy k m with h | h | h
      · simp [h, Nat.lt_succ_of_lt h, Nat.ne_of_lt h]
      · simp [h]
      · simp [Nat.not_lt_of_gt h, Nat.ne_of_gt h, show ¬ k < m + 1 by omega]
    rw [h, lift_linear, ih, Finset.sum_range_succ, one_mul]

/-- BladeMomentClosure.v `qenvD`: `m` summary coordinates. A reconstruction may name other
variables, which read zero. -/
def qenvD (m : ℕ) (q : ℕ → pexp R) (rho : ℕ → DualNumber R) : ℕ → DualNumber R :=
  fun j => if j < m then pevD (q j) rho else 0

/-- BladeMomentClosure.v `qval`. -/
def qval (m : ℕ) (q : ℕ → pexp R) (x : ℕ → R) : ℕ → R :=
  fun j => if j < m then pev (q j) x else 0

/-- BladeMomentClosure.v `D_factor`: when an observation factors through `m` coordinates over the
dual numbers, its derivative is a combination of theirs with coefficients that do not depend on the
direction. -/
theorem D_factor (m : ℕ) (q : ℕ → pexp R) (O Rr : pexp R)
    (h : ∀ rho, pevD O rho = pevD Rr (qenvD m q rho)) (x v : ℕ → R) :
    D O x v =
      ((List.range' 0 m).map fun j =>
        D (q j) x v * (pevD Rr (lift (qval m q x) (unitR j))).snd).sum := by
  rw [D, h, ← lift_basis Rr (qval m q x) (fun j => D (q j) x v) m]
  congr 1
  refine pevD_ext Rr _ _ fun j => ?_
  simp only [qenvD, lift, qval, truncm]
  split
  · exact TrivSqZeroExt.ext (pevD_fst_lift (q j) x v) rfl
  · rfl

/-! ### P10: evaluation at `x = eps`, `y = n` -/

/-- BladeMomentClosure.v `Dpow_const`. -/
theorem Dpow_const (n : R) (k : ℕ) : dmk n 0 ^ k = dmk (n ^ k) 0 := by
  cases k with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ k => rw [rpow_dual, mul_zero]

/-- BladeMomentClosure.v `zlift`: all values vanish. It is `lift` at the zero point. -/
def zlift (t : ℕ → R) : ℕ → DualNumber R := fun k => dmk 0 (t k)

/-- BladeMomentClosure.v `zlift_fst`. -/
theorem zlift_fst (e : pexp R) (t : ℕ → R) : (pevD e (zlift t)).fst = pev e fun _ => 0 :=
  pevD_fst e _

/-- BladeMomentClosure.v `zlift_linear`. -/
theorem zlift_linear (e : pexp R) (a : R) (s : ℕ → R) (b : R) (t : ℕ → R) :
    (pevD e (zlift fun k => a * s k + b * t k)).snd =
      a * (pevD e (zlift s)).snd + b * (pevD e (zlift t)).snd :=
  lift_linear e (fun _ => 0) a s b t

/-- BladeMomentClosure.v `zlift_zero`. -/
theorem zlift_zero (e : pexp R) : (pevD e (zlift fun _ => 0)).snd = 0 := lift_zero e fun _ => 0

/-- BladeMomentClosure.v `zlift_basis`. -/
theorem zlift_basis (e : pexp R) (t : ℕ → R) (m : ℕ) :
    (pevD e (zlift (truncm m t))).snd =
      ((List.range' 0 m).map fun k => t k * (pevD e (zlift (unitR k))).snd).sum :=
  lift_basis e (fun _ => 0) t m

/-- BladeMomentClosure.v `genv`: the observables `g_0 .. g_T` at `(x, y)`; variables beyond `T` read
zero. -/
def genv (T : ℕ) (x y : DualNumber R) : ℕ → DualNumber R :=
  fun k => if k < T + 1 then x * y ^ k else 0

/-- BladeMomentClosure.v `p10_degree_one_part`. -/
theorem p10_degree_one_part (E : pexp R) (T : ℕ) (n : R) :
    (pevD E (genv T (dmk 0 1) (dmk n 0))).snd =
      ((List.range' 0 (T + 1)).map fun k => n ^ k * (pevD E (zlift (unitR k))).snd).sum := by
  rw [← zlift_basis E (fun k => n ^ k) (T + 1)]
  congr 1
  refine pevD_ext E _ _ fun k => ?_
  simp only [genv, zlift, truncm]
  split
  · rw [Dpow_const]
    exact TrivSqZeroExt.ext (by simp) (by simp)
  · rfl

end Dual

/-! ## Part C. Closed instances over `ℤ` -/

/-- BladeMomentClosure.v `zq2`: the summary `(S, Q)`. -/
def zq2 (xs : List ℤ) : ℤ × ℤ := (psum 1 xs, psum 2 xs)

/-- BladeMomentClosure.v `sqmap`. -/
def sqmap (_ : Unit) (xs : List ℤ) : List ℤ := xs.map fun x => x * x

/-- BladeMomentClosure.v `same_SQ_674_1250`: same `(S, Q)`, different next `Q`. -/
theorem same_SQ_674_1250 :
    zq2 [3, -3, 4, -4] = (0, 50) ∧ zq2 [5, -5, 0, 0] = (0, 50) ∧
      zq2 (sqmap () [3, -3, 4, -4]) = (50, 674) ∧
      zq2 (sqmap () [5, -5, 0, 0]) = (50, 1250) := by
  decide +kernel

/-- BladeMomentClosure.v `same_SQ_positive_N3`: a smaller collision, on positive arrays. -/
theorem same_SQ_positive_N3 :
    zq2 [1, 5, 6] = (12, 62) ∧ zq2 [2, 3, 7] = (12, 62) ∧
      zq2 (sqmap () [1, 5, 6]) = (62, 1922) ∧ zq2 (sqmap () [2, 3, 7]) = (62, 2498) := by
  decide +kernel

/-- BladeMomentClosure.v `pos_adm`. -/
def pos_adm (N : ℕ) (xs : List ℤ) : Prop := xs.length = N ∧ ∀ x ∈ xs, 0 < x

/-- BladeMomentClosure.v `collision_tail_positive`. -/
theorem collision_tail_positive (m : ℕ) (a b c : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∀ x ∈ [a, b, c] ++ (List.range' 8 m).map fun n : ℕ => (n : ℤ), 0 < x := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range'_1] at hn
    omega

/-- BladeMomentClosure.v `square_not_closed_SQ`: at every extent `N ≥ 3` the squaring update admits
no update of `(S, Q)`, even on strictly positive arrays. -/
theorem square_not_closed_SQ (N : ℕ) (hN : 3 ≤ N) (G : Unit → ℤ × ℤ → ℤ × ℤ) :
    ¬ ∀ u xs, pos_adm N xs → zq2 (sqmap u xs) = G u (zq2 xs) := by
  refine collision_refutes_update (F := sqmap) (q := zq2) (Adm := pos_adm N) ()
    ([1, 5, 6] ++ (List.range' 8 (N - 3)).map fun n : ℕ => (n : ℤ))
    ([2, 3, 7] ++ (List.range' 8 (N - 3)).map fun n : ℕ => (n : ℤ))
    ⟨by simp; omega, collision_tail_positive _ _ _ _ (by decide) (by decide) (by decide)⟩
    ⟨by simp; omega, collision_tail_positive _ _ _ _ (by decide) (by decide) (by decide)⟩ ?_ ?_ G
  · simp only [zq2, psum_app]
    rfl
  · intro h
    simp only [zq2, sqmap, List.map_append, psum_app, Prod.mk.injEq] at h
    exact absurd (add_right_cancel h.2) (by decide +kernel)

/-- BladeMomentClosure.v `two_point_newton`. -/
theorem two_point_newton (x1 x2 y1 y2 : ℤ) (h1 : x1 + x2 = y1 + y2)
    (h2 : x1 * x1 + x2 * x2 = y1 * y1 + y2 * y2) :
    x1 * x1 * (x1 * x1) + x2 * x2 * (x2 * x2) = y1 * y1 * (y1 * y1) + y2 * y2 * (y2 * y2) := by
  have e : x1 * x2 = y1 * y2 := by
    have e2 : 2 * (x1 * x2) = 2 * (y1 * y2) := by
      linear_combination (x1 + x2 + (y1 + y2)) * h1 - h2
    omega
  linear_combination (x1 * x1 + x2 * x2 + (y1 * y1 + y2 * y2)) * h2 -
    2 * (x1 * x2 + y1 * y2) * e

/-- BladeMomentClosure.v `square_closed_SQ_small`: below the threshold the first two power sums
determine the array up to order, and the tower closes. -/
theorem square_closed_SQ_small (xs ys : List ℤ) (hl : xs.length ≤ 2) (hy : ys.length = xs.length)
    (h : zq2 xs = zq2 ys) : zq2 (sqmap () xs) = zq2 (sqmap () ys) := by
  match xs, ys, hl, hy with
  | [], [], _, _ => rfl
  | [x1], [y1], _, _ =>
    have h1 : x1 = y1 := by simpa [zq2, psum] using congrArg Prod.fst h
    rw [h1]
  | [x1, x2], [y1, y2], _, _ =>
    have h1 : x1 + x2 = y1 + y2 := by simpa [zq2, psum] using congrArg Prod.fst h
    have h2 : x1 * x1 + x2 * x2 = y1 * y1 + y2 * y2 := by
      simpa [zq2, psum, pow_two] using congrArg Prod.snd h
    have h4 := two_point_newton x1 x2 y1 y2 h1 h2
    simp only [zq2, sqmap, psum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      pow_one, pow_two, add_zero, h2, h4]

/-- BladeMomentClosure.v `square_SQ_threshold`: the functional relation an update of `(S, Q)` would
have to realize holds exactly when `N ≤ 2`. -/
theorem square_SQ_threshold (N : ℕ) :
    (∀ xs ys : List ℤ, xs.length = N → ys.length = N → zq2 xs = zq2 ys →
      zq2 (sqmap () xs) = zq2 (sqmap () ys)) ↔ N ≤ 2 := by
  constructor
  · intro H
    by_contra hN
    have h := H ([1, 5, 6] ++ (List.range' 8 (N - 3)).map fun n : ℕ => (n : ℤ))
      ([2, 3, 7] ++ (List.range' 8 (N - 3)).map fun n : ℕ => (n : ℤ))
      (by simp; omega) (by simp; omega) (by simp only [zq2, psum_app]; rfl)
    simp only [zq2, sqmap, List.map_append, psum_app, Prod.mk.injEq] at h
    exact absurd (add_right_cancel h.2) (by decide +kernel)
  · intro hN xs ys hx hy
    exact square_closed_SQ_small xs ys (by omega) (by omega)

/-! ### Rank-bound instances -/

/-- BladeMomentClosure.v `ppow`. -/
def ppow (e : pexp ℤ) : ℕ → pexp ℤ
  | 0 => .PConst 1
  | k' + 1 => .PMul e (ppow e k')

/-- BladeMomentClosure.v `pP3`: `p_k` on three particles. -/
def pP3 (k : ℕ) : pexp ℤ :=
  .PAdd (ppow (.PVar 0) k) (.PAdd (ppow (.PVar 1) k) (ppow (.PVar 2) k))

/-- BladeMomentClosure.v `pP2`: `p_k` on two particles. -/
def pP2 (k : ℕ) : pexp ℤ := .PAdd (ppow (.PVar 0) k) (ppow (.PVar 1) k)

/-- BladeMomentClosure.v `unitv`. -/
def unitv (j : ℕ) : ℕ → ℤ := fun i => if i = j then 1 else 0

/-- BladeMomentClosure.v `pt123`. -/
def pt123 : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | _ => 3

/-- BladeMomentClosure.v `squaring_minor_N3`: the `3 × 3` minor at `(1, 2, 3)`. -/
theorem squaring_minor_N3 :
    det3 (D (pP3 1) pt123 (unitv 0)) (D (pP3 1) pt123 (unitv 1)) (D (pP3 1) pt123 (unitv 2))
      (D (pP3 2) pt123 (unitv 0)) (D (pP3 2) pt123 (unitv 1)) (D (pP3 2) pt123 (unitv 2))
      (D (pP3 4) pt123 (unitv 0)) (D (pP3 4) pt123 (unitv 1)) (D (pP3 4) pt123 (unitv 2)) =
      96 := by
  decide +kernel

/-- BladeMomentClosure.v `squaring_three_steps_need_three_coordinates`: no two polynomial summary
coordinates carry `p_1`, `p_2` and `p_4` of three particles. -/
theorem squaring_three_steps_need_three_coordinates :
    ¬ ∃ q1 q2 R1 R2 R3 : pexp ℤ,
      (∀ rho, pevD (pP3 1) rho = pevD R1 (env2 (pevD q1 rho) (pevD q2 rho))) ∧
      (∀ rho, pevD (pP3 2) rho = pevD R2 (env2 (pevD q1 rho) (pevD q2 rho))) ∧
      (∀ rho, pevD (pP3 4) rho = pevD R3 (env2 (pevD q1 rho) (pevD q2 rho))) := by
  rintro ⟨q1, q2, R1, R2, R3, h1, h2, h3⟩
  have h := poly_rank_bound_2_3 q1 q2 _ _ _ R1 R2 R3 h1 h2 h3 pt123 (unitv 0) (unitv 1) (unitv 2)
  rw [squaring_minor_N3] at h
  exact absurd h (by decide)

/-- BladeMomentClosure.v `SQ_needs_two_coordinates`: `S` and `Q` of two particles are not both
carried by one polynomial summary coordinate. -/
theorem SQ_needs_two_coordinates :
    ¬ ∃ q R1 R2 : pexp ℤ,
      (∀ rho, pevD (pP2 1) rho = pevD R1 fun _ => pevD q rho) ∧
      (∀ rho, pevD (pP2 2) rho = pevD R2 fun _ => pevD q rho) := by
  rintro ⟨q, R1, R2, h1, h2⟩
  have h := poly_rank_bound_1_2 q _ _ R1 R2 h1 h2 (unitv 1) (unitv 0) (unitv 1)
  exact absurd h (by decide +kernel)

/-- BladeMomentClosure.v `p10_needs_two_coordinates`. -/
theorem p10_needs_two_coordinates :
    ¬ ∃ q R1 R2 : pexp ℤ,
      (∀ rho, pevD (.PVar 0) rho = pevD R1 fun _ => pevD q rho) ∧
      (∀ rho, pevD (.PMul (.PVar 0) (.PVar 1)) rho = pevD R2 fun _ => pevD q rho) := by
  rintro ⟨q, R1, R2, h1, h2⟩
  have h := poly_rank_bound_1_2 q _ _ R1 R2 h1 h2 (unitv 0) (unitv 0) (unitv 1)
  exact absurd h (by decide +kernel)

/-- BladeMomentClosure.v `p10_no_identification`: every certified summary, polynomial or not, is
injective where `x` and `y` are nonzero. -/
theorem p10_no_identification {W : Type} (q : ℤ × ℤ → W) (G : Unit → W → W) (hb : W → ℤ)
    (c : certificate (fun (_ : Unit) p => p10F p) q Prod.fst (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0) G hb)
    (p p' : ℤ × ℤ) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) (hp' : p'.1 ≠ 0 ∧ p'.2 ≠ 0) (hq : q p = q p') :
    p = p' := by
  have hf := summary_refines_future c p p' hp hp' hq
  have e0 : p.1 = p'.1 := hf []
  have e1 : p.1 * p.2 = p'.1 * p'.2 := hf [()]
  rw [← e0] at e1
  exact Prod.ext e0 (mul_left_cancel₀ hp.1 e1)

/-- BladeMomentClosure.v `zrsum_snoc`. -/
theorem zrsum_snoc (f : ℕ → ℤ) (m : ℕ) :
    ((List.range' 0 (m + 1)).map f).sum = ((List.range' 0 m).map f).sum + f m := by
  rw [sum_map_range', sum_map_range', Finset.sum_range_succ]

/-- BladeMomentClosure.v `abs_sum_nonneg`. -/
theorem abs_sum_nonneg (c : ℕ → ℤ) (m : ℕ) :
    0 ≤ ((List.range' 0 m).map fun k => |c k|).sum := by
  rw [sum_map_range']
  exact Finset.sum_nonneg fun k _ => abs_nonneg _

/-- BladeMomentClosure.v `lower_terms_bound`. -/
theorem lower_terms_bound (c : ℕ → ℤ) (n : ℤ) (T m : ℕ) (hn : 1 ≤ n) (hm : m ≤ T + 1) :
    ((List.range' 0 m).map fun k => n ^ k * c k).sum ≤
      ((List.range' 0 m).map fun k => |c k|).sum * n ^ T := by
  rw [sum_map_range', sum_map_range', Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [Finset.mem_range] at hk
  calc n ^ k * c k ≤ n ^ k * |c k| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nonneg (by omega) k)
    _ ≤ n ^ T * |c k| :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (by omega)) (abs_nonneg _)
    _ = |c k| * n ^ T := mul_comm _ _

/-- BladeMomentClosure.v `p10_next_observable_is_new`: `x y^(T+1)` is not a polynomial in
`x, x y, ..., x y^T`, so the ascending chain of observable subalgebras never stabilizes. -/
theorem p10_next_observable_is_new (T : ℕ) (E : pexp ℤ) :
    ¬ ∀ x y : DualNumber ℤ, pevD E (genv T x y) = x * y ^ (T + 1) := by
  intro H
  have hB := abs_sum_nonneg (fun k => (pevD E (zlift (unitR k))).snd) (T + 1)
  set B := ((List.range' 0 (T + 1)).map fun k => |(pevD E (zlift (unitR k))).snd|).sum with hBdef
  have h := congrArg TrivSqZeroExt.snd (H (dmk 0 1) (dmk (B + 1) 0))
  rw [p10_degree_one_part, Dpow_const, DualNumber.snd_mul, snd_dmk, snd_dmk, fst_dmk, fst_dmk,
    pow_succ', zero_mul, zero_add, one_mul] at h
  have hb := lower_terms_bound (fun k => (pevD E (zlift (unitR k))).snd) (B + 1) T (T + 1)
    (by omega) le_rfl
  rw [← hBdef, h] at hb
  have hp : 0 < (B + 1) ^ T := pow_pos (by omega) T
  nlinarith

/-- BladeMomentClosure.v `powmap`. -/
def powmap (d : ℕ) (_ : Unit) (xs : List ℤ) : List ℤ := xs.map fun x => x ^ d

/-- BladeMomentClosure.v `zpow_two`. -/
theorem zpow_two (d : ℕ) (hd : 2 ≤ d) : (2 : ℤ) < 2 ^ d := by
  calc (2 : ℤ) < 2 ^ 2 := by decide
    _ ≤ 2 ^ d := pow_le_pow_right₀ (by decide) hd

/-- BladeMomentClosure.v `power_not_closed_S`: `x ↦ x^d` never closes the sum alone, from extent 2
on. -/
theorem power_not_closed_S (d N : ℕ) (hd : 2 ≤ d) (hN : 2 ≤ N) (G : Unit → ℤ → ℤ) :
    ¬ ∀ u xs, xs.length = N → psum 1 (powmap d u xs) = G u (psum 1 xs) := by
  refine collision_refutes_update (F := powmap d) (q := psum 1) (Adm := fun xs => xs.length = N) ()
    ([0, 2] ++ List.replicate (N - 2) 0) ([1, 1] ++ List.replicate (N - 2) 0)
    (by simp; omega) (by simp; omega) ?_ ?_ G
  · simp only [psum_app]
    rfl
  · intro h
    simp only [powmap, List.map_append, psum_app] at h
    have h := add_right_cancel h
    simp only [psum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_one, one_pow,
      zero_pow (show d ≠ 0 by omega)] at h
    have := zpow_two d hd
    omega

/-- BladeMomentClosure.v `affFs`. -/
def affFs (a b : ℤ) (i : ℕ) : pexp ℤ := .PAdd (.PMul (.PConst a) (.PVar i)) (.PConst b)

/-- BladeMomentClosure.v `sqQs`. -/
def sqQs : ℕ → pexp ℤ
  | 0 => pP3 1
  | _ + 1 => pP3 2

/-- BladeMomentClosure.v `sqGs`. -/
def sqGs (a b : ℤ) : ℕ → pexp ℤ
  | 0 => .PAdd (.PMul (.PConst a) (.PVar 0)) (.PConst (b * 3))
  | _ + 1 => .PAdd (.PMul (.PConst (a * a)) (.PVar 1))
      (.PAdd (.PMul (.PConst (a * b * 2)) (.PVar 0)) (.PConst (b * b * 3)))

/-- BladeMomentClosure.v `poly_certificate_affine_N3`: supplied expressions for the reduced update,
checked by `ring`, at the fixed extent 3. -/
theorem poly_certificate_affine_N3 (a b : ℤ) :
    certificate (fun (_ : Unit) rho => pstep (affFs a b) rho) (qlist 2 sqQs)
      (fun rho => pev (pP3 2) rho) (fun _ => True) (fun _ z => Glist 2 (sqGs a b) z)
      (fun z => pev (.PVar 1) (lenv z)) := by
  refine poly_certificate_sound 2 _ _ _ _ _ (fun j rho hj => ?_) fun rho => rfl
  match j, hj with
  | 0, _ =>
    simp [pstep, sqQs, sqGs, affFs, pP3, ppow, pev, lenv, qlist, List.range'_succ]
    ring
  | 1, _ =>
    simp [pstep, sqQs, sqGs, affFs, pP3, ppow, pev, lenv, qlist, List.range'_succ]
    ring

end Blade.MomentClosure
