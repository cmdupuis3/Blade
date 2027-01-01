module

public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import BladeProofs.Binomial
public import BladeProofs.Summary
public import BladeProofs.MomentClosure

@[expose] public section

/-!
# BladeNumericContract.v: exact recurrence reduction, the numerical contract

The certificate theorems are ring identities. Which arithmetic may they be run in?

* Part A: integers modulo `m` (`Zm`) are a commutative ring, so the reduction is exact in wrapping
  arithmetic; and whenever a true moment is representable, the signed reading of the wrapped
  reduced run returns it (`wrapped_observation_exact`, `int64_observation_exact`).
* Part B: rationals.
* Part C: rounded arithmetic is not a fragment. Round-to-nearest, ties-to-even (`rne`) breaks the
  `S'` formula at every precision `p ≥ 2`, once on each side, and at 24, 53, 64 and 113 bits no
  ordering or parenthesization of either side gives the other's value.

Scope, as in the Rocq file: Blade emits `int64_t` without `-fwrapv`, so signed overflow in the
emitted C++ is undefined; the wrapping theorems describe the emitted code only where nothing
overflows, or under a wrapping build. The rounding model has no exponent range and integer data.

Encoding. `Z.modulo` is `Int.fmod`; for the divisor 2 and for the positive divisor `s` of `rne`
it is `%`, and `Z.div` is `/`, which are the same functions there. `Zm m` is the subtype of the
canonical residues, as in Rocq, with a Mathlib `CommRing` instance whose operations are
`zmadd`, `zmmul`, ... . The Rocq section assumes `0 < m`; with `Int.fmod` the ring laws hold for
every `m` (`x mod 0 = x`), so the hypothesis appears only where it is needed. `Qc` is `ℚ`. In
Part C the precision `p` is an integer, `2 ^ p` is `2 ^ p.toNat` (every use has `p ≥ 1` or an
exponent `max 0 _`), `Z.log2` is `zlog2` and `Z.even q` is `q % 2 = 0`.
-/

namespace Blade.NumericContract

open Blade.Binomial Blade.Summary Blade.MomentClosure

/-! ## Part A. Exact fragment 1: integers modulo `m` -/

/-- BladeNumericContract.v `canon`. -/
def canon (m x : ℤ) : Bool := x.fmod m == x

/-- BladeNumericContract.v `Zm`: the canonical residues modulo `m`. -/
def Zm (m : ℤ) : Type := { x : ℤ // canon m x = true }

/-- BladeNumericContract.v `canon_mod`. -/
theorem canon_mod (m x : ℤ) : canon m (x.fmod m) = true :=
  beq_iff_eq.2 (Int.fmod_fmod x m)

/-- BladeNumericContract.v `wrap`. -/
def wrap (m x : ℤ) : Zm m := ⟨x.fmod m, canon_mod m x⟩

section Wrap

variable {m : ℤ}

/-- BladeNumericContract.v `val`. -/
def val (a : Zm m) : ℤ := a.1

/-- BladeNumericContract.v `val_wrap`. -/
theorem val_wrap (x : ℤ) : val (wrap m x) = x.fmod m := rfl

/-- BladeNumericContract.v `val_canon`. -/
theorem val_canon (a : Zm m) : (val a).fmod m = val a := beq_iff_eq.1 a.2

/-- BladeNumericContract.v `Zm_eq`. -/
theorem Zm_eq (a b : Zm m) (h : val a = val b) : a = b := Subtype.ext h

/-- BladeNumericContract.v `wrap_val`. -/
theorem wrap_val (a : Zm m) : wrap m (val a) = a := Zm_eq _ _ (val_canon a)

/-- BladeNumericContract.v `wrap_eq`. -/
theorem wrap_eq (x y : ℤ) (h : x.fmod m = y.fmod m) : wrap m x = wrap m y := Zm_eq _ _ h

/-- BladeNumericContract.v `zm0`. -/
def zm0 : Zm m := wrap m 0
/-- BladeNumericContract.v `zm1`. -/
def zm1 : Zm m := wrap m 1
/-- BladeNumericContract.v `zmadd`. -/
def zmadd (a b : Zm m) : Zm m := wrap m (val a + val b)
/-- BladeNumericContract.v `zmmul`. -/
def zmmul (a b : Zm m) : Zm m := wrap m (val a * val b)
/-- BladeNumericContract.v `zmsub`. -/
def zmsub (a b : Zm m) : Zm m := wrap m (val a - val b)
/-- BladeNumericContract.v `zmopp`. -/
def zmopp (a : Zm m) : Zm m := wrap m (-val a)

/-- BladeNumericContract.v `wrap_add`. -/
theorem wrap_add (x y : ℤ) : wrap m (x + y) = zmadd (wrap m x) (wrap m y) :=
  wrap_eq _ _ (Int.add_fmod x y m)

/-- BladeNumericContract.v `wrap_mul`. -/
theorem wrap_mul (x y : ℤ) : wrap m (x * y) = zmmul (wrap m x) (wrap m y) :=
  wrap_eq _ _ (Int.mul_fmod x y m)

/-- BladeNumericContract.v `wrap_sub`. -/
theorem wrap_sub (x y : ℤ) : wrap m (x - y) = zmsub (wrap m x) (wrap m y) :=
  wrap_eq _ _ (Int.sub_fmod x y m)

/-- BladeNumericContract.v `wrap_opp`. -/
theorem wrap_opp (x : ℤ) : wrap m (-x) = zmopp (wrap m x) := by
  refine wrap_eq _ _ ?_
  rw [val_wrap, ← zero_sub x, ← zero_sub (x.fmod m), Int.sub_fmod 0 x, Int.sub_fmod 0 (x.fmod m),
    Int.fmod_fmod]

/-- BladeNumericContract.v `Zm_ring_theory`: the nine laws of Rocq's `ring_theory`, in its
order. The Mathlib instance `Zm.instCommRing` is built from them. -/
theorem Zm_ring_theory :
    (∀ a : Zm m, zmadd zm0 a = a) ∧
    (∀ a b : Zm m, zmadd a b = zmadd b a) ∧
    (∀ a b c : Zm m, zmadd a (zmadd b c) = zmadd (zmadd a b) c) ∧
    (∀ a : Zm m, zmmul zm1 a = a) ∧
    (∀ a b : Zm m, zmmul a b = zmmul b a) ∧
    (∀ a b c : Zm m, zmmul a (zmmul b c) = zmmul (zmmul a b) c) ∧
    (∀ a b c : Zm m, zmmul (zmadd a b) c = zmadd (zmmul a c) (zmmul b c)) ∧
    (∀ a b : Zm m, zmsub a b = zmadd a (zmopp b)) ∧
    (∀ a : Zm m, zmadd a (zmopp a) = zm0) := by
  refine ⟨fun a => ?_, fun a b => ?_, fun a b c => ?_, fun a => ?_, fun a b => ?_,
    fun a b c => ?_, fun a b c => ?_, fun a b => ?_, fun a => ?_⟩
  · rw [← wrap_val a, zm0, ← wrap_add, zero_add]
  · rw [zmadd, add_comm, ← zmadd]
  · rw [← wrap_val a, ← wrap_val b, ← wrap_val c]
    simp only [← wrap_add, add_assoc]
  · rw [← wrap_val a, zm1, ← wrap_mul, one_mul]
  · rw [zmmul, mul_comm, ← zmmul]
  · rw [← wrap_val a, ← wrap_val b, ← wrap_val c]
    simp only [← wrap_mul, mul_assoc]
  · rw [← wrap_val a, ← wrap_val b, ← wrap_val c]
    simp only [← wrap_mul, ← wrap_add, add_mul]
  · rw [← wrap_val a, ← wrap_val b, ← wrap_sub, ← wrap_opp, ← wrap_add, sub_eq_add_neg]
  · rw [← wrap_val a, ← wrap_opp, ← wrap_add, add_neg_cancel, zm0]

instance : Zero (Zm m) := ⟨zm0⟩
instance : One (Zm m) := ⟨zm1⟩
instance : Add (Zm m) := ⟨zmadd⟩
instance : Mul (Zm m) := ⟨zmmul⟩
instance : Sub (Zm m) := ⟨zmsub⟩
instance : Neg (Zm m) := ⟨zmopp⟩

/-- The ring of `Zm_ring_theory`, as a Mathlib `CommRing`. The cast of `n : ℕ` is
`wrap m n`. -/
instance Zm.instCommRing : CommRing (Zm m) where
  zero_add := Zm_ring_theory.1
  add_zero a := (Zm_ring_theory.2.1 a zm0).trans (Zm_ring_theory.1 a)
  add_comm := Zm_ring_theory.2.1
  add_assoc a b c := (Zm_ring_theory.2.2.1 a b c).symm
  one_mul := Zm_ring_theory.2.2.2.1
  mul_one a := (Zm_ring_theory.2.2.2.2.1 a zm1).trans (Zm_ring_theory.2.2.2.1 a)
  mul_comm := Zm_ring_theory.2.2.2.2.1
  mul_assoc a b c := (Zm_ring_theory.2.2.2.2.2.1 a b c).symm
  right_distrib := Zm_ring_theory.2.2.2.2.2.2.1
  left_distrib a b c := by
    have k : ∀ a b : Zm m, zmmul a b = zmmul b a := Zm_ring_theory.2.2.2.2.1
    have h := Zm_ring_theory.2.2.2.2.2.2.1 b c a
    exact (k a (zmadd b c)).trans (h.trans (congrArg₂ zmadd (k b a) (k c a)))
  zero_mul a := by
    change zmmul zm0 a = zm0
    rw [← wrap_val a, zm0, ← wrap_mul, zero_mul]
  mul_zero a := by
    change zmmul a zm0 = zm0
    rw [← wrap_val a, zm0, ← wrap_mul, mul_zero]
  sub_eq_add_neg := Zm_ring_theory.2.2.2.2.2.2.2.1
  neg_add_cancel a :=
    (Zm_ring_theory.2.1 (zmopp a) a).trans (Zm_ring_theory.2.2.2.2.2.2.2.2 a)
  natCast n := wrap m n
  natCast_zero := rfl
  natCast_succ n := by
    change wrap m ((n + 1 : ℕ) : ℤ) = zmadd (wrap m n) (wrap m 1)
    rw [← wrap_add, Nat.cast_succ]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `wrap` is a ring homomorphism from `ℤ`. -/
def wrapHom (m : ℤ) : ℤ →+* Zm m where
  toFun := wrap m
  map_one' := rfl
  map_mul' := wrap_mul
  map_zero' := rfl
  map_add' := wrap_add

/-- BladeNumericContract.v `wrap_rsum`. -/
theorem wrap_rsum (l : List ℤ) : wrap m l.sum = (l.map (wrap m)).sum :=
  map_list_sum (wrapHom m) l

/-- BladeNumericContract.v `wrap_rpow`. -/
theorem wrap_rpow (x : ℤ) (k : ℕ) : wrap m (x ^ k) = wrap m x ^ k := map_pow (wrapHom m) x k

/-- BladeNumericContract.v `wrap_ofnat`. -/
theorem wrap_ofnat (n : ℕ) : wrap m (n : ℤ) = (n : Zm m) := map_natCast (wrapHom m) n

/-- BladeNumericContract.v `wrap_psum`. -/
theorem wrap_psum (k : ℕ) (xs : List ℤ) : wrap m (psum k xs) = psum k (xs.map (wrap m)) := by
  rw [psum, psum, wrap_rsum, List.map_map, List.map_map]
  exact congrArg _ (List.map_congr_left fun x _ => wrap_rpow x k)

/-- BladeNumericContract.v `wrapped_moment_reduction_sound`: the reduction theorem read in
wrapping arithmetic. Coefficients are arbitrary functions of the wrapped summary; every product
and sum may overflow. -/
theorem wrapped_moment_reduction_sound {U Y : Type} (r N : ℕ) (alpha beta : U → List (Zm m) → Zm m)
    (hb : List (Zm m) → Y) (w : List U) (xs : List (Zm m)) (HN : xs.length = N) :
    trace (Fm r alpha beta) (fun xs => hb (qr r xs)) w xs =
      trace (Gm r N alpha beta) hb w (qr r xs) :=
  moment_reduction_sound r N alpha beta hb w xs HN

/-! Wrapped versus true integers. Coefficients computed from the summary by ring operations commute
with `wrap`; then the wrapped reduced run carries the residues of the true original moments. -/

/-- BladeNumericContract.v `wrap_qr`. -/
theorem wrap_qr (r : ℕ) (xs : List ℤ) :
    (qr r xs).map (wrap m) = qr r (xs.map (wrap m)) := by
  rw [qr, qr, List.map_map]
  exact List.map_congr_left fun k _ => wrap_psum k xs

theorem getD_map_wrap (z : List ℤ) (j : ℕ) :
    (z.map (wrap m)).getD j 0 = wrap m (z.getD j 0) := by
  change (z.map (wrap m)).getD j (wrap m 0) = _
  exact List.getD_map ..

/-- BladeNumericContract.v `wrap_mom`. -/
theorem wrap_mom (N : ℕ) (z : List ℤ) (j : ℕ) :
    wrap m (mom N z j) = mom N (z.map (wrap m)) j := by
  cases j with
  | zero => exact wrap_ofnat N
  | succ j => exact (getD_map_wrap z j).symm

/-- BladeNumericContract.v `wrap_Gm`. -/
theorem wrap_Gm {U : Type} (r N : ℕ) (alpha beta : U → List ℤ → ℤ)
    (alphaW betaW : U → List (Zm m) → Zm m)
    (Ha : ∀ u z, alphaW u (z.map (wrap m)) = wrap m (alpha u z))
    (Hb : ∀ u z, betaW u (z.map (wrap m)) = wrap m (beta u z)) (u : U) (z : List ℤ) :
    (Gm r N alpha beta u z).map (wrap m) = Gm r N alphaW betaW u (z.map (wrap m)) := by
  rw [Gm, Gm, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  rw [Function.comp_apply, wrap_rsum, List.map_map]
  refine congrArg _ (List.map_congr_left fun j _ => ?_)
  rw [Function.comp_apply, Ha, Hb, ← wrap_mom, ← wrap_ofnat, ← wrap_rpow, ← wrap_rpow]
  exact (map_mul (wrapHom m) _ _).trans (congrArg (· * _) ((map_mul (wrapHom m) _ _).trans
    (congrArg (· * _) (map_mul (wrapHom m) _ _))))

/-- BladeNumericContract.v `wrapped_reduced_run_is_residue`. -/
theorem wrapped_reduced_run_is_residue {U : Type} (r N : ℕ) (alpha beta : U → List ℤ → ℤ)
    (alphaW betaW : U → List (Zm m) → Zm m)
    (Ha : ∀ u z, alphaW u (z.map (wrap m)) = wrap m (alpha u z))
    (Hb : ∀ u z, betaW u (z.map (wrap m)) = wrap m (beta u z)) (w : List U) :
    ∀ xs : List ℤ, xs.length = N →
      run (Gm r N alphaW betaW) w ((qr r xs).map (wrap m)) =
        (qr r (run (Fm r alpha beta) w xs)).map (wrap m) := by
  induction w with
  | nil => intro xs _; rfl
  | cons u w ih =>
    intro xs HN
    rw [run_cons, run_cons, ← wrap_Gm r N alpha beta alphaW betaW Ha Hb,
      ← moment_step_closed r N alpha beta u xs HN]
    exact ih _ (by simpa [Fm] using HN)

/-- BladeNumericContract.v `sread`: the signed reading of a residue, for an even modulus: the
representative in `[-m/2, m/2)`. -/
def sread (a : Zm m) : ℤ := if val a < m / 2 then val a else val a - m

/-- BladeNumericContract.v `sread_wrap`. -/
theorem sread_wrap (Hm : 0 < m) (v : ℤ) (Hev : m % 2 = 0) (Hv : -(m / 2) ≤ v ∧ v < m / 2) :
    sread (wrap m v) = v := by
  rw [sread, val_wrap, Int.fmod_eq_emod_of_nonneg v Hm.le]
  rcases lt_or_ge v 0 with h | h
  · have e : v % m = v + m := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [e, ite_eq_right (by omega)]
    ring
  · rw [Int.emod_eq_of_lt h (by omega), ite_eq_left Hv.2]

/-- BladeNumericContract.v `wrapped_observation_exact`, the integer contract. Run the reduced
program in wrapping arithmetic. Whenever the true `k`-th moment of the original execution is
representable, the signed reading returns it exactly, whatever overflowed on the way. -/
theorem wrapped_observation_exact (Hm : 0 < m) {U : Type} (r N : ℕ)
    (alpha beta : U → List ℤ → ℤ) (alphaW betaW : U → List (Zm m) → Zm m) (Hev : m % 2 = 0)
    (Ha : ∀ u z, alphaW u (z.map (wrap m)) = wrap m (alpha u z))
    (Hb : ∀ u z, betaW u (z.map (wrap m)) = wrap m (beta u z)) (w : List U) (xs : List ℤ) (k : ℕ)
    (HN : xs.length = N) (Hk : k < r) :
    let truth := psum (k + 1) (run (Fm r alpha beta) w xs)
    (-(m / 2) ≤ truth ∧ truth < m / 2) →
      sread ((run (Gm r N alphaW betaW) w ((qr r xs).map (wrap m))).getD k zm0) = truth := by
  intro truth Hrep
  have h : (qr r (run (Fm r alpha beta) w xs)).getD k 0 = truth := by
    have hk : k < (qr r (run (Fm r alpha beta) w xs)).length := by simpa [qr] using Hk
    rw [List.getD_eq_getElem _ _ hk]
    simp [qr, truth, Nat.add_comm]
  rw [wrapped_reduced_run_is_residue r N alpha beta alphaW betaW Ha Hb w xs HN]
  refine (congrArg sread (getD_map_wrap _ k)).trans ?_
  rw [h]
  exact sread_wrap Hm truth Hev Hrep

end Wrap

/-- BladeNumericContract.v `int64_modulus`: 64-bit two's complement is the instance
`m = 2^64`. -/
def int64_modulus : ℤ := 2 ^ 64

/-- BladeNumericContract.v `int64_modulus_pos`. -/
theorem int64_modulus_pos : 0 < int64_modulus := by decide

/-- BladeNumericContract.v `int64_observation_exact`. -/
theorem int64_observation_exact {U : Type} (r N : ℕ) (alpha beta : U → List ℤ → ℤ)
    (alphaW betaW : U → List (Zm int64_modulus) → Zm int64_modulus)
    (Ha : ∀ u z, alphaW u (z.map (wrap int64_modulus)) = wrap int64_modulus (alpha u z))
    (Hb : ∀ u z, betaW u (z.map (wrap int64_modulus)) = wrap int64_modulus (beta u z))
    (w : List U) (xs : List ℤ) (k : ℕ) (HN : xs.length = N) (Hk : k < r) :
    let truth := psum (k + 1) (run (Fm r alpha beta) w xs)
    (-2 ^ 63 ≤ truth ∧ truth < 2 ^ 63) →
      sread ((run (Gm r N alphaW betaW) w ((qr r xs).map (wrap int64_modulus))).getD k zm0) =
        truth := by
  intro truth Hrep
  have h : int64_modulus / 2 = 2 ^ 63 := by decide
  exact wrapped_observation_exact int64_modulus_pos r N alpha beta alphaW betaW (by decide) Ha Hb
    w xs k HN Hk (by rw [h]; exact Hrep)

/-! ## Part B. Exact fragment 2: rationals -/

/-- BladeNumericContract.v `rational_moment_reduction_sound`. -/
theorem rational_moment_reduction_sound {U Y : Type} (r N : ℕ) (alpha beta : U → List ℚ → ℚ)
    (hb : List ℚ → Y) (w : List U) (xs : List ℚ) (HN : xs.length = N) :
    trace (Fm r alpha beta) (fun xs => hb (qr r xs)) w xs =
      trace (Gm r N alpha beta) hb w (qr r xs) :=
  moment_reduction_sound r N alpha beta hb w xs HN

/-! ## Part C. Rounded arithmetic is not a fragment -/

/-- Rocq's `Z.log2`: 0 on the nonpositive integers. -/
def zlog2 (x : ℤ) : ℤ := (Nat.log2 x.toNat : ℤ)

/-- BladeNumericContract.v `rne`: round-to-nearest, ties-to-even, precision `p`, unbounded
exponent, on integer data. -/
def rne (p x : ℤ) : ℤ :=
  let ax := |x|
  let s := 2 ^ (max 0 (zlog2 ax + 1 - p)).toNat
  let q := ax / s
  let rm := ax % s
  let q' := if 2 * rm < s then q
            else if s < 2 * rm then q + 1
            else if q % 2 = 0 then q else q + 1
  Int.sign x * (q' * s)

/-- BladeNumericContract.v `fadd`. -/
def fadd (p x y : ℤ) : ℤ := rne p (x + y)
/-- BladeNumericContract.v `fmul`. -/
def fmul (p x y : ℤ) : ℤ := rne p (x * y)

/-- BladeNumericContract.v `rne_opp`. -/
theorem rne_opp (p x : ℤ) : rne p (-x) = -rne p x := by
  simp only [rne, abs_neg, Int.sign_neg, neg_mul]

theorem zlog2_eq {t : ℤ} {k : ℕ} (h : 2 ^ k ≤ t ∧ t < 2 ^ (k + 1)) : zlog2 t = k := by
  have hk : (0 : ℤ) < 2 ^ k := by positivity
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = n := ⟨t.toNat, by omega⟩
  have h1 : 2 ^ k ≤ n := by exact_mod_cast h.1
  have h2 : n < 2 ^ (k + 1) := by exact_mod_cast h.2
  have h3 : 0 < 2 ^ k := by positivity
  rw [zlog2, Int.toNat_natCast, (Nat.log2_eq_iff (by omega)).2 ⟨h1, h2⟩]

/-- BladeNumericContract.v `rne_exact`: `p` significant bits hold every integer below `2^p`
exactly. -/
theorem rne_exact (p x : ℤ) (Hp : 1 ≤ p) (Hx : |x| < 2 ^ p.toNat) : rne p x = x := by
  have he : max 0 (zlog2 |x| + 1 - p) = 0 := by
    refine max_eq_left ?_
    have : zlog2 |x| < p := by
      rcases eq_or_ne x 0 with rfl | h0
      · exact lt_of_eq_of_lt (by decide) (by omega : (0 : ℤ) < p)
      · have hn : x.natAbs ≠ 0 := Int.natAbs_ne_zero.2 h0
        have hx : x.natAbs < 2 ^ p.toNat := by
          rw [Int.abs_eq_natAbs] at Hx
          exact_mod_cast Hx
        have := (Nat.log2_lt hn).2 hx
        rw [zlog2, Int.abs_eq_natAbs, Int.toNat_natCast]
        omega
    omega
  simp only [rne, he]
  simp [Int.sign_mul_abs]

/-- BladeNumericContract.v `binade_log2`: the binade `[2^p, 2^(p+1))`. -/
theorem binade_log2 (p t : ℤ) (Hp : 1 ≤ p) (Ht : 2 ^ (p - 1).toNat ≤ t ∧ t < 2 ^ p.toNat) (d : ℤ)
    (Hd : 0 ≤ d ∧ d ≤ 1) : zlog2 (2 * t + d) = p := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = k + 1 := ⟨(p - 1).toNat, by omega⟩
  have e1 : ((k : ℤ) + 1 - 1).toNat = k := by omega
  have e2 : ((k : ℤ) + 1).toNat = k + 1 := by omega
  rw [e1, e2] at Ht
  rw [zlog2_eq (k := k + 1)]
  · push_cast; rfl
  · rw [pow_succ] at Ht
    rw [pow_succ _ (k + 1), pow_succ]
    omega

theorem binade_scale (p t d : ℤ) (Hp : 1 ≤ p)
    (Ht : 2 ^ (p - 1).toNat ≤ t ∧ t < 2 ^ p.toNat) (Hd : 0 ≤ d ∧ d ≤ 1) :
    0 < 2 * t + d ∧ (2 : ℤ) ^ (max 0 (zlog2 (2 * t + d) + 1 - p)).toNat = 2 := by
  have h : (0 : ℤ) < 2 ^ (p - 1).toNat := by positivity
  refine ⟨by omega, ?_⟩
  rw [binade_log2 p t Hp Ht d Hd]
  have : (max 0 (p + 1 - p)).toNat = 1 := by omega
  rw [this, pow_one]

/-- BladeNumericContract.v `rne_binade_even`: in the binade `[2^p, 2^(p+1))` the spacing is 2. -/
theorem rne_binade_even (p t : ℤ) (Hp : 1 ≤ p) (Ht : 2 ^ (p - 1).toNat ≤ t ∧ t < 2 ^ p.toNat) :
    rne p (2 * t) = 2 * t := by
  have h := binade_scale p t 0 Hp Ht (by decide)
  rw [add_zero] at h
  simp only [rne, abs_of_pos h.1, Int.sign_eq_one_of_pos h.1, h.2]
  have h1 : 2 * t / 2 = t := by omega
  have h2 : 2 * t % 2 = 0 := by omega
  rw [h1, h2, ite_eq_left (by decide)]
  ring

/-- BladeNumericContract.v `rne_binade_odd`. -/
theorem rne_binade_odd (p t : ℤ) (Hp : 1 ≤ p) (Ht : 2 ^ (p - 1).toNat ≤ t ∧ t < 2 ^ p.toNat) :
    rne p (2 * t + 1) = if t % 2 = 0 then 2 * t else 2 * t + 2 := by
  have h := binade_scale p t 1 Hp Ht (by decide)
  simp only [rne, abs_of_pos h.1, Int.sign_eq_one_of_pos h.1, h.2]
  have h1 : (2 * t + 1) / 2 = t := by omega
  have h2 : (2 * t + 1) % 2 = 1 := by omega
  rw [h1, h2, ite_eq_right (by decide), ite_eq_right (by decide)]
  split <;> ring

/-- BladeNumericContract.v `pow2_split`. -/
theorem pow2_split (p : ℤ) (Hp : 1 ≤ p) : (2 : ℤ) ^ p.toNat = 2 * 2 ^ (p - 1).toNat := by
  rw [← pow_succ']
  congr 1
  omega

theorem pow2_half_mem (p : ℤ) (Hp : 1 ≤ p) :
    (2 : ℤ) ^ (p - 1).toNat ≤ 2 ^ (p - 1).toNat ∧ (2 : ℤ) ^ (p - 1).toNat < 2 ^ p.toNat := by
  have h : (0 : ℤ) < 2 ^ (p - 1).toNat := by positivity
  rw [pow2_split p Hp]
  omega

/-- BladeNumericContract.v `rne_pow2`. -/
theorem rne_pow2 (p : ℤ) (Hp : 1 ≤ p) : rne p (2 ^ p.toNat) = 2 ^ p.toNat := by
  rw [pow2_split p Hp]
  exact rne_binade_even p _ Hp (pow2_half_mem p Hp)

/-- BladeNumericContract.v `rne_tie`: `2^p + 1` lies halfway between `2^p` and `2^p + 2`, and
`2^p` has the even significand. -/
theorem rne_tie (p : ℤ) (Hp : 2 ≤ p) : rne p (2 ^ p.toNat + 1) = 2 ^ p.toNat := by
  rw [pow2_split p (by omega), rne_binade_odd p _ (by omega) (pow2_half_mem p (by omega)), ite_eq_left]
  obtain ⟨k, hk⟩ : ∃ k, (p - 1).toNat = k + 1 := ⟨(p - 2).toNat, by omega⟩
  rw [hk, pow_succ, Int.mul_emod_left]

/-- BladeNumericContract.v `pow2_gt`. -/
theorem pow2_gt (p : ℤ) (Hp : 2 ≤ p) : (4 : ℤ) ≤ 2 ^ p.toNat :=
  calc (4 : ℤ) = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ p.toNat := pow_le_pow_right₀ (by norm_num) (by omega)

/-! Two particles, `a = b = 1`. With `N = 2` there is one summation order up to commutativity, so
no reassociation license changes either side. -/

/-- BladeNumericContract.v `orig2`. -/
def orig2 (p a b x1 x2 : ℤ) : ℤ := fadd p (fadd p (fmul p a x1) b) (fadd p (fmul p a x2) b)
/-- BladeNumericContract.v `red2`. -/
def red2 (p a b x1 x2 : ℤ) : ℤ := fadd p (fmul p a (fadd p x1 x2)) (fmul p 2 b)

/-- BladeNumericContract.v `rounding_breaks_update_original_inexact`. The exact answer is 2. The
original loses it; the reduced form is exact. -/
theorem rounding_breaks_update_original_inexact (p : ℤ) (Hp : 2 ≤ p) :
    orig2 p 1 1 (2 ^ p.toNat) (-2 ^ p.toNat) = 1 ∧
      red2 p 1 1 (2 ^ p.toNat) (-2 ^ p.toNat) = 2 := by
  have h4 := pow2_gt p Hp
  have ex : ∀ x : ℤ, |x| < 2 ^ p.toNat → rne p x = x := fun x => rne_exact p x (by omega)
  simp only [orig2, red2, fadd, fmul, one_mul]
  constructor
  · rw [rne_opp, rne_pow2 p (by omega), rne_tie p Hp,
      ex (-2 ^ p.toNat + 1) (by rw [abs_lt]; omega)]
    rw [show (2 : ℤ) ^ p.toNat + (-2 ^ p.toNat + 1) = 1 by ring]
    exact ex 1 (by rw [abs_lt]; omega)
  · rw [add_neg_cancel, ex 0 (by rw [abs_lt]; omega), ex 0 (by rw [abs_lt]; omega),
      mul_one, ex 2 (by rw [abs_lt]; omega), zero_add, ex 2 (by rw [abs_lt]; omega)]

/-- BladeNumericContract.v `rounding_breaks_update_reduced_inexact`. The exact answer is
`-2^p + 1`. The original is exact; the reduced form loses it. -/
theorem rounding_breaks_update_reduced_inexact (p : ℤ) (Hp : 2 ≤ p) :
    orig2 p 1 1 (-2 ^ p.toNat) (-1) = -2 ^ p.toNat + 1 ∧
      red2 p 1 1 (-2 ^ p.toNat) (-1) = -2 ^ p.toNat + 2 := by
  have h4 := pow2_gt p Hp
  have ex : ∀ x : ℤ, |x| < 2 ^ p.toNat → rne p x = x := fun x => rne_exact p x (by omega)
  simp only [orig2, red2, fadd, fmul, one_mul]
  constructor
  · rw [rne_opp, rne_pow2 p (by omega), ex (-2 ^ p.toNat + 1) (by rw [abs_lt]; omega),
      ex (-1) (by rw [abs_lt]; omega), neg_add_cancel, ex 0 (by rw [abs_lt]; omega), add_zero,
      ex (-2 ^ p.toNat + 1) (by rw [abs_lt]; omega)]
  · rw [show -(2 : ℤ) ^ p.toNat + -1 = -(2 ^ p.toNat + 1) by ring, rne_opp, rne_tie p Hp, rne_opp,
      rne_pow2 p (by omega), mul_one, ex 2 (by rw [abs_lt]; omega),
      ex (-2 ^ p.toNat + 2) (by rw [abs_lt]; omega)]

/-- BladeNumericContract.v `rounded_update_not_closed`. -/
theorem rounded_update_not_closed (p : ℤ) (Hp : 2 ≤ p) :
    ∃ a b x1 x2, orig2 p a b x1 x2 ≠ red2 p a b x1 x2 := by
  refine ⟨1, 1, 2 ^ p.toNat, -2 ^ p.toNat, ?_⟩
  rw [(rounding_breaks_update_original_inexact p Hp).1,
    (rounding_breaks_update_original_inexact p Hp).2]
  decide

/-! A reassociation license is not a distributivity license. Three particles: every ordering and
parenthesization of the original fold gives one value, every ordering of the reduced form
another. -/

/-- BladeNumericContract.v `orders3`. -/
def orders3 (p y1 y2 y3 : ℤ) : List ℤ :=
  [(y1, y2, y3), (y1, y3, y2), (y2, y1, y3), (y2, y3, y1), (y3, y1, y2), (y3, y2, y1)].flatMap
    fun (u, v, w) => [fadd p (fadd p u v) w, fadd p u (fadd p v w)]

/-- BladeNumericContract.v `orig3`. -/
def orig3 (p a b x1 x2 x3 : ℤ) : List ℤ :=
  orders3 p (fadd p (fmul p a x1) b) (fadd p (fmul p a x2) b) (fadd p (fmul p a x3) b)

/-- BladeNumericContract.v `red3`. -/
def red3 (p a b x1 x2 x3 : ℤ) : List ℤ :=
  (orders3 p x1 x2 x3).flatMap fun S =>
    [fadd p (fmul p a S) (fmul p 3 b), fadd p (fmul p 3 b) (fmul p a S)]

/-- BladeNumericContract.v `disjointb`. -/
def disjointb (l1 l2 : List ℤ) : Bool := l1.all fun v => !(l2.any fun w => v == w)

/-- BladeNumericContract.v `disjointb_sound`. -/
theorem disjointb_sound (l1 l2 : List ℤ) (H : disjointb l1 l2 = true) (v : ℤ) (H1 : v ∈ l1) :
    v ∉ l2 := by
  intro H2
  have h := List.all_eq_true.1 H v H1
  rw [Bool.not_eq_true', List.any_eq_false] at h
  exact h v H2 (beq_self_eq_true v)

/-- BladeNumericContract.v `no_ordering_recovers_the_reduced_value`: binary32, binary64, x87
extended, binary128. -/
theorem no_ordering_recovers_the_reduced_value (p : ℤ) (Hp : p ∈ [(24 : ℤ), 53, 64, 113]) (v : ℤ)
    (Hv : v ∈ orig3 p 1 1 1 3 (2 ^ p.toNat)) : v ∉ red3 p 1 1 1 3 (2 ^ p.toNat) := by
  refine disjointb_sound _ _ ?_ v Hv
  have h : ∀ q ∈ [(24 : ℤ), 53, 64, 113],
      disjointb (orig3 q 1 1 1 3 (2 ^ q.toNat)) (red3 q 1 1 1 3 (2 ^ q.toNat)) = true := by
    decide +kernel
  exact h p Hp

end Blade.NumericContract
