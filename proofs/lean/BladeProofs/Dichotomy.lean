module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Ring
public import BladeProofs.Basic

@[expose] public section

/-!
# BladeDichotomy.v: the r ≥ 3 storage dichotomy, at r = 3

Part A: an explicit nonzero slot-pair-symmetric integer tensor whose symmetric and alternating
components both vanish. Part B: no two weight functions over any commutative ring with `1 ≠ 0`
reconstruct every symmetric tensor from two scalars per canonical cell. Part C: the
six-component scheme reconstructs everywhere, its isotypic form reads through integer irrep
matrices, and the repaired store is lossless in count.

Encoding: the abstract ring of Part B, given in Rocq by a `ring_theory` record on explicit
operations, is a Mathlib `CommRing R`, and `r1 <> r0` is `(1 : R) ≠ 0`. `nth k l 0` is
`l.getD k 0`; `forallb`/`existsb` are `List.all`/`List.any`; `fold_right Z.add 0` and
`fold_right Nat.add 0` are `List.sum`; the 4-tuple `M2` is Lean's right-nested product; the
componentwise Boolean comparison of `stdmat_is_rep` is equality of tuples; the local binomial
`Cb` is `Nat.choose`. The computed pins are kernel computations.
-/

namespace Blade.Dichotomy

/-- BladeDichotomy.v `perms3`: the six permutations of three points, as image lists. -/
def perms3 : List (List ℕ) := [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]

/-- BladeDichotomy.v `pact`: `pact p l` places `l`'s `p[k]`-th entry at position `k`. -/
def pact (p l : List ℕ) : List ℕ := p.map fun k => l.getD k 0

/-- BladeDichotomy.v `nleqb`: Boolean equality of lists of naturals. -/
def nleqb : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: a, y :: b => Nat.beq x y && nleqb a b
  | _, _ => false

/-- BladeDichotomy.v `nleqb_eq`. -/
theorem nleqb_eq : ∀ a b : List ℕ, nleqb a b = true → a = b := by
  intro a
  induction a with
  | nil =>
    intro b h
    cases b with
    | nil => rfl
    | cons y b => exact absurd h (by simp [nleqb])
  | cons x a ih =>
    intro b h
    cases b with
    | nil => exact absurd h (by simp [nleqb])
    | cons y b =>
      simp only [nleqb, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, ih b h.2]

/-- BladeDichotomy.v `sgn3`: the sign, by table. -/
def sgn3 (p : List ℕ) : ℤ :=
  if nleqb p [0, 1, 2] then 1 else if nleqb p [1, 2, 0] then 1
  else if nleqb p [2, 0, 1] then 1 else -1

/-- BladeDichotomy.v `pmul`: composition, "first `b`, then `a`" on positions. -/
def pmul (a b : List ℕ) : List ℕ := pact b a

/-- BladeDichotomy.v `pinv`: the inverse, by table. -/
def pinv (p : List ℕ) : List ℕ :=
  if nleqb p [1, 2, 0] then [2, 0, 1]
  else if nleqb p [2, 0, 1] then [1, 2, 0]
  else p

/-- BladeDichotomy.v `pact_pact`. -/
theorem pact_pact :
    (perms3.all fun a => perms3.all fun b =>
      nleqb (pact a (pact b [3, 4, 5])) (pact (pmul b a) [3, 4, 5])) = true := by
  decide +kernel

/-- BladeDichotomy.v `pinv_correct`. -/
theorem pinv_correct :
    (perms3.all fun p =>
      nleqb (pmul p (pinv p)) [0, 1, 2] && nleqb (pmul (pinv p) p) [0, 1, 2]) = true := by
  decide +kernel

/-- BladeDichotomy.v `sgn3_multiplicative`. -/
theorem sgn3_multiplicative :
    (perms3.all fun a => perms3.all fun b =>
      decide (sgn3 (pmul a b) = sgn3 a * sgn3 b)) = true := by
  decide +kernel

/-- BladeDichotomy.v `sort3`: sort a 3-list by min, mid, max. -/
def sort3 (l : List ℕ) : List ℕ :=
  match l with
  | [a, b, c] => [min a (min b c), a + b + c - min a (min b c) - max a (max b c),
      max a (max b c)]
  | _ => l

/-- BladeDichotomy.v `diagact`: the diagonal action on a 6-list, permuting the three
slot-pairs jointly. -/
def diagact (p x : List ℕ) : List ℕ :=
  match x with
  | [i0, i1, i2, j0, j1, j2] => pact p [i0, i1, i2] ++ pact p [j0, j1, j2]
  | _ => x

/-- BladeDichotomy.v `lonact`: permute the second block alone. -/
def lonact (p x : List ℕ) : List ℕ :=
  match x with
  | [i0, i1, i2, j0, j1, j2] => [i0, i1, i2] ++ pact p [j0, j1, j2]
  | _ => x

/-- BladeDichotomy.v `cells6`: all 6-tuples over `[0, n)`. -/
def cells6 (n : ℕ) : List (List ℕ) :=
  (List.range' 0 n).flatMap fun a => (List.range' 0 n).flatMap fun b =>
    (List.range' 0 n).flatMap fun c => (List.range' 0 n).flatMap fun d =>
      (List.range' 0 n).flatMap fun e => (List.range' 0 n).map fun f => [a, b, c, d, e, f]

/-- BladeDichotomy.v `cells6_2_card`. -/
theorem cells6_2_card : (cells6 2).length = 64 := by decide +kernel

/-- BladeDichotomy.v `cells6_3_card`. -/
theorem cells6_3_card : (cells6 3).length = 729 := by decide +kernel

/-- BladeDichotomy.v `diag_symb`: slot-pair symmetry over the finite domain, as a Boolean. -/
def diag_symb (n : ℕ) (T : List ℕ → ℤ) : Bool :=
  (cells6 n).all fun x => perms3.all fun p => decide (T (diagact p x) = T x)

/-- BladeDichotomy.v `paircodes`: the sorted pair-codes `2 * i + j`. -/
def paircodes (x : List ℕ) : List ℕ :=
  match x with
  | [i0, i1, i2, j0, j1, j2] => sort3 [2 * i0 + j0, 2 * i1 + j1, 2 * i2 + j2]
  | _ => []

/-- BladeDichotomy.v `wT`: the witness tensor at extent 2. -/
def wT (x : List ℕ) : ℤ :=
  if nleqb (paircodes x) [0, 0, 3] then -2
  else if nleqb (paircodes x) [0, 1, 2] then 1
  else 0

/-- BladeDichotomy.v `wPsym`. -/
def wPsym (x : List ℕ) : ℤ := (perms3.map fun p => wT (lonact p x)).sum

/-- BladeDichotomy.v `wQalt`. -/
def wQalt (x : List ℕ) : ℤ := (perms3.map fun p => sgn3 p * wT (lonact p x)).sum

/-- BladeDichotomy.v `witness_symmetric`. -/
theorem witness_symmetric : diag_symb 2 wT = true := by decide +kernel

/-- BladeDichotomy.v `witness_nonzero`. -/
theorem witness_nonzero : wT [0, 0, 1, 0, 0, 1] = -2 := by decide +kernel

/-- BladeDichotomy.v `witness_components_vanish`. -/
theorem witness_components_vanish :
    ((cells6 2).all fun x => decide (wPsym x = 0) && decide (wQalt x = 0)) = true := by
  decide +kernel

/-- BladeDichotomy.v `naive_split_confuses_witness_with_zero`: the witness is nonzero, yet both
stored components vanish at every index. -/
theorem naive_split_confuses_witness_with_zero :
    wT [0, 0, 1, 0, 0, 1] ≠ 0 ∧ ∀ x, x ∈ cells6 2 → wPsym x = 0 ∧ wQalt x = 0 := by
  refine ⟨by rw [witness_nonzero]; decide, fun x hx => ?_⟩
  have h := List.all_eq_true.mp witness_components_vanish x hx
  simpa using h

/-- BladeDichotomy.v `paircodes3`: the sorted pair-codes `3 * i + j`. -/
def paircodes3 (x : List ℕ) : List ℕ :=
  match x with
  | [i0, i1, i2, j0, j1, j2] => sort3 [3 * i0 + j0, 3 * i1 + j1, 3 * i2 + j2]
  | _ => []

/-- BladeDichotomy.v `TA`: the indicator of the orbit of `(id, id)`. -/
def TA (x : List ℕ) : ℤ := if nleqb (paircodes3 x) [0, 4, 8] then 1 else 0

/-- BladeDichotomy.v `TB`: the indicator of the orbit of `(id, (01))`. -/
def TB (x : List ℕ) : ℤ := if nleqb (paircodes3 x) [1, 3, 8] then 1 else 0

/-- BladeDichotomy.v `TC`: the indicator of the orbit of `(id, (012))`. -/
def TC (x : List ℕ) : ℤ := if nleqb (paircodes3 x) [1, 5, 6] then 1 else 0

/-- BladeDichotomy.v `indicators_symmetric`. -/
theorem indicators_symmetric :
    (diag_symb 3 TA && (diag_symb 3 TB && diag_symb 3 TC)) = true := by
  decide +kernel

/-- BladeDichotomy.v `fib`. -/
def fib (t : List ℕ) : List ℕ := [0, 1, 2] ++ t

/-- BladeDichotomy.v `indicator_matrix_is_identity`. -/
theorem indicator_matrix_is_identity :
    TA (fib [0, 1, 2]) = 1 ∧ TA (fib [1, 0, 2]) = 0 ∧ TA (fib [1, 2, 0]) = 0 ∧
      TB (fib [0, 1, 2]) = 0 ∧ TB (fib [1, 0, 2]) = 1 ∧ TB (fib [1, 2, 0]) = 0 ∧
      TC (fib [0, 1, 2]) = 0 ∧ TC (fib [1, 0, 2]) = 0 ∧ TC (fib [1, 2, 0]) = 1 := by
  decide +kernel

/-- BladeDichotomy.v `emb`: embed the 0/1 tensor values in the ring. -/
def emb {R : Type} [CommRing R] (z : ℤ) : R := if z = 0 then 0 else 1

/-- BladeDichotomy.v `det3_span2`: the determinant of three rows that each lie in the span of
two vectors vanishes. -/
theorem det3_span2 {R : Type} [CommRing R] (a1 b1 a2 b2 a3 b3 u1 v1 u2 v2 u3 v3 : R) :
    (u1 * a1 + v1 * b1) *
          ((u2 * a2 + v2 * b2) * (u3 * a3 + v3 * b3) -
            (u3 * a2 + v3 * b2) * (u2 * a3 + v2 * b3)) -
        (u2 * a1 + v2 * b1) *
          ((u1 * a2 + v1 * b2) * (u3 * a3 + v3 * b3) -
            (u3 * a2 + v3 * b2) * (u1 * a3 + v1 * b3)) +
      (u3 * a1 + v3 * b1) *
        ((u1 * a2 + v1 * b2) * (u2 * a3 + v2 * b3) -
          (u2 * a2 + v2 * b2) * (u1 * a3 + v1 * b3)) = 0 := by
  ring

/-- BladeDichotomy.v `width2_scalar_access_refuted`: over any commutative ring with `1 ≠ 0`,
no pair of weight functions reconstructs every symmetric 0/1 tensor from two stored scalars
across the fiber of the free cell. -/
theorem width2_scalar_access_refuted {R : Type} [CommRing R] (one_neq_zero : (1 : R) ≠ 0)
    (eps1 eps2 : List ℕ → List ℕ → R)
    (sound : ∀ T : List ℕ → ℤ, diag_symb 3 T = true →
      ∃ p q : R, ∀ s t, s ∈ perms3 → t ∈ perms3 →
        emb (T (pact s [0, 1, 2] ++ pact t [0, 1, 2])) = eps1 s t * p + eps2 s t * q) :
    False := by
  have hsyms := indicators_symmetric
  simp only [Bool.and_eq_true] at hsyms
  obtain ⟨hsA, hsB, hsC⟩ := hsyms
  obtain ⟨pA, qA, EA⟩ := sound TA hsA
  obtain ⟨pB, qB, EB⟩ := sound TB hsB
  obtain ⟨pC, qC, EC⟩ := sound TC hsC
  have hid : [0, 1, 2] ∈ perms3 := by decide
  have ht : [1, 0, 2] ∈ perms3 := by decide
  have hc : [1, 2, 0] ∈ perms3 := by decide
  have e1 : emb (R := R) 1 = 1 := by simp [emb]
  have e0 : emb (R := R) 0 = 0 := by simp [emb]
  have E11 := EA _ _ hid hid
  have E12 := EA _ _ hid ht
  have E13 := EA _ _ hid hc
  have E21 := EB _ _ hid hid
  have E22 := EB _ _ hid ht
  have E23 := EB _ _ hid hc
  have E31 := EC _ _ hid hid
  have E32 := EC _ _ hid ht
  have E33 := EC _ _ hid hc
  rw [show TA (pact [0, 1, 2] [0, 1, 2] ++ pact [0, 1, 2] [0, 1, 2]) = 1 from by decide +kernel,
    e1] at E11
  rw [show TA (pact [0, 1, 2] [0, 1, 2] ++ pact [1, 0, 2] [0, 1, 2]) = 0 from by decide +kernel,
    e0] at E12
  rw [show TA (pact [0, 1, 2] [0, 1, 2] ++ pact [1, 2, 0] [0, 1, 2]) = 0 from by decide +kernel,
    e0] at E13
  rw [show TB (pact [0, 1, 2] [0, 1, 2] ++ pact [0, 1, 2] [0, 1, 2]) = 0 from by decide +kernel,
    e0] at E21
  rw [show TB (pact [0, 1, 2] [0, 1, 2] ++ pact [1, 0, 2] [0, 1, 2]) = 1 from by decide +kernel,
    e1] at E22
  rw [show TB (pact [0, 1, 2] [0, 1, 2] ++ pact [1, 2, 0] [0, 1, 2]) = 0 from by decide +kernel,
    e0] at E23
  rw [show TC (pact [0, 1, 2] [0, 1, 2] ++ pact [0, 1, 2] [0, 1, 2]) = 0 from by decide +kernel,
    e0] at E31
  rw [show TC (pact [0, 1, 2] [0, 1, 2] ++ pact [1, 0, 2] [0, 1, 2]) = 0 from by decide +kernel,
    e0] at E32
  rw [show TC (pact [0, 1, 2] [0, 1, 2] ++ pact [1, 2, 0] [0, 1, 2]) = 1 from by decide +kernel,
    e1] at E33
  have H0 := det3_span2 pA qA pB qB pC qC (eps1 [0, 1, 2] [0, 1, 2]) (eps2 [0, 1, 2] [0, 1, 2])
    (eps1 [0, 1, 2] [1, 0, 2]) (eps2 [0, 1, 2] [1, 0, 2]) (eps1 [0, 1, 2] [1, 2, 0])
    (eps2 [0, 1, 2] [1, 2, 0])
  rw [← E11, ← E12, ← E13, ← E21, ← E22, ← E23, ← E31, ← E32, ← E33] at H0
  exact one_neq_zero (by simpa using H0)

/-- BladeDichotomy.v `width2_refuted_over_Z`: the instance at the integers. -/
theorem width2_refuted_over_Z (eps1 eps2 : List ℕ → List ℕ → ℤ)
    (h : ∀ T : List ℕ → ℤ, diag_symb 3 T = true →
      ∃ p q : ℤ, ∀ s t, s ∈ perms3 → t ∈ perms3 →
        emb (R := ℤ) (T (pact s [0, 1, 2] ++ pact t [0, 1, 2])) = eps1 s t * p + eps2 s t * q) :
    False :=
  width2_scalar_access_refuted (R := ℤ) (by decide) eps1 eps2 h

/-- BladeDichotomy.v `Tcyc2`. -/
theorem Tcyc2 {V : Type} (T : List ℕ → V)
    (Tcyc : ∀ i0 i1 i2 j0 j1 j2 : ℕ, T [i1, i2, i0, j1, j2, j0] = T [i0, i1, i2, j0, j1, j2])
    (i0 i1 i2 j0 j1 j2 : ℕ) : T [i2, i0, i1, j2, j0, j1] = T [i0, i1, i2, j0, j1, j2] := by
  rw [Tcyc, Tcyc]

/-- BladeDichotomy.v `Tswap02`. -/
theorem Tswap02 {V : Type} (T : List ℕ → V)
    (Tswap : ∀ i0 i1 i2 j0 j1 j2 : ℕ, T [i1, i0, i2, j1, j0, j2] = T [i0, i1, i2, j0, j1, j2])
    (Tcyc : ∀ i0 i1 i2 j0 j1 j2 : ℕ, T [i1, i2, i0, j1, j2, j0] = T [i0, i1, i2, j0, j1, j2])
    (i0 i1 i2 j0 j1 j2 : ℕ) : T [i2, i1, i0, j2, j1, j0] = T [i0, i1, i2, j0, j1, j2] := by
  rw [Tcyc, Tswap]
  exact Tcyc2 T Tcyc _ _ _ _ _ _

/-- BladeDichotomy.v `Tswap12`. -/
theorem Tswap12 {V : Type} (T : List ℕ → V)
    (Tswap : ∀ i0 i1 i2 j0 j1 j2 : ℕ, T [i1, i0, i2, j1, j0, j2] = T [i0, i1, i2, j0, j1, j2])
    (Tcyc : ∀ i0 i1 i2 j0 j1 j2 : ℕ, T [i1, i2, i0, j1, j2, j0] = T [i0, i1, i2, j0, j1, j2])
    (i0 i1 i2 j0 j1 j2 : ℕ) : T [i0, i2, i1, j0, j2, j1] = T [i0, i1, i2, j0, j1, j2] := by
  rw [Tcyc2 T Tcyc, Tswap]
  exact Tcyc _ _ _ _ _ _

/-- BladeDichotomy.v `Tid`. -/
theorem Tid {V : Type} (T : List ℕ → V) (i0 i1 i2 j0 j1 j2 : ℕ) :
    T [i0, i1, i2, j0, j1, j2] = T [i0, i1, i2, j0, j1, j2] := rfl

/-- BladeDichotomy.v `six_component_access`: the six-component scheme is sound at every index,
free or tied, for values in any type. Read `T` at the index `(pact s a ++ pact t b)` as the
component `pmul t (pinv s)`, in that order. -/
theorem six_component_access {V : Type} (T : List ℕ → V)
    (Tswap : ∀ i0 i1 i2 j0 j1 j2 : ℕ, T [i1, i0, i2, j1, j0, j2] = T [i0, i1, i2, j0, j1, j2])
    (Tcyc : ∀ i0 i1 i2 j0 j1 j2 : ℕ, T [i1, i2, i0, j1, j2, j0] = T [i0, i1, i2, j0, j1, j2])
    (s t : List ℕ) (hs : s ∈ perms3) (ht : t ∈ perms3) (a0 a1 a2 b0 b1 b2 : ℕ) :
    T (pact s [a0, a1, a2] ++ pact t [b0, b1, b2]) =
      T ([a0, a1, a2] ++ pact (pmul t (pinv s)) [b0, b1, b2]) := by
  have hs' : s = [0, 1, 2] ∨ s = [0, 2, 1] ∨ s = [1, 0, 2] ∨ s = [1, 2, 0] ∨ s = [2, 0, 1] ∨
      s = [2, 1, 0] := by simpa [perms3] using hs
  have ht' : t = [0, 1, 2] ∨ t = [0, 2, 1] ∨ t = [1, 0, 2] ∨ t = [1, 2, 0] ∨ t = [2, 0, 1] ∨
      t = [2, 1, 0] := by simpa [perms3] using ht
  rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact Tid T _ _ _ _ _ _
    | exact Tswap _ _ _ _ _ _
    | exact Tcyc _ _ _ _ _ _
    | exact Tcyc2 T Tcyc _ _ _ _ _ _
    | exact Tswap02 T Tswap Tcyc _ _ _ _ _ _
    | exact Tswap12 T Tswap Tcyc _ _ _ _ _ _

/-- BladeDichotomy.v `M2`: a 2 by 2 integer matrix `(m11, m12, m21, m22)`. -/
abbrev M2 : Type := ℤ × ℤ × ℤ × ℤ

/-- BladeDichotomy.v `mmul`. -/
def mmul (A B : M2) : M2 :=
  match A, B with
  | (a11, a12, a21, a22), (b11, b12, b21, b22) =>
    (a11 * b11 + a12 * b21, a11 * b12 + a12 * b22, a21 * b11 + a22 * b21, a21 * b12 + a22 * b22)

/-- BladeDichotomy.v `mtr`. -/
def mtr (A : M2) : ℤ :=
  match A with
  | (a11, _, _, a22) => a11 + a22

/-- BladeDichotomy.v `stdmat`: the standard representation of `S_3` on the root lattice basis,
with integer matrices. -/
def stdmat (p : List ℕ) : M2 :=
  if nleqb p [0, 1, 2] then (1, 0, 0, 1)
  else if nleqb p [0, 2, 1] then (1, 0, 1, -1)
  else if nleqb p [1, 0, 2] then (-1, 1, 0, 1)
  else if nleqb p [1, 2, 0] then (0, -1, 1, -1)
  else if nleqb p [2, 0, 1] then (-1, 1, -1, 0)
  else (0, -1, -1, 0)

/-- BladeDichotomy.v `stdmat_is_rep`. -/
theorem stdmat_is_rep :
    (perms3.all fun a => perms3.all fun b =>
      decide (mmul (stdmat a) (stdmat b) = stdmat (pmul a b))) = true := by
  decide +kernel

/-- BladeDichotomy.v `std_characters`. -/
theorem std_characters : (perms3.map fun p => mtr (stdmat p)) = [2, 0, 0, -1, -1, 0] := by
  decide +kernel

/-- BladeDichotomy.v `fourier_orthogonality_S3`: column orthogonality, division-free. -/
theorem fourier_orthogonality_S3 :
    (perms3.all fun mu => perms3.all fun nu =>
      decide (1 + sgn3 (pmul (pinv mu) nu) * 1 + 2 * mtr (stdmat (pmul (pinv mu) nu)) =
        if nleqb mu nu then 6 else 0)) = true := by
  decide +kernel

/-- BladeDichotomy.v `read`: the isotypic access rule. The six values `g` at
`e, (12), (01), (012), (021), (02)` are stored as the trivial sum, the sign sum, and the four
integers of the standard block. -/
def read (g0 g1 g2 g3 g4 g5 : ℤ) (mu : List ℕ) : ℤ :=
  match stdmat (pinv mu) with
  | (m11, m12, m21, m22) =>
    (g0 + g1 + g2 + g3 + g4 + g5) + sgn3 mu * (g0 - g1 - g2 + g3 + g4 - g5) +
      2 * (m11 * (g0 * 1 + g1 * 1 + g2 * (-1) + g3 * 0 + g4 * (-1) + g5 * 0) +
        m12 * (g0 * 0 + g1 * 1 + g2 * 0 + g3 * 1 + g4 * (-1) + g5 * (-1)) +
        m21 * (g0 * 0 + g1 * 0 + g2 * 1 + g3 * (-1) + g4 * 1 + g5 * (-1)) +
        m22 * (g0 * 1 + g1 * (-1) + g2 * 1 + g3 * (-1) + g4 * 0 + g5 * 0))

/-- BladeDichotomy.v `isotypic_access_r3`: `6 * g_mu` is read back from the three isotypic
blocks, with the 6 exhibited. -/
theorem isotypic_access_r3 (g0 g1 g2 g3 g4 g5 : ℤ) :
    read g0 g1 g2 g3 g4 g5 [0, 1, 2] = 6 * g0 ∧ read g0 g1 g2 g3 g4 g5 [0, 2, 1] = 6 * g1 ∧
      read g0 g1 g2 g3 g4 g5 [1, 0, 2] = 6 * g2 ∧ read g0 g1 g2 g3 g4 g5 [1, 2, 0] = 6 * g3 ∧
      read g0 g1 g2 g3 g4 g5 [2, 0, 1] = 6 * g4 ∧ read g0 g1 g2 g3 g4 g5 [2, 1, 0] = 6 * g5 := by
  have m0 : stdmat (pinv [0, 1, 2]) = (1, 0, 0, 1) := by decide +kernel
  have m1 : stdmat (pinv [0, 2, 1]) = (1, 0, 1, -1) := by decide +kernel
  have m2 : stdmat (pinv [1, 0, 2]) = (-1, 1, 0, 1) := by decide +kernel
  have m3 : stdmat (pinv [1, 2, 0]) = (-1, 1, -1, 0) := by decide +kernel
  have m4 : stdmat (pinv [2, 0, 1]) = (0, -1, 1, -1) := by decide +kernel
  have m5 : stdmat (pinv [2, 1, 0]) = (0, -1, -1, 0) := by decide +kernel
  have s0 : sgn3 [0, 1, 2] = 1 := by decide +kernel
  have s1 : sgn3 [0, 2, 1] = -1 := by decide +kernel
  have s2 : sgn3 [1, 0, 2] = -1 := by decide +kernel
  have s3 : sgn3 [1, 2, 0] = 1 := by decide +kernel
  have s4 : sgn3 [2, 0, 1] = 1 := by decide +kernel
  have s5 : sgn3 [2, 1, 0] = -1 := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [read, m0, s0]
    ring
  · simp only [read, m1, s1]
    ring
  · simp only [read, m2, s2]
    ring
  · simp only [read, m3, s3]
    ring
  · simp only [read, m4, s4]
    ring
  · simp only [read, m5, s5]
    ring

/-- BladeDichotomy.v `sorted3`: the sorted 3-tuples over `[0, n)`. -/
def sorted3 (n : ℕ) : List (List ℕ) :=
  (List.range' 0 n).flatMap fun a => (List.range' a (n - a)).flatMap fun b =>
    (List.range' b (n - b)).map fun c => [a, b, c]

/-- BladeDichotomy.v `stab`: the stabilizer of a 3-list. -/
def stab (l : List ℕ) : List (List ℕ) := perms3.filter fun p => nleqb (pact p l) l

/-- BladeDichotomy.v `idx_of`: the index of a permutation in a list. -/
def idx_of (p : List ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | q :: l => if nleqb p q then 0 else idx_of p l + 1

/-- BladeDichotomy.v `insert_nat`. -/
def insert_nat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: l => if Nat.ble x y then x :: y :: l else y :: insert_nat x l

/-- BladeDichotomy.v `sort_nat`: insertion sort. -/
def sort_nat : List ℕ → List ℕ
  | [] => []
  | x :: l => insert_nat x (sort_nat l)

/-- BladeDichotomy.v `dedup_nat`: remove adjacent duplicates. -/
def dedup_nat : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: y :: l => if Nat.beq x y then dedup_nat (y :: l) else x :: dedup_nat (y :: l)

/-- BladeDichotomy.v `dcoset`: the double coset of `mu`, named by the sorted, deduplicated
index set of `{a * mu * b}`. -/
def dcoset (alpha beta : List (List ℕ)) (mu : List ℕ) : List ℕ :=
  dedup_nat (sort_nat
    (alpha.flatMap fun a => beta.map fun b => idx_of (pmul a (pmul mu b)) perms3))

/-- BladeDichotomy.v `dedup_ll`. -/
def dedup_ll : List (List ℕ) → List (List ℕ)
  | [] => []
  | x :: l => if l.any (nleqb x) then dedup_ll l else x :: dedup_ll l

/-- BladeDichotomy.v `ndc`: the number of double cosets. -/
def ndc (alpha beta : List (List ℕ)) : ℕ := (dedup_ll (perms3.map (dcoset alpha beta))).length

/-- BladeDichotomy.v `dc_sum`. -/
def dc_sum (nL nM : ℕ) : ℕ :=
  ((sorted3 nL).flatMap fun a => (sorted3 nM).map fun b => ndc (stab a) (stab b)).sum

/-- BladeDichotomy.v `orbit_name`: the sorted pair-code list at extent `n`, a complete orbit
name. -/
def orbit_name (n : ℕ) (x : List ℕ) : List ℕ :=
  match x with
  | [i0, i1, i2, j0, j1, j2] => sort3 [n * i0 + j0, n * i1 + j1, n * i2 + j2]
  | _ => []

/-- BladeDichotomy.v `orbit_count'`. -/
def orbit_count' (n : ℕ) : ℕ := (dedup_ll ((cells6 n).map (orbit_name n))).length

/-- BladeDichotomy.v `Cb`: the binomial coefficient. It is `Nat.choose`. -/
abbrev Cb (n k : ℕ) : ℕ := Nat.choose n k

/-- BladeDichotomy.v `cell_accounting_2_2`. -/
theorem cell_accounting_2_2 : dc_sum 2 2 = 20 ∧ orbit_count' 2 = 20 ∧ Cb 6 3 = 20 := by
  decide +kernel

/-- BladeDichotomy.v `cell_accounting_3_3`: the repaired store holds exactly
`dim Sym^3(V ⊗ W)` numbers at extents `(3, 3)`. -/
theorem cell_accounting_3_3 : dc_sum 3 3 = 165 ∧ orbit_count' 3 = 165 ∧ Cb 11 3 = 165 := by
  decide +kernel

end Blade.Dichotomy
