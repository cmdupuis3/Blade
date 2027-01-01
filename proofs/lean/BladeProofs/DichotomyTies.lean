module

public import Mathlib.Tactic.Ring
public import BladeProofs.Dichotomy
public import BladeProofs.FiniteChecks

@[expose] public section

/-!
# BladeDichotomyTies.v: the dichotomy below the free cell, at extents (2, 2) and (2, 3)

Part A: of the 4096 two-dimensional tie-breaking rules at extent 2, exactly four have disjoint
sorter sets in both dimensions, and they are the parity-graded ones. Part B: a rule that lets a
001-type and a 011-type tuple share a sorter admits no width-2 scheme at (3,2,2) and no width-3
scheme at (3,2,3), over any commutative ring with `1 ≠ 0`. Part C: under the parity-graded
rules the counting bound is attained.

Encoding: as in `BladeProofs.Dichotomy`, the `ring_theory` record is a Mathlib `CommRing`;
`firstn`/`skipn` are `List.take`/`List.drop`; `hd d l` is `l.headD d`; `list_prod` is
`List.product`; `implb a b` is `!a || b`; a destructuring `let '(a, b, c) := p` is written with
projections. The computed pins are kernel computations.
-/

namespace Blade.DichotomyTies

open Blade.FiniteChecks

open Blade.Dichotomy

/-- BladeDichotomyTies.v `lat`. -/
def lat (x : List ℕ) : List ℕ := x.take 3

/-- BladeDichotomyTies.v `lon`. -/
def lon (x : List ℕ) : List ℕ := x.drop 3

/-- BladeDichotomyTies.v `inb`: Boolean membership. -/
def inb (x : List ℕ) (l : List (List ℕ)) : Bool := l.any (nleqb x)

/-- BladeDichotomyTies.v `inb_In`. -/
theorem inb_In (x : List ℕ) (l : List (List ℕ)) (h : inb x l = true) : x ∈ l := by
  obtain ⟨y, hy, heq⟩ := List.any_eq_true.mp h
  rw [nleqb_eq x y heq]
  exact hy

/-- BladeDichotomyTies.v `nleqb_refl`. -/
theorem nleqb_refl : ∀ l : List ℕ, nleqb l l = true := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => simp [nleqb, ih]

/-- BladeDichotomyTies.v `is_const`. -/
def is_const (l : List ℕ) : Bool :=
  match l with
  | [a, b, c] => Nat.beq a b && Nat.beq b c
  | _ => false

/-- BladeDichotomyTies.v `sorters`: the permutations that sort a tuple. -/
def sorters (i : List ℕ) : List (List ℕ) := perms3.filter fun p => nleqb (pact p i) (sort3 i)

/-- BladeDichotomyTies.v `sorters_rule`: the sorters under a parity-graded rule; constant
tuples are unconstrained. -/
def sorters_rule (sig : Bool) (i : List ℕ) : List (List ℕ) :=
  perms3.filter fun p =>
    nleqb (pact p i) (sort3 i) &&
      (if is_const i then true
       else if nleqb (sort3 i) [0, 0, 1] then decide (sgn3 p = if sig then 1 else -1)
       else decide (sgn3 p = if sig then -1 else 1))

/-- BladeDichotomyTies.v `type001`. -/
def type001 : List (List ℕ) := [[0, 0, 1], [0, 1, 0], [1, 0, 0]]

/-- BladeDichotomyTies.v `type011`. -/
def type011 : List (List ℕ) := [[0, 1, 1], [1, 0, 1], [1, 1, 0]]

/-- BladeDichotomyTies.v `choices`: a one-dimension choice is a list of six sorters, one per
tuple of `type001 ++ type011`. -/
def choices : List (List (List ℕ)) :=
  (type001 ++ type011).foldr (fun i acc => (sorters i).flatMap fun s => acc.map (List.cons s))
    [[]]

/-- BladeDichotomyTies.v `R001`. -/
def R001 (ch : List (List ℕ)) : List (List ℕ) := ch.take 3

/-- BladeDichotomyTies.v `R011`. -/
def R011 (ch : List (List ℕ)) : List (List ℕ) := ch.drop 3

/-- BladeDichotomyTies.v `disjoint`. -/
def disjoint (ch : List (List ℕ)) : Bool := (R001 ch).all fun s => !(inb s (R011 ch))

/-- BladeDichotomyTies.v `all_sign`. -/
def all_sign (z : ℤ) (l : List (List ℕ)) : Bool := l.all fun p => decide (sgn3 p = z)

/-- BladeDichotomyTies.v `parity_graded`. -/
def parity_graded (ch : List (List ℕ)) : Bool :=
  (all_sign 1 (R001 ch) && all_sign (-1) (R011 ch)) ||
    (all_sign (-1) (R001 ch) && all_sign 1 (R011 ch))

/-- BladeDichotomyTies.v `choiceE`: 001-type tuples sorted by even permutations. -/
def choiceE : List (List ℕ) :=
  [[0, 1, 2], [2, 0, 1], [1, 2, 0], [0, 2, 1], [1, 0, 2], [2, 1, 0]]

/-- BladeDichotomyTies.v `choiceO`: 001-type tuples sorted by odd permutations. -/
def choiceO : List (List ℕ) :=
  [[1, 0, 2], [0, 2, 1], [2, 1, 0], [0, 1, 2], [1, 2, 0], [2, 0, 1]]

/-- BladeDichotomyTies.v `choices_count`. -/
theorem choices_count : choices.length = 64 := by decide +kernel

/-- BladeDichotomyTies.v `choices_valid`: every choice is a valid tie-break. -/
theorem choices_valid :
    (choices.all fun ch => (List.range' 0 6).all fun k =>
      nleqb (pact (ch.getD k []) ((type001 ++ type011).getD k []))
        (sort3 ((type001 ++ type011).getD k []))) = true := by
  decide +kernel

/-- BladeDichotomyTies.v `disjoint_choices_are_parity_graded`. -/
theorem disjoint_choices_are_parity_graded :
    choices.filter disjoint = [choiceE, choiceO] ∧
      choices.filter parity_graded = [choiceE, choiceO] := by
  decide +kernel

/-- BladeDichotomyTies.v `four_of_4096`: of the 4096 two-dimensional rules exactly four have
both dimensions disjoint. -/
theorem four_of_4096 :
    (choices ×ˢ choices).length = 4096 ∧
      ((choices ×ˢ choices).filter fun lm => disjoint lm.1 && disjoint lm.2) =
        [(choiceE, choiceE), (choiceE, choiceO), (choiceO, choiceE), (choiceO, choiceO)] := by
  decide +kernel

/-- BladeDichotomyTies.v `parity_graded_sets`: the parity-graded sorter sets are the two cosets
of `A_3`. -/
theorem parity_graded_sets :
    R001 choiceE = [[0, 1, 2], [2, 0, 1], [1, 2, 0]] ∧
      R011 choiceE = [[0, 2, 1], [1, 0, 2], [2, 1, 0]] ∧
      R001 choiceO = [[1, 0, 2], [0, 2, 1], [2, 1, 0]] ∧
      R011 choiceO = [[0, 1, 2], [1, 2, 0], [2, 0, 1]] := by
  decide +kernel

/-- BladeDichotomyTies.v `chi1`: the indicator of the orbit named `[0, 0, 3]`. -/
def chi1 (x : List ℕ) : ℤ := if nleqb (orbit_name 2 x) [0, 0, 3] then 1 else 0

/-- BladeDichotomyTies.v `chi2`: the indicator of the orbit named `[1, 2, 2]`. -/
def chi2 (x : List ℕ) : ℤ := if nleqb (orbit_name 2 x) [1, 2, 2] then 1 else 0

/-- BladeDichotomyTies.v `one`: the constant tensor. -/
def one (_x : List ℕ) : ℤ := 1

/-- BladeDichotomyTies.v `cert3_tensors_symmetric`. -/
theorem cert3_tensors_symmetric :
    (diag_symb 2 chi1 && (diag_symb 2 chi2 && diag_symb 2 one)) = true := by
  decide +kernel

/-- BladeDichotomyTies.v `cert3`: the certificate for a shared lat sorter at (3,2,2). -/
def cert3 (i0 i0' ja jb jc : List ℕ) : Bool :=
  inb (i0 ++ ja) (cells6 2) &&
    inb (i0 ++ jb) (cells6 2) &&
    inb (i0 ++ jc) (cells6 2) &&
    inb (i0' ++ ja) (cells6 2) &&
    inb (i0' ++ jb) (cells6 2) &&
    inb (i0' ++ jc) (cells6 2) &&
    nleqb (lat (i0 ++ ja)) i0 &&
    nleqb (lat (i0 ++ jb)) i0 &&
    nleqb (lat (i0 ++ jc)) i0 &&
    nleqb (lon (i0 ++ ja)) ja &&
    nleqb (lon (i0 ++ jb)) jb &&
    nleqb (lon (i0 ++ jc)) jc &&
    nleqb (lat (i0' ++ ja)) i0' &&
    nleqb (lat (i0' ++ jb)) i0' &&
    nleqb (lat (i0' ++ jc)) i0' &&
    nleqb (lon (i0' ++ ja)) ja &&
    nleqb (lon (i0' ++ jb)) jb &&
    nleqb (lon (i0' ++ jc)) jc &&
    nleqb (sort3 i0) [0, 0, 1] &&
    nleqb (sort3 i0') [0, 1, 1] &&
    nleqb (sort3 ja) [0, 0, 1] &&
    nleqb (sort3 jb) [0, 0, 1] &&
    nleqb (sort3 jc) [0, 0, 1] &&
    decide (chi1 (i0 ++ ja) = 1) &&
    decide (chi1 (i0 ++ jb) = 0) &&
    decide (chi1 (i0 ++ jc) = 0) &&
    decide (chi2 (i0' ++ ja) = 0) &&
    decide (chi2 (i0' ++ jb) = 1) &&
    decide (chi2 (i0' ++ jc) = 0)

/-- BladeDichotomyTies.v `pick3`: the certificate chosen from the overlap. -/
def pick3 (i0 i0' : List ℕ) : List ℕ × List ℕ × List ℕ :=
  let jb := (type001.filter fun j => decide (chi2 (i0' ++ j) = 1)).headD []
  let jc := (type001.filter fun j => !(nleqb j i0) && !(nleqb j jb)).headD []
  (i0, jb, jc)

/-- BladeDichotomyTies.v `pick3_ok`. -/
theorem pick3_ok :
    (type001.all fun i0 => type011.all fun i0' => perms3.all fun s0 =>
      !(nleqb (pact s0 i0) [0, 0, 1] && nleqb (pact s0 i0') [0, 1, 1]) ||
        cert3 i0 i0' (pick3 i0 i0').1 (pick3 i0 i0').2.1 (pick3 i0 i0').2.2) = true := by
  decide +kernel

/-- BladeDichotomyTies.v `det3r`: a 3 by 3 determinant. -/
def det3r {R : Type} [CommRing R] (a b c d e f g h i : R) : R :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

/-- BladeDichotomyTies.v `det4r`: a 4 by 4 determinant, by Laplace along the first row. -/
def det4r {R : Type} [CommRing R]
    (m11 m12 m13 m14 m21 m22 m23 m24 m31 m32 m33 m34 m41 m42 m43 m44 : R) : R :=
  m11 * det3r m22 m23 m24 m32 m33 m34 m42 m43 m44 -
      m12 * det3r m21 m23 m24 m31 m33 m34 m41 m43 m44 +
    m13 * det3r m21 m22 m24 m31 m32 m34 m41 m42 m44 -
    m14 * det3r m21 m22 m23 m31 m32 m33 m41 m42 m43

/-- BladeDichotomyTies.v `ent`: an entry `u a + v b + w c`. -/
def ent {R : Type} [CommRing R] (u v w a b c : R) : R := u * a + v * b + w * c

/-- BladeDichotomyTies.v `det4_span3`: four rows in a 3-span have zero determinant. -/
theorem det4_span3 {R : Type} [CommRing R]
    (u1 v1 w1 u2 v2 w2 u3 v3 w3 u4 v4 w4 a1 b1 c1 a2 b2 c2 a3 b3 c3 a4 b4 c4 : R) :
    det4r (ent u1 v1 w1 a1 b1 c1) (ent u1 v1 w1 a2 b2 c2) (ent u1 v1 w1 a3 b3 c3)
        (ent u1 v1 w1 a4 b4 c4)
        (ent u2 v2 w2 a1 b1 c1) (ent u2 v2 w2 a2 b2 c2) (ent u2 v2 w2 a3 b3 c3)
        (ent u2 v2 w2 a4 b4 c4)
        (ent u3 v3 w3 a1 b1 c1) (ent u3 v3 w3 a2 b2 c2) (ent u3 v3 w3 a3 b3 c3)
        (ent u3 v3 w3 a4 b4 c4)
        (ent u4 v4 w4 a1 b1 c1) (ent u4 v4 w4 a2 b2 c2) (ent u4 v4 w4 a3 b3 c3)
        (ent u4 v4 w4 a4 b4 c4) = 0 := by
  unfold det4r det3r ent
  ring

/-- BladeDichotomyTies.v `det4_identity`. -/
theorem det4_identity {R : Type} [CommRing R] :
    det4r (1 : R) 0 0 0 0 1 0 0 0 0 1 0 0 0 0 1 = 1 := by
  unfold det4r det3r
  ring

/-- BladeDichotomyTies.v `cert3_refutes`. `sound` is the section hypothesis: soundness of a
width-2 per-dimension-canonical scheme at extent (2, 2). -/
theorem cert3_refutes {R : Type} [CommRing R] (one_neq_zero : (1 : R) ≠ 0)
    (rho_lat rho_lon : List ℕ → List ℕ) (eps1 eps2 : List ℕ → List ℕ → R)
    (sound : ∀ T : List ℕ → ℤ, diag_symb 2 T = true →
      ∀ a b, a ∈ sorted3 2 → b ∈ sorted3 2 →
        ∃ p q : R, ∀ x, x ∈ cells6 2 → sort3 (lat x) = a → sort3 (lon x) = b →
          emb (T x) = eps1 (rho_lat (lat x)) (rho_lon (lon x)) * p +
            eps2 (rho_lat (lat x)) (rho_lon (lon x)) * q)
    (i0 i0' ja jb jc : List ℕ) (hc : cert3 i0 i0' ja jb jc = true)
    (hrho : rho_lat i0 = rho_lat i0') : False := by
  simp only [cert3, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨inA_a, inA_b⟩, inA_c⟩, inB_a⟩, inB_b⟩, inB_c⟩, latA_a⟩, latA_b⟩, latA_c⟩, lonA_a⟩, lonA_b⟩, lonA_c⟩, latB_a⟩, latB_b⟩, latB_c⟩, lonB_a⟩, lonB_b⟩, lonB_c⟩, s0⟩, s0'⟩, sa⟩, sb⟩, sc⟩, c1a⟩, c1b⟩, c1c⟩, c2a⟩, c2b⟩, c2c⟩ := hc
  have hsym := cert3_tensors_symmetric
  simp only [Bool.and_eq_true] at hsym
  obtain ⟨hsA, hsB, hsC⟩ := hsym
  have ha : [0, 0, 1] ∈ sorted3 2 := by decide +kernel
  have hb : [0, 1, 1] ∈ sorted3 2 := by decide +kernel
  obtain ⟨pA, qA, EA⟩ := sound chi1 hsA _ _ ha ha
  obtain ⟨pB, qB, EB⟩ := sound chi2 hsB _ _ hb ha
  obtain ⟨pC, qC, EC⟩ := sound one hsC _ _ ha ha
  have e1 : emb (R := R) 1 = 1 := by simp [emb]
  have e0 : emb (R := R) 0 = 0 := by simp [emb]
  have row : ∀ (T : List ℕ → ℤ) (p q : R) (i a : List ℕ),
      (∀ x, x ∈ cells6 2 → sort3 (lat x) = a → sort3 (lon x) = [0, 0, 1] →
        emb (T x) = eps1 (rho_lat (lat x)) (rho_lon (lon x)) * p +
          eps2 (rho_lat (lat x)) (rho_lon (lon x)) * q) →
      nleqb (sort3 i) a = true → rho_lat i = rho_lat i0 →
      ∀ j, inb (i ++ j) (cells6 2) = true → nleqb (lat (i ++ j)) i = true →
        nleqb (lon (i ++ j)) j = true → nleqb (sort3 j) [0, 0, 1] = true →
        emb (T (i ++ j)) = eps1 (rho_lat i0) (rho_lon j) * p + eps2 (rho_lat i0) (rho_lon j) * q := by
    intro T p q i a ET hsa hi j hin hl hn hs
    have hl' := nleqb_eq _ _ hl
    have hn' := nleqb_eq _ _ hn
    have := ET _ (inb_In _ _ hin) (by rw [hl']; exact nleqb_eq _ _ hsa)
      (by rw [hn']; exact nleqb_eq _ _ hs)
    rw [hl', hn', hi] at this
    exact this
  have E11 := row chi1 pA qA i0 _ EA s0 rfl ja inA_a latA_a lonA_a sa
  rw [c1a, e1] at E11
  have E12 := row chi1 pA qA i0 _ EA s0 rfl jb inA_b latA_b lonA_b sb
  rw [c1b, e0] at E12
  have E13 := row chi1 pA qA i0 _ EA s0 rfl jc inA_c latA_c lonA_c sc
  rw [c1c, e0] at E13
  have E21 := row chi2 pB qB i0' _ EB s0' hrho.symm ja inB_a latB_a lonB_a sa
  rw [c2a, e0] at E21
  have E22 := row chi2 pB qB i0' _ EB s0' hrho.symm jb inB_b latB_b lonB_b sb
  rw [c2b, e1] at E22
  have E23 := row chi2 pB qB i0' _ EB s0' hrho.symm jc inB_c latB_c lonB_c sc
  rw [c2c, e0] at E23
  have E31 := row one pC qC i0 _ EC s0 rfl ja inA_a latA_a lonA_a sa
  rw [show one (i0 ++ ja) = 1 from rfl, e1] at E31
  have E32 := row one pC qC i0 _ EC s0 rfl jb inA_b latA_b lonA_b sb
  rw [show one (i0 ++ jb) = 1 from rfl, e1] at E32
  have E33 := row one pC qC i0 _ EC s0 rfl jc inA_c latA_c lonA_c sc
  rw [show one (i0 ++ jc) = 1 from rfl, e1] at E33
  have H0 := det3_span2 pA qA pB qB pC qC (eps1 (rho_lat i0) (rho_lon ja))
    (eps2 (rho_lat i0) (rho_lon ja)) (eps1 (rho_lat i0) (rho_lon jb))
    (eps2 (rho_lat i0) (rho_lon jb)) (eps1 (rho_lat i0) (rho_lon jc))
    (eps2 (rho_lat i0) (rho_lon jc))
  rw [← E11, ← E12, ← E13, ← E21, ← E22, ← E23, ← E31, ← E32, ← E33] at H0
  exact one_neq_zero (by simpa using H0)

/-- BladeDichotomyTies.v `lat_overlap_refutes_width2`: a lat rule that lets a 001-type and a
011-type tuple share their sorter admits no width-2 scheme at (3,2,2), over any commutative
ring with `1 ≠ 0`. -/
theorem lat_overlap_refutes_width2 {R : Type} [CommRing R] (one_neq_zero : (1 : R) ≠ 0)
    (rho_lat rho_lon : List ℕ → List ℕ) (eps1 eps2 : List ℕ → List ℕ → R)
    (sound : ∀ T : List ℕ → ℤ, diag_symb 2 T = true →
      ∀ a b, a ∈ sorted3 2 → b ∈ sorted3 2 →
        ∃ p q : R, ∀ x, x ∈ cells6 2 → sort3 (lat x) = a → sort3 (lon x) = b →
          emb (T x) = eps1 (rho_lat (lat x)) (rho_lon (lon x)) * p +
            eps2 (rho_lat (lat x)) (rho_lon (lon x)) * q)
    (i0 i0' : List ℕ) (hi : i0 ∈ type001) (hi' : i0' ∈ type011) (hs : rho_lat i0 ∈ perms3)
    (hp : pact (rho_lat i0) i0 = [0, 0, 1]) (hp' : pact (rho_lat i0') i0' = [0, 1, 1])
    (heq : rho_lat i0 = rho_lat i0') : False := by
  rw [← heq] at hp'
  have hok := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp pick3_ok i0 hi)
    i0' hi') (rho_lat i0) hs
  rw [hp, hp'] at hok
  have hcert : cert3 i0 i0' (pick3 i0 i0').1 (pick3 i0 i0').2.1 (pick3 i0 i0').2.2 = true := by
    simpa [nleqb_refl] using hok
  exact cert3_refutes one_neq_zero rho_lat rho_lon eps1 eps2 sound i0 i0' _ _ _ hcert heq

/-- BladeDichotomyTies.v `cells23`: indices with lat over `{0, 1}` and lon over
`{0, 1, 2}`. -/
def cells23 : List (List ℕ) :=
  (List.range' 0 2).flatMap fun a => (List.range' 0 2).flatMap fun b =>
    (List.range' 0 2).flatMap fun c => (List.range' 0 3).flatMap fun d =>
      (List.range' 0 3).flatMap fun e => (List.range' 0 3).map fun f => [a, b, c, d, e, f]

/-- BladeDichotomyTies.v `cells23_card`. -/
theorem cells23_card : cells23.length = 216 := by decide +kernel

/-- BladeDichotomyTies.v `diag_symb23`. -/
def diag_symb23 (T : List ℕ → ℤ) : Bool :=
  cells23.all fun x => perms3.all fun p => decide (T (diagact p x) = T x)

/-- BladeDichotomyTies.v `indic3`: the indicator of a pair-code name. -/
def indic3 (name : List ℕ) (x : List ℕ) : ℤ := if nleqb (paircodes3 x) name then 1 else 0

/-- BladeDichotomyTies.v `A0`. -/
def A0 : List ℕ → ℤ := indic3 [1, 2, 3]
/-- BladeDichotomyTies.v `A2`. -/
def A2 : List ℕ → ℤ := indic3 [0, 1, 5]
/-- BladeDichotomyTies.v `B0`. -/
def B0 : List ℕ → ℤ := indic3 [0, 4, 5]
/-- BladeDichotomyTies.v `B2`. -/
def B2 : List ℕ → ℤ := indic3 [2, 3, 4]

/-- BladeDichotomyTies.v `cert4_tensors_symmetric`. -/
theorem cert4_tensors_symmetric :
    ((diag_symb23 A0 && diag_symb23 A2) && (diag_symb23 B0 && diag_symb23 B2)) = true := by
  decide +kernel

/-- BladeDichotomyTies.v `cert4`: the certificate for a shared lat sorter at (3,2,3). -/
def cert4 (i0 i0' j1 j2 j3 j4 : List ℕ) : Bool :=
  inb (i0 ++ j1) cells23 &&
    inb (i0 ++ j2) cells23 &&
    inb (i0 ++ j3) cells23 &&
    inb (i0 ++ j4) cells23 &&
    inb (i0' ++ j1) cells23 &&
    inb (i0' ++ j2) cells23 &&
    inb (i0' ++ j3) cells23 &&
    inb (i0' ++ j4) cells23 &&
    nleqb (lat (i0 ++ j1)) i0 &&
    nleqb (lat (i0 ++ j2)) i0 &&
    nleqb (lat (i0 ++ j3)) i0 &&
    nleqb (lat (i0 ++ j4)) i0 &&
    nleqb (lon (i0 ++ j1)) j1 &&
    nleqb (lon (i0 ++ j2)) j2 &&
    nleqb (lon (i0 ++ j3)) j3 &&
    nleqb (lon (i0 ++ j4)) j4 &&
    nleqb (lat (i0' ++ j1)) i0' &&
    nleqb (lat (i0' ++ j2)) i0' &&
    nleqb (lat (i0' ++ j3)) i0' &&
    nleqb (lat (i0' ++ j4)) i0' &&
    nleqb (lon (i0' ++ j1)) j1 &&
    nleqb (lon (i0' ++ j2)) j2 &&
    nleqb (lon (i0' ++ j3)) j3 &&
    nleqb (lon (i0' ++ j4)) j4 &&
    nleqb (sort3 i0) [0, 0, 1] &&
    nleqb (sort3 i0') [0, 1, 1] &&
    nleqb (sort3 j1) [0, 1, 2] &&
    nleqb (sort3 j2) [0, 1, 2] &&
    nleqb (sort3 j3) [0, 1, 2] &&
    nleqb (sort3 j4) [0, 1, 2] &&
    decide (A0 (i0 ++ j1) = 1) &&
    decide (A0 (i0 ++ j2) = 0) &&
    decide (A0 (i0 ++ j3) = 0) &&
    decide (A0 (i0 ++ j4) = 0) &&
    decide (B0 (i0' ++ j1) = 0) &&
    decide (B0 (i0' ++ j2) = 1) &&
    decide (B0 (i0' ++ j3) = 0) &&
    decide (B0 (i0' ++ j4) = 0) &&
    decide (A2 (i0 ++ j1) = 0) &&
    decide (A2 (i0 ++ j2) = 0) &&
    decide (A2 (i0 ++ j3) = 1) &&
    decide (A2 (i0 ++ j4) = 0) &&
    decide (B2 (i0' ++ j1) = 0) &&
    decide (B2 (i0' ++ j2) = 0) &&
    decide (B2 (i0' ++ j3) = 0) &&
    decide (B2 (i0' ++ j4) = 1)

/-- BladeDichotomyTies.v `pos_of`. -/
def pos_of (v : ℕ) (l : List ℕ) : ℕ := idx_of [v] (l.map fun a => [a])

/-- BladeDichotomyTies.v `pick4`. -/
def pick4 (i0 i0' : List ℕ) : List (List ℕ) :=
  ([(0, 1), (1, 0), (2, 1), (1, 2)] : List (ℕ × ℕ)).map fun vw =>
    (perms3.filter fun j =>
      Nat.beq (j.getD (pos_of 1 i0) 9) vw.1 && Nat.beq (j.getD (pos_of 0 i0') 9) vw.2).headD []

/-- BladeDichotomyTies.v `pick4_ok`. -/
theorem pick4_ok :
    (type001.all fun i0 => type011.all fun i0' => perms3.all fun s0 =>
      !(nleqb (pact s0 i0) [0, 0, 1] && nleqb (pact s0 i0') [0, 1, 1]) ||
        (match pick4 i0 i0' with
          | [j1, j2, j3, j4] => cert4 i0 i0' j1 j2 j3 j4
          | _ => false)) = true := by
  decide +kernel

/-- BladeDichotomyTies.v `cert4_refutes`. `sound` is the section hypothesis: soundness of a
width-3 per-dimension-canonical scheme at extent (2, 3). -/
theorem cert4_refutes {R : Type} [CommRing R] (one_neq_zero : (1 : R) ≠ 0)
    (rho_lat rho_lon : List ℕ → List ℕ) (eps1 eps2 eps3 : List ℕ → List ℕ → R)
    (sound : ∀ T : List ℕ → ℤ, diag_symb23 T = true →
      ∀ a b, a ∈ sorted3 2 → b ∈ sorted3 3 →
        ∃ p q s : R, ∀ x, x ∈ cells23 → sort3 (lat x) = a → sort3 (lon x) = b →
          emb (T x) = eps1 (rho_lat (lat x)) (rho_lon (lon x)) * p +
            eps2 (rho_lat (lat x)) (rho_lon (lon x)) * q +
            eps3 (rho_lat (lat x)) (rho_lon (lon x)) * s)
    (i0 i0' j1 j2 j3 j4 : List ℕ) (hc : cert4 i0 i0' j1 j2 j3 j4 = true)
    (hrho : rho_lat i0 = rho_lat i0') : False := by
  simp only [cert4, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨inA1, inA2⟩, inA3⟩, inA4⟩, inB1⟩, inB2⟩, inB3⟩, inB4⟩, latA1⟩, latA2⟩, latA3⟩, latA4⟩, lonA1⟩, lonA2⟩, lonA3⟩, lonA4⟩, latB1⟩, latB2⟩, latB3⟩, latB4⟩, lonB1⟩, lonB2⟩, lonB3⟩, lonB4⟩, s0⟩, s0'⟩, sj1⟩, sj2⟩, sj3⟩, sj4⟩, vA01⟩, vA02⟩, vA03⟩, vA04⟩, vB01⟩, vB02⟩, vB03⟩, vB04⟩, vA21⟩, vA22⟩, vA23⟩, vA24⟩, vB21⟩, vB22⟩, vB23⟩, vB24⟩ := hc
  have hsym := cert4_tensors_symmetric
  simp only [Bool.and_eq_true] at hsym
  obtain ⟨⟨hA0, hA2⟩, hB0, hB2⟩ := hsym
  have ha : [0, 0, 1] ∈ sorted3 2 := by decide +kernel
  have ha' : [0, 1, 1] ∈ sorted3 2 := by decide +kernel
  have hb : [0, 1, 2] ∈ sorted3 3 := by decide +kernel
  obtain ⟨a1, b1, c1, EA0⟩ := sound A0 hA0 _ _ ha hb
  obtain ⟨a2, b2, c2, EB0⟩ := sound B0 hB0 _ _ ha' hb
  obtain ⟨a3, b3, c3, EA2⟩ := sound A2 hA2 _ _ ha hb
  obtain ⟨a4, b4, c4, EB2⟩ := sound B2 hB2 _ _ ha' hb
  have e1 : emb (R := R) 1 = 1 := by simp [emb]
  have e0 : emb (R := R) 0 = 0 := by simp [emb]
  have row : ∀ (T : List ℕ → ℤ) (a b c : R) (i a' : List ℕ),
      (∀ x, x ∈ cells23 → sort3 (lat x) = a' → sort3 (lon x) = [0, 1, 2] →
        emb (T x) = eps1 (rho_lat (lat x)) (rho_lon (lon x)) * a +
          eps2 (rho_lat (lat x)) (rho_lon (lon x)) * b +
          eps3 (rho_lat (lat x)) (rho_lon (lon x)) * c) →
      nleqb (sort3 i) a' = true → rho_lat i = rho_lat i0 →
      ∀ j, inb (i ++ j) cells23 = true → nleqb (lat (i ++ j)) i = true →
        nleqb (lon (i ++ j)) j = true → nleqb (sort3 j) [0, 1, 2] = true →
        emb (T (i ++ j)) = ent (eps1 (rho_lat i0) (rho_lon j)) (eps2 (rho_lat i0) (rho_lon j))
          (eps3 (rho_lat i0) (rho_lon j)) a b c := by
    intro T a b c i a' ET hsa hi j hin hl hn hs
    have hl' := nleqb_eq _ _ hl
    have hn' := nleqb_eq _ _ hn
    have := ET _ (inb_In _ _ hin) (by rw [hl']; exact nleqb_eq _ _ hsa)
      (by rw [hn']; exact nleqb_eq _ _ hs)
    rw [hl', hn', hi] at this
    exact this
  have E11 := row A0 a1 b1 c1 i0 _ EA0 s0 rfl j1 inA1 latA1 lonA1 sj1
  rw [vA01, e1] at E11
  have E12 := row A0 a1 b1 c1 i0 _ EA0 s0 rfl j2 inA2 latA2 lonA2 sj2
  rw [vA02, e0] at E12
  have E13 := row A0 a1 b1 c1 i0 _ EA0 s0 rfl j3 inA3 latA3 lonA3 sj3
  rw [vA03, e0] at E13
  have E14 := row A0 a1 b1 c1 i0 _ EA0 s0 rfl j4 inA4 latA4 lonA4 sj4
  rw [vA04, e0] at E14
  have E21 := row B0 a2 b2 c2 i0' _ EB0 s0' hrho.symm j1 inB1 latB1 lonB1 sj1
  rw [vB01, e0] at E21
  have E22 := row B0 a2 b2 c2 i0' _ EB0 s0' hrho.symm j2 inB2 latB2 lonB2 sj2
  rw [vB02, e1] at E22
  have E23 := row B0 a2 b2 c2 i0' _ EB0 s0' hrho.symm j3 inB3 latB3 lonB3 sj3
  rw [vB03, e0] at E23
  have E24 := row B0 a2 b2 c2 i0' _ EB0 s0' hrho.symm j4 inB4 latB4 lonB4 sj4
  rw [vB04, e0] at E24
  have E31 := row A2 a3 b3 c3 i0 _ EA2 s0 rfl j1 inA1 latA1 lonA1 sj1
  rw [vA21, e0] at E31
  have E32 := row A2 a3 b3 c3 i0 _ EA2 s0 rfl j2 inA2 latA2 lonA2 sj2
  rw [vA22, e0] at E32
  have E33 := row A2 a3 b3 c3 i0 _ EA2 s0 rfl j3 inA3 latA3 lonA3 sj3
  rw [vA23, e1] at E33
  have E34 := row A2 a3 b3 c3 i0 _ EA2 s0 rfl j4 inA4 latA4 lonA4 sj4
  rw [vA24, e0] at E34
  have E41 := row B2 a4 b4 c4 i0' _ EB2 s0' hrho.symm j1 inB1 latB1 lonB1 sj1
  rw [vB21, e0] at E41
  have E42 := row B2 a4 b4 c4 i0' _ EB2 s0' hrho.symm j2 inB2 latB2 lonB2 sj2
  rw [vB22, e0] at E42
  have E43 := row B2 a4 b4 c4 i0' _ EB2 s0' hrho.symm j3 inB3 latB3 lonB3 sj3
  rw [vB23, e0] at E43
  have E44 := row B2 a4 b4 c4 i0' _ EB2 s0' hrho.symm j4 inB4 latB4 lonB4 sj4
  rw [vB24, e1] at E44
  have D := det4_span3
    (eps1 (rho_lat i0) (rho_lon j1)) (eps2 (rho_lat i0) (rho_lon j1)) (eps3 (rho_lat i0) (rho_lon j1))
    (eps1 (rho_lat i0) (rho_lon j2)) (eps2 (rho_lat i0) (rho_lon j2)) (eps3 (rho_lat i0) (rho_lon j2))
    (eps1 (rho_lat i0) (rho_lon j3)) (eps2 (rho_lat i0) (rho_lon j3)) (eps3 (rho_lat i0) (rho_lon j3))
    (eps1 (rho_lat i0) (rho_lon j4)) (eps2 (rho_lat i0) (rho_lon j4)) (eps3 (rho_lat i0) (rho_lon j4))
    a1 b1 c1 a2 b2 c2 a3 b3 c3 a4 b4 c4
  rw [← E11, ← E12, ← E13, ← E14, ← E21, ← E22, ← E23, ← E24, ← E31, ← E32, ← E33, ← E34, ← E41, ← E42, ← E43, ← E44] at D
  rw [det4_identity] at D
  exact one_neq_zero D

/-- BladeDichotomyTies.v `lat_overlap_refutes_width3`: a lat rule that lets a 001-type and a
011-type tuple share their sorter admits no width-3 scheme at (3,2,3). -/
theorem lat_overlap_refutes_width3 {R : Type} [CommRing R] (one_neq_zero : (1 : R) ≠ 0)
    (rho_lat rho_lon : List ℕ → List ℕ) (eps1 eps2 eps3 : List ℕ → List ℕ → R)
    (sound : ∀ T : List ℕ → ℤ, diag_symb23 T = true →
      ∀ a b, a ∈ sorted3 2 → b ∈ sorted3 3 →
        ∃ p q s : R, ∀ x, x ∈ cells23 → sort3 (lat x) = a → sort3 (lon x) = b →
          emb (T x) = eps1 (rho_lat (lat x)) (rho_lon (lon x)) * p +
            eps2 (rho_lat (lat x)) (rho_lon (lon x)) * q +
            eps3 (rho_lat (lat x)) (rho_lon (lon x)) * s)
    (i0 i0' : List ℕ) (hi : i0 ∈ type001) (hi' : i0' ∈ type011) (hs : rho_lat i0 ∈ perms3)
    (hp : pact (rho_lat i0) i0 = [0, 0, 1]) (hp' : pact (rho_lat i0') i0' = [0, 1, 1])
    (heq : rho_lat i0 = rho_lat i0') : False := by
  rw [← heq] at hp'
  have hok := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp pick4_ok i0 hi)
    i0' hi') (rho_lat i0) hs
  rw [hp, hp'] at hok
  simp only [nleqb_refl, Bool.and_self, Bool.not_true, Bool.false_or] at hok
  generalize pick4 i0 i0' = L at hok
  match L, hok with
  | [j1, j2, j3, j4], hok =>
    exact cert4_refutes one_neq_zero rho_lat rho_lon eps1 eps2 eps3 sound i0 i0' j1 j2 j3 j4 hok heq
  | [], hok => exact absurd hok Bool.false_ne_true
  | [_], hok => exact absurd hok Bool.false_ne_true
  | [_, _], hok => exact absurd hok Bool.false_ne_true
  | [_, _, _], hok => exact absurd hok Bool.false_ne_true
  | _ :: _ :: _ :: _ :: _ :: _, hok => exact absurd hok Bool.false_ne_true

/-- BladeDichotomyTies.v `same_orbit_connected`: two indices with the same name are related by
a diagonal permutation. -/
def same_orbit_connected (cells : List (List ℕ)) (name : List ℕ → List ℕ) : Bool :=
  cells.all fun x => cells.all fun y =>
    !(nleqb (name x) (name y)) || perms3.any fun p => nleqb (diagact p x) y

/-- BladeDichotomyTies.v `connected_2`. -/
theorem connected_2 : same_orbit_connected (cells6 2) (orbit_name 2) = true := by
  decide +kernel

/-- BladeDichotomyTies.v `connected_23`. -/
theorem connected_23 : same_orbit_connected cells23 paircodes3 = true := by
  unfold same_orbit_connected
  iterate 5
    apply all_parts 36
    · decide +kernel
  decide +kernel

/-- BladeDichotomyTies.v `symb_value_by_name`: a symmetric tensor takes the same value at two
indices with the same orbit name. -/
theorem symb_value_by_name (cells : List (List ℕ)) (name : List ℕ → List ℕ) (T : List ℕ → ℤ)
    (hc : same_orbit_connected cells name = true)
    (hs : (cells.all fun x => perms3.all fun p => decide (T (diagact p x) = T x)) = true)
    (x y : List ℕ) (hx : x ∈ cells) (hy : y ∈ cells) (hn : name x = name y) : T x = T y := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hc x hx) y hy
  rw [hn, nleqb_refl] at h1
  simp only [Bool.not_true, Bool.false_or] at h1
  obtain ⟨p, hp, hpy⟩ := List.any_eq_true.mp h1
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp hs x hx) p hp
  rw [← nleqb_eq _ _ hpy]
  exact (of_decide_eq_true h2).symm

/-- BladeDichotomyTies.v `fiber2`: the fiber of a cell. -/
def fiber2 (a b : List ℕ) : List (List ℕ) :=
  (cells6 2).filter fun x => nleqb (sort3 (lat x)) a && nleqb (sort3 (lon x)) b

/-- BladeDichotomyTies.v `orbit_size2`. -/
def orbit_size2 (x : List ℕ) : ℕ :=
  ((cells6 2).filter fun y => nleqb (orbit_name 2 y) (orbit_name 2 x)).length

/-- BladeDichotomyTies.v `small2`: a representative of the 3-point orbit of a full cell. -/
def small2 (a b : List ℕ) : List ℕ :=
  ((fiber2 a b).filter fun x => Nat.beq (orbit_size2 x) 3).headD []

/-- BladeDichotomyTies.v `big2`: a representative of the 6-point orbit of a full cell. -/
def big2 (a b : List ℕ) : List ℕ :=
  ((fiber2 a b).filter fun x => Nat.beq (orbit_size2 x) 6).headD []

/-- BladeDichotomyTies.v `rep2`. -/
def rep2 (a b : List ℕ) : List ℕ := (fiber2 a b).headD []

/-- BladeDichotomyTies.v `full_cell`: both tuples non-constant. -/
def full_cell (a b : List ℕ) : Bool := !(is_const a) && !(is_const b)

/-- BladeDichotomyTies.v `chi`: the second weight; true at `(sigma, tau)` iff some small-orbit
index of a full cell reads its weights there under the rule `(sl, sm)`. -/
def chi (sl sm : Bool) (sigma tau : List ℕ) : Bool :=
  (cells6 2).any fun x =>
    full_cell (sort3 (lat x)) (sort3 (lon x)) &&
      (Nat.beq (orbit_size2 x) 3 &&
        (inb sigma (sorters_rule sl (lat x)) && inb tau (sorters_rule sm (lon x))))

/-- BladeDichotomyTies.v `read322`: the width-2 scheme's read at (3,2,2). -/
def read322 (sl sm : Bool) (T : List ℕ → ℤ) (x sigma tau : List ℕ) : ℤ :=
  if full_cell (sort3 (lat x)) (sort3 (lon x)) then
    T (big2 (sort3 (lat x)) (sort3 (lon x))) +
      (if chi sl sm sigma tau then 1 else 0) *
        (T (small2 (sort3 (lat x)) (sort3 (lon x))) - T (big2 (sort3 (lat x)) (sort3 (lon x))))
  else T (rep2 (sort3 (lat x)) (sort3 (lon x)))

/-- BladeDichotomyTies.v `check322_one`. -/
def check322_one (sl sm : Bool) (x sigma tau : List ℕ) : Bool :=
  if full_cell (sort3 (lat x)) (sort3 (lon x)) then
    inb (small2 (sort3 (lat x)) (sort3 (lon x))) (cells6 2) &&
      (inb (big2 (sort3 (lat x)) (sort3 (lon x))) (cells6 2) &&
        nleqb (orbit_name 2 (if chi sl sm sigma tau then small2 (sort3 (lat x)) (sort3 (lon x))
          else big2 (sort3 (lat x)) (sort3 (lon x)))) (orbit_name 2 x))
  else
    inb (rep2 (sort3 (lat x)) (sort3 (lon x))) (cells6 2) &&
      nleqb (orbit_name 2 (rep2 (sort3 (lat x)) (sort3 (lon x)))) (orbit_name 2 x)

/-- BladeDichotomyTies.v `check322`. -/
theorem check322 :
    ([true, false].all fun sl => [true, false].all fun sm =>
      (cells6 2).all fun x => (sorters_rule sl (lat x)).all fun sigma =>
        (sorters_rule sm (lon x)).all fun tau => check322_one sl sm x sigma tau) = true := by
  decide +kernel

/-- BladeDichotomyTies.v `In_bools`. -/
theorem In_bools (b : Bool) : b ∈ [true, false] := by
  cases b <;> simp

/-- BladeDichotomyTies.v `scheme322_sound`: under any of the four parity-graded rules, every
symmetric tensor at extent (2, 2) is read back exactly at every index from two scalars per
cell. -/
theorem scheme322_sound (sl sm : Bool) (T : List ℕ → ℤ) (hT : diag_symb 2 T = true)
    (x : List ℕ) (hx : x ∈ cells6 2) (sigma tau : List ℕ)
    (hs : sigma ∈ sorters_rule sl (lat x)) (ht : tau ∈ sorters_rule sm (lon x)) :
    T x = read322 sl sm T x sigma tau := by
  have hc := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp check322 sl (In_bools sl)) sm (In_bools sm))
    x hx) sigma hs) tau ht
  unfold check322_one at hc
  unfold read322
  cases hfc : full_cell (sort3 (lat x)) (sort3 (lon x))
  · simp only [hfc, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc ⊢
    exact symb_value_by_name _ _ T connected_2 hT x _ hx (inb_In _ _ hc.1) (nleqb_eq _ _ hc.2).symm
  · simp only [hfc, ↓reduceIte, Bool.and_eq_true] at hc ⊢
    obtain ⟨hsm, hbg, hc⟩ := hc
    cases hchi : chi sl sm sigma tau
    · simp only [hchi, Bool.false_eq_true, ↓reduceIte] at hc ⊢
      rw [symb_value_by_name _ _ T connected_2 hT x _ hx (inb_In _ _ hbg) (nleqb_eq _ _ hc).symm]
      ring
    · simp only [hchi, ↓reduceIte] at hc ⊢
      rw [symb_value_by_name _ _ T connected_2 hT x _ hx (inb_In _ _ hsm) (nleqb_eq _ _ hc).symm]
      ring

/-- BladeDichotomyTies.v `H001`: the stabilizer of the 001 type. -/
def H001 : List (List ℕ) := [[0, 1, 2], [1, 0, 2]]

/-- BladeDichotomyTies.v `H011`: the stabilizer of the 011 type. -/
def H011 : List (List ℕ) := [[0, 1, 2], [0, 2, 1]]

/-- BladeDichotomyTies.v `Htype`. -/
def Htype (sl : Bool) (sigma : List ℕ) : List (List ℕ) :=
  if sgn3 sigma = (if sl then 1 else -1) then H001 else H011

/-- BladeDichotomyTies.v `coset_rep`: the first `g` in `perms3` with `g ∈ mu H`. -/
def coset_rep (H : List (List ℕ)) (mu : List ℕ) : List ℕ :=
  (perms3.filter fun g => H.any fun h => nleqb (pmul mu h) g).headD mu

/-- BladeDichotomyTies.v `coset_rep_three_values`. -/
theorem coset_rep_three_values :
    ((perms3.all fun mu => inb (coset_rep H001 mu) [[0, 1, 2], [0, 2, 1], [1, 2, 0]]) &&
      (perms3.all fun mu => inb (coset_rep H011 mu) [[0, 1, 2], [1, 0, 2], [2, 0, 1]])) =
        true := by
  decide +kernel

/-- BladeDichotomyTies.v `target323`: the index the width-3 scheme reads. -/
def target323 (sl : Bool) (x sigma tau : List ℕ) : List ℕ :=
  sort3 (lat x) ++ pact (coset_rep (Htype sl sigma) (pmul (pinv tau) sigma)) (sort3 (lon x))

/-- BladeDichotomyTies.v `read323`. -/
def read323 (sl : Bool) (T : List ℕ → ℤ) (x sigma tau : List ℕ) : ℤ := T (target323 sl x sigma tau)

/-- BladeDichotomyTies.v `check323`. -/
theorem check323 :
    ([true, false].all fun sl => cells23.all fun x =>
      (sorters_rule sl (lat x)).all fun sigma => (sorters (lon x)).all fun tau =>
        inb (target323 sl x sigma tau) cells23 &&
          nleqb (paircodes3 (target323 sl x sigma tau)) (paircodes3 x)) = true := by
  rw [List.all_cons, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  constructor
  all_goals
    iterate 11
      apply all_parts 18
      · decide +kernel
    decide +kernel

/-- BladeDichotomyTies.v `scheme323_sound`: under either parity-graded lat rule and any lon
tie-break, every symmetric tensor at extent (2, 3) is read back exactly at every index from
three scalars per cell. -/
theorem scheme323_sound (sl : Bool) (T : List ℕ → ℤ) (hT : diag_symb23 T = true) (x : List ℕ)
    (hx : x ∈ cells23) (sigma tau : List ℕ) (hs : sigma ∈ sorters_rule sl (lat x))
    (ht : tau ∈ sorters (lon x)) : T x = read323 sl T x sigma tau := by
  have hc := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp check323 sl (In_bools sl)) x hx) sigma hs) tau ht
  simp only [Bool.and_eq_true] at hc
  exact symb_value_by_name _ _ T connected_23 hT x _ hx (inb_In _ _ hc.1) (nleqb_eq _ _ hc.2).symm

end Blade.DichotomyTies
