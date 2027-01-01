module

public import BladeProofs.Basic

/-!
# BladeFloatMirror.v

A deduced pair law over floats, without error analysis. A packed pair space evaluates one cell
of each mirrored pair and reads the other from it. Over floats the two cells are not one value:
a compiled build may contract a product and a sum to one fused multiply-add, and which product
it rounds differs between the two orders. So nothing here bounds an error. The statement is
about legal values: `ev x y e v` says `v` is a value the floating-point contract allows the
kernel `e` to have at `(x, y)`.

The model. `F` is the set of float values with every not-a-number identified. The hypotheses
are facts of IEEE 754 round-to-nearest arithmetic; they are assumed here, not derived from a
formalization of binary64. `same a b`: one number (equal, or two zeros). `zeroish a`: a zero, or
not a number. Proved: statements about a kernel evaluated as written on its two cell values.
Not proved: that a compiled build evaluates it so. The compiler's judgment is
`Deduce.floatPairLaw`; no theorem translates the F#.

Encoding: the Rocq section variable `F` is an implicit argument of the theorems and an explicit
argument of `expr`; the constructor arguments of `ev`, `exch`, `par`, `zdiag`, `pfree`, `plain`
other than the premises are implicit; `xorb` is `^^`. Each theorem takes, as explicit
arguments, the operations its statement names and the section hypotheses its Rocq proof uses
(reconstructed by reading the Rocq proofs; Rocq was not run).
-/

@[expose] public section

namespace Blade.FloatMirror

/-- A kernel of two cells. `Cst` is a literal or a scalar capture; a subtraction is
`Add l (Neg r)`; `Div e k` divides by a literal. -/
inductive expr (F : Type) where
  | X
  | Y
  | Cst (c : F)
  | Add (l r : expr F)
  | Mul (l r : expr F)
  | Neg (e : expr F)
  | Abs (e : expr F)
  | Div (e : expr F) (k : F)

section FloatModel

variable {F : Type} (add mul : F → F → F) (fma : F → F → F → F) (neg absf : F → F)
  (scale : F → F → F) (same : F → F → Prop) (zeroish : F → Prop)

variable (same_refl : ∀ a, same a a) (same_sym : ∀ a b, same a b → same b a)
  (same_trans : ∀ a b c, same a b → same b c → same a c)
  (add_same : ∀ a a' b b', same a a' → same b b' → same (add a b) (add a' b'))
  (mul_same : ∀ a a' b b', same a a' → same b b' → same (mul a b) (mul a' b'))
  (fma_same : ∀ a a' b b' c c',
    same a a' → same b b' → same c c' → same (fma a b c) (fma a' b' c'))
  (neg_same : ∀ a a', same a a' → same (neg a) (neg a'))
  (abs_same : ∀ a a', same a a' → same (absf a) (absf a'))
  (scale_same : ∀ k a a', same a a' → same (scale k a) (scale k a'))
  (add_comm : ∀ a b, add a b = add b a) (mul_comm : ∀ a b, mul a b = mul b a)
  (fma_comm : ∀ a b c, fma a b c = fma b a c)
  (neg_neg : ∀ a, neg (neg a) = a)
  (neg_add : ∀ a b, same (add (neg a) (neg b)) (neg (add a b)))
  (neg_mul : ∀ a b, mul (neg a) b = neg (mul a b))
  (neg_fma : ∀ a b c, same (fma (neg a) b (neg c)) (neg (fma a b c)))
  (fma_neg_side : ∀ a b c, fma (neg a) b c = fma a (neg b) c)
  (abs_neg : ∀ a, absf (neg a) = absf a)
  (neg_scale : ∀ k a, scale k (neg a) = neg (scale k a))
  (cancel : ∀ a, zeroish (add a (neg a)))
  (zeroish_same : ∀ a b, same a b → zeroish a → zeroish b)
  (zeroish_add : ∀ a b, zeroish a → zeroish b → zeroish (add a b))
  (zeroish_mul : ∀ a b, zeroish a → zeroish (mul a b))
  (zeroish_neg : ∀ a, zeroish a → zeroish (neg a))
  (zeroish_abs : ∀ a, zeroish a → zeroish (absf a))
  (zeroish_scale : ∀ k a, zeroish a → zeroish (scale k a))

open expr

/-- The legal values of a kernel at `(x, y)`: a sum with a product (or a negated product) for an
operand may be one fused operation. -/
inductive ev (x y : F) : expr F → F → Prop where
  | ev_x : ev x y X x
  | ev_y : ev x y Y y
  | ev_c {c : F} : ev x y (Cst c) c
  | ev_add {l r : expr F} {a b : F} : ev x y l a → ev x y r b → ev x y (Add l r) (add a b)
  | ev_fma_l {l1 l2 r : expr F} {a b c : F} :
      ev x y l1 a → ev x y l2 b → ev x y r c → ev x y (Add (Mul l1 l2) r) (fma a b c)
  | ev_fma_r {l r1 r2 : expr F} {a b c : F} :
      ev x y l c → ev x y r1 a → ev x y r2 b → ev x y (Add l (Mul r1 r2)) (fma a b c)
  | ev_fnma_l {l1 l2 r : expr F} {a b c : F} :
      ev x y l1 a → ev x y l2 b → ev x y r c →
        ev x y (Add (Neg (Mul l1 l2)) r) (fma (neg a) b c)
  | ev_fnma_r {l r1 r2 : expr F} {a b c : F} :
      ev x y l c → ev x y r1 a → ev x y r2 b →
        ev x y (Add l (Neg (Mul r1 r2))) (fma (neg a) b c)
  | ev_mul {l r : expr F} {a b : F} : ev x y l a → ev x y r b → ev x y (Mul l r) (mul a b)
  | ev_neg {e : expr F} {a : F} : ev x y e a → ev x y (Neg e) (neg a)
  | ev_abs {e : expr F} {a : F} : ev x y e a → ev x y (Abs e) (absf a)
  | ev_div {e : expr F} {k a : F} : ev x y e a → ev x y (Div e k) (scale k a)

/-- `r` is `l` with the two parameters exchanged, up to the order of the two operands of a `+`
or a `*`. No association moves. -/
inductive exch : expr F → expr F → Prop where
  | ex_xy : exch X Y
  | ex_yx : exch Y X
  | ex_c {c : F} : exch (Cst c) (Cst c)
  | ex_add {l1 r1 l2 r2 : expr F} : exch l1 l2 → exch r1 r2 → exch (Add l1 r1) (Add l2 r2)
  | ex_add_sw {l1 r1 l2 r2 : expr F} : exch l1 r2 → exch r1 l2 → exch (Add l1 r1) (Add l2 r2)
  | ex_mul {l1 r1 l2 r2 : expr F} : exch l1 l2 → exch r1 r2 → exch (Mul l1 r1) (Mul l2 r2)
  | ex_mul_sw {l1 r1 l2 r2 : expr F} : exch l1 r2 → exch r1 l2 → exch (Mul l1 r1) (Mul l2 r2)
  | ex_neg {e1 e2 : expr F} : exch e1 e2 → exch (Neg e1) (Neg e2)
  | ex_abs {e1 e2 : expr F} : exch e1 e2 → exch (Abs e1) (Abs e2)
  | ex_div {e1 e2 : expr F} {k : F} : exch e1 e2 → exch (Div e1 k) (Div e2 k)

/-- Joint parity: `true` = odd. -/
inductive par : expr F → Bool → Prop where
  | par_x : par X true
  | par_y : par Y true
  | par_c {c : F} : par (Cst c) false
  | par_add {l r : expr F} {p : Bool} : par l p → par r p → par (Add l r) p
  | par_mul {l r : expr F} {p q : Bool} : par l p → par r q → par (Mul l r) (p ^^ q)
  | par_neg {e : expr F} {p : Bool} : par e p → par (Neg e) p
  | par_abs {e : expr F} {p : Bool} : par e p → par (Abs e) false
  | par_div {e : expr F} {k : F} {p : Bool} : par e p → par (Div e k) p

/-- The diagonal `k(x, -x)` has a legal value that is a zero. -/
inductive zdiag : expr F → Prop where
  | zd_pair {l r : expr F} : exch l r → par l true → zdiag (Add l r)
  | zd_add {l r : expr F} : zdiag l → zdiag r → zdiag (Add l r)
  | zd_mul_l {l r : expr F} : zdiag l → zdiag (Mul l r)
  | zd_mul_r {l r : expr F} : zdiag r → zdiag (Mul l r)
  | zd_neg {e : expr F} : zdiag e → zdiag (Neg e)
  | zd_abs {e : expr F} : zdiag e → zdiag (Abs e)
  | zd_div {e : expr F} {k : F} : zdiag e → zdiag (Div e k)

local notation "EV" => ev add mul fma neg absf scale

include fma_comm fma_neg_side in
/-- BladeFloatMirror.v `fnma_comm`. -/
theorem fnma_comm (a b c : F) : fma (neg a) b c = fma (neg b) a c := by
  rw [fma_neg_side a b c, fma_comm a (neg b) c]

/-- BladeFloatMirror.v `ev_total`. Every kernel has a legal value: the one with nothing fused. -/
theorem ev_total (x y : F) (e : expr F) : ∃ v, EV x y e v := by
  induction e with
  | X => exact ⟨_, .ev_x⟩
  | Y => exact ⟨_, .ev_y⟩
  | Cst c => exact ⟨_, .ev_c⟩
  | Add l r ihl ihr =>
    obtain ⟨vl, hl⟩ := ihl
    obtain ⟨vr, hr⟩ := ihr
    exact ⟨_, .ev_add hl hr⟩
  | Mul l r ihl ihr =>
    obtain ⟨vl, hl⟩ := ihl
    obtain ⟨vr, hr⟩ := ihr
    exact ⟨_, .ev_mul hl hr⟩
  | Neg e ih => obtain ⟨v, h⟩ := ih; exact ⟨_, .ev_neg h⟩
  | Abs e ih => obtain ⟨v, h⟩ := ih; exact ⟨_, .ev_abs h⟩
  | Div e k ih => obtain ⟨v, h⟩ := ih; exact ⟨_, .ev_div h⟩

local macro "ev_close" : tactic =>
  `(tactic| (constructor <;> first | assumption | (apply_assumption <;> assumption)))

include add_comm mul_comm fma_comm fma_neg_side in
/-- BladeFloatMirror.v `exchange`. Every legal value of `l` at `(x, y)` is a legal value of its
exchange at `(y, x)`: the same bits, the mirrored contraction. -/
theorem exchange (x y : F) (l : expr F) (v : F) (H : EV x y l v) :
    ∀ r, exch l r → EV y x r v := by
  induction H <;> intro r' E <;> cases E <;>
    (repeat first
      | cases ‹exch (expr.Mul _ _) _›
      | cases ‹exch (expr.Neg _) _›) <;>
    first
      | ev_close
      | (rw [add_comm]; ev_close)
      | (rw [mul_comm]; ev_close)
      | (rw [fma_comm]; ev_close)
      | (rw [fnma_comm fma neg fma_comm fma_neg_side]; ev_close)

def flip (p : Bool) (v : F) : F := if p then neg v else v

include same_trans add_same neg_add in
/-- BladeFloatMirror.v `flip_add`. -/
theorem flip_add (p : Bool) (a b a' b' : F) (Ha : same a' (flip neg p a))
    (Hb : same b' (flip neg p b)) : same (add a' b') (flip neg p (add a b)) := by
  cases p
  · exact add_same _ _ _ _ Ha Hb
  · exact same_trans _ _ _ (add_same _ _ _ _ Ha Hb) (neg_add a b)

include mul_comm neg_mul in
/-- BladeFloatMirror.v `neg_mul_r`. -/
theorem neg_mul_r (a b : F) : mul a (neg b) = neg (mul a b) := by
  rw [mul_comm a (neg b), neg_mul, mul_comm b a]

include same_refl same_trans mul_same mul_comm neg_neg neg_mul in
/-- BladeFloatMirror.v `flip_mul`. -/
theorem flip_mul (p q : Bool) (a b a' b' : F) (Ha : same a' (flip neg p a))
    (Hb : same b' (flip neg q b)) : same (mul a' b') (flip neg (p ^^ q) (mul a b)) := by
  refine same_trans _ _ _ (mul_same _ _ _ _ Ha Hb) ?_
  cases p <;> cases q
  · exact same_refl _
  · show same (mul a (neg b)) (neg (mul a b))
    rw [neg_mul_r mul neg mul_comm neg_mul]
    exact same_refl _
  · show same (mul (neg a) b) (neg (mul a b))
    rw [neg_mul]
    exact same_refl _
  · show same (mul (neg a) (neg b)) (mul a b)
    rw [neg_mul, neg_mul_r mul neg mul_comm neg_mul, neg_neg]
    exact same_refl _

include same_refl same_trans fma_same neg_neg neg_fma fma_neg_side in
/-- BladeFloatMirror.v `flip_fma`. -/
theorem flip_fma (p q : Bool) (a b c a' b' c' : F) (Ha : same a' (flip neg p a))
    (Hb : same b' (flip neg q b)) (Hc : same c' (flip neg (p ^^ q) c)) :
    same (fma a' b' c') (flip neg (p ^^ q) (fma a b c)) := by
  refine same_trans _ _ _ (fma_same _ _ _ _ _ _ Ha Hb Hc) ?_
  cases p <;> cases q
  · exact same_refl _
  · show same (fma a (neg b) (neg c)) (neg (fma a b c))
    rw [← fma_neg_side]
    exact neg_fma a b c
  · exact neg_fma a b c
  · show same (fma (neg a) (neg b) c) (fma a b c)
    rw [fma_neg_side, neg_neg]
    exact same_refl _

include neg_same in
/-- BladeFloatMirror.v `flip_neg`. -/
theorem flip_neg (p : Bool) (a a' : F) (H : same a' (flip neg p a)) :
    same (neg a') (flip neg p (neg a)) := by
  cases p <;> exact neg_same _ _ H

include same_refl same_trans add_same mul_same fma_same neg_same abs_same scale_same mul_comm
  neg_neg neg_add neg_mul neg_fma fma_neg_side abs_neg neg_scale in
/-- BladeFloatMirror.v `joint_sign`. Negating both parameters keeps an even kernel's legal values
and negates an odd kernel's, up to the sign of a zero. -/
theorem joint_sign (x y : F) (e : expr F) (v : F) (H : EV x y e v) :
    ∀ p, par e p → ∃ v', EV (neg x) (neg y) e v' ∧ same v' (flip neg p v) := by
  have fadd := flip_add add neg same same_trans add_same neg_add
  have fmul := flip_mul mul neg same same_refl same_trans mul_same mul_comm neg_neg neg_mul
  have ffma := flip_fma fma neg same same_refl same_trans fma_same neg_neg neg_fma fma_neg_side
  have fneg := flip_neg neg same neg_same
  induction H with
  | ev_x => intro p P; cases P; exact ⟨_, .ev_x, same_refl _⟩
  | ev_y => intro p P; cases P; exact ⟨_, .ev_y, same_refl _⟩
  | ev_c => intro p P; cases P; exact ⟨_, .ev_c, same_refl _⟩
  | ev_add _ _ ihl ihr =>
    intro p P
    cases P with
    | par_add pl pr =>
      obtain ⟨a', E1, S1⟩ := ihl _ pl
      obtain ⟨b', E2, S2⟩ := ihr _ pr
      exact ⟨_, .ev_add E1 E2, fadd _ _ _ _ _ S1 S2⟩
  | ev_fma_l _ _ _ ih1 ih2 ih3 =>
    intro p P
    cases P with
    | par_add pm pr =>
      cases pm with
      | par_mul p1 p2 =>
        obtain ⟨a', E1, S1⟩ := ih1 _ p1
        obtain ⟨b', E2, S2⟩ := ih2 _ p2
        obtain ⟨c', E3, S3⟩ := ih3 _ pr
        exact ⟨_, .ev_fma_l E1 E2 E3, ffma _ _ _ _ _ _ _ _ S1 S2 S3⟩
  | ev_fma_r _ _ _ ih1 ih2 ih3 =>
    intro p P
    cases P with
    | par_add pl pm =>
      cases pm with
      | par_mul p1 p2 =>
        obtain ⟨c', E1, S1⟩ := ih1 _ pl
        obtain ⟨a', E2, S2⟩ := ih2 _ p1
        obtain ⟨b', E3, S3⟩ := ih3 _ p2
        exact ⟨_, .ev_fma_r E1 E2 E3, ffma _ _ _ _ _ _ _ _ S2 S3 S1⟩
  | ev_fnma_l _ _ _ ih1 ih2 ih3 =>
    intro p P
    cases P with
    | par_add pn pr =>
      cases pn with
      | par_neg pm =>
        cases pm with
        | par_mul p1 p2 =>
          obtain ⟨a', E1, S1⟩ := ih1 _ p1
          obtain ⟨b', E2, S2⟩ := ih2 _ p2
          obtain ⟨c', E3, S3⟩ := ih3 _ pr
          exact ⟨_, .ev_fnma_l E1 E2 E3, ffma _ _ _ _ _ _ _ _ (fneg _ _ _ S1) S2 S3⟩
  | ev_fnma_r _ _ _ ih1 ih2 ih3 =>
    intro p P
    cases P with
    | par_add pl pn =>
      cases pn with
      | par_neg pm =>
        cases pm with
        | par_mul p1 p2 =>
          obtain ⟨c', E1, S1⟩ := ih1 _ pl
          obtain ⟨a', E2, S2⟩ := ih2 _ p1
          obtain ⟨b', E3, S3⟩ := ih3 _ p2
          exact ⟨_, .ev_fnma_r E1 E2 E3, ffma _ _ _ _ _ _ _ _ (fneg _ _ _ S2) S3 S1⟩
  | ev_mul _ _ ihl ihr =>
    intro p P
    cases P with
    | par_mul p1 p2 =>
      obtain ⟨a', E1, S1⟩ := ihl _ p1
      obtain ⟨b', E2, S2⟩ := ihr _ p2
      exact ⟨_, .ev_mul E1 E2, fmul _ _ _ _ _ _ S1 S2⟩
  | ev_neg _ ih =>
    intro p P
    cases P with
    | par_neg pe =>
      obtain ⟨a', E1, S1⟩ := ih _ pe
      exact ⟨_, .ev_neg E1, fneg _ _ _ S1⟩
  | @ev_abs e a _ ih =>
    intro p P
    cases P with
    | @par_abs _ q pe =>
      obtain ⟨a', E1, S1⟩ := ih _ pe
      refine ⟨_, .ev_abs E1, same_trans _ _ _ (abs_same _ _ S1) ?_⟩
      cases q
      · exact same_refl _
      · show same (absf (neg a)) (absf a)
        rw [abs_neg]
        exact same_refl _
  | @ev_div e k a _ ih =>
    intro p P
    cases P with
    | par_div pe =>
      obtain ⟨a', E1, S1⟩ := ih _ pe
      refine ⟨_, .ev_div E1, same_trans _ _ _ (scale_same _ _ _ S1) ?_⟩
      cases p
      · exact same_refl _
      · show same (scale k (neg a)) (neg (scale k a))
        rw [neg_scale]
        exact same_refl _

include same_refl same_trans add_same mul_same fma_same neg_same abs_same scale_same add_comm
  mul_comm fma_comm neg_neg neg_add neg_mul neg_fma fma_neg_side abs_neg neg_scale in
/-- BladeFloatMirror.v `mirrored_cell`. For a kernel that is its own exchange and has a joint
parity, the value stored for `(i, j)`, evaluated at `(q_i, -q_j)`, is, negated when the kernel is
odd, the same number as a legal value of the dense cell `(j, i)`, evaluated at `(q_j, -q_i)`. -/
theorem mirrored_cell (e : expr F) (p : Bool) (E : exch e e) (P : par e p) (qi qj v : F)
    (H : EV qi (neg qj) e v) : ∃ w, EV qj (neg qi) e w ∧ same w (flip neg p v) := by
  obtain ⟨w, Hw, Sw⟩ := joint_sign add mul fma neg absf scale same same_refl same_trans add_same
    mul_same fma_same neg_same abs_same scale_same mul_comm neg_neg neg_add neg_mul neg_fma
    fma_neg_side abs_neg neg_scale _ _ _ _ H _ P
  rw [neg_neg] at Hw
  exact ⟨w, exchange add mul fma neg absf scale add_comm mul_comm fma_comm fma_neg_side _ _ _ _
    Hw _ E, Sw⟩

include same_refl same_trans add_same mul_same fma_same neg_same abs_same scale_same add_comm
  mul_comm fma_comm neg_neg neg_add neg_mul neg_fma fma_neg_side abs_neg neg_scale in
/-- BladeFloatMirror.v `symmetric_cell`. -/
theorem symmetric_cell (e : expr F) (E : exch e e) (P : par e false) (qi qj v : F)
    (H : EV qi (neg qj) e v) : ∃ w, EV qj (neg qi) e w ∧ same w v :=
  mirrored_cell add mul fma neg absf scale same same_refl same_trans add_same mul_same fma_same
    neg_same abs_same scale_same add_comm mul_comm fma_comm neg_neg neg_add neg_mul neg_fma
    fma_neg_side abs_neg neg_scale e false E P qi qj v H

include same_refl same_trans add_same mul_same fma_same neg_same abs_same scale_same add_comm
  mul_comm fma_comm neg_neg neg_add neg_mul neg_fma fma_neg_side abs_neg neg_scale in
/-- BladeFloatMirror.v `antisymmetric_cell`. -/
theorem antisymmetric_cell (e : expr F) (E : exch e e) (P : par e true) (qi qj v : F)
    (H : EV qi (neg qj) e v) : ∃ w, EV qj (neg qi) e w ∧ same w (neg v) :=
  mirrored_cell add mul fma neg absf scale same same_refl same_trans add_same mul_same fma_same
    neg_same abs_same scale_same add_comm mul_comm fma_comm neg_neg neg_add neg_mul neg_fma
    fma_neg_side abs_neg neg_scale e true E P qi qj v H

include same_refl same_sym same_trans add_same mul_same fma_same neg_same abs_same scale_same
  add_comm mul_comm fma_comm neg_neg neg_add neg_mul neg_fma fma_neg_side abs_neg neg_scale
  cancel zeroish_same zeroish_add zeroish_mul zeroish_neg zeroish_abs zeroish_scale in
/-- BladeFloatMirror.v `diagonal`. A legal value of `k(x, -x)` is a zero, or not a number: the
cell a strict triangle does not store, and reads as 0. -/
theorem diagonal (e : expr F) (Z : zdiag e) :
    ∀ x, ∃ v, EV x (neg x) e v ∧ zeroish v := by
  induction Z with
  | @zd_pair l r hex hp =>
    intro x
    obtain ⟨vl, Hl⟩ := ev_total add mul fma neg absf scale x (neg x) l
    obtain ⟨w, Hw, Sw⟩ := joint_sign add mul fma neg absf scale same same_refl same_trans
      add_same mul_same fma_same neg_same abs_same scale_same mul_comm neg_neg neg_add neg_mul
      neg_fma fma_neg_side abs_neg neg_scale _ _ _ _ Hl _ hp
    rw [neg_neg] at Hw
    have Hr := exchange add mul fma neg absf scale add_comm mul_comm fma_comm fma_neg_side _ _ _
      _ Hw _ hex
    exact ⟨add vl w, .ev_add Hl Hr,
      zeroish_same (add vl (neg vl)) _ (add_same _ _ _ _ (same_refl _) (same_sym _ _ Sw))
        (cancel vl)⟩
  | zd_add _ _ ih1 ih2 =>
    intro x
    obtain ⟨a, Ha, Za⟩ := ih1 x
    obtain ⟨b, Hb, Zb⟩ := ih2 x
    exact ⟨add a b, .ev_add Ha Hb, zeroish_add _ _ Za Zb⟩
  | @zd_mul_l l r _ ih =>
    intro x
    obtain ⟨a, Ha, Za⟩ := ih x
    obtain ⟨b, Hb⟩ := ev_total add mul fma neg absf scale x (neg x) r
    exact ⟨mul a b, .ev_mul Ha Hb, zeroish_mul _ _ Za⟩
  | @zd_mul_r l r _ ih =>
    intro x
    obtain ⟨b, Hb, Zb⟩ := ih x
    obtain ⟨a, Ha⟩ := ev_total add mul fma neg absf scale x (neg x) l
    refine ⟨mul a b, .ev_mul Ha Hb, ?_⟩
    rw [mul_comm]
    exact zeroish_mul _ _ Zb
  | zd_neg _ ih =>
    intro x
    obtain ⟨a, Ha, Za⟩ := ih x
    exact ⟨neg a, .ev_neg Ha, zeroish_neg _ Za⟩
  | zd_abs _ ih =>
    intro x
    obtain ⟨a, Ha, Za⟩ := ih x
    exact ⟨absf a, .ev_abs Ha, zeroish_abs _ Za⟩
  | zd_div _ ih =>
    intro x
    obtain ⟨a, Ha, Za⟩ := ih x
    exact ⟨scale _ a, .ev_div Ha, zeroish_scale _ _ Za⟩

/-! The plain case: nothing to contract. -/

/-- The value with nothing fused. -/
def value (x y : F) (e : expr F) : F :=
  match e with
  | .X => x
  | .Y => y
  | .Cst c => c
  | .Add l r => add (value x y l) (value x y r)
  | .Mul l r => mul (value x y l) (value x y r)
  | .Neg e' => neg (value x y e')
  | .Abs e' => absf (value x y e')
  | .Div e' k => scale k (value x y e')

local notation "VAL" => value add mul neg absf scale

/-- BladeFloatMirror.v `ev_value`. -/
theorem ev_value (x y : F) (e : expr F) : EV x y e (VAL x y e) := by
  induction e with
  | X => exact .ev_x
  | Y => exact .ev_y
  | Cst c => exact .ev_c
  | Add l r ihl ihr => exact .ev_add ihl ihr
  | Mul l r ihl ihr => exact .ev_mul ihl ihr
  | Neg e ih => exact .ev_neg ih
  | Abs e ih => exact .ev_abs ih
  | Div e k ih => exact .ev_div ih

/-- No product or quotient anywhere inside. -/
inductive pfree : expr F → Prop where
  | pf_x : pfree X
  | pf_y : pfree Y
  | pf_c {c : F} : pfree (Cst c)
  | pf_add {l r : expr F} : pfree l → pfree r → pfree (Add l r)
  | pf_neg {e : expr F} : pfree e → pfree (Neg e)
  | pf_abs {e : expr F} : pfree e → pfree (Abs e)

/-- Plain: every operand of a sum is product-free. Products, negations, `abs` and divisions by a
literal may stand above sums. -/
inductive plain : expr F → Prop where
  | pl_x : plain X
  | pl_y : plain Y
  | pl_c {c : F} : plain (Cst c)
  | pl_add {l r : expr F} : pfree l → pfree r → plain (Add l r)
  | pl_mul {l r : expr F} : plain l → plain r → plain (Mul l r)
  | pl_neg {e : expr F} : plain e → plain (Neg e)
  | pl_abs {e : expr F} : plain e → plain (Abs e)
  | pl_div {e : expr F} {k : F} : plain e → plain (Div e k)

/-- BladeFloatMirror.v `pfree_plain`. -/
theorem pfree_plain (e : expr F) (H : pfree e) : plain e := by
  induction H with
  | pf_x => exact .pl_x
  | pf_y => exact .pl_y
  | pf_c => exact .pl_c
  | pf_add hl hr _ _ => exact .pl_add hl hr
  | pf_neg _ ih => exact .pl_neg ih
  | pf_abs _ ih => exact .pl_abs ih

/-- BladeFloatMirror.v `plain_single`. A plain kernel has one legal value: no contraction
applies to it. -/
theorem plain_single (x y : F) (e : expr F) (v : F) (H : EV x y e v) :
    plain e → v = VAL x y e := by
  induction H with
  | ev_x => intro _; rfl
  | ev_y => intro _; rfl
  | ev_c => intro _; rfl
  | ev_add _ _ ihl ihr =>
    intro P
    cases P with
    | pl_add pl pr =>
      simp only [value]
      rw [← ihl (pfree_plain _ pl), ← ihr (pfree_plain _ pr)]
  | ev_fma_l _ _ _ _ _ _ =>
    intro P
    cases P with
    | pl_add pl pr => cases pl
  | ev_fma_r _ _ _ _ _ _ =>
    intro P
    cases P with
    | pl_add pl pr => cases pr
  | ev_fnma_l _ _ _ _ _ _ =>
    intro P
    cases P with
    | pl_add pl pr =>
      cases pl with
      | pf_neg h => cases h
  | ev_fnma_r _ _ _ _ _ _ =>
    intro P
    cases P with
    | pl_add pl pr =>
      cases pr with
      | pf_neg h => cases h
  | ev_mul _ _ ihl ihr =>
    intro P
    cases P with
    | pl_mul pl pr =>
      simp only [value]
      rw [← ihl pl, ← ihr pr]
  | ev_neg _ ih =>
    intro P
    cases P with
    | pl_neg pe =>
      simp only [value]
      rw [← ih pe]
  | ev_abs _ ih =>
    intro P
    cases P with
    | pl_abs pe =>
      simp only [value]
      rw [← ih pe]
  | ev_div _ ih =>
    intro P
    cases P with
    | pl_div pe =>
      simp only [value]
      rw [← ih pe]

include same_refl same_trans add_same mul_same fma_same neg_same abs_same scale_same add_comm
  mul_comm fma_comm neg_neg neg_add neg_mul neg_fma fma_neg_side abs_neg neg_scale in
/-- BladeFloatMirror.v `plain_mirrored_cell`. -/
theorem plain_mirrored_cell (e : expr F) (p : Bool) (E : exch e e) (P : par e p) (L : plain e)
    (qi qj : F) : same (VAL qj (neg qi) e) (flip neg p (VAL qi (neg qj) e)) := by
  obtain ⟨w, Hw, Sw⟩ := mirrored_cell add mul fma neg absf scale same same_refl same_trans
    add_same mul_same fma_same neg_same abs_same scale_same add_comm mul_comm fma_comm neg_neg
    neg_add neg_mul neg_fma fma_neg_side abs_neg neg_scale e p E P qi qj _
    (ev_value add mul fma neg absf scale qi (neg qj) e)
  rw [← plain_single add mul fma neg absf scale _ _ _ _ Hw L]
  exact Sw

include same_refl same_trans add_same mul_same fma_same neg_same abs_same scale_same add_comm
  mul_comm fma_comm neg_neg neg_add neg_mul neg_fma fma_neg_side abs_neg neg_scale in
/-- BladeFloatMirror.v `plain_symmetric_cell`. -/
theorem plain_symmetric_cell (e : expr F) (E : exch e e) (P : par e false) (L : plain e)
    (qi qj : F) : same (VAL qj (neg qi) e) (VAL qi (neg qj) e) :=
  plain_mirrored_cell add mul fma neg absf scale same same_refl same_trans add_same mul_same
    fma_same neg_same abs_same scale_same add_comm mul_comm fma_comm neg_neg neg_add neg_mul
    neg_fma fma_neg_side abs_neg neg_scale e false E P L qi qj

include same_refl same_trans add_same mul_same fma_same neg_same abs_same scale_same add_comm
  mul_comm fma_comm neg_neg neg_add neg_mul neg_fma fma_neg_side abs_neg neg_scale in
/-- BladeFloatMirror.v `plain_antisymmetric_cell`. -/
theorem plain_antisymmetric_cell (e : expr F) (E : exch e e) (P : par e true) (L : plain e)
    (qi qj : F) : same (VAL qj (neg qi) e) (neg (VAL qi (neg qj) e)) :=
  plain_mirrored_cell add mul fma neg absf scale same same_refl same_trans add_same mul_same
    fma_same neg_same abs_same scale_same add_comm mul_comm fma_comm neg_neg neg_add neg_mul
    neg_fma fma_neg_side abs_neg neg_scale e true E P L qi qj

include same_refl same_sym same_trans add_same mul_same fma_same neg_same abs_same scale_same
  add_comm mul_comm fma_comm neg_neg neg_add neg_mul neg_fma fma_neg_side abs_neg neg_scale
  cancel zeroish_same zeroish_add zeroish_mul zeroish_neg zeroish_abs zeroish_scale in
/-- BladeFloatMirror.v `plain_diagonal`. -/
theorem plain_diagonal (e : expr F) (Z : zdiag e) (L : plain e) (x : F) :
    zeroish (VAL x (neg x) e) := by
  obtain ⟨v, Hv, Zv⟩ := diagonal add mul fma neg absf scale same zeroish same_refl same_sym
    same_trans add_same mul_same fma_same neg_same abs_same scale_same add_comm mul_comm fma_comm
    neg_neg neg_add neg_mul neg_fma fma_neg_side abs_neg neg_scale cancel zeroish_same
    zeroish_add zeroish_mul zeroish_neg zeroish_abs zeroish_scale e Z x
  rw [← plain_single add mul fma neg absf scale _ _ _ _ Hv L]
  exact Zv

end FloatModel

end Blade.FloatMirror
