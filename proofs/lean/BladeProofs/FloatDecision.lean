module

public import Mathlib
public import BladeProofs.FloatMirror

/-!
# BladeFloatDecision.v

Executable judgment on flattened, floating-point typed scalar trees. Integers intern literal
spellings and capture IDs in separate spaces. Divisors intern the signed literal tree. The
frontend supplies the nonzero-at-width test. Unsupported syntax projects to `Outside`.
Subtraction stays ordered, even though the model interprets it by adding a negation. No
reassociation or polynomial normalization.

Encoding: Rocq's `matches` is `«matches»` (`matches` is a Lean keyword); `Nat.eqb`, `Bool.eqb`
are `==`; `xorb` is `^^`; Rocq's module alias `M` is the namespace `Blade.FloatMirror`, whose
type argument `F` is implicit here.
-/

@[expose] public section

namespace Blade.FloatDecision

inductive tree where
  | A
  | B
  | Lit (n : ℕ)
  | Capture (n : ℕ)
  | Plus (l r : tree)
  | Minus (l r : tree)
  | Times (l r : tree)
  | Opp (e : tree)
  | Magnitude (e : tree)
  | Quot (e : tree) (k : ℕ) (nonzero : Bool)
  | Outside
deriving DecidableEq, Repr

open tree

/-- With swap off, test identity up to commuted operands. With swap on, match the other
parameter at each leaf. -/
def «matches» (swap : Bool) (l r : tree) : Bool :=
  match l, r with
  | .A, .A | .B, .B => !swap
  | .A, .B | .B, .A => swap
  | .Lit i, .Lit j | .Capture i, .Capture j => i == j
  | .Plus a b, .Plus c d | .Times a b, .Times c d =>
    («matches» swap a c && «matches» swap b d) || («matches» swap a d && «matches» swap b c)
  | .Minus a b, .Minus c d => «matches» swap a c && «matches» swap b d
  | .Opp a, .Opp b | .Magnitude a, .Magnitude b => «matches» swap a b
  | .Quot a k ok, .Quot b h yes => (k == h) && (ok == yes) && «matches» swap a b
  | _, _ => false

def core (negative : Bool) (t : tree) : Bool × tree :=
  match t with
  | .Opp u => core (!negative) u
  | _ => (negative, t)

def doubles (sub : Bool) (l r : tree) : Bool :=
  let (s, a) := core false l
  let (t, b) := core sub r
  (s == t) && «matches» false a b

/-- Under sums only literals and the two rounded cells are admissible. -/
def fragment (under_sum : Bool) (e : tree) : Bool :=
  match e with
  | .A | .B | .Lit _ => true
  | .Capture _ => !under_sum
  | .Plus l r => fragment true l && fragment true r && !(doubles false l r)
  | .Minus l r => fragment true l && fragment true r && !(doubles true l r)
  | .Times l r => !under_sum && fragment false l && fragment false r
  | .Opp a | .Magnitude a => fragment under_sum a
  | .Quot a _ ok => !under_sum && ok && fragment false a
  | .Outside => false

def parity (e : tree) : Option Bool :=
  match e with
  | .A | .B => some true
  | .Lit _ | .Capture _ => some false
  | .Plus l r | .Minus l r =>
    match parity l, parity r with
    | some p, some q => if p == q then some p else none
    | _, _ => none
  | .Times l r =>
    match parity l, parity r with
    | some p, some q => some (p ^^ q)
    | _, _ => none
  | .Opp a | .Quot a _ _ => parity a
  | .Magnitude a => (parity a).map (fun _ => false)
  | .Outside => none

def odd (e : tree) : Bool :=
  match parity e with
  | some true => true
  | _ => false

def diagonal (e : tree) : Bool :=
  match e with
  | .Plus l r => («matches» true l r && odd l) || (diagonal l && diagonal r)
  | .Minus l r => diagonal l && diagonal r
  | .Times l r => diagonal l || diagonal r
  | .Opp a | .Magnitude a | .Quot a _ _ => diagonal a
  | _ => false

def inspect (e : tree) : Option (Bool × Option Bool × Bool) :=
  if fragment false e then some («matches» true e e, parity e, diagonal e) else none

def strict (e : tree) : Bool :=
  match inspect e with
  | some (true, some true, true) => true
  | _ => false

section Sound

open Blade.FloatMirror

variable {F : Type} (literal capture divisor : ℕ → F)

def denote (e : tree) : expr F :=
  match e with
  | .A => .X
  | .B => .Y
  | .Lit n => .Cst (literal n)
  | .Capture n => .Cst (capture n)
  | .Plus l r => .Add (denote l) (denote r)
  | .Minus l r => .Add (denote l) (.Neg (denote r))
  | .Times l r => .Mul (denote l) (denote r)
  | .Opp a => .Neg (denote a)
  | .Magnitude a => .Abs (denote a)
  | .Quot a k _ => .Div (denote a) (divisor k)
  | .Outside => .X -- unreachable on acceptance

local notation "DEN" => denote literal capture divisor

/-- BladeFloatDecision.v `exchange_ok`. -/
theorem exchange_ok (e f : tree) (H : «matches» true e f = true) : exch (DEN e) (DEN f) := by
  induction e generalizing f with
  | A =>
    cases f with
    | B => exact .ex_xy
    | _ => simp [«matches»] at H
  | B =>
    cases f with
    | A => exact .ex_yx
    | _ => simp [«matches»] at H
  | Lit i =>
    cases f with
    | Lit j =>
      simp only [«matches», beq_iff_eq] at H
      subst H
      exact .ex_c
    | _ => simp [«matches»] at H
  | Capture i =>
    cases f with
    | Capture j =>
      simp only [«matches», beq_iff_eq] at H
      subst H
      exact .ex_c
    | _ => simp [«matches»] at H
  | Plus a b iha ihb =>
    cases f with
    | Plus c d =>
      simp only [«matches», Bool.or_eq_true, Bool.and_eq_true] at H
      rcases H with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .ex_add (iha _ h1) (ihb _ h2)
      · exact .ex_add_sw (iha _ h1) (ihb _ h2)
    | _ => simp [«matches»] at H
  | Minus a b iha ihb =>
    cases f with
    | Minus c d =>
      simp only [«matches», Bool.and_eq_true] at H
      exact .ex_add (iha _ H.1) (.ex_neg (ihb _ H.2))
    | _ => simp [«matches»] at H
  | Times a b iha ihb =>
    cases f with
    | Times c d =>
      simp only [«matches», Bool.or_eq_true, Bool.and_eq_true] at H
      rcases H with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .ex_mul (iha _ h1) (ihb _ h2)
      · exact .ex_mul_sw (iha _ h1) (ihb _ h2)
    | _ => simp [«matches»] at H
  | Opp a iha =>
    cases f with
    | Opp b => exact .ex_neg (iha _ (by simpa [«matches»] using H))
    | _ => simp [«matches»] at H
  | Magnitude a iha =>
    cases f with
    | Magnitude b => exact .ex_abs (iha _ (by simpa [«matches»] using H))
    | _ => simp [«matches»] at H
  | Quot a k ok iha =>
    cases f with
    | Quot b h yes =>
      simp only [«matches», Bool.and_eq_true, beq_iff_eq] at H
      obtain ⟨⟨hk, _⟩, hm⟩ := H
      subst hk
      exact .ex_div (iha _ hm)
    | _ => simp [«matches»] at H
  | Outside => simp [«matches»] at H

/-- BladeFloatDecision.v `parity_ok`. -/
theorem parity_ok (e : tree) (p : Bool) (H : parity e = some p) : par (DEN e) p := by
  induction e generalizing p with
  | A => simp only [parity, Option.some.injEq] at H; subst H; exact .par_x
  | B => simp only [parity, Option.some.injEq] at H; subst H; exact .par_y
  | Lit n => simp only [parity, Option.some.injEq] at H; subst H; exact .par_c
  | Capture n => simp only [parity, Option.some.injEq] at H; subst H; exact .par_c
  | Plus l r ihl ihr =>
    simp only [parity] at H
    cases hl : parity l with
    | none => simp [hl] at H
    | some pl =>
      cases hr : parity r with
      | none => simp [hl, hr] at H
      | some pr =>
        simp only [hl, hr] at H
        split at H
        next heq =>
          simp only [beq_iff_eq] at heq
          simp only [Option.some.injEq] at H
          subst heq
          subst H
          exact .par_add (ihl _ hl) (ihr _ hr)
        next => simp at H
  | Minus l r ihl ihr =>
    simp only [parity] at H
    cases hl : parity l with
    | none => simp [hl] at H
    | some pl =>
      cases hr : parity r with
      | none => simp [hl, hr] at H
      | some pr =>
        simp only [hl, hr] at H
        split at H
        next heq =>
          simp only [beq_iff_eq] at heq
          simp only [Option.some.injEq] at H
          subst heq
          subst H
          exact .par_add (ihl _ hl) (.par_neg (ihr _ hr))
        next => simp at H
  | Times l r ihl ihr =>
    simp only [parity] at H
    cases hl : parity l with
    | none => simp [hl] at H
    | some pl =>
      cases hr : parity r with
      | none => simp [hl, hr] at H
      | some pr =>
        simp only [hl, hr, Option.some.injEq] at H
        subst H
        exact .par_mul (ihl _ hl) (ihr _ hr)
  | Opp a ih => exact .par_neg (ih _ (by simpa [parity] using H))
  | Magnitude a ih =>
    simp only [parity] at H
    cases ha : parity a with
    | none => simp [ha] at H
    | some q =>
      simp only [ha, Option.map_some, Option.some.injEq] at H
      subst H
      exact .par_abs (ih _ ha)
  | Quot a k ok ih => exact .par_div (ih _ (by simpa [parity] using H))
  | Outside => simp [parity] at H

/-- BladeFloatDecision.v `diagonal_ok`. -/
theorem diagonal_ok (e : tree) (H : diagonal e = true) : zdiag (DEN e) := by
  induction e with
  | Plus l r ihl ihr =>
    simp only [diagonal, Bool.or_eq_true, Bool.and_eq_true] at H
    rcases H with ⟨E, O⟩ | ⟨h1, h2⟩
    · have hp : parity l = some true := by
        cases hp : parity l with
        | none => simp [odd, hp] at O
        | some b =>
          cases b
          · simp [odd, hp] at O
          · rfl
      exact .zd_pair (exchange_ok literal capture divisor l r E)
        (parity_ok literal capture divisor l true hp)
    · exact .zd_add (ihl h1) (ihr h2)
  | Minus l r ihl ihr =>
    simp only [diagonal, Bool.and_eq_true] at H
    exact .zd_add (ihl H.1) (.zd_neg (ihr H.2))
  | Times l r ihl ihr =>
    simp only [diagonal, Bool.or_eq_true] at H
    rcases H with h | h
    · exact .zd_mul_l (ihl h)
    · exact .zd_mul_r (ihr h)
  | Opp a ih => exact .zd_neg (ih (by simpa [diagonal] using H))
  | Magnitude a ih => exact .zd_abs (ih (by simpa [diagonal] using H))
  | Quot a k ok ih => exact .zd_div (ih (by simpa [diagonal] using H))
  | _ => simp [diagonal] at H

/-- BladeFloatDecision.v `sum_ok`. -/
theorem sum_ok (e : tree) (H : fragment true e = true) : pfree (DEN e) := by
  induction e with
  | A => exact .pf_x
  | B => exact .pf_y
  | Lit n => exact .pf_c
  | Plus l r ihl ihr =>
    simp only [fragment, Bool.and_eq_true] at H
    exact .pf_add (ihl H.1.1) (ihr H.1.2)
  | Minus l r ihl ihr =>
    simp only [fragment, Bool.and_eq_true] at H
    exact .pf_add (ihl H.1.1) (.pf_neg (ihr H.1.2))
  | Opp a ih => exact .pf_neg (ih (by simpa [fragment] using H))
  | Magnitude a ih => exact .pf_abs (ih (by simpa [fragment] using H))
  | _ => simp [fragment] at H

/-- BladeFloatDecision.v `fragment_ok`. -/
theorem fragment_ok (e : tree) (H : fragment false e = true) : plain (DEN e) := by
  induction e with
  | A => exact .pl_x
  | B => exact .pl_y
  | Lit n => exact .pl_c
  | Capture n => exact .pl_c
  | Plus l r _ _ =>
    simp only [fragment, Bool.and_eq_true] at H
    exact .pl_add (sum_ok literal capture divisor l H.1.1)
      (sum_ok literal capture divisor r H.1.2)
  | Minus l r _ _ =>
    simp only [fragment, Bool.and_eq_true] at H
    exact .pl_add (sum_ok literal capture divisor l H.1.1)
      (.pf_neg (sum_ok literal capture divisor r H.1.2))
  | Times l r ihl ihr =>
    simp only [fragment, Bool.and_eq_true] at H
    exact .pl_mul (ihl H.1.2) (ihr H.2)
  | Opp a ih => exact .pl_neg (ih (by simpa [fragment] using H))
  | Magnitude a ih => exact .pl_abs (ih (by simpa [fragment] using H))
  | Quot a k ok ih =>
    simp only [fragment, Bool.and_eq_true] at H
    exact .pl_div (ih H.2)
  | Outside => simp [fragment] at H

/-- BladeFloatDecision.v `strict_sound`. Exactly the premises of `plain_antisymmetric_cell` and
`plain_diagonal`. Quantified over all trees and all interpretations of the scalar tokens. -/
theorem strict_sound (e : tree) (H : strict e = true) :
    exch (DEN e) (DEN e) ∧ par (DEN e) true ∧ zdiag (DEN e) ∧ plain (DEN e) := by
  have hP : fragment false e = true := by
    by_contra h
    simp [strict, inspect, h] at H
  simp only [strict, inspect, hP, ↓reduceIte] at H
  split at H
  next heq =>
    simp only [Option.some.injEq, Prod.mk.injEq] at heq
    obtain ⟨E, S, D⟩ := heq
    exact ⟨exchange_ok literal capture divisor e e E, parity_ok literal capture divisor e true S,
      diagonal_ok literal capture divisor e D, fragment_ok literal capture divisor e hP⟩
  next => simp at H

end Sound

end Blade.FloatDecision
