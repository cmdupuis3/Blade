module

public import Mathlib
public import BladeProofs.FloatDecision

/-!
# BladeLiteralDivisor.v

Projection before `FloatDecision`. Slots are binder IDs. The frontend supplies the literal token
and the nonzero test at the supported width. Every unary minus is retained: mirror matching
compares the signed syntax.

Encoding: `Nat.eqb` is `==`; Rocq's module alias `D` is the namespace `Blade.FloatDecision`.
-/

@[expose] public section

namespace Blade.LiteralDivisor

open Blade.FloatDecision (tree)

inductive rhs where
  | Literal (id : ℕ) (ok : Bool)
  | Local (slot : ℕ)
  | Negative (e : rhs)
  | Other
deriving DecidableEq, Repr

structure token where
  Tok ::
  bits : ℕ
  signs : ℕ
  nonzero : Bool
deriving DecidableEq, Repr

export token (Tok)

abbrev env := ℕ → Option token
def empty : env := fun _ => none
def negate (t : token) : token := Tok t.bits (t.signs + 1) t.nonzero

def lookup (rho : env) (e : rhs) : Option token :=
  match e with
  | .Literal k ok => some (Tok k 0 ok)
  | .Local n => rho n
  | .Negative u => (lookup rho u).map negate
  | .Other => none

def bind (rho : env) (n : ℕ) (v : rhs) : env :=
  fun k => if k == n then lookup rho v else rho k

def subst (n : ℕ) (v : rhs) (e : rhs) : rhs :=
  match e with
  | .Local k => if k == n then v else e
  | .Negative u => .Negative (subst n v u)
  | _ => e

/-- BladeLiteralDivisor.v `resolve_bind`. -/
theorem resolve_bind (rho : env) (n : ℕ) (v e : rhs) :
    lookup (bind rho n v) e = lookup rho (subst n v e) := by
  induction e with
  | Literal k ok => rfl
  | Local slot => by_cases h : (slot == n) = true <;> simp [lookup, bind, subst, h]
  | Negative u ih => simp [lookup, subst, ih]
  | Other => rfl

section Projection

variable (intern : ℕ → ℕ → ℕ)

def project (rho : env) (a : tree) (e : rhs) : tree :=
  match lookup rho e with
  | some t => .Quot a (intern t.bits t.signs) t.nonzero
  | none => .Outside

/-- BladeLiteralDivisor.v `inline_divisor`. Equality of trees makes the result valid even inside
a mirror test with a second quotient, where preserving only nonzero would not do. -/
theorem inline_divisor (rho : env) (n : ℕ) (v : rhs) (a : tree) (e : rhs) :
    project intern (bind rho n v) a e = project intern rho a (subst n v e) := by
  unfold project
  rw [resolve_bind]

/-- BladeLiteralDivisor.v `reject`. -/
theorem reject (rho : env) (a : tree) (e : rhs)
    (H : (lookup rho e).map token.nonzero ≠ some true) :
    FloatDecision.inspect (project intern rho a e) = none := by
  unfold project
  cases h : lookup rho e with
  | none => rfl
  | some t =>
    obtain ⟨k, s, nz⟩ := t
    cases nz
    · rfl
    · simp [h] at H

/-- BladeLiteralDivisor.v `sum_decision`. -/
theorem sum_decision (rho : env) (e : rhs) :
    FloatDecision.strict (project intern rho (.Plus .A .B) e) =
      match lookup rho e with
      | some t => t.nonzero
      | none => false := by
  unfold project
  cases h : lookup rho e with
  | none => rfl
  | some t =>
    obtain ⟨k, s, nz⟩ := t
    cases nz
    · rfl
    · simp [FloatDecision.strict, FloatDecision.inspect, FloatDecision.fragment,
        FloatDecision.matches, FloatDecision.parity, FloatDecision.diagonal,
        FloatDecision.doubles, FloatDecision.core, FloatDecision.odd]

/-- BladeLiteralDivisor.v `local_strict_sound`. Transfer the soundness theorem to the inlined
body. -/
theorem local_strict_sound (F : Type) (lit cap div : ℕ → F) (rho : env) (n : ℕ) (v : rhs)
    (a : tree) (e : rhs)
    (H : FloatDecision.strict (project intern (bind rho n v) a e) = true) :
    let t := FloatDecision.denote lit cap div (project intern rho a (subst n v e))
    FloatMirror.exch t t ∧ FloatMirror.par t true ∧ FloatMirror.zdiag t ∧
      FloatMirror.plain t := by
  rw [inline_divisor] at H
  exact FloatDecision.strict_sound lit cap div _ H

end Projection

end Blade.LiteralDivisor
