module

public import Mathlib.Tactic.Ring
public import BladeProofs.StructuralCalls
public import BladeProofs.RelativeAction
public import BladeProofs.IndexedAction

/-!
# BladeSharedTransform.v

Mirrors `src/StructuralTransform.fs`. Inputs are checked words of swaps and the two commuting
involutions. Axes here are natural numbers.

Encoding: `list_eq_dec Nat.eq_dec p q` is the decidable proposition `p = q`; `xorb` is `^^`;
`Z.add`, `Z.sub`, `Z.mul` are lambdas over `ℤ`.
-/

@[expose] public section

namespace Blade.SharedTransform

open Blade.StructuralCalls Blade.RelativeAction

def exact_op (op : bin) : Option (ℤ → ℤ → ℤ) :=
  match op with
  | .Plus => some (fun a b => a + b)
  | .Minus => some (fun a b => a - b)
  | .Times => some (fun a b => a * b)
  | .Divide | .Other => none

abbrev signed := IndexedAction.signed

/-- BladeSharedTransform.v `dispatch_mirror`. -/
theorem dispatch_mirror (op : bin) (f : ℤ → ℤ → ℤ) (x y b : Bool) (E : exact_op op = some f)
    (H : result_sign (dispatch op x y) x = some b) (a c : ℤ) :
    f (signed x a) (signed y c) = signed b (f a c) := by
  cases op <;> simp only [exact_op, Option.some.injEq, reduceCtorEq] at E <;> subst E <;>
    cases x <;> cases y <;> simp [dispatch, result_sign] at H <;> subst H <;>
    simp [IndexedAction.signed] <;> ring

/-- BladeSharedTransform.v `dispatch_zero`. -/
theorem dispatch_zero (op : bin) (f : ℤ → ℤ → ℤ) (x y : Bool) (E : exact_op op = some f)
    (H : result_sign (dispatch op x y) x = some true) (a c : ℤ) (L : x = true → a = 0)
    (R : y = true → c = 0) : f a c = 0 := by
  cases op <;> simp only [exact_op, Option.some.injEq, reduceCtorEq] at E <;> subst E <;>
    cases x <;> cases y <;> simp [dispatch, result_sign] at H <;> simp_all

/-- BladeSharedTransform.v `division_boundary`. -/
theorem division_boundary :
    dispatch .Divide false true = .Full ∧ dispatch .Divide true true = .Gather false := by
  decide

/-- Per-class signatures returned by `IRStorage`. Only the three simple exchange classes have a
whole-pool transform and a flat canonical fold. -/
inductive simple where
  | Sym
  | Anti
  | Herm
deriving DecidableEq, Repr

def mirror (c : simple) : action :=
  match c with
  | .Sym => unit_action
  | .Anti => step Neg
  | .Herm => step Conj

def strict (c : simple) : Bool :=
  match c with
  | .Anti => true
  | _ => false

def gram (complex : Bool) : simple := if complex then .Herm else .Sym

def wreath (levels : List Bool) : action :=
  if levels.all (fun x => x) then unit_action else step Neg

/-- BladeSharedTransform.v `exchange_twice`. -/
theorem exchange_twice (c : simple) : compose (mirror c) (mirror c) = unit_action := by
  cases c <;> rfl

/-- BladeSharedTransform.v `wreath_needs_sign`. -/
theorem wreath_needs_sign (levels : List Bool) :
    (wreath levels).sign = true ↔ false ∈ levels := by
  induction levels with
  | nil => simp [wreath, unit_action]
  | cons b t ih => cases b <;> simp_all [wreath, unit_action, step, is_neg]

end Blade.SharedTransform
