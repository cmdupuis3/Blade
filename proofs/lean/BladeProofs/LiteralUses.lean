module

public import Mathlib
public import BladeProofs.LiteralDivisor
public import BladeProofs.FloatDecision

/-!
# BladeLiteralUses.v

A literal-only prefix, followed by an arbitrary number of reads at arbitrary positions in the
floating decision fragment. Unary signs are syntax, not parity. Source substitution is the
specification, not the implementation: a local is resolved once and its tree is shared.

Encoding: `Nat.iter n f x` is `f^[n] x` (`Nat.iterate`); `fold_left`, `fold_right` are
`List.foldl`, `List.foldr`; Rocq's module aliases `L`, `D` are the namespaces
`Blade.LiteralDivisor`, `Blade.FloatDecision`.
-/

@[expose] public section

namespace Blade.LiteralUses

open Blade.FloatDecision (tree)
open Blade.LiteralDivisor (rhs env token)

inductive expr where
  | Fixed (t : tree)
  | Read (v : rhs)
  | Unary (op : tree → tree) (a : expr)
  | Binary (op : tree → tree → tree) (a b : expr)
  | Divide (a : expr) (d : rhs)

def subst (n : ℕ) (v : rhs) (e : expr) : expr :=
  match e with
  | .Fixed t => .Fixed t
  | .Read u => .Read (LiteralDivisor.subst n v u)
  | .Unary op a => .Unary op (subst n v a)
  | .Binary op a b => .Binary op (subst n v a) (subst n v b)
  | .Divide a d => .Divide (subst n v a) (LiteralDivisor.subst n v d)

def material (t : token) : tree := tree.Opp^[t.signs] (.Lit t.bits)

def read (rho : env) (u : rhs) : tree :=
  match LiteralDivisor.lookup rho u with
  | some t => material t
  | none => .Outside

/-- BladeLiteralUses.v `sign_retained`. -/
theorem sign_retained (rho : env) (u : rhs) (t : token)
    (H : LiteralDivisor.lookup rho u = some t) :
    read rho (.Negative u) = .Opp (read rho u) := by
  simp [read, LiteralDivisor.lookup, H, material, LiteralDivisor.negate,
    Function.iterate_succ_apply']

abbrev binding := ℕ × rhs

def collect (rho : env) (bs : List binding) : env :=
  bs.foldl (fun r b => LiteralDivisor.bind r b.1 b.2) rho

def inline_all (bs : List binding) (e : expr) : expr :=
  bs.foldr (fun b a => subst b.1 b.2 a) e

section Projection

variable (intern : ℕ → ℕ → ℕ)

def project (rho : env) (e : expr) : tree :=
  match e with
  | .Fixed t => t
  | .Read v => read rho v
  | .Unary op a => op (project rho a)
  | .Binary op a b => op (project rho a) (project rho b)
  | .Divide a d => LiteralDivisor.project intern rho (project rho a) d

/-- BladeLiteralUses.v `all_uses`. -/
theorem all_uses (rho : env) (n : ℕ) (v : rhs) (e : expr) :
    project intern (LiteralDivisor.bind rho n v) e = project intern rho (subst n v e) := by
  induction e with
  | Fixed t => rfl
  | Read u => simp [project, subst, read, LiteralDivisor.resolve_bind]
  | Unary op a ih => simp [project, subst, ih]
  | Binary op a b iha ihb => simp [project, subst, iha, ihb]
  | Divide a d ih => simp [project, subst, ih, LiteralDivisor.inline_divisor]

/-- BladeLiteralUses.v `prefix_substitution`. -/
theorem prefix_substitution (bs : List binding) (rho : env) (e : expr) :
    project intern (collect rho bs) e = project intern rho (inline_all bs e) := by
  induction bs generalizing rho with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨n, v⟩ := b
    show project intern (collect (LiteralDivisor.bind rho n v) bs) e =
      project intern rho (subst n v (inline_all bs e))
    rw [ih, all_uses]

/-- BladeLiteralUses.v `all_decisions`. -/
theorem all_decisions (bs : List binding) (rho : env) (e : expr) :
    FloatDecision.inspect (project intern (collect rho bs) e) =
        FloatDecision.inspect (project intern rho (inline_all bs e)) ∧
      FloatDecision.strict (project intern (collect rho bs) e) =
        FloatDecision.strict (project intern rho (inline_all bs e)) := by
  rw [prefix_substitution]
  exact ⟨rfl, rfl⟩

/-- BladeLiteralUses.v `prefix_sound`. -/
theorem prefix_sound (F : Type) (lit cap div : ℕ → F) (bs : List binding) (rho : env)
    (e : expr) (H : FloatDecision.strict (project intern (collect rho bs) e) = true) :
    let t := FloatDecision.denote lit cap div (project intern rho (inline_all bs e))
    FloatMirror.exch t t ∧ FloatMirror.par t true ∧ FloatMirror.zdiag t ∧
      FloatMirror.plain t := by
  rw [prefix_substitution] at H
  exact FloatDecision.strict_sound lit cap div _ H

end Projection

end Blade.LiteralUses
