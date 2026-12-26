module

public import Mathlib
public import BladeProofs.StructuralCalls
public import BladeProofs.SharedTransform
public import BladeProofs.StructuralAB
public import BladeProofs.ViewAlias

/-!
# BladeErasedViews.v

A checker step is classified after checking shape, axes and static counts. `Pass` requires that
the very same typed operand is returned. A snapshot, retyping or arbitrary simplification cannot
supply this evidence.
-/

@[expose] public section

namespace Blade.ErasedViews

open Blade.StructuralCalls (op root)
open Blade.SharedTransform (summarize simple)
open Blade.StructuralAB Blade.ViewAlias

inductive stage where
  | Pass
  | Keep (o : op)
  | Boundary
deriving DecidableEq, Repr

export stage (Pass Keep Boundary)

def exchange (c : simple) : stage :=
  match c with
  | .Sym => Pass
  | .Anti => Keep .Neg
  | .Herm => Keep .Conj

def replicate (n : ℕ) : stage :=
  match n with
  | 1 => Pass
  | _ => Boundary

def project (steps : List stage) : Option (List op) :=
  match steps with
  | [] => some []
  | Pass :: rest => project rest
  | Keep o :: rest => (project rest).map (List.cons o)
  | Boundary :: _ => none

/-- BladeErasedViews.v `exchange_action`. -/
theorem exchange_action (c : simple) (rank : ℕ) :
    (project [exchange c]).map (fun w => (summarize rank w).2) =
      some (SharedTransform.mirror c) := by
  cases c <;> rfl

/-- BladeErasedViews.v `singleton_only`. -/
theorem singleton_only (n : ℕ) : project [replicate n] = some [] ↔ n = 1 :=
  match n with
  | 0 => by simp [replicate, project]
  | 1 => by simp [replicate, project]
  | n + 2 => by
    have h : replicate (n + 2) = Boundary := rfl
    simp [h, project]

/-- Arbitrary interleavings. In particular an unsupported operation anywhere remains a boundary,
even when surrounded by pass-through steps. -/
def residual (s : stage) : Bool :=
  match s with
  | Pass => false
  | _ => true

/-- BladeErasedViews.v `erase`. -/
theorem erase (steps : List stage) : project steps = project (steps.filter residual) := by
  induction steps with
  | nil => rfl
  | cons s rest ih => cases s <;> simp [project, residual, List.filter_cons, ih]

/-- BladeErasedViews.v `boundary`. -/
theorem boundary (pre post : List stage) : project (pre ++ Boundary :: post) = none := by
  induction pre with
  | nil => rfl
  | cons s rest ih => cases s <;> simp [project, ih]

def checked_link (n : ℕ) (stable : Bool) (steps : List stage) : link :=
  match project steps with
  | some w => Link n stable w
  | none => Link n false []

/-- BladeErasedViews.v `copy_guard`. -/
theorem copy_guard (steps : List stage) (n : ℕ) (stable : Bool) (x : input) (bs : List link)
    (H : project steps = some []) :
    (∃ y, resolve x (checked_link n stable steps :: bs) = some y) ↔
      stable = true ∧ bs.all link.certified = true := by
  rw [resolve_guard]
  unfold checked_link
  rw [H]
  simp

/-- BladeErasedViews.v `erased_partition`. -/
theorem erased_partition (steps : List stage) (rank : ℕ) (before after : List (Option input))
    (x : input) (n : ℕ) (bs : List link) (y z : input) (suffix : List op)
    (H : project steps = some []) (H0 : resolve x bs = some y)
    (H1 : resolve x (checked_link n true steps :: bs) = some z) :
    labels rank (before ++ some (extend z suffix) :: after) =
      labels rank (before ++ some (extend y suffix) :: after) := by
  unfold checked_link at H1
  rw [H] at H1
  exact alias_partition rank before after x n bs y z suffix H0 H1

section Evaluation

variable {V B : Type} (neg conj : V → V) (rank : ℕ) (cells : root → ℕ → List ℕ → Option V)
  (coord : ℕ → ℕ → ℕ) (kernel : Option V → Option V → B)

/-- BladeErasedViews.v `erased_canonical`. -/
theorem erased_canonical (neg2 : ∀ x, neg (neg x) = x) (conj2 : ∀ x, conj (conj x) = x)
    (commute : ∀ x, neg (conj x) = conj (neg x)) (steps : List stage) (n : ℕ) (x y : input)
    (suffix : List op) (other : input) (eligible : Bool) (i j : ℕ)
    (P : project steps = some []) (R : resolve x [checked_link n true steps] = some y) :
    let a := extend y suffix
    let b := extend x suffix
    layoutA rank eligible a other = layoutA rank eligible b other ∧
      canonicalA neg conj rank cells coord kernel eligible a other i j =
        canonicalA neg conj rank cells coord kernel eligible b other i j := by
  intro a b
  refine substituteA neg conj rank cells coord kernel neg2 conj2 commute _ _ _ _ eligible i j
    ?_ rfl
  unfold checked_link at R
  rw [P] at R
  simp [resolve] at R
  subst R
  show key rank (extend (bind_view x (Link n true [])) suffix) = key rank (extend x suffix)
  rw [key_eq, key_eq]
  simp [extend, bind_view, StructuralCalls.strip]

end Evaluation

end Blade.ErasedViews
