module

public import Mathlib
public import BladeProofs.StructuralCalls
public import BladeProofs.SharedTransform
public import BladeProofs.StructuralAB
public import BladeProofs.ErasedViews
public import BladeProofs.ViewAlias

/-!
# BladeTypedProvenance.v

Structural evidence belongs to the typed occurrence. Reading a variable starts a new spine.
Retyping its storage is a boundary, and an erased wrapper cannot recreate evidence on the other
side of a boundary.

Encoding: Rocq's module aliases `E` and `V` are the namespaces `Blade.ErasedViews` and
`Blade.ViewAlias`; `nth_error` is `l[i]?`.
-/

@[expose] public section

namespace Blade.TypedProvenance

open Blade.StructuralCalls (classify number class_witness)
open Blade.StructuralAB

def advance_use (p : Option input) (s : ErasedViews.stage) : Option input :=
  match s with
  | .Pass => p
  | .Keep o => p.map (fun x => ViewAlias.extend x [o])
  | .Boundary => none

def checked (p : Option input) (steps : List ErasedViews.stage) : Option input :=
  steps.foldl advance_use p

/-- BladeTypedProvenance.v `blocked`. -/
theorem blocked (steps : List ErasedViews.stage) : checked none steps = none := by
  induction steps with
  | nil => rfl
  | cons s rest ih => cases s <;> exact ih

/-- BladeTypedProvenance.v `check_project`. Relate incremental checking to the source
projection, including the prefix of a previously named view. -/
theorem check_project (steps : List ErasedViews.stage) (x : input) :
    checked (some x) steps = (ErasedViews.project steps).map (ViewAlias.extend x) := by
  induction steps generalizing x with
  | nil =>
    obtain ⟨s, v, o⟩ := x
    simp [checked, ErasedViews.project, ViewAlias.extend]
  | cons s rest ih =>
    cases s with
    | Pass => exact ih x
    | Keep o =>
      show checked (some (ViewAlias.extend x [o])) rest = _
      rw [ih]
      simp only [ErasedViews.project]
      cases ErasedViews.project rest with
      | none => rfl
      | some w => simp [ViewAlias.extend, List.append_assoc]
    | Boundary => exact blocked rest

/-- A pack can have arbitrary grouping. The compiler checks each leaf once, then flattens the
argument slots for the consumer. -/
inductive pack where
  | Leaf (p : Option input) (steps : List ErasedViews.stage)
  | Join (l r : pack)

def direct (t : pack) : List (Option input) :=
  match t with
  | .Leaf p steps =>
    [match p with
     | some x => (ErasedViews.project steps).map (ViewAlias.extend x)
     | none => none]
  | .Join a b => direct a ++ direct b

def splice (t : pack) (acc : List (Option input)) : List (Option input) :=
  match t with
  | .Leaf p steps => checked p steps :: acc
  | .Join a b => splice a (splice b acc)

/-- BladeTypedProvenance.v `splice_direct`. -/
theorem splice_direct (t : pack) (acc : List (Option input)) :
    splice t acc = direct t ++ acc := by
  induction t generalizing acc with
  | Leaf p steps =>
    cases p with
    | some x => simp [splice, direct, check_project]
    | none => simp [splice, direct, blocked]
  | Join a b iha ihb => simp [splice, direct, iha, ihb, List.append_assoc]

/-- BladeTypedProvenance.v `same_partition`. -/
theorem same_partition (rank : ℕ) (t : pack) (pre post : List (Option input)) :
    labels rank (pre ++ splice t post) = labels rank (pre ++ direct t ++ post) := by
  rw [splice_direct, List.append_assoc]

/-- Loop formers compare keys. Calls number classes. These decisions agree at any two distinct
positions, even when both have lost their origin. -/
def shares (rank : ℕ) (l r : Option input) : Bool :=
  match l, r with
  | some x, some y => same rank x y
  | _, _ => false

/-- BladeTypedProvenance.v `unknown_later`. -/
theorem unknown_later (xs rs : List (Option oriented)) (i c : ℕ) (E : xs[i]? = some none)
    (H : (classify rs xs)[i]? = some c) : rs.length ≤ c := by
  induction xs generalizing rs i with
  | nil => simp at E
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at E
      subst E
      simp only [classify, List.getElem?_cons_zero, Option.some.injEq, number] at H
      omega
    | succ i =>
      simp only [List.getElem?_cons_succ] at E
      simp only [classify, List.getElem?_cons_succ] at H
      have h := ih (StructuralCalls.extend rs x) i E H
      unfold StructuralCalls.extend at h
      split_ifs at h
      · exact h
      · simp at h; omega

/-- BladeTypedProvenance.v `distinct_unknowns`. -/
theorem distinct_unknowns (xs rs : List (Option oriented)) (i j : ℕ) (L : i < j)
    (A : xs[i]? = some none) (B : xs[j]? = some none) :
    (classify rs xs)[i]? ≠ (classify rs xs)[j]? := by
  induction xs generalizing rs i j with
  | nil => simp at A
  | cons x xs ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at A
        subst A
        simp only [List.getElem?_cons_succ] at B
        intro H
        simp only [classify, List.getElem?_cons_zero, List.getElem?_cons_succ, number] at H
        have hx : StructuralCalls.extend rs (none : Option oriented) = rs ++ [none] := by
          simp [StructuralCalls.extend, number]
        rw [hx] at H
        have F := unknown_later xs (rs ++ [none]) j rs.length B H.symm
        simp at F
      | succ i =>
        simp only [List.getElem?_cons_succ] at A B
        simp only [classify, List.getElem?_cons_succ]
        exact ih (StructuralCalls.extend rs x) i j (by omega) A B

/-- BladeTypedProvenance.v `call_loop_agreement`. -/
theorem call_loop_agreement (rank : ℕ) (xs : List (Option input)) (i j : ℕ)
    (l r : Option input) (L : i < j) (A : xs[i]? = some l) (B : xs[j]? = some r) :
    (labels rank xs)[i]? = (labels rank xs)[j]? ↔ shares rank l r = true := by
  cases l with
  | some x =>
    cases r with
    | some y => exact sharing_exact rank xs i j x y A B
    | none =>
      simp only [shares]
      constructor
      · intro H
        have Ai : (xs.map (known rank))[i]? = some (some (key rank x)) := by simp [A, known]
        have Bj : (xs.map (known rank))[j]? = some none := by simp [B, known]
        obtain ⟨c, C, M, _⟩ := class_witness (xs.map (known rank)) [] i _ Ai
        obtain ⟨d, D, N, _⟩ := class_witness (xs.map (known rank)) [] j _ Bj
        unfold labels at H
        rw [C, D] at H
        have hcd : c = d := by simpa using H
        subst hcd
        rw [M] at N
        simp at N
      · intro h; simp at h
  | none =>
    cases r with
    | some y =>
      simp only [shares]
      constructor
      · intro H
        have Ai : (xs.map (known rank))[i]? = some none := by simp [A, known]
        have Bj : (xs.map (known rank))[j]? = some (some (key rank y)) := by simp [B, known]
        obtain ⟨c, C, M, _⟩ := class_witness (xs.map (known rank)) [] i _ Ai
        obtain ⟨d, D, N, _⟩ := class_witness (xs.map (known rank)) [] j _ Bj
        unfold labels at H
        rw [C, D] at H
        have hcd : c = d := by simpa using H
        subst hcd
        rw [M] at N
        simp at N
      · intro h; simp at h
    | none =>
      simp only [shares]
      constructor
      · intro H
        exact absurd H (distinct_unknowns (xs.map (known rank)) [] i j L
          (by simp [A, known]) (by simp [B, known]))
      · intro h; simp at h

end Blade.TypedProvenance
