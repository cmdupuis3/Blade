module

public import Mathlib
public import BladeProofs.DMWF

@[expose] public section

/-!
# BladeTrinity.v: the applicative combination, the fold closure, the arity-indexed output family

Encoding: Rocq's `concat` is `List.flatten`, `Forall2` is `List.Forall₂`, `fold_right Nat.mul 1`
is `List.prod`, and Rocq's `Set` is Lean's `Type`.
-/

namespace Blade.Trinity

open Blade.DMWF

/-- BladeTrinity.v `enumShape_app`: `<*>` is shape concatenation. -/
theorem enumShape_app : ∀ (s1 s2 : Blade.DMWF.Shape) (t : List ℕ),
    t ∈ enumShape (s1 ++ s2) ↔
      ∃ t1 t2, t = t1 ++ t2 ∧ t1 ∈ enumShape s1 ∧ t2 ∈ enumShape s2 := by
  intro s1
  induction s1 with
  | nil =>
    intro s2 t
    simp [enumShape]
  | cons c s1 ih =>
    intro s2 t
    simp only [List.cons_append, enumShape, List.mem_flatMap, List.mem_map, ih]
    constructor
    · rintro ⟨th, hth, tr, ⟨t1, t2, rfl, h1, h2⟩, rfl⟩
      exact ⟨th ++ t1, t2, by simp, ⟨th, hth, t1, h1, rfl⟩, h2⟩
    · rintro ⟨t1, t2, rfl, ⟨th, hth, tr, htr, rfl⟩, h2⟩
      exact ⟨th, hth, tr ++ t2, ⟨tr, t2, rfl, htr, h2⟩, by simp⟩

/-- BladeTrinity.v `enumShape_app_length`: cardinality is multiplicative under `<*>`. -/
theorem enumShape_app_length (s1 s2 : Blade.DMWF.Shape) :
    (enumShape (s1 ++ s2)).length = (enumShape s1).length * (enumShape s2).length := by
  rw [enumShape_length, enumShape_length, enumShape_length, List.map_append, List.prod_append]

/-- BladeTrinity.v `trinity_fold_closure`: the tuples of a fold of `<*>` over any number of
shapes are exactly the concatenations of per-shape tuples. -/
theorem trinity_fold_closure : ∀ (shapes : List Blade.DMWF.Shape) (t : List ℕ),
    t ∈ enumShape shapes.flatten ↔
      ∃ parts : List (List ℕ),
        t = parts.flatten ∧ parts.length = shapes.length ∧
          List.Forall₂ (fun s p => p ∈ enumShape s) shapes parts := by
  intro shapes
  induction shapes with
  | nil =>
    intro t
    simp only [List.flatten_nil, enumShape, List.mem_singleton, List.length_nil,
      List.length_eq_zero_iff]
    constructor
    · rintro rfl
      exact ⟨[], rfl, rfl, List.Forall₂.nil⟩
    · rintro ⟨parts, rfl, rfl, _⟩
      rfl
  | cons a shapes ih =>
    intro t
    simp only [List.flatten_cons, enumShape_app, ih, List.length_cons]
    constructor
    · rintro ⟨t1, t2, rfl, h1, parts, rfl, hlen, hF⟩
      exact ⟨t1 :: parts, by simp, by simp [hlen], List.Forall₂.cons h1 hF⟩
    · rintro ⟨parts, rfl, hlen, hF⟩
      cases hF with
      | cons hp hps =>
        rename_i p ps
        exact ⟨p, ps.flatten, by simp, hp, ps, rfl, by simpa using hlen, hps⟩

/-- BladeTrinity.v `rew_rt`: transport along a type equality and back. -/
theorem rew_rt (X Y : Type) (e : X = Y) (y : Y) : cast e (cast e.symm y) = y := by
  subst e
  rfl

/-- BladeTrinity.v `nat_not_arrow`: `ℕ` is not the type `ℕ → ℕ`, by Cantor's diagonal through
the transport functions of a hypothetical type equality. -/
theorem nat_not_arrow : (ℕ : Type) ≠ (ℕ → ℕ) := by
  intro e
  let f : ℕ → ℕ → ℕ := fun x => cast e x
  let g : (ℕ → ℕ) → ℕ := fun h => cast e.symm h
  have fg : ∀ h, f (g h) = h := fun h => rew_rt _ _ e h
  let d : ℕ → ℕ := fun x => f x x + 1
  have ed : f (g d) = d := fg d
  have contra : d (g d) = d (g d) + 1 := by
    have h1 : d (g d) = f (g d) (g d) + 1 := rfl
    rw [ed] at h1
    exact h1
  omega

/-- BladeTrinity.v `OutT`: the `r`-ary curried output type. -/
def OutT (T : Type) : ℕ → Type
  | 0 => T
  | r + 1 => ℕ → OutT T r

/-- BladeTrinity.v `output_family_not_constant`: the output type is a family indexed by the
arity, and it is not a constant family. -/
theorem output_family_not_constant : OutT ℕ 0 ≠ OutT ℕ 1 := nat_not_arrow

end Blade.Trinity
