module

public import Mathlib
public import BladeProofs.DMWF

@[expose] public section

/-!
# BladeShape.v: the enumeration of a shape has no duplicates
-/

namespace Blade.Shape

open Blade.DMWF

/-- BladeShape.v `canonical_length`. -/
theorem canonical_length : ∀ (r l u : ℕ) (t : List ℕ), canonical r l u t → t.length = r := by
  intro r
  induction r with
  | zero =>
    intro l u t h
    cases t with
    | nil => rfl
    | cons i t' => exact absurd h (by simp [canonical])
  | succ r ih =>
    intro l u t h
    cases t with
    | nil => exact absurd h (by simp [canonical])
    | cons i t' => simp [ih i u t' h.2]

/-- BladeShape.v `enumShape_NoDup`. -/
theorem enumShape_NoDup : ∀ s : Blade.DMWF.Shape, (enumShape s).Nodup := by
  intro s
  induction s with
  | nil => simp [enumShape]
  | cons c s ih =>
    rw [enumShape, List.nodup_flatMap]
    refine ⟨fun t _ => ih.map (List.append_right_injective t), ?_⟩
    refine List.Pairwise.imp_of_mem ?_ (enum_NoDup c.ix_r c.ix_l c.ix_u)
    intro t1 t2 h1 h2 hne
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro b ⟨x1, _, rfl⟩ ⟨x2, _, h⟩
    have l1 := canonical_length _ _ _ _ (enum_sound _ _ _ _ h1)
    have l2 := canonical_length _ _ _ _ (enum_sound _ _ _ _ h2)
    exact hne (List.append_inj_left h (by omega)).symm

end Blade.Shape
