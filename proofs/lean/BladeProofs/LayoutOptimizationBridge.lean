module

public import Mathlib
public import BladeProofs.Layout
public import BladeProofs.CompositionalOptimization

/-!
# BladeLayoutOptimizationBridge.v

The connection from the layout results to the compositional optimizer: the canonical schedule of
`Layout` under an executable admission check, and the bridge from its stride minimum to resource
dominance. This is a mathematical bridge, not verification of the F# lowering; the hypotheses are
obligations for a compiler instantiation.

Encoding: as in `Layout`, with the section variables `d G refs admissible` as explicit arguments
and each section hypothesis an argument of the theorems that use it. The Rocq binder `prefix` is
`pre` (a Lean keyword).
-/

@[expose] public section

namespace Blade.LayoutOptimizationBridge

open Blade.Layout Blade.CompositionalOptimization

/-- BladeLayoutOptimizationBridge.v `forward_reduction_certificate`. This does not license
changing an IEEE tree without its own permission. -/
theorem forward_reduction_certificate (op : ℕ → ℕ → ℕ) (a n : ℕ) (g : ℕ → ℕ)
    (Hc : ∀ x y, op x y = op y x) (Ha : ∀ x y z, op x (op y z) = op (op x y) z) :
    reduce_bwd op a n g = reduce_fwd op a n g := direction_is_free_gauge op a n g Hc Ha

section ForwardLayout

variable (d : ℕ) (G refs : List (List ℕ)) (admissible : sched → Bool)

/-- The licensed schedules that pass the checker. Admission must certify canonical-read
semantics, legal contiguous curried traversal, numerical permissions and the exact boundary. -/
def admissible_space : List sched := (sched_space d G refs).filter admissible

/-- The empty fallback has no admissibility guarantee: a client must establish nonemptiness
before treating this as a valid realization. -/
def forward_canon : sched :=
  match admissible_space d G refs admissible with
  | [] => canon_sched d G refs
  | s :: rest => foldpick sched_cost sched_key s rest

/-- BladeLayoutOptimizationBridge.v `forward_canon_in_space`. -/
theorem forward_canon_in_space (Hne : admissible_space d G refs admissible ≠ []) :
    forward_canon d G refs admissible ∈ admissible_space d G refs admissible := by
  unfold forward_canon
  split
  · next h => exact absurd h Hne
  · next s rest h => rw [h]; exact foldpick_in sched_cost sched_key rest s

/-- BladeLayoutOptimizationBridge.v `forward_canon_minimal`. -/
theorem forward_canon_minimal (s : sched) (Hs : s ∈ admissible_space d G refs admissible) :
    sched_cost (forward_canon d G refs admissible) ≤ sched_cost s := by
  unfold forward_canon
  split
  · next h => rw [h] at Hs; simp at Hs
  · next s0 rest h => rw [h] at Hs; exact foldpick_min sched_cost sched_key rest s0 s Hs

/-- BladeLayoutOptimizationBridge.v `forward_canon_certificate`. -/
theorem forward_canon_certificate (Hne : admissible_space d G refs admissible ≠ []) :
    forward_canon d G refs admissible ∈ sched_space d G refs ∧
      admissible (forward_canon d G refs admissible) = true ∧
      ∀ s, s ∈ sched_space d G refs → admissible s = true →
        sched_cost (forward_canon d G refs admissible) ≤ sched_cost s := by
  obtain ⟨Hi, Ha⟩ := List.mem_filter.mp (forward_canon_in_space d G refs admissible Hne)
  exact ⟨Hi, Ha, fun s Hs Has =>
    forward_canon_minimal d G refs admissible s (List.mem_filter.mpr ⟨Hs, Has⟩)⟩

/-- BladeLayoutOptimizationBridge.v `zero_order_feasible_iff_selected_zero`. Zero is the Kendall
metric of `Layout`, not a hardware-time claim. -/
theorem zero_order_feasible_iff_selected_zero (Hne : admissible_space d G refs admissible ≠ []) :
    (∃ s, s ∈ admissible_space d G refs admissible ∧ sched_cost s = 0) ↔
      sched_cost (forward_canon d G refs admissible) = 0 := by
  constructor
  · rintro ⟨s, Hs, Hz⟩
    have h := forward_canon_minimal d G refs admissible s Hs
    omega
  · exact fun Hz => ⟨_, forward_canon_in_space d G refs admissible Hne, Hz⟩

/-- BladeLayoutOptimizationBridge.v `existing_canon_if_admissible`. -/
theorem existing_canon_if_admissible (Hne : sched_space d G refs ≠ [])
    (Ha : admissible (canon_sched d G refs) = true) :
    canon_sched d G refs ∈ admissible_space d G refs admissible ∧
      ∀ s, s ∈ admissible_space d G refs admissible →
        sched_cost (canon_sched d G refs) ≤ sched_cost s :=
  ⟨List.mem_filter.mpr ⟨canonical_is_in_space d G refs Hne, Ha⟩,
    fun s Hs => canonical_is_cost_minimal d G refs s (List.mem_filter.mp Hs).1⟩

/-- Every minimum is kept, for when later resource costs differ between equal strides. -/
def minimum_stride_space : List sched :=
  (admissible_space d G refs admissible).filter
    (fun s => sched_cost s == sched_cost (forward_canon d G refs admissible))

/-- BladeLayoutOptimizationBridge.v `minimum_stride_space_spec`. -/
theorem minimum_stride_space_spec (s : sched) :
    s ∈ minimum_stride_space d G refs admissible ↔
      s ∈ admissible_space d G refs admissible ∧
        sched_cost s = sched_cost (forward_canon d G refs admissible) := by
  unfold minimum_stride_space
  rw [List.mem_filter, beq_iff_eq]

/-- BladeLayoutOptimizationBridge.v `selected_realization_is_sound_and_forward`. -/
theorem selected_realization_is_sound_and_forward
    (realizes_boundary_soundly_and_forward : sched → Prop)
    (checker_sound : ∀ s, s ∈ sched_space d G refs → admissible s = true →
      realizes_boundary_soundly_and_forward s)
    (Hne : admissible_space d G refs admissible ≠ []) :
    realizes_boundary_soundly_and_forward (forward_canon d G refs admissible) := by
  obtain ⟨Hi, Ha, _⟩ := forward_canon_certificate d G refs admissible Hne
  exact checker_sound _ Hi Ha

/-- BladeLayoutOptimizationBridge.v `layout_minimum_lifts_to_resource_dominance`. The resource
factorization and its monotonicity are hypotheses; where they fail, keep the alternatives on the
resource frontier. -/
theorem layout_minimum_lifts_to_resource_dominance (resource : sched → cost)
    (cost_of_stride : ℕ → cost)
    (resource_factor : ∀ s, s ∈ admissible_space d G refs admissible →
      resource s = cost_of_stride (sched_cost s))
    (resource_monotone : ∀ x y, x ≤ y → cost_le (cost_of_stride x) (cost_of_stride y))
    (Hne : admissible_space d G refs admissible ≠ []) (s : sched)
    (Hs : s ∈ admissible_space d G refs admissible) :
    cost_le (resource (forward_canon d G refs admissible)) (resource s) := by
  rw [resource_factor _ (forward_canon_in_space d G refs admissible Hne), resource_factor s Hs]
  exact resource_monotone _ _ (forward_canon_minimal d G refs admissible s Hs)

/-- BladeLayoutOptimizationBridge.v `layout_replacement_in_cost_context`. -/
theorem layout_replacement_in_cost_context (resource : sched → cost)
    (cost_of_stride : ℕ → cost)
    (resource_factor : ∀ s, s ∈ admissible_space d G refs admissible →
      resource s = cost_of_stride (sched_cost s))
    (resource_monotone : ∀ x y, x ≤ y → cost_le (cost_of_stride x) (cost_of_stride y))
    (Hne : admissible_space d G refs admissible ≠ []) (s : sched) (pre suffix : cost)
    (Hs : s ∈ admissible_space d G refs admissible) :
    cost_le (compose (compose pre (resource (forward_canon d G refs admissible))) suffix)
      (compose (compose pre (resource s)) suffix) :=
  contextual_cost_replacement _ _ _ _
    (layout_minimum_lifts_to_resource_dominance d G refs admissible resource cost_of_stride
      resource_factor resource_monotone Hne s Hs)

end ForwardLayout

end Blade.LayoutOptimizationBridge
