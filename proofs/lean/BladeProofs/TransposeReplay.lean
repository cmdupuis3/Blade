module

public import BladeProofs.TransformCore
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-!
# Transpose replay

These inputs describe two IR expressions at the same evaluation site. Blade
checks the concrete leaf, element type and named axes before projecting them.
Only a strictly shorter chain that still materializes a fresh copy is in scope.
-/

@[expose] public section

namespace Blade.TransposeReplay

open Blade.StructuralCalls Blade.SharedTransform

structure Side where
  root : Int
  axes : List Int
  resultAxes : List Int
  steps : List op

def inRange (rank : Nat) : op → Bool
  | .Swap i j => decide (i < rank ∧ j < rank)
  | _ => false

def eligible (u v : Side) : Bool :=
  let rank := u.axes.length
  decide (u.resultAxes = v.resultAxes ∧
    u.resultAxes.length = rank ∧ 0 < v.steps.length ∧ v.steps.length < u.steps.length) &&
    u.steps.all (inRange rank) && v.steps.all (inRange rank)

/-- Recompute both permutations. No permutation supplied by the optimizer is trusted. -/
def accepts (u v : Side) : Bool :=
  eligible u v && decide (u.root = v.root ∧ u.axes = v.axes ∧
    summarize u.axes.length u.steps = summarize v.axes.length v.steps)

/-- Payload actions are identities in the swap-only fragment. Both reads use
the same environment, which represents one version of each binding. -/
def ReadsAgree (u v : Side) : Prop :=
  ∀ (V : Type) (store : Int → List Nat → Option V) (out : Nat → Nat),
    structural_read id id u.axes.length (store u.root) u.steps out =
    structural_read id id v.axes.length (store v.root) v.steps out

theorem accepted_reads (u v : Side) (h : accepts u v = true) : ReadsAgree u v := by
  intro V store out
  unfold accepts at h
  have e : u.root = v.root ∧ u.axes = v.axes ∧
      summarize u.axes.length u.steps = summarize v.axes.length v.steps :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  obtain ⟨root, axesEq, same⟩ := e
  rw [← root, ← axesEq]
  rw [← axesEq] at same
  exact replay_sound V id id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    u.axes.length u.steps v.steps (store u.root) out same

end Blade.TransposeReplay

-- A local replay may be built without the full library audit. Check the
-- transitive dependencies of the theorem before producing a usable module.
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for a in ← Lean.collectAxioms ``Blade.TransposeReplay.accepted_reads do
    unless allowed.contains a do throwError "unexpected dependency of accepted_reads: {a}"
