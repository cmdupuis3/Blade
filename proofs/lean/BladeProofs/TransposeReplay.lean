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

/-- The swap permutation sends an input slot to its output slot. Compare
axis IDs in those slots, including repeated IDs and equal-sized named axes. -/
def axesMatch (s : Side) : Bool :=
  (List.range s.axes.length).all fun k =>
    decide (s.resultAxes[perm s.steps k]? = s.axes[k]?)

def AxesCorrect (s : Side) : Prop :=
  s.resultAxes.length = s.axes.length ∧
  ∀ k, k < s.axes.length → s.resultAxes[perm s.steps k]? = s.axes[k]?

def eligible (u v : Side) : Bool :=
  let rank := u.axes.length
  decide (2 ≤ rank ∧ u.resultAxes = v.resultAxes ∧
    u.resultAxes.length = rank ∧ 0 < v.steps.length ∧ v.steps.length < u.steps.length) &&
    u.steps.all (inRange rank) && v.steps.all (inRange rank) &&
    axesMatch u && axesMatch v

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

/-- A swap materializes a copy at the next unused pool ID. The counter
describes logical allocations at this rewrite site, before storage reuse.
An empty chain would keep the caller's original pool. -/
def outputPool (root high : Nat) : List op → Nat
  | [] => root
  | _ :: rest => outputPool (high + 1) (high + 1) rest

private theorem fresh {ops : List op} (pos : 0 < ops.length) (root high : Nat) :
    high < outputPool root high ops := by
  induction ops generalizing root high with
  | nil => simp at pos
  | cons step rest ih =>
    simp only [outputPool]
    cases rest with
    | nil => exact Nat.lt_succ_self high
    | cons _ _ => exact Nat.lt_trans (Nat.lt_succ_self high) (ih (by simp) _ _)

def Normalization (u v : Side) : Prop :=
  AxesCorrect u ∧ AxesCorrect v ∧ ReadsAgree u v ∧
  ∀ root high, high < outputPool root high u.steps ∧ high < outputPool root high v.steps

theorem accepted_normalization (u v : Side) (h : accepts u v = true) : Normalization u v := by
  have reads := accepted_reads u v h
  simp only [accepts, eligible, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨_, same, len, pos, shorter⟩, _⟩, _⟩, left⟩, right⟩, _, axesEq, _⟩ := h
  have correct (s : Side) (hs : axesMatch s = true) (n : s.resultAxes.length = s.axes.length) :
      AxesCorrect s :=
    ⟨n, fun k hk => of_decide_eq_true (List.all_eq_true.mp hs k (List.mem_range.mpr hk))⟩
  exact ⟨correct u left len, correct v right (by rw [← same, ← axesEq, len]), reads,
    fun root high => ⟨fresh (Nat.lt_trans pos shorter) root high, fresh pos root high⟩⟩

end Blade.TransposeReplay

-- A local replay may be built without the full library audit. Check the
-- transitive dependencies of the theorem before producing a usable module.
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for a in ← Lean.collectAxioms ``Blade.TransposeReplay.accepted_normalization do
    unless allowed.contains a do throwError "unexpected dependency of accepted_normalization: {a}"
