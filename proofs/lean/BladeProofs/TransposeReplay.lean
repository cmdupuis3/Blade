module

public import BladeProofs.TransformCore
public import BladeProofs.StorageReplay
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-!
# Transpose replay

These inputs describe two IR expressions at the same evaluation site. Blade
checks the concrete leaf, element type and named axes before projecting them.
An empty chain needs an independent copy-on-bind witness.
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

open Blade.StorageReplay

/-- Empty replacements are admitted only at a binding that copies on bind.
The separate alias pass may subsequently prove this copy unobservable. -/
def identityAt (u v : Side) (dst : Int) : Bool :=
  decide (u.root = v.root ∧ v.root ≠ dst ∧ u.axes = v.axes ∧ 2 ≤ u.axes.length ∧
    u.resultAxes = u.axes ∧ v.resultAxes = u.axes ∧
    0 < u.steps.length ∧ v.steps = [] ∧
    summarize u.axes.length u.steps = summarize v.axes.length v.steps) &&
  u.steps.all (inRange u.axes.length) && axesMatch u && axesMatch v

def boundPool (root high : Nat) (steps : List op) :=
  if steps.isEmpty then high + 1 else outputPool root high steps

def CopyAt (u v : Side) (dst : Int) : Prop :=
  v.root ≠ dst ∧ u.root = v.root ∧ v.steps = [] ∧ AxesCorrect u ∧ AxesCorrect v ∧
  ReadsAgree u v ∧ ∀ root high,
    high < boundPool root high u.steps ∧ high < boundPool root high v.steps

theorem accepted_copy (u v : Side) (dst : Int) (h : identityAt u v dst = true) :
    CopyAt u v dst := by
  simp only [identityAt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨root, ne, axesEq, _, a, b, pos, empty, eq⟩, _⟩, left⟩, right⟩ := h
  have correct (s : Side) (hs : axesMatch s = true) (n : s.resultAxes = s.axes) :
      AxesCorrect s :=
    ⟨congrArg List.length n, fun k hk =>
      of_decide_eq_true (List.all_eq_true.mp hs k (List.mem_range.mpr hk))⟩
  refine ⟨ne, root, empty, correct u left a, correct v right (b.trans axesEq), ?_, ?_⟩
  · intro V store out
    rw [← root, ← axesEq]
    rw [← axesEq] at eq
    exact replay_sound V id id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      u.axes.length u.steps v.steps (store u.root) out eq
  · intro base high
    rw [empty]
    have nonempty : u.steps.isEmpty = false := by
      cases e : u.steps with
      | nil => simp [e] at pos
      | cons => rfl
    simpa [boundPool, nonempty] using fresh pos base high

/-- The alias is of the same source and destination as the preceding
cancellation. Every later covered observation of the shared pool agrees
with the original chain's value at the binding. -/
def AliasAfter (u v : Side) (dst : Int) (g : Graph) : Prop :=
    AliasSafe g v.root dst ∧
    ∀ (V : Type) (s : Int → List Nat → Option V) (out : Nat → Nat)
      (es : List (Int × (List Nat → Option V))), Covered g es →
      structural_read id id u.axes.length (s u.root) u.steps out =
      structural_read id id v.axes.length (run s es v.root) v.steps out

theorem alias_after_copy (u v : Side) (dst : Int) (g : Graph)
    (copy : CopyAt u v dst) (alias : AliasSafe g v.root dst) : AliasAfter u v dst g := by
  refine ⟨alias, ?_⟩
  intro V s out es cov
  obtain ⟨_, _, _, _, _, reads, _⟩ := copy
  rw [reads V s out, alias.2.2.1 _ s es cov]

def combined (p q : Side) : Side :=
  ⟨p.root, p.axes, q.resultAxes, p.steps ++ q.steps⟩

def named (p q : Side) (seeds : List Int) : Bool :=
  decide (p.root ≠ q.root ∧ p.root ∈ seeds ∧ q.root ∈ seeds ∧
    p.resultAxes = q.axes ∧ p.resultAxes.length = p.axes.length ∧
    q.resultAxes.length = q.axes.length ∧ 0 < p.steps.length ∧ 0 < q.steps.length) &&
  p.steps.all (inRange p.axes.length) && q.steps.all (inRange q.axes.length) &&
  axesMatch p && axesMatch q

private theorem chainPerm (a b : List op) (k : Nat) :
    perm (a ++ b) k = perm b (perm a k) := by
  induction a generalizing k with
  | nil => rfl
  | cons o l ih => exact ih (move o k)

private theorem noAction {V : Type} (ops : List op) :
    payload (id : V → V) id ops = id := by
  funext v
  induction ops generalizing v with
  | nil => rfl
  | cons o l ih => cases o <;> simp [payload, act, ih]

/-- A materialized intermediate and its root retain their snapshots. The
outer chain reads the intermediate at its permuted coordinate. -/
def Splice (p q v : Side) (dst : Int) (g : Graph) : Prop :=
  CopyAt (combined p q) v dst ∧ AxesCorrect p ∧ AxesCorrect q ∧
  ∀ (V : Type) (base : Int → List Nat → Option V)
    (images : Int → (Nat → Nat) → Option V)
    (es : List (Int × ((Nat → Nat) → Option V))) (out : Nat → Nat),
    Covered g es →
    images p.root = structural_read id id v.axes.length (base v.root) v.steps →
    images q.root = structural_read id id p.axes.length (base p.root) p.steps →
    run images es q.root (fun k => out (perm q.steps k)) = run images es p.root out

theorem accepted_splice (p q v : Side) (dst : Int) (g : Graph) (seeds : List Int)
    (stable : Stable g seeds) (copy : CopyAt (combined p q) v dst)
    (h : named p q seeds = true) : Splice p q v dst g := by
  simp only [named, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨_, a, b, _, lp, lq, _, _⟩, _⟩, _⟩, hp⟩, hq⟩ := h
  refine ⟨copy, ⟨lp, fun k hk => of_decide_eq_true
    (List.all_eq_true.mp hp k (List.mem_range.mpr hk))⟩,
    ⟨lq, fun k hk => of_decide_eq_true
    (List.all_eq_true.mp hq k (List.mem_range.mpr hk))⟩, ?_⟩
  intro V base images es out cov root mid
  obtain ⟨_, _, _, _, _, reads, _⟩ := copy
  rw [unchanged stable b _ _ cov, unchanged stable a _ _ cov, root, mid, ← reads V base out]
  simp [structural_read, combined, chainPerm, noAction]

end Blade.TransposeReplay

-- A local replay may be built without the full library audit. Check the
-- transitive dependencies of the theorem before producing a usable module.
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in [``Blade.TransposeReplay.accepted_normalization,
              ``Blade.TransposeReplay.accepted_copy,
              ``Blade.StorageReplay.accepted_stability,
              ``Blade.StorageReplay.accepted_alias,
              ``Blade.TransposeReplay.alias_after_copy,
              ``Blade.TransposeReplay.accepted_splice] do
    for a in ← Lean.collectAxioms thm do
      unless allowed.contains a do throwError "unexpected dependency of {thm}: {a}"
