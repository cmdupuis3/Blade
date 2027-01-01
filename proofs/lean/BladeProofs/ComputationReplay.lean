module

public import BladeProofs.IndexDomain
public import BladeProofs.TransposeReplay
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

@[expose] public section
namespace Blade.ComputationReplay

open Blade.IndexDomain Blade.StorageReplay

inductive Operator where
  | other | addI64 | addF64 | mulF64
deriving DecidableEq

structure Facts where
  op : Operator
  stored : Bool
  writes : Bool
  foreignRead : Bool
  repro : Bool
  total : Bool
  mapped : Bool
  mapTotal : Bool
deriving DecidableEq

def Safe (f : Facts) := f.stored = true ∧ f.writes = false ∧ f.foreignRead = false
def MayReorder (f : Facts) := Safe f ∧ f.repro = false ∧ f.total = true ∧ f.mapTotal = true
instance (f : Facts) : Decidable (Safe f) := by unfold Safe; infer_instance
instance (f : Facts) : Decidable (MayReorder f) := by unfold MayReorder; infer_instance

/-- Strict folds preserve the sequence, including short circuit on failure.
No totality or algebraic law is required of the common kernel. -/
def Strict (w : Walk) (f : Facts) : Prop :=
  Safe f ∧ w.original = w.actual ∧
  ∀ (V A E : Type) (step : A → V → Except E A) (seed : Except E A) (read : Coord → V),
    (seed >>= fun s => (w.original.map read).foldlM step s) =
    (seed >>= fun s => (w.actual.map read).foldlM step s)

theorem strict_fold (w : Walk) (f : Facts) (walk : Corresponds w)
    (ok : decide (Safe f ∧ w.read.swapped = true ∧ f.mapped = false) = true) :
    Strict w f := by
  obtain ⟨safe, swap, _⟩ := of_decide_eq_true ok
  have eq := walk.2.2.2 swap
  exact ⟨safe, eq, by intros; rw [eq]⟩

private theorem add_perm {xs ys : List (BitVec 64)} (p : xs.Perm ys) (seed : BitVec 64) :
    xs.foldl (· + ·) seed = ys.foldl (· + ·) seed := by
  induction p generalizing seed with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | swap x y l =>
    simp only [List.foldl_cons, BitVec.add_assoc]
    rw [BitVec.add_comm y x]
  | trans _ _ ih jh => exact (ih seed).trans (jh seed)

def Wrapped (w : Walk) (f : Facts) : Prop :=
    MayReorder f ∧ f.op = .addI64 ∧
    ∀ (seed : BitVec 64) (read : Coord → BitVec 64),
      (w.original.map read).foldl (· + ·) seed = (w.actual.map read).foldl (· + ·) seed

theorem wrap_add (w : Walk) (f : Facts) (walk : Corresponds w)
    (ok : decide (MayReorder f ∧ w.read.swapped = false ∧
      f.op = .addI64 ∧ f.mapped = false) = true) : Wrapped w f := by
  obtain ⟨legal, _, add, _⟩ := of_decide_eq_true ok
  exact ⟨legal, add, fun seed read => add_perm (walk.2.2.1.map read) seed⟩

/-- The floating-point permission preserves operands and a distinguished
seed. It deliberately makes no claim of equality of rounded results. -/
def Licensed (w : Walk) (f : Facts) : Prop :=
  MayReorder f ∧ (f.op = .addF64 ∨ f.op = .mulF64) ∧
  ∀ (seed : BitVec 64) (term : Coord → BitVec 64),
    (seed :: w.original.map term).Perm (seed :: w.actual.map term)

theorem licensed_fold (w : Walk) (f : Facts) (walk : Corresponds w)
    (ok : decide (MayReorder f ∧ w.read.swapped = false ∧
      (f.op = .addF64 ∨ f.op = .mulF64)) = true) :
    Licensed w f := by
  obtain ⟨legal, _, permit⟩ := of_decide_eq_true ok
  exact ⟨legal, permit, fun seed term => .cons seed (walk.2.2.1.map term)⟩

structure Input where
  base : Domain
  access : Access

structure Point where
  output : Domain
  loops : Domain
  inputs : List Input
  reads : List Access

def Point.accepts (p : Point) (seeds : List Int) :=
  decide (p.output = p.loops ∧ p.inputs.map Input.access = p.reads) &&
  p.inputs.any (fun i => i.access.swapped) &&
  p.inputs.all fun i => decide (i.access.domain i.base = p.output ∧
    (i.access.swapped = true → i.access.root ∈ seeds))

def gather {V : Type} (s : Int → Coord → V) (c : Coord) (a : Access) :=
  s a.root (a.atCoord c)

def Pointwise (p : Point) (g : Graph) : Prop :=
  p.output = p.loops ∧ (∀ i ∈ p.inputs, i.access.domain i.base = p.output) ∧
  ∀ (V R : Type) (s : Int → Coord → V) (es : List (Int × (Coord → V))),
    Covered g es → ∀ (kernel : List V → R),
    (p.output.cells.map fun c => kernel (p.inputs.map fun i =>
      gather (if i.access.swapped then s else run s es) c i.access)) =
    (p.loops.cells.map fun c => kernel (p.reads.map (gather (run s es) c)))

theorem accepted_point (p : Point) (g : Graph) (seeds : List Int)
    (stable : Stable g seeds) (h : p.accepts seeds = true) : Pointwise p g := by
  simp only [Point.accepts, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨loops, reads⟩, _⟩, inputs⟩ := h
  refine ⟨loops, fun i hi => (inputs i hi).1, ?_⟩
  intro V R s es cov kernel
  rw [← loops, ← reads]
  apply List.map_congr_left
  intro c _
  rw [List.map_map]
  apply congrArg kernel
  apply List.map_congr_left
  intro i hi
  simp only [Function.comp_apply, gather]
  cases e : i.access.swapped with
  | false => rfl
  | true => simp [unchanged stable ((inputs i hi).2 e) s es cov]

end Blade.ComputationReplay

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in [``Blade.IndexDomain.accepted_walk,
              ``Blade.ComputationReplay.strict_fold, ``Blade.ComputationReplay.wrap_add,
              ``Blade.ComputationReplay.licensed_fold, ``Blade.ComputationReplay.accepted_point] do
    for a in ← Lean.collectAxioms thm do
      unless allowed.contains a do throwError "unexpected dependency of {thm}: {a}"
