module

/-! Ordered rank-two index domains and direct reads. Dimensions carry nominal
IDs as well as sizes. The proofs work for arbitrary extents without evaluating
a program-sized list during replay. -/
@[expose] public section
namespace Blade.IndexDomain

structure Axis where
  key : Int
  size : Nat
deriving DecidableEq

structure Domain where
  first : Axis
  second : Axis
deriving DecidableEq

abbrev Coord := Nat × Nat

def Domain.flip (d : Domain) : Domain := ⟨d.second, d.first⟩

def Domain.cells (d : Domain) : List Coord :=
  (List.range d.first.size).flatMap fun i => (List.range d.second.size).map fun j => (i,j)

structure Access where
  root : Int
  swapped : Bool
deriving DecidableEq

def Access.atCoord (a : Access) : Coord → Coord := if a.swapped then Prod.swap else id

def Access.domain (a : Access) (base : Domain) := if a.swapped then base.flip else base

private theorem interleave (i : Nat) (js : List Nat) (tail : Nat → List Coord) :
    ((js.map fun j => (i,j)) ++ js.flatMap tail).Perm
      (js.flatMap fun j => (i,j) :: tail j) := by
  induction js with
  | nil => exact List.Perm.nil
  | cons j js ih =>
    simp only [List.map_cons, List.flatMap_cons, List.cons_append]
    apply List.Perm.cons
    rw [← List.append_assoc]
    exact (List.perm_append_comm.append_right _).trans (by
      rw [List.append_assoc]
      exact List.Perm.append_left _ ih)

private theorem exchange (xs ys : List Nat) :
    (xs.flatMap fun i => ys.map fun j => (i,j)).Perm
      (ys.flatMap fun j => xs.map fun i => (i,j)) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.flatMap_cons, List.map_cons]
    exact (List.Perm.append_left _ ih).trans (interleave i ys _)

theorem flip_perm (d : Domain) : (d.flip.cells.map Prod.swap).Perm d.cells := by
  simp only [Domain.cells, Domain.flip, List.map_flatMap, List.map_map, Function.comp_def,
    Prod.swap_prod_mk]
  exact (exchange _ _).symm

/-- Original consumption of transpose(root), and the projected new loop. -/
structure Walk where
  root : Int
  base : Domain
  loops : Domain
  read : Access
deriving DecidableEq

def Walk.original (w : Walk) := w.base.flip.cells.map Prod.swap
def Walk.actual (w : Walk) := w.loops.cells.map w.read.atCoord
def Walk.accepts (w : Walk) :=
  decide (w.root = w.read.root ∧ w.loops = w.read.domain w.base)

def Corresponds (w : Walk) : Prop :=
  w.root = w.read.root ∧ w.loops = w.read.domain w.base ∧
  w.original.Perm w.actual ∧ (w.read.swapped = true → w.original = w.actual)

theorem accepted_walk (w : Walk) (h : w.accepts = true) : Corresponds w := by
  obtain ⟨root, loops⟩ := of_decide_eq_true h
  refine ⟨root, loops, ?_, ?_⟩
  · cases e : w.read.swapped with
    | false =>
      simpa [Walk.original, Walk.actual, loops, Access.domain, Access.atCoord, e] using
        flip_perm w.base
    | true =>
      simp [Walk.original, Walk.actual, loops, Access.domain, Access.atCoord, e]
  · intro e
    simp [Walk.original, Walk.actual, loops, Access.domain, Access.atCoord, e]

end Blade.IndexDomain
