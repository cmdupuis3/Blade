module

import BladeRep
meta import BladeRep
meta import Mathlib.LinearAlgebra.Matrix.Notation
meta import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.ZMod.Defs

/-! Executable checks. No test result is used by the proofs in BladeRep. -/

namespace BladeRep.Checks

def A : Mat 2 ℤ := !![2, 3; 0, 5]
def B : Mat 2 ℤ := !![1, -2; 3, 0]

def entries {n k : ℕ} {R : Type} (M : SIdx n k → SIdx n k → R) :=
  let ss := states n k
  ss.map fun s => ss.map (M s)

#guard feedback 0 2 0 3 == [[0,0], [0,1], [0,2], [1,1], [1,2], [2,2]]
#guard (enumerate 1 4 2 0).map key == [[0,1], [0,2], [0,3], [1,2], [1,3], [2,3]]
#guard (states 3 2).map (fun s => ((symmetric 3 2).rank s).val) == List.range 6
#guard (states 3 3).map orbitSize == (states 3 3).map weight
#guard (states 3 3).map weight == [1,3,3,3,6,3,1,3,3,1]
#guard (enumerate 1 2 3 0).isEmpty
#guard (states 0 1).isEmpty
#guard (states 0 0).map address == [[]]
#guard entries (computeRow (k := 0) (Matrix.of (fun _ _ : Fin 0 => (0 : ℤ)))) == [[1]]

#guard (states 2 2).map (packedRow A) == [[4,12,9], [0,10,15], [0,0,25]]
#guard entries (polyHom 2 A) == [[4,6,9], [0,10,30], [0,0,25]]
#guard entries (computeRow (k := 4) B) == entries (symHom 4 B)
#guard entries (computeRow (k := 3) (A * B)) == entries (symHom 3 A * symHom 3 B)

-- In characteristic two the middle weight vanishes and S and P differ.
def U : Mat 2 (ZMod 2) := !![1, 1; 0, 1]
#guard entries (computeRow (k := 2) U) == [[1,0,1], [0,1,1], [0,0,1]]
#guard entries (polyHom 2 U) == [[1,1,1], [0,1,0], [0,0,1]]
#guard entries (D 2 2 (ZMod 2) * symHom 2 U) == entries (polyHom 2 U * D 2 2 (ZMod 2))

-- A single dense row would inspect 8^8 words. Compute the whole row once.
def large : Bool :=
  let t := table (Matrix.of fun _ _ : Fin 8 => (1 : ℕ)) (k := 8) (fun _ => 0)
  t.size == 6435 && t.getD [0,1,2,3,4,5,6,7] 0 == orbitSize (orbit (fun i : Fin 8 => i)) &&
    t.getD [2,2,2,2,2,2,2,2] 0 == 1 && t.values.sum == 8^8

#guard large

-- Symmetric values and counts share offsets. At a mixed cell the sign
-- refers to the parity in the strict block.
#guard symWeights 3 2 == [1,2,2,1,2,1]
#guard ((states 2 3).map fun s => sliceWeight s 0) == [1,2,1,0]
#guard ((states 2 3).map fun s => sliceWeight s 1) == [0,1,2,1]
#guard (symCensus 3 2).reduceColumn (symmetric 3 2).rank
  (fun i => (i.val : ℤ)) id == 22
#guard extCounts 0 == ⟨1,0⟩ && extCounts 1 == ⟨1,0⟩ && extCounts 3 == ⟨3,3⟩
#guard (mixedRows 3 2 2 3).isEmpty
#guard (mixedRows 0 0 0 0) == [(([],[]), ⟨1,0⟩)]

def mixedSample := mixedRows 3 2 3 2
#guard mixedSample.length == 18
#guard mixedSample[0]? == some (([0,0],[0,1]), ⟨1,1⟩)
#guard mixedSample[3]? == some (([0,1],[0,1]), ⟨2,2⟩)
#guard (mixedSample.map fun t => t.2.pos).sum == 27
#guard (mixedSample.map fun t => t.2.neg).sum == 27

-- Test a kernel with a nonzero value at zero. Generate the 81 logical
-- inputs independently of the packed counts.
def fullWalk (f : ℤ → ℤ) :=
  ((List.range 9).map fun _ =>
    ((List.range 3).map fun i =>
      ((List.range 3).map fun j =>
        f (if i < j then 2 else if j < i then -2 else 0)).sum).sum).sum

def packedWalk (f : ℤ → ℤ) :=
  (3^2 * (3^2 - Nat.choose 3 2 * Nat.factorial 2) : ℕ) • f 0 +
  (mixedSample.map fun t => t.2.eval fun b => f (if b then -2 else 2)).sum

#guard packedWalk id == fullWalk id && fullWalk id == 0
#guard packedWalk (fun x => x*x+1) == fullWalk (fun x => x*x+1)
#guard packedWalk (fun x => x*x+1) == 297

end BladeRep.Checks
