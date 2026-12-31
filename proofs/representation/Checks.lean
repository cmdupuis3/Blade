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

end BladeRep.Checks
