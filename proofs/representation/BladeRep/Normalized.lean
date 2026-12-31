/-
Adapted from the unit orbit columns of isFunctor_symmetric in gln's
SymmetricExteriorPowers.lean. Here we identify the diagonal conjugation explicitly.
Source credit and changes in UPSTREAM.md. Apache-2.0 text in LICENSE-gln.
-/
module

public import BladeRep.Action
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

@[expose] public section

namespace BladeRep
open Matrix
noncomputable section

variable {n k : ℕ}

/-- Division is confined to this change of coordinates. -/
theorem poly_conjugate {F : Type} [Field F] (A : Mat n F)
    (h : ∀ s : SIdx n k, (weight s : F) ≠ 0) :
    polyHom k A = D n k F * symHom k A * diagonal (fun s => (weight s : F)⁻¹) := by
  have hi : D n k F * diagonal (fun s => (weight s : F)⁻¹) = 1 := by
    rw [D, diagonal_mul_diagonal]
    simp [h]
  rw [weighted, Matrix.mul_assoc, hi, Matrix.mul_one]

def lengthOf (s : SIdx n k) : ℂ := (Real.sqrt (weight s : ℝ) : ℂ)

theorem length_sq (s : SIdx n k) : lengthOf s * lengthOf s = weight s := by
  rw [lengthOf, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp

theorem length_ne (s : SIdx n k) : lengthOf s ≠ 0 := by
  intro h
  have hn : (weight s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (weight_pos s).ne'
  exact hn (by rw [← length_sq, h, zero_mul])

def H (n k : ℕ) := diagonal (lengthOf (n := n) (k := k))
def Hinv (n k : ℕ) := diagonal fun s : SIdx n k => (lengthOf s)⁻¹

theorem H_sq : H n k * H n k = D n k ℂ := by
  rw [H, diagonal_mul_diagonal]
  simp only [length_sq, D]

theorem H_left : Hinv n k * H n k = 1 := by
  rw [Hinv, H, diagonal_mul_diagonal]
  simp [length_ne]

theorem H_right : H n k * Hinv n k = 1 := by
  rw [Hinv, H, diagonal_mul_diagonal]
  simp [length_ne]

/-- Columns are the unit vectors supported uniformly on individual orbits. -/
def V (n k : ℕ) := pull n k ℂ * Hinv n k

theorem V_apply (f : Word n k) (s : SIdx n k) :
    V n k f s = if orbit f = s then (lengthOf s)⁻¹ else 0 := by
  simp [V, Hinv, pull, Matrix.mul_diagonal]

theorem orthonormal : (V n k)ᴴ * V n k = 1 := by
  have hp : (pull n k ℂ)ᴴ = (pull n k ℂ)ᵀ := by
    ext
    simp [pull, apply_ite star]
  have hi : (Hinv n k)ᴴ = Hinv n k := by
    ext s t
    by_cases h : s = t
    · subst t
      simp [Hinv, lengthOf, Complex.star_def]
    · simp [Hinv, h, Ne.symm h]
  rw [V, conjTranspose_mul, hp, hi, ← Matrix.mul_assoc,
    Matrix.mul_assoc (Hinv n k), gram, ← H_sq, ← Matrix.mul_assoc, H_left,
    Matrix.one_mul, H_right]

/-- Compression of the dense tensor action on the orthonormal orbit basis. -/
def normalized (k : ℕ) (A : Mat n ℂ) := (V n k)ᴴ * tensor k A * V n k

theorem normalized_eq (A : Mat n ℂ) :
    normalized k A = H n k * symHom k A * Hinv n k := by
  have hv : pull n k ℂ = V n k * H n k := by
    rw [V, Matrix.mul_assoc, H_left, Matrix.mul_one]
  have ht : tensor k A * V n k = V n k * H n k * sym k A * Hinv n k := by
    rw [← hv, V, ← Matrix.mul_assoc, intertwine]
  rw [normalized, Matrix.mul_assoc, ht, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, orthonormal, Matrix.one_mul]
  rfl

def normalizedHom (k : ℕ) : Mat n ℂ →* Matrix (SIdx n k) (SIdx n k) ℂ where
  toFun := normalized k
  map_one' := by rw [normalized_eq, map_one, Matrix.mul_one, H_right]
  map_mul' A B := by
    simp only [normalized_eq, map_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Hinv n k), H_left, Matrix.one_mul]

theorem normalized_adjoint (A : Mat n ℂ) :
    normalized k Aᴴ = (normalized k A)ᴴ := by
  have ht : tensor k Aᴴ = (tensor k A)ᴴ := by
    ext f g
    simp [tensor, star_prod]
  simp only [normalized, ht, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

end
end BladeRep
