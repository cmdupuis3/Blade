/-
Adapts the row coefficients and representative invariance of gln's
SymmetricPowerTraces.lean. The pullback argument replaces the multiplication proof.
Source credit and changes in UPSTREAM.md. Apache-2.0 text in LICENSE-gln.
-/
module

public import BladeRep.Basis
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

@[expose] public section

/-! The invariant subspace of the tensor power consists of vectors constant
on each orbit. Pullback along the quotient embeds this space over any
commutative semiring, even when orbit sizes are zero in the coefficients. -/

namespace BladeRep
open Matrix

variable {n k : ℕ} {R : Type} [CommSemiring R]
abbrev Mat (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R

def tensor (k : ℕ) (A : Mat n R) : Matrix (Word n k) (Word n k) R :=
  Matrix.of fun f g => ∏ i, A (f i) (g i)

def pull (n k : ℕ) (R : Type) [CommSemiring R] : Matrix (Word n k) (SIdx n k) R :=
  Matrix.of fun f s => if orbit f = s then 1 else 0

theorem pull_mul {I : Type} (B : Matrix (SIdx n k) I R) (f : Word n k) (i : I) :
    (pull n k R * B) f i = B (orbit f) i := by
  simp [Matrix.mul_apply, pull]

theorem pull_cancel {I : Type} {B C : Matrix (SIdx n k) I R}
    (h : pull n k R * B = pull n k R * C) : B = C := by
  ext s i
  simpa only [pull_mul, orbit_repr] using congrArg (fun M => M (repr s) i) h

theorem tensor_one : tensor k (1 : Mat n R) = 1 := by
  ext f g
  by_cases h : f = g
  · subst g
    simp [tensor]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (one_apply_ne hi)

theorem tensor_mul (A B : Mat n R) : tensor k (A * B) = tensor k A * tensor k B := by
  ext f g
  simp only [tensor, of_apply, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

/-- The column fibre sum, with the row representative still arbitrary. -/
def row (A : Mat n R) (f : Word n k) (s : SIdx n k) : R :=
  ∑ g : Word n k, if orbit g = s then tensor k A f g else 0

theorem row_congr (A : Mat n R) {f g : Word n k} (h : orbit f = orbit g) :
    row A f = row A g := by
  obtain ⟨e, he⟩ := orbit_eq_iff.mp h
  funext s
  symm
  refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl (Fin n))) _ _ fun u => ?_
  change (if orbit u = s then tensor k A g u else 0) =
    if orbit (u ∘ e) = s then tensor k A f (u ∘ e) else 0
  rw [orbit_perm]
  simp only [tensor, of_apply, ← Equiv.prod_comp e (fun i => A (g i) (u i)), he,
    Function.comp_apply]

def sym (k : ℕ) (A : Mat n R) : Matrix (SIdx n k) (SIdx n k) R :=
  Matrix.of fun s => row A (repr s)

theorem sym_apply (A : Mat n R) (f : Word n k) (t : SIdx n k) :
    sym k A (orbit f) t = row A f t :=
  congrFun (row_congr A (orbit_repr (orbit f))) t

theorem intertwine (A : Mat n R) :
    tensor k A * pull n k R = pull n k R * sym k A := by
  ext f t
  rw [pull_mul, sym_apply]
  simp [Matrix.mul_apply, pull, row]

def symHom (k : ℕ) : Mat n R →* Matrix (SIdx n k) (SIdx n k) R where
  toFun := sym k
  map_one' := by
    apply pull_cancel
    rw [← intertwine, tensor_one, Matrix.one_mul, Matrix.mul_one]
  map_mul' A B := by
    apply pull_cancel
    rw [← intertwine, tensor_mul, Matrix.mul_assoc, intertwine,
      ← Matrix.mul_assoc, intertwine, Matrix.mul_assoc]

/-- Column substitution acts on the coinvariants (commutative monomials). -/
def polyHom (k : ℕ) : Mat n R →* Matrix (SIdx n k) (SIdx n k) R where
  toFun A := (symHom k Aᵀ)ᵀ
  map_one' := by simp
  map_mul' A B := by simp [transpose_mul]

theorem tensor_transpose (A : Mat n R) : tensor k Aᵀ = (tensor k A)ᵀ := by
  ext
  rfl

theorem push_tensor (A : Mat n R) :
    (pull n k R)ᵀ * tensor k A = polyHom k A * (pull n k R)ᵀ := by
  have h := congrArg Matrix.transpose (intertwine (k := k) Aᵀ)
  rw [transpose_mul, transpose_mul, tensor_transpose, transpose_transpose] at h
  exact h

def weight (s : SIdx n k) : ℕ := (Finset.univ.filter fun f : Word n k => orbit f = s).card

theorem weight_pos (s : SIdx n k) : 0 < weight s :=
  Finset.card_pos.mpr ⟨repr s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, orbit_repr _⟩⟩

def D (n k : ℕ) (R : Type) [CommSemiring R] : Matrix (SIdx n k) (SIdx n k) R :=
  diagonal fun s => (weight s : R)

theorem gram : (pull n k R)ᵀ * pull n k R = D n k R := by
  ext s t
  rw [Matrix.mul_apply, D, diagonal_apply, weight]
  by_cases h : s = t
  · subst t
    simp [pull, Finset.filter_filter, ← Finset.sum_filter]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun f _ => ?_
    by_cases e : orbit f = s
    · simp [pull, e, h]
    · simp [pull, e]

/-- No division or cancellation, including in characteristics dividing k!. -/
theorem weighted (A : Mat n R) :
    D n k R * symHom k A = polyHom k A * D n k R := by
  change D n k R * sym k A = _
  rw [← gram, Matrix.mul_assoc, ← intertwine, ← Matrix.mul_assoc, push_tensor, Matrix.mul_assoc]

end BladeRep
