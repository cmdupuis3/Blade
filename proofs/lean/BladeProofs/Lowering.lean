module

public import BladeProofs.Basic

@[expose] public section

/-!
# BladeLowering.v: symmetry lowering and raising (formalism Theorems 9.9 to 9.22)

A call site is a kernel `f` over position-indexed argument tuples, a binding `B` from positions
to array identities, and data `D` from identities and indices to values. A permutation of
argument positions is licensed when it lies in the kernel's invariance group and stabilizes the
binding.

Encoding: the Rocq section variables are arguments; the types are implicit, the rest explicit in
the Rocq order.
-/

namespace Blade.Lowering

/-- BladeLowering.v `Out`: the kernel applied to the values selected by the index assignment. -/
def Out {T U Ix : Type} (f : (ℕ → T) → U) (B : ℕ → ℕ) (D : ℕ → Ix → T) (ix : ℕ → Ix) : U :=
  f fun p => D (B p) (ix p)

/-- BladeLowering.v `invariant_under`: `s` is in H, the kernel cannot tell permuted tuples
apart. -/
def invariant_under {T U : Type} (f : (ℕ → T) → U) (s : ℕ → ℕ) : Prop :=
  ∀ v : ℕ → T, f (fun p => v (s p)) = f v

/-- BladeLowering.v `stabilizes`: permuted positions hold the same array. -/
def stabilizes (r : ℕ) (B : ℕ → ℕ) (s : ℕ → ℕ) : Prop :=
  ∀ p, p < r → B (s p) = B p

/-- BladeLowering.v `into_range`. -/
def into_range (r : ℕ) (s : ℕ → ℕ) : Prop :=
  ∀ p, p < r → s p < r

/-- BladeLowering.v `output_symmetry_soundness` (Theorem 9.11, soundness half). `Hext` is the
locality hypothesis of the Rocq section: the kernel reads only positions below `r`. -/
theorem output_symmetry_soundness {T U Ix : Type} (r : ℕ) (f : (ℕ → T) → U)
    (Hext : ∀ v v' : ℕ → T, (∀ p, p < r → v p = v' p) → f v = f v')
    (B : ℕ → ℕ) (D : ℕ → Ix → T) (s : ℕ → ℕ)
    (hinv : invariant_under f s) (hstab : stabilizes r B s) (ix : ℕ → Ix) :
    Out f B D (fun p => ix (s p)) = Out f B D ix := by
  unfold Out
  calc f (fun p => D (B p) (ix (s p)))
      = f (fun p => D (B (s p)) (ix (s p))) :=
        Hext _ _ fun p hp => by rw [hstab p hp]
    _ = f (fun p => D (B p) (ix p)) := hinv fun q => D (B q) (ix q)

/-- BladeLowering.v `invariant_id`. -/
theorem invariant_id {T U : Type} (f : (ℕ → T) → U) : invariant_under f (fun p => p) :=
  fun _ => rfl

/-- BladeLowering.v `stabilizes_id`. -/
theorem stabilizes_id (r : ℕ) (B : ℕ → ℕ) : stabilizes r B (fun p => p) :=
  fun _ _ => rfl

/-- BladeLowering.v `invariant_compose`. -/
theorem invariant_compose {T U : Type} (f : (ℕ → T) → U) (s t : ℕ → ℕ)
    (hs : invariant_under f s) (ht : invariant_under f t) :
    invariant_under f (fun p => t (s p)) :=
  fun v => (hs fun q => v (t q)).trans (ht v)

/-- BladeLowering.v `stabilizes_compose`. -/
theorem stabilizes_compose (r : ℕ) (B : ℕ → ℕ) (s t : ℕ → ℕ)
    (hs : stabilizes r B s) (ht : stabilizes r B t) (hdom : into_range r s) :
    stabilizes r B (fun p => t (s p)) :=
  fun p hp => (ht (s p) (hdom p hp)).trans (hs p hp)

/-- BladeLowering.v `antiinvariant_under`: permuting the arguments negates the value. -/
def antiinvariant_under {T U : Type} (f : (ℕ → T) → U) (neg : U → U) (s : ℕ → ℕ) : Prop :=
  ∀ v : ℕ → T, f (fun p => v (s p)) = neg (f v)

/-- BladeLowering.v `output_antisymmetry_soundness`. -/
theorem output_antisymmetry_soundness {T U Ix : Type} (r : ℕ) (f : (ℕ → T) → U)
    (Hext : ∀ v v' : ℕ → T, (∀ p, p < r → v p = v' p) → f v = f v')
    (B : ℕ → ℕ) (D : ℕ → Ix → T) (neg : U → U) (s : ℕ → ℕ)
    (hinv : antiinvariant_under f neg s) (hstab : stabilizes r B s) (ix : ℕ → Ix) :
    Out f B D (fun p => ix (s p)) = neg (Out f B D ix) := by
  unfold Out
  calc f (fun p => D (B p) (ix (s p)))
      = f (fun p => D (B (s p)) (ix (s p))) :=
        Hext _ _ fun p hp => by rw [hstab p hp]
    _ = neg (f fun p => D (B p) (ix p)) := hinv fun q => D (B q) (ix q)

/-- BladeLowering.v `swap`: the transposition of positions 0 and 1. -/
def swap : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | p => p

/-- BladeLowering.v `f2`: a binary kernel as a kernel over position-indexed tuples. -/
def f2 {T U : Type} (g : T → T → U) (v : ℕ → T) : U := g (v 0) (v 1)

/-- BladeLowering.v `f2_ext`. -/
theorem f2_ext {T U : Type} (g : T → T → U) (v v' : ℕ → T)
    (h : ∀ p, p < 2 → v p = v' p) : f2 g v = f2 g v' := by
  unfold f2
  rw [h 0 (by omega), h 1 (by omega)]

/-- BladeLowering.v `f2_swap_invariant`. -/
theorem f2_swap_invariant {T U : Type} (g : T → T → U) (Hg : ∀ x y, g x y = g y x) :
    invariant_under (f2 g) swap :=
  fun v => Hg (v 1) (v 0)

/-- BladeLowering.v `swap_stab_const`. -/
theorem swap_stab_const (a : ℕ) : stabilizes 2 (fun _ => a) swap :=
  fun _ _ => rfl

/-- BladeLowering.v `Out2` (section `LowerTwoOne`). -/
def Out2 {T U : Type} (g : T → T → U) (D : ℕ → ℕ → T) (a : ℕ) (i j : ℕ) : U :=
  g (D a i) (D a j)

/-- BladeLowering.v `lower_2_1` (Theorem 9.9): a commutative binary kernel on one array bound
at both positions gives a symmetric output. Derived as an instance of
`output_symmetry_soundness`, as in the Rocq file. -/
theorem lower_2_1 {T U : Type} (g : T → T → U) (Hg : ∀ x y, g x y = g y x)
    (D : ℕ → ℕ → T) (a : ℕ) (i j : ℕ) : Out2 g D a j i = Out2 g D a i j :=
  output_symmetry_soundness 2 (f2 g) (f2_ext g) (fun _ => a) D swap
    (f2_swap_invariant g Hg) (swap_stab_const a) (fun p => if p = 0 then i else j)

namespace SharedUnitsInsufficient

/-- BladeLowering.v `SharedUnitsInsufficient.g`. -/
def g (x y : ℕ) : ℕ := x * y

/-- BladeLowering.v `SharedUnitsInsufficient.g_comm`. -/
theorem g_comm (x y : ℕ) : g x y = g y x := Nat.mul_comm x y

/-- BladeLowering.v `SharedUnitsInsufficient.D`: array 0 is the identity series, array 1 the
constant-1 series. -/
def D (aid i : ℕ) : ℕ := if aid = 0 then i else 1

/-- BladeLowering.v `SharedUnitsInsufficient.Out2`. -/
def Out2 (i j : ℕ) : ℕ := g (D 0 i) (D 1 j)

/-- BladeLowering.v `shared_units_insufficient` (Theorem 9.17): two distinct arrays over the
same index space and a commutative kernel, and the output is not symmetric. -/
theorem shared_units_insufficient : Out2 1 0 ≠ Out2 0 1 := by decide

end SharedUnitsInsufficient

namespace InputSymmetryConsumed

/-- BladeLowering.v `InputSymmetryConsumed.E`. -/
def E (x y : ℕ) : ℕ := x + y

/-- BladeLowering.v `InputSymmetryConsumed.E_sym`. -/
theorem E_sym (x y : ℕ) : E x y = E y x := Nat.add_comm x y

/-- BladeLowering.v `InputSymmetryConsumed.Out2`: a kernel that reads only the first
argument's fiber. -/
def Out2 (i _j : ℕ) : ℕ := E i 0

/-- BladeLowering.v `input_symmetry_not_sufficient` (Theorems 9.13 and 9.14). -/
theorem input_symmetry_not_sufficient : Out2 1 0 ≠ Out2 0 1 := by decide

end InputSymmetryConsumed

/-- BladeLowering.v `acc`: the accessor of an array, as a kernel over positions. -/
def acc {T : Type} (Sy : ℕ → ℕ → T) (v : ℕ → ℕ) : T := Sy (v 0) (v 1)

/-- BladeLowering.v `raise_1_2` (Theorems 9.16 and 9.18): a symmetric array's accessor is a
commutative kernel. -/
theorem raise_1_2 {T : Type} (Sy : ℕ → ℕ → T) (HSy : ∀ i j, Sy i j = Sy j i) :
    invariant_under (acc Sy) swap :=
  fun v => HSy (v 1) (v 0)

/-- BladeLowering.v `OutD`. -/
def OutD {T U : Type} (g : T → T → U) (D : ℕ → ℕ × ℕ → T) (a : ℕ) (i1 j1 i2 j2 : ℕ) : U :=
  g (D a (i1, j1)) (D a (i2, j2))

/-- BladeLowering.v `diagonal_group_law`: the joint swap over one identity group of rank-2
arrays, as the swap instance with pair-valued indices. -/
theorem diagonal_group_law {T U : Type} (g : T → T → U) (Hg : ∀ x y, g x y = g y x)
    (D : ℕ → ℕ × ℕ → T) (a : ℕ) (i1 j1 i2 j2 : ℕ) :
    OutD g D a i2 j2 i1 j1 = OutD g D a i1 j1 i2 j2 :=
  output_symmetry_soundness 2 (f2 g) (f2_ext g) (fun _ => a) D swap
    (f2_swap_invariant g Hg) (swap_stab_const a) (fun p => if p = 0 then (i1, j1) else (i2, j2))

/-- BladeLowering.v `f2_swap_antiinvariant`. -/
theorem f2_swap_antiinvariant {T U : Type} (neg : U → U) (g : T → T → U)
    (Hg : ∀ x y, g x y = neg (g y x)) : antiinvariant_under (f2 g) neg swap :=
  fun v => Hg (v 1) (v 0)

/-- BladeLowering.v `OutA`. -/
def OutA {T U : Type} (g : T → T → U) (D : ℕ → ℕ → T) (a : ℕ) (i j : ℕ) : U :=
  g (D a i) (D a j)

/-- BladeLowering.v `antisym_lower_2_1`: sign-tracked lowering. On the diagonal it says
`OutA i i = neg (OutA i i)` and no more: vanishing needs a carrier without 2-torsion. -/
theorem antisym_lower_2_1 {T U : Type} (neg : U → U) (g : T → T → U)
    (Hg : ∀ x y, g x y = neg (g y x)) (D : ℕ → ℕ → T) (a : ℕ) (i j : ℕ) :
    OutA g D a j i = neg (OutA g D a i j) :=
  output_antisymmetry_soundness 2 (f2 g) (f2_ext g) (fun _ => a) D neg swap
    (f2_swap_antiinvariant neg g Hg) (swap_stab_const a) (fun p => if p = 0 then i else j)

end Blade.Lowering
