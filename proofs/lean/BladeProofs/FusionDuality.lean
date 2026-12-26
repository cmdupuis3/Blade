module

public import Mathlib
public import BladeProofs.DMWF
public import BladeProofs.Currying
public import BladeProofs.CurryingGeneral
public import BladeProofs.Lowering

@[expose] public section

/-!
# BladeFusionDuality.v: the two detections jointly license the fused primitive
-/

namespace Blade.FusionDuality

open Blade.DMWF Blade.Currying Blade.CurryingGeneral Blade.Lowering

/-- BladeFusionDuality.v `fused_form`: the fused primitive is the loop-index weld with kernel
and arrays abstract. -/
theorem fused_form {T U : Type} (f : (ℕ → T) → U) {Ix : Type} (B : ℕ → ℕ) (D : ℕ → Ix → T)
    (ix : ℕ → Ix) : Out f B D ix = f fun p => D (B p) (ix p) := rfl

/-- BladeFusionDuality.v `swap_into_range`. -/
theorem swap_into_range : into_range 2 swap := by
  intro p hp
  match p, hp with
  | 0, _ => decide
  | 1, _ => decide

/-- BladeFusionDuality.v `all_same_stabilizes`: full identity is the stabilizer premise. -/
theorem all_same_stabilizes (r : ℕ) (B : ℕ → ℕ) (s : ℕ → ℕ) (hA : all_same r B)
    (hin : into_range r s) : stabilizes r B s :=
  fun p hp => hA (s p) p (hin p hp) hp

/-- BladeFusionDuality.v `detections_jointly_license`: commutativity supplies H, identity
supplies Stab, and together they license the swap on the fused primitive. -/
theorem detections_jointly_license {T U : Type} (g : T → T → U) (hg : ∀ x y, g x y = g y x)
    (B : ℕ → ℕ) (hB : all_same 2 B) (D : ℕ → ℕ → T) (ix : ℕ → ℕ) :
    Out (f2 g) B D (fun p => ix (swap p)) = Out (f2 g) B D ix :=
  output_symmetry_soundness 2 (f2 g) (f2_ext g) B D swap (f2_swap_invariant g hg)
    (all_same_stabilizes 2 B swap hB swap_into_range) ix

/-- BladeFusionDuality.v `fusion_duality`: over the fused primitive's non-index slots the only
proper, wasteless, detection-bearing curryings are `method_for` and `object_for`. -/
theorem fusion_duality (r : ℕ) (hr : 2 ≤ r) (S : Spec) (hproper : proper r S)
    (hdet : detects r S (ArrQ (all_same r)) ∨ detects r S (KerQ commutative))
    (hw : gwasteless r (all_same r) commutative S) :
    (S.hasK = true ∧ (∀ p, p < r → S.hasPos p = false)) ∨ (S.hasK = false ∧ allPos r S) :=
  two_maximal_identity_comm r hr S hproper hdet hw

end Blade.FusionDuality
