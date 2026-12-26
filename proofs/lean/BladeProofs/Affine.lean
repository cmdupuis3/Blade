module

public import Mathlib
public import BladeProofs.DMWF
public import BladeProofs.Arrow

@[expose] public section

/-!
# BladeAffine.v: the affine arrow (feedback `i + delta`)

`delta = 0` is the symmetric arrow and `delta = 1` the strict one.

Encoding: the section variables `u`, `delta` are explicit arguments, in that order, of the
definitions that use them.
-/

namespace Blade.Affine

open Blade.DMWF Blade.Arrow

/-- BladeAffine.v `d_heads`. -/
def d_heads (u l : ℕ) : List ℕ := List.range' l (u - l)

/-- BladeAffine.v `d_step`. -/
def d_step (delta _l i : ℕ) : ℕ := i + delta

/-- BladeAffine.v `dcanonical`. -/
def dcanonical (u delta : ℕ) : ℕ → ℕ → List ℕ → Prop
  | 0, _, [] => True
  | r + 1, l, i :: t => (l ≤ i ∧ i < u) ∧ dcanonical u delta r (i + delta) t
  | _, _, _ => False

/-- BladeAffine.v `affine_arrow_correct`. -/
theorem affine_arrow_correct (u delta : ℕ) : ∀ (r l : ℕ) (t : List ℕ),
    canonA (d_heads u) (d_step delta) r l t ↔ dcanonical u delta r l t := by
  intro r
  induction r with
  | zero =>
    intro l t
    cases t with
    | nil => simp [canonA, dcanonical]
    | cons i t' => simp [canonA, dcanonical]
  | succ r ih =>
    intro l t
    cases t with
    | nil => simp [canonA, dcanonical]
    | cons i t' =>
      simp only [canonA, dcanonical, d_step, ih, d_heads, List.mem_range'_1]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, by omega⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, by omega⟩, h3⟩

/-- BladeAffine.v `affine_enum_NoDup`. -/
theorem affine_enum_NoDup (u delta r l : ℕ) : (enumA (d_heads u) (d_step delta) r l).Nodup :=
  enumA_NoDup _ _ (fun _ => List.nodup_range') r l

/-- BladeAffine.v `dlj`: the affine left-justified storage coordinates. -/
def dlj (delta : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | prev, i :: t => (i - prev) :: dlj delta (i + delta) t

/-- BladeAffine.v `dunlj`: the inverse of `dlj`. -/
def dunlj (delta : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | prev, a :: c => (prev + a) :: dunlj delta (prev + a + delta) c

/-- BladeAffine.v `dstorageOK`. -/
def dstorageOK (u delta r l : ℕ) (c : List ℕ) : Prop :=
  c.length = r ∧ (r = 0 ∨ l + lsum c + delta * (r - 1) < u)

/-- BladeAffine.v `dlj_correct`. -/
theorem dlj_correct (u delta : ℕ) : ∀ (r l : ℕ) (t : List ℕ), dcanonical u delta r l t →
    dstorageOK u delta r l (dlj delta l t) ∧ dunlj delta l (dlj delta l t) = t := by
  intro r
  induction r with
  | zero =>
    intro l t h
    cases t with
    | nil => simp [dstorageOK, dlj, dunlj]
    | cons i t' => exact absurd h (by simp [dcanonical])
  | succ r ih =>
    intro l t h
    cases t with
    | nil => exact absurd h (by simp [dcanonical])
    | cons i t' =>
      obtain ⟨hb, hc⟩ := h
      obtain ⟨⟨hlen, hbd⟩, hrt⟩ := ih (i + delta) t' hc
      refine ⟨⟨by simp [dlj, hlen], Or.inr ?_⟩, ?_⟩
      · simp only [dlj, lsum, List.sum_cons, Nat.add_sub_cancel]
        rcases Nat.eq_zero_or_pos r with h0 | hp
        · have : lsum (dlj delta (i + delta) t') = 0 := lsum_zero_len _ (by omega)
          simp only [lsum] at this
          subst h0
          simp only [Nat.mul_zero]
          omega
        · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
          rcases hbd with h0 | hs
          · omega
          · simp only [lsum, Nat.add_sub_cancel] at hs
            rw [Nat.mul_succ]
            omega
      · simp only [dlj, dunlj]
        have : l + (i - l) = i := by omega
        rw [this, hrt]

/-- BladeAffine.v `dunlj_correct`. -/
theorem dunlj_correct (u delta : ℕ) : ∀ (r l : ℕ) (c : List ℕ), dstorageOK u delta r l c →
    dcanonical u delta r l (dunlj delta l c) ∧ dlj delta l (dunlj delta l c) = c := by
  intro r
  induction r with
  | zero =>
    intro l c h
    obtain ⟨hlen, _⟩ := h
    cases c with
    | nil => simp [dcanonical, dlj, dunlj]
    | cons a c' => simp at hlen
  | succ r ih =>
    intro l c h
    obtain ⟨hlen, hb⟩ := h
    cases c with
    | nil => simp at hlen
    | cons a c' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hb1 : l + (a + c'.sum) + delta * r < u := by
        rcases hb with h0 | hb
        · omega
        · simpa [lsum] using hb
      have hb' : r = 0 ∨ (l + a + delta) + lsum c' + delta * (r - 1) < u := by
        simp only [lsum]
        rcases Nat.eq_zero_or_pos r with h0 | hp
        · exact Or.inl h0
        · right
          obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
          rw [Nat.mul_succ] at hb1
          simp only [Nat.add_sub_cancel]
          omega
      obtain ⟨hcan, hlj⟩ := ih (l + a + delta) c' ⟨hlen, hb'⟩
      refine ⟨⟨⟨by omega, by omega⟩, hcan⟩, ?_⟩
      simp only [dunlj, dlj]
      have : l + a - l = a := by omega
      rw [this, hlj]

/-- BladeAffine.v `delta0_recovers_canonical`. -/
theorem delta0_recovers_canonical (u : ℕ) : ∀ (r l : ℕ) (t : List ℕ),
    dcanonical u 0 r l t ↔ canonical r l u t := by
  intro r
  induction r with
  | zero =>
    intro l t
    cases t with
    | nil => simp [canonical, dcanonical]
    | cons i t' => simp [canonical, dcanonical]
  | succ r ih =>
    intro l t
    cases t with
    | nil => simp [canonical, dcanonical]
    | cons i t' => simp only [canonical, dcanonical, Nat.add_zero, ih]

/-- BladeAffine.v `delta1_recovers_scanonical`. -/
theorem delta1_recovers_scanonical (u : ℕ) : ∀ (r l : ℕ) (t : List ℕ),
    dcanonical u 1 r l t ↔ scanonical u r l t := by
  intro r
  induction r with
  | zero =>
    intro l t
    cases t with
    | nil => simp [scanonical, dcanonical]
    | cons i t' => simp [scanonical, dcanonical]
  | succ r ih =>
    intro l t
    cases t with
    | nil => simp [scanonical, dcanonical]
    | cons i t' => simp only [scanonical, dcanonical, ih]

/-- BladeAffine.v `delta0_recovers_storageOK`. -/
theorem delta0_recovers_storageOK (u r l : ℕ) (c : List ℕ) :
    dstorageOK u 0 r l c ↔ storageOK r l u c := by
  simp [dstorageOK, storageOK]

/-- BladeAffine.v `delta1_recovers_astorageOK`. -/
theorem delta1_recovers_astorageOK (u r l : ℕ) (c : List ℕ) :
    dstorageOK u 1 r l c ↔ astorageOK u r l c := by
  simp [dstorageOK, astorageOK]

end Blade.Affine
