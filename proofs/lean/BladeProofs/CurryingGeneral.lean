module

public import Mathlib
public import BladeProofs.DMWF
public import BladeProofs.Currying

@[expose] public section

/-!
# BladeCurryingGeneral.v: the two maximal curryings, for abstract array and kernel properties

Encoding: the section variables (`r`, `ArrProp`, `KerProp`) and hypotheses (`Harr_local`,
`Harr_support`, `Hker_nonconst`) are explicit arguments, in the Rocq order.
-/

namespace Blade.CurryingGeneral

open Blade.DMWF Blade.Currying

/-- BladeCurryingGeneral.v `Kern`. -/
abbrev Kern := ℕ → ℕ → ℕ

/-- BladeCurryingGeneral.v `Args`. -/
abbrev Args := ℕ → ℕ

/-- BladeCurryingGeneral.v `respects`: `P` cannot distinguish call sites that agree on
everything `S` exposes. -/
def respects (r : ℕ) (S : Spec) (P : Kern → Args → Prop) : Prop :=
  ∀ (f f' : Kern) (A A' : Args),
    (S.hasK = true → f = f') → (∀ q, q < r → S.hasPos q = true → A q = A' q) →
      (P f A ↔ P f' A')

/-- BladeCurryingGeneral.v `detects`: some `S`-respecting predicate coincides with `Q`. -/
def detects (r : ℕ) (S : Spec) (Q : Kern → Args → Prop) : Prop :=
  ∃ P, respects r S P ∧ ∀ f A, P f A ↔ Q f A

/-- BladeCurryingGeneral.v `positional_detection_example`: a property with per-position
support is detectable from a partial binding. -/
theorem positional_detection_example (r : ℕ) (hr : 0 < r) :
    detects r { hasK := false, hasPos := fun q => q == 0 } (fun _ A => A 0 = 0) := by
  refine ⟨fun _ A => A 0 = 0, ?_, fun _ _ => Iff.rfl⟩
  intro f f' A A' _ hag
  have e : A 0 = A' 0 := hag 0 hr (by simp)
  show A 0 = 0 ↔ A' 0 = 0
  rw [e]

/-- BladeCurryingGeneral.v `ArrQ`. -/
def ArrQ (ArrProp : Args → Prop) : Kern → Args → Prop := fun _ A => ArrProp A

/-- BladeCurryingGeneral.v `KerQ`. -/
def KerQ (KerProp : Kern → Prop) : Kern → Args → Prop := fun f _ => KerProp f

/-- BladeCurryingGeneral.v `detects_arr_char`: an array property with full relational support
is detected exactly when every position is bound. -/
theorem detects_arr_char (r : ℕ) (ArrProp : Args → Prop)
    (Harr_local : ∀ A A' : Args, (∀ q, q < r → A q = A' q) → (ArrProp A ↔ ArrProp A'))
    (Harr_support : ∀ p, p < r →
      ∃ A A' : Args, (∀ q, q ≠ p → A q = A' q) ∧ ArrProp A ∧ ¬ ArrProp A')
    (S : Spec) : detects r S (ArrQ ArrProp) ↔ allPos r S := by
  constructor
  · rintro ⟨P, hresp, hiff⟩ p hp
    cases hP : S.hasPos p with
    | true => rfl
    | false =>
      exfalso
      obtain ⟨A, A', hag, hA, hnA'⟩ := Harr_support p hp
      have hPP : P (fun _ _ => 0) A ↔ P (fun _ _ => 0) A' := by
        refine hresp _ _ A A' (fun _ => rfl) fun q _ hq' => hag q ?_
        rintro rfl
        rw [hP] at hq'
        exact Bool.false_ne_true hq'
      exact hnA' ((hiff _ A').mp (hPP.mp ((hiff _ A).mpr hA)))
  · intro hall
    refine ⟨fun _ A => ArrProp A, ?_, fun _ _ => Iff.rfl⟩
    intro f f' A A' _ hag
    exact Harr_local A A' fun q hq => hag q hq (hall q hq)

/-- BladeCurryingGeneral.v `detects_ker_char`: a nonconstant kernel property is detected
exactly when the kernel is bound. -/
theorem detects_ker_char (r : ℕ) (KerProp : Kern → Prop)
    (Hker_nonconst : ∃ f1 f2, KerProp f1 ∧ ¬ KerProp f2) (S : Spec) :
    detects r S (KerQ KerProp) ↔ S.hasK = true := by
  constructor
  · rintro ⟨P, hresp, hiff⟩
    cases hK : S.hasK with
    | true => rfl
    | false =>
      exfalso
      obtain ⟨f1, f2, h1, h2⟩ := Hker_nonconst
      have hPP : P f1 (fun _ => 0) ↔ P f2 (fun _ => 0) := by
        refine hresp f1 f2 _ _ (fun e => ?_) fun _ _ _ => rfl
        rw [hK] at e
        exact absurd e Bool.false_ne_true
      exact h2 ((hiff f2 _).mp (hPP.mp ((hiff f1 _).mpr h1)))
  · intro hK
    refine ⟨fun f _ => KerProp f, ?_, fun _ _ => Iff.rfl⟩
    intro f f' A A' hf _
    rw [hf hK]

/-- BladeCurryingGeneral.v `gwastedK`. -/
def gwastedK (r : ℕ) (ArrProp : Args → Prop) (KerProp : Kern → Prop) (S : Spec) : Prop :=
  (detects r (dropK S) (ArrQ ArrProp) ↔ detects r S (ArrQ ArrProp)) ∧
    (detects r (dropK S) (KerQ KerProp) ↔ detects r S (KerQ KerProp))

/-- BladeCurryingGeneral.v `gwastedP`. -/
def gwastedP (r : ℕ) (ArrProp : Args → Prop) (KerProp : Kern → Prop) (p : ℕ) (S : Spec) :
    Prop :=
  (detects r (dropP p S) (ArrQ ArrProp) ↔ detects r S (ArrQ ArrProp)) ∧
    (detects r (dropP p S) (KerQ KerProp) ↔ detects r S (KerQ KerProp))

/-- BladeCurryingGeneral.v `gwasteless`. -/
def gwasteless (r : ℕ) (ArrProp : Args → Prop) (KerProp : Kern → Prop) (S : Spec) : Prop :=
  (S.hasK = true → ¬ gwastedK r ArrProp KerProp S) ∧
    (∀ p, p < r → S.hasPos p = true → ¬ gwastedP r ArrProp KerProp p S)

/-- BladeCurryingGeneral.v `two_maximal_curryings_general`. -/
theorem two_maximal_curryings_general (r : ℕ) (ArrProp : Args → Prop)
    (Harr_local : ∀ A A' : Args, (∀ q, q < r → A q = A' q) → (ArrProp A ↔ ArrProp A'))
    (Harr_support : ∀ p, p < r →
      ∃ A A' : Args, (∀ q, q ≠ p → A q = A' q) ∧ ArrProp A ∧ ¬ ArrProp A')
    (KerProp : Kern → Prop) (Hker_nonconst : ∃ f1 f2, KerProp f1 ∧ ¬ KerProp f2)
    (S : Spec) (hproper : proper r S)
    (hdet : detects r S (ArrQ ArrProp) ∨ detects r S (KerQ KerProp))
    (hw : gwasteless r ArrProp KerProp S) :
    (S.hasK = true ∧ (∀ p, p < r → S.hasPos p = false)) ∨ (S.hasK = false ∧ allPos r S) := by
  have arr := detects_arr_char r ArrProp Harr_local Harr_support
  have ker := detects_ker_char r KerProp Hker_nonconst
  obtain ⟨_, hwP⟩ := hw
  cases hK : S.hasK with
  | true =>
    refine Or.inl ⟨rfl, fun p hpr => ?_⟩
    cases hP : S.hasPos p with
    | false => rfl
    | true =>
      exfalso
      have hnid : ¬ allPos r S := fun hall => hproper ⟨hK, hall⟩
      refine hwP p hpr hP ⟨?_, ?_⟩
      · rw [arr, arr]
        refine ⟨fun hx => ?_, fun hx => absurd hx hnid⟩
        have := hx p hpr
        simp [dropP] at this
      · rw [ker, ker]
        exact Iff.rfl
  | false =>
    refine Or.inr ⟨rfl, ?_⟩
    rcases hdet with hid | hcm
    · exact (arr S).mp hid
    · have := (ker S).mp hcm
      rw [hK] at this
      exact absurd this Bool.false_ne_true

/-- BladeCurryingGeneral.v `method_spec_general_ok`. -/
theorem method_spec_general_ok (r : ℕ) (ArrProp : Args → Prop)
    (Harr_local : ∀ A A' : Args, (∀ q, q < r → A q = A' q) → (ArrProp A ↔ ArrProp A'))
    (Harr_support : ∀ p, p < r →
      ∃ A A' : Args, (∀ q, q ≠ p → A q = A' q) ∧ ArrProp A ∧ ¬ ArrProp A')
    (KerProp : Kern → Prop) :
    proper r method_spec ∧ detects r method_spec (ArrQ ArrProp) ∧
      gwasteless r ArrProp KerProp method_spec := by
  have arr := detects_arr_char r ArrProp Harr_local Harr_support
  refine ⟨fun h => ?_, (arr _).mpr fun _ _ => rfl, fun hK => ?_, fun p hpr _ hwst => ?_⟩
  · have := h.1
    simp [method_spec] at this
  · simp [method_spec] at hK
  · have hid := hwst.1
    rw [arr, arr] at hid
    have ha : allPos r (dropP p method_spec) := hid.mpr fun _ _ => rfl
    have := ha p hpr
    simp [dropP] at this

/-- BladeCurryingGeneral.v `object_spec_general_ok`. -/
theorem object_spec_general_ok (r : ℕ) (ArrProp : Args → Prop) (KerProp : Kern → Prop)
    (Hker_nonconst : ∃ f1 f2, KerProp f1 ∧ ¬ KerProp f2) (hr : 0 < r) :
    proper r object_spec ∧ detects r object_spec (KerQ KerProp) ∧
      gwasteless r ArrProp KerProp object_spec := by
  have ker := detects_ker_char r KerProp Hker_nonconst
  refine ⟨fun h => ?_, (ker _).mpr rfl, fun _ hwst => ?_, fun p _ hpres => ?_⟩
  · have := h.2 0 hr
    simp [object_spec] at this
  · have hc := hwst.2
    rw [ker, ker] at hc
    have hx : (dropK object_spec).hasK = true := hc.mpr rfl
    simp [dropK] at hx
  · simp [object_spec] at hpres

/-- BladeCurryingGeneral.v `all_same`: every position holds the same array. -/
def all_same (r : ℕ) (A : Args) : Prop := ∀ p q, p < r → q < r → A p = A q

/-- BladeCurryingGeneral.v `all_same_local`. -/
theorem all_same_local (r : ℕ) (A A' : Args) (hag : ∀ q, q < r → A q = A' q) :
    all_same r A ↔ all_same r A' := by
  constructor
  · intro h p q hp hq
    rw [← hag p hp, ← hag q hq]
    exact h p q hp hq
  · intro h p q hp hq
    rw [hag p hp, hag q hq]
    exact h p q hp hq

/-- BladeCurryingGeneral.v `all_same_support`. `Hr2` is the section hypothesis `2 <= r`. -/
theorem all_same_support (r : ℕ) (Hr2 : 2 ≤ r) (p : ℕ) (hp : p < r) :
    ∃ A A' : Args, (∀ q, q ≠ p → A q = A' q) ∧ all_same r A ∧ ¬ all_same r A' := by
  refine ⟨fun _ => 0, updpos p 1 fun _ => 0, fun q hq => by simp [updpos, hq],
    fun _ _ _ _ => rfl, fun h => ?_⟩
  let q0 : ℕ := if p = 0 then 1 else 0
  have hq0p : q0 ≠ p := by
    simp only [q0]
    split <;> omega
  have hq0r : q0 < r := by
    simp only [q0]
    split <;> omega
  have := h p q0 hp hq0r
  simp [updpos, hq0p] at this

/-- BladeCurryingGeneral.v `comm_nonconst`. -/
theorem comm_nonconst : ∃ f1 f2 : Kern, commutative f1 ∧ ¬ commutative f2 := by
  refine ⟨Nat.add, fun x _ => x, fun x y => Nat.add_comm x y, fun hc => ?_⟩
  have := hc 0 1
  simp at this

/-- BladeCurryingGeneral.v `two_maximal_identity_comm`: Theorem 9.26 as a corollary of the
general theorem, at identity and commutativity. -/
theorem two_maximal_identity_comm (r : ℕ) (Hr2 : 2 ≤ r) (S : Spec) (hproper : proper r S)
    (hdet : detects r S (ArrQ (all_same r)) ∨ detects r S (KerQ commutative))
    (hw : gwasteless r (all_same r) commutative S) :
    (S.hasK = true ∧ (∀ p, p < r → S.hasPos p = false)) ∨ (S.hasK = false ∧ allPos r S) :=
  two_maximal_curryings_general r (all_same r) (all_same_local r) (all_same_support r Hr2)
    commutative comm_nonconst S hproper hdet hw

end Blade.CurryingGeneral
