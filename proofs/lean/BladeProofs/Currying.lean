module

public import Mathlib
public import BladeProofs.DMWF

@[expose] public section

/-!
# BladeCurrying.v: the arrow dependence boundary, relationality, the two maximal curryings

Encoding: the section variable `r` is an explicit first argument of the definitions of
`TwoMaximalCurryings` that use it; `q =? p` is decidable equality on `ℕ`.
-/

namespace Blade.Currying

open Blade.DMWF

/-- BladeCurrying.v `enumShape_single`: a single-arrow shape enumerates exactly the arrow. -/
theorem enumShape_single (c : IxRec) (t : List ℕ) : t ∈ enumShape [c] ↔ t ∈ enumIx c := by
  simp [enumShape]

/-- BladeCurrying.v `rect_arrow_redundant`: a rectilinear 2-dimensional arrow has exactly the
tuples of the two-arrow shape `[Idx<n>, Idx<m>]`. -/
theorem rect_arrow_redundant (n m i j : ℕ) :
    [i, j] ∈ enumShape [⟨1, 0, n⟩, ⟨1, 0, m⟩] ↔ (i < n ∧ j < m) := by
  constructor
  · intro h
    simp only [enumShape, List.mem_flatMap, List.mem_map] at h
    obtain ⟨t, ht, t2, ⟨t3, ht3, _, _, rfl⟩, e⟩ := h
    have ht' := enum_sound _ _ _ _ ht
    have ht3' := enum_sound _ _ _ _ ht3
    match t, ht' with
    | [], h => exact absurd h (by simp [canonical])
    | x :: y :: ys, h => exact absurd h.2 (by simp [canonical])
    | [x], hx =>
      match t3, ht3' with
      | [], h => exact absurd h (by simp [canonical])
      | z :: w :: ws, h => exact absurd h.2 (by simp [canonical])
      | [z], hz =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
        obtain ⟨rfl, rfl, _⟩ := e
        exact ⟨hx.1.2, hz.1.2⟩
  · rintro ⟨hi, hj⟩
    simp only [enumShape, List.mem_flatMap, List.mem_map]
    refine ⟨[i], enum_complete 1 0 n [i] ⟨⟨Nat.zero_le _, hi⟩, trivial⟩, [j], ?_, rfl⟩
    exact ⟨[j], enum_complete 1 0 m [j] ⟨⟨Nat.zero_le _, hj⟩, trivial⟩, [], by simp, by simp⟩

/-- BladeCurrying.v `sym_arrow_not_factorable`: the symmetric arrow's domain is not a
rectangle. -/
theorem sym_arrow_not_factorable (n : ℕ) (hn : 2 ≤ n) :
    ¬ ∃ (P Q : ℕ → Prop), ∀ i j, canonical 2 0 n [i, j] ↔ (P i ∧ Q j) := by
  rintro ⟨P, Q, h⟩
  have h00 : P 0 ∧ Q 0 := (h 0 0).mp ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
  have h11 : P 1 ∧ Q 1 := (h 1 1).mp ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
  have h10 : canonical 2 0 n [1, 0] := (h 1 0).mpr ⟨h11.1, h00.2⟩
  have := h10.2.1.1
  omega

/-- BladeCurrying.v `updpos`. -/
def updpos (p v : ℕ) (A : ℕ → ℕ) : ℕ → ℕ := fun q => if q = p then v else A q

/-- BladeCurrying.v `identity_needs_every_position` (Lemma 9.23): a relation detector that
ignores even one position cannot compute the identity relation. -/
theorem identity_needs_every_position (r p : ℕ) (hr : 2 ≤ r) (hp : p < r)
    (g : (ℕ → ℕ) → ℕ → ℕ → Bool)
    (hign : ∀ A A' : ℕ → ℕ, (∀ q, q ≠ p → A q = A' q) → ∀ a b, g A a b = g A' a b) :
    ¬ ∀ (A : ℕ → ℕ) (a b : ℕ), a < r → b < r → (g A a b = true ↔ A a = A b) := by
  intro hspec
  let A1 : ℕ → ℕ := fun _ => 0
  let A2 : ℕ → ℕ := updpos p 1 A1
  let q0 : ℕ := if p = 0 then 1 else 0
  have hq0p : q0 ≠ p := by
    simp only [q0]
    split <;> omega
  have hq0r : q0 < r := by
    simp only [q0]
    split <;> omega
  have hagree : ∀ q, q ≠ p → A1 q = A2 q := by
    intro q hq
    simp [A2, updpos, hq]
  have e12 : g A1 p q0 = g A2 p q0 := hign A1 A2 hagree p q0
  have t1 : g A1 p q0 = true := (hspec A1 p q0 hp hq0r).mpr rfl
  have t2 : A2 p = A2 q0 := (hspec A2 p q0 hp hq0r).mp (e12 ▸ t1)
  simp [A2, A1, updpos, hq0p] at t2

/-- BladeCurrying.v `commutative`. -/
def commutative (f : ℕ → ℕ → ℕ) : Prop := ∀ x y, f x y = f y x

/-- BladeCurrying.v `comm_needs_kernel` (Lemma 9.24): no function of the arrays decides
commutativity of the unseen kernel. -/
theorem comm_needs_kernel (g : (ℕ → ℕ) → Bool) :
    ¬ ∀ (f : ℕ → ℕ → ℕ) (A : ℕ → ℕ), g A = true ↔ commutative f := by
  intro h
  have hplus : commutative Nat.add := fun x y => Nat.add_comm x y
  have ht : g (fun _ => 0) = true := (h Nat.add fun _ => 0).mpr hplus
  have hfst : commutative fun x _ => x := (h (fun x _ => x) fun _ => 0).mp ht
  have := hfst 0 1
  simp at this

/-- BladeCurrying.v `Spec`: a currying specification, which array positions and whether the
kernel are bound. -/
structure Spec where
  /-- is the kernel bound? -/
  hasK : Bool
  /-- is position `p` bound? -/
  hasPos : ℕ → Bool

/-- BladeCurrying.v `allPos`. -/
def allPos (r : ℕ) (S : Spec) : Prop := ∀ p, p < r → S.hasPos p = true

/-- BladeCurrying.v `detects_id`. -/
def detects_id (r : ℕ) (S : Spec) : Prop := allPos r S

/-- BladeCurrying.v `detects_comm`. -/
def detects_comm (S : Spec) : Prop := S.hasK = true

/-- BladeCurrying.v `full`. -/
def full (r : ℕ) (S : Spec) : Prop := S.hasK = true ∧ allPos r S

/-- BladeCurrying.v `proper`. -/
def proper (r : ℕ) (S : Spec) : Prop := ¬ full r S

/-- BladeCurrying.v `dropK`. -/
def dropK (S : Spec) : Spec := { hasK := false, hasPos := S.hasPos }

/-- BladeCurrying.v `dropP`. -/
def dropP (p : ℕ) (S : Spec) : Spec :=
  { hasK := S.hasK, hasPos := fun q => if q = p then false else S.hasPos q }

/-- BladeCurrying.v `wastedK`. -/
def wastedK (r : ℕ) (S : Spec) : Prop :=
  (detects_id r (dropK S) ↔ detects_id r S) ∧ (detects_comm (dropK S) ↔ detects_comm S)

/-- BladeCurrying.v `wastedP`. -/
def wastedP (r p : ℕ) (S : Spec) : Prop :=
  (detects_id r (dropP p S) ↔ detects_id r S) ∧ (detects_comm (dropP p S) ↔ detects_comm S)

/-- BladeCurrying.v `wasteless`. -/
def wasteless (r : ℕ) (S : Spec) : Prop :=
  (S.hasK = true → ¬ wastedK r S) ∧ (∀ p, p < r → S.hasPos p = true → ¬ wastedP r p S)

/-- BladeCurrying.v `two_maximal_curryings` (Theorem 9.26): the only proper, wasteless,
detection-bearing specifications are "kernel only" (`object_for`) and "all positions, no
kernel" (`method_for`). -/
theorem two_maximal_curryings (r : ℕ) (S : Spec) (hproper : proper r S)
    (hdet : detects_id r S ∨ detects_comm S) (hw : wasteless r S) :
    (S.hasK = true ∧ (∀ p, p < r → S.hasPos p = false)) ∨ (S.hasK = false ∧ allPos r S) := by
  obtain ⟨_, hwP⟩ := hw
  cases hK : S.hasK with
  | true =>
    refine Or.inl ⟨rfl, fun p hpr => ?_⟩
    cases hP : S.hasPos p with
    | false => rfl
    | true =>
      exfalso
      have hnid : ¬ allPos r S := fun hall => hproper ⟨hK, hall⟩
      refine hwP p hpr hP ⟨⟨fun hx => ?_, fun hx => absurd hx hnid⟩, Iff.rfl⟩
      have := hx p hpr
      simp [dropP] at this
  | false =>
    refine Or.inr ⟨rfl, ?_⟩
    rcases hdet with hid | hcm
    · exact hid
    · simp [detects_comm, hK] at hcm

/-- BladeCurrying.v `method_spec`. -/
def method_spec : Spec := { hasK := false, hasPos := fun _ => true }

/-- BladeCurrying.v `object_spec`. -/
def object_spec : Spec := { hasK := true, hasPos := fun _ => false }

/-- BladeCurrying.v `method_spec_ok`. -/
theorem method_spec_ok (r : ℕ) :
    proper r method_spec ∧ detects_id r method_spec ∧ wasteless r method_spec := by
  refine ⟨fun h => ?_, fun _ _ => rfl, fun hK => ?_, fun p hpr _ hwst => ?_⟩
  · have := h.1
    simp [method_spec] at this
  · simp [method_spec] at hK
  · have ha : allPos r (dropP p method_spec) := hwst.1.mpr fun _ _ => rfl
    have := ha p hpr
    simp [dropP] at this

/-- BladeCurrying.v `object_spec_ok`. `Hr` is the section hypothesis `1 <= r`. -/
theorem object_spec_ok (r : ℕ) (Hr : 1 ≤ r) :
    proper r object_spec ∧ detects_comm object_spec ∧ wasteless r object_spec := by
  refine ⟨fun h => ?_, rfl, fun _ hwst => ?_, fun p _ hpres => ?_⟩
  · have := h.2 0 (by omega)
    simp [object_spec] at this
  · have hx : (dropK object_spec).hasK = true := hwst.2.mpr rfl
    simp [dropK] at hx
  · simp [object_spec] at hpres

end Blade.Currying
