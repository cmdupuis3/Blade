module

public import Mathlib.Tactic.Ring
public import BladeProofs.DMWF
public import BladeProofs.Compute

@[expose] public section

/-!
# BladeSafety.v: the triangular offset is total, correct and injective

Encoding: Rocq's `nth_error l k` is `l[k]?`; the sigma types `BIdx`, `RIdx` are subtypes.
-/

namespace Blade.Safety

open Blade.DMWF Blade.Compute

/-- BladeSafety.v `enum1_length`. -/
theorem enum1_length (l u : ℕ) : (enum 1 l u).length = u - l := by
  rw [enum1_singletons, List.length_map, List.length_range']

/-- BladeSafety.v `roff`: the running block sum, `roff u start d` is the total length of the
`d` blocks starting at row `start`, each of length `u - row`. -/
def roff (u : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | start, d + 1 => (u - start) + roff u (start + 1) d

/-- BladeSafety.v `roff_closed`: the closed form the compiler emits, times two to stay free of
division. -/
theorem roff_closed : ∀ (d s u : ℕ), s + d ≤ u → 2 * roff u s d = d * (2 * (u - s) - d + 1) := by
  intro d
  induction d with
  | zero => intro s u _; simp [roff]
  | succ d ih =>
    intro s u h
    obtain ⟨k, rfl⟩ : ∃ k, u = s + d + 1 + k := ⟨u - (s + d + 1), by omega⟩
    have ih' := ih (s + 1) (s + d + 1 + k) (by omega)
    have e1 : s + d + 1 + k - s = d + 1 + k := by omega
    have e2 : s + d + 1 + k - (s + 1) = d + k := by omega
    have e3 : 2 * (d + k) - d + 1 = d + 2 * k + 1 := by omega
    have e4 : 2 * (d + 1 + k) - (d + 1) + 1 = d + 2 * k + 2 := by omega
    rw [e2, e3] at ih'
    rw [roff, e1, e4, Nat.mul_add, ih']
    ring

/-- BladeSafety.v `triangle_gen`. -/
theorem triangle_gen : ∀ (d cnt start j u : ℕ), d < cnt → start + d ≤ j → j < u →
    ((List.range' start cnt).flatMap fun k => (enum 1 k u).map (List.cons k))[
        roff u start d + (j - (start + d))]? = some [start + d, j] := by
  intro d
  induction d with
  | zero =>
    intro cnt start j u hd hle hu
    cases cnt with
    | zero => omega
    | succ cnt =>
      simp only [List.range'_succ, List.flatMap_cons, roff, Nat.add_zero, Nat.zero_add]
      rw [List.getElem?_append_left (by rw [List.length_map, enum1_length]; omega)]
      rw [enum1_singletons, List.map_map, List.getElem?_map,
        List.getElem?_range' (by omega)]
      simp only [Nat.one_mul, Option.map_some, Function.comp]
      have : start + (j - start) = j := by omega
      rw [this]
  | succ d ih =>
    intro cnt start j u hd hle hu
    cases cnt with
    | zero => omega
    | succ cnt =>
      simp only [List.range'_succ, List.flatMap_cons, roff]
      rw [List.getElem?_append_right (by rw [List.length_map, enum1_length]; omega)]
      rw [List.length_map, enum1_length]
      have e1 : u - start + roff u (start + 1) d + (j - (start + (d + 1))) - (u - start)
          = roff u (start + 1) d + (j - (start + 1 + d)) := by omega
      have e2 : start + (d + 1) = start + 1 + d := by omega
      rw [e1, e2]
      exact ih cnt (start + 1) j u (by omega) (by omega) hu

/-- BladeSafety.v `typed_access_safe`: for every canonical index pair the offset lookup into
the materialized buffer returns exactly the right cell, never `none`. -/
theorem typed_access_safe (u i j : ℕ) (hij : i ≤ j) (hu : j < u) :
    (enum 2 0 u)[roff u 0 i + (j - i)]? = some [i, j] := by
  have G := triangle_gen i u 0 j u (by omega) (by omega) hu
  simp only [Nat.zero_add] at G
  rw [show enum 2 0 u =
    (List.range' 0 (u - 0)).flatMap fun k => (enum 1 k u).map (List.cons k) from rfl,
    Nat.sub_zero]
  exact G

/-- BladeSafety.v `offset_in_range`. -/
theorem offset_in_range (u i j : ℕ) (hij : i ≤ j) (hu : j < u) :
    roff u 0 i + (j - i) < (enum 2 0 u).length := by
  have h := typed_access_safe u i j hij hu
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp h
  exact hlt

/-- BladeSafety.v `offset_injective`. -/
theorem offset_injective (u i j i' j' : ℕ) (h1 : i ≤ j) (h2 : j < u) (h3 : i' ≤ j')
    (h4 : j' < u) (e : roff u 0 i + (j - i) = roff u 0 i' + (j' - i')) : i = i' ∧ j = j' := by
  have A := typed_access_safe u i j h1 h2
  have B := typed_access_safe u i' j' h3 h4
  rw [e, B] at A
  simp only [Option.some.injEq, List.cons.injEq, and_true] at A
  exact ⟨A.1.symm, A.2.symm⟩

/-- BladeSafety.v `BIdx`: `Idx<n>` as a subtype; the bound proof lives in the index value. -/
abbrev BIdx (b : ℕ) : Type := { v : ℕ // v < b }

/-- BladeSafety.v `RIdx`: the dependent residual as a subtype. -/
abbrev RIdx (l u : ℕ) : Type := { v : ℕ // l ≤ v ∧ v < u }

/-- BladeSafety.v `bidx_access_safe`: given any inhabitants of the typed indices, the buffer
lookup succeeds and returns the right cell. -/
theorem bidx_access_safe (u : ℕ) (i : BIdx u) (j : RIdx i.1 u) :
    (enum 2 0 u)[roff u 0 i.1 + (j.1 - i.1)]? = some [i.1, j.1] :=
  typed_access_safe u i.1 j.1 j.2.1 j.2.2

/-- BladeSafety.v `fusion_eliminates_buffer`: materializing stage 1 into a buffer and reading
it back through a lookup that can fail agrees with the fused single pass. -/
theorem fusion_eliminates_buffer {U W : Type} (dflt : U) (p : Arr U) (g : U → W) :
    (List.range' 0 (veval p).length).map
        (fun k => match (veval p)[k]? with
          | some v => g v
          | none => g dflt) = veval (pipe p g) := by
  rw [compose_apply_duality]
  generalize veval p = V
  have h : (fun k => match V[k]? with
      | some v => g v
      | none => g dflt) = fun k => g (V.getD k dflt) := by
    funext k
    rw [List.getD_eq_getElem?_getD]
    cases V[k]? <;> rfl
  rw [h]
  conv_rhs => rw [← nth_seq_id dflt V]
  rw [List.map_map]
  rfl

end Blade.Safety
