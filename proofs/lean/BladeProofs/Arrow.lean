module

public import Mathlib.Tactic.Tauto
public import BladeProofs.DMWF

@[expose] public section

/-!
# BladeArrow.v: the general arrow (index coalgebra) and its three instances

Encoding: the Rocq section variables (`St`, `heads`, `step`, `u`, `n`, `m`, `M`) are explicit
arguments, in the Rocq order.
-/

namespace Blade.Arrow

open Blade.DMWF

/-- BladeArrow.v `enumA`: the enumeration of an arrow with state `St`. -/
def enumA {St : Type} (heads : St → List ℕ) (step : St → ℕ → St) : ℕ → St → List (List ℕ)
  | 0, _ => [[]]
  | r + 1, s => (heads s).flatMap fun i => (enumA heads step r (step s i)).map (List.cons i)

/-- BladeArrow.v `canonA`: the denotation of an arrow. -/
def canonA {St : Type} (heads : St → List ℕ) (step : St → ℕ → St) : ℕ → St → List ℕ → Prop
  | 0, _, [] => True
  | r + 1, s, i :: t => i ∈ heads s ∧ canonA heads step r (step s i) t
  | _, _, _ => False

/-- BladeArrow.v `arrow_dmwf_equation`. -/
theorem arrow_dmwf_equation {St : Type} (heads : St → List ℕ) (step : St → ℕ → St) (r : ℕ)
    (s : St) :
    enumA heads step (r + 1) s =
      (heads s).flatMap fun i => (enumA heads step r (step s i)).map (List.cons i) := rfl

/-- BladeArrow.v `enumA_sound`. -/
theorem enumA_sound {St : Type} (heads : St → List ℕ) (step : St → ℕ → St) :
    ∀ (r : ℕ) (s : St) (t : List ℕ), t ∈ enumA heads step r s → canonA heads step r s t := by
  intro r
  induction r with
  | zero =>
    intro s t h
    simp [enumA] at h
    subst h
    trivial
  | succ r ih =>
    intro s t h
    simp only [enumA, List.mem_flatMap, List.mem_map] at h
    obtain ⟨i, hi, t', ht', rfl⟩ := h
    exact ⟨hi, ih _ t' ht'⟩

/-- BladeArrow.v `enumA_complete`. -/
theorem enumA_complete {St : Type} (heads : St → List ℕ) (step : St → ℕ → St) :
    ∀ (r : ℕ) (s : St) (t : List ℕ), canonA heads step r s t → t ∈ enumA heads step r s := by
  intro r
  induction r with
  | zero =>
    intro s t h
    cases t with
    | nil => simp [enumA]
    | cons i t' => exact absurd h (by simp [canonA])
  | succ r ih =>
    intro s t h
    cases t with
    | nil => exact absurd h (by simp [canonA])
    | cons i t' =>
      simp only [enumA, List.mem_flatMap, List.mem_map]
      exact ⟨i, h.1, t', ih _ t' h.2, rfl⟩

/-- BladeArrow.v `enumA_NoDup`. -/
theorem enumA_NoDup {St : Type} (heads : St → List ℕ) (step : St → ℕ → St)
    (heads_NoDup : ∀ s, (heads s).Nodup) : ∀ (r : ℕ) (s : St), (enumA heads step r s).Nodup := by
  intro r
  induction r with
  | zero => intro s; simp [enumA]
  | succ r ih =>
    intro s
    rw [enumA, List.nodup_flatMap]
    refine ⟨fun i _ => (ih _).map List.cons_injective, ?_⟩
    refine List.Nodup.pairwise_of_forall_ne (heads_NoDup s) ?_
    intro a _ b _ hab
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro t ⟨ta, _, rfl⟩ ⟨tb, _, h⟩
    exact hab (List.cons.inj h).1.symm

/-- BladeArrow.v `const_state_rectilinear`: an arrow with trivial feedback has a rectilinear
domain. -/
theorem const_state_rectilinear {St : Type} (heads : St → List ℕ) (step : St → ℕ → St)
    (hconst : ∀ s i, step s i = s) :
    ∀ (r : ℕ) (s : St) (t : List ℕ),
      canonA heads step r s t ↔ (t.length = r ∧ List.Forall (fun i => i ∈ heads s) t) := by
  intro r
  induction r with
  | zero =>
    intro s t
    cases t with
    | nil => simp [canonA]
    | cons i t' => simp [canonA]
  | succ r ih =>
    intro s t
    cases t with
    | nil => simp [canonA]
    | cons i t' =>
      simp only [canonA, hconst, ih, List.length_cons, Nat.add_right_cancel_iff,
        List.forall_cons]
      tauto

/-- BladeArrow.v `sym_heads`. -/
def sym_heads (u l : ℕ) : List ℕ := List.range' l (u - l)

/-- BladeArrow.v `sym_step`. -/
def sym_step (_l i : ℕ) : ℕ := i

/-- BladeArrow.v `sym_arrow_correct`: the symmetric arrow is `Blade.DMWF.enum`, as a list. -/
theorem sym_arrow_correct (u : ℕ) : ∀ (r l : ℕ), enumA (sym_heads u) sym_step r l = enum r l u := by
  intro r
  induction r with
  | zero => intro l; rfl
  | succ r ih =>
    intro l
    simp only [enumA, enum, sym_heads, sym_step, ih]

/-- BladeArrow.v `anti_heads`. -/
def anti_heads (u l : ℕ) : List ℕ := List.range' l (u - l)

/-- BladeArrow.v `anti_step`: the feedback shifted by one (the compiler's StrictOffset). -/
def anti_step (_l i : ℕ) : ℕ := i + 1

/-- BladeArrow.v `scanonical`: strictly increasing tuples in `[l, u)`. -/
def scanonical (u : ℕ) : ℕ → ℕ → List ℕ → Prop
  | 0, _, [] => True
  | r + 1, l, i :: t => (l ≤ i ∧ i < u) ∧ scanonical u r (i + 1) t
  | _, _, _ => False

/-- BladeArrow.v `antisym_arrow_correct`. -/
theorem antisym_arrow_correct (u : ℕ) : ∀ (r l : ℕ) (t : List ℕ),
    canonA (anti_heads u) anti_step r l t ↔ scanonical u r l t := by
  intro r
  induction r with
  | zero =>
    intro l t
    cases t with
    | nil => simp [canonA, scanonical]
    | cons i t' => simp [canonA, scanonical]
  | succ r ih =>
    intro l t
    cases t with
    | nil => simp [canonA, scanonical]
    | cons i t' =>
      simp only [canonA, scanonical, anti_step, ih, anti_heads, List.mem_range'_1]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, by omega⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, by omega⟩, h3⟩

/-- BladeArrow.v `antisym_enum_sound`. -/
theorem antisym_enum_sound (u r l : ℕ) (t : List ℕ)
    (h : t ∈ enumA (anti_heads u) anti_step r l) : scanonical u r l t :=
  (antisym_arrow_correct u r l t).mp (enumA_sound _ _ r l t h)

/-- BladeArrow.v `antisym_enum_complete`. -/
theorem antisym_enum_complete (u r l : ℕ) (t : List ℕ) (h : scanonical u r l t) :
    t ∈ enumA (anti_heads u) anti_step r l :=
  enumA_complete _ _ r l t ((antisym_arrow_correct u r l t).mpr h)

/-- BladeArrow.v `antisym_enum_NoDup`. -/
theorem antisym_enum_NoDup (u r l : ℕ) : (enumA (anti_heads u) anti_step r l).Nodup :=
  enumA_NoDup _ _ (fun _ => List.nodup_range') r l

/-- BladeArrow.v `alj`: the strict left-justified storage coordinates. -/
def alj : ℕ → List ℕ → List ℕ
  | _, [] => []
  | prev, i :: t => (i - prev) :: alj (i + 1) t

/-- BladeArrow.v `aunlj`: the inverse of `alj`. -/
def aunlj : ℕ → List ℕ → List ℕ
  | _, [] => []
  | prev, a :: c => (prev + a) :: aunlj (prev + a + 1) c

/-- BladeArrow.v `astorageOK`: the strict left-justified loop domain; `r - 1` is the
StrictOffset. -/
def astorageOK (u r l : ℕ) (c : List ℕ) : Prop :=
  c.length = r ∧ (r = 0 ∨ l + lsum c + (r - 1) < u)

/-- BladeArrow.v `alj_correct`. -/
theorem alj_correct (u : ℕ) : ∀ (r l : ℕ) (t : List ℕ), scanonical u r l t →
    astorageOK u r l (alj l t) ∧ aunlj l (alj l t) = t := by
  intro r
  induction r with
  | zero =>
    intro l t h
    cases t with
    | nil => simp [astorageOK, alj, aunlj]
    | cons i t' => exact absurd h (by simp [scanonical])
  | succ r ih =>
    intro l t h
    cases t with
    | nil => exact absurd h (by simp [scanonical])
    | cons i t' =>
      obtain ⟨hb, hc⟩ := h
      obtain ⟨⟨hlen, hbd⟩, hrt⟩ := ih (i + 1) t' hc
      refine ⟨⟨by simp [alj, hlen], Or.inr ?_⟩, ?_⟩
      · simp only [alj, lsum, List.sum_cons]
        rcases hbd with h0 | hs
        · have : lsum (alj (i + 1) t') = 0 := lsum_zero_len _ (by omega)
          simp only [lsum] at this
          omega
        · simp only [lsum] at hs
          omega
      · simp only [alj, aunlj]
        have : l + (i - l) = i := by omega
        rw [this, hrt]

/-- BladeArrow.v `aunlj_correct`. -/
theorem aunlj_correct (u : ℕ) : ∀ (r l : ℕ) (c : List ℕ), astorageOK u r l c →
    scanonical u r l (aunlj l c) ∧ alj l (aunlj l c) = c := by
  intro r
  induction r with
  | zero =>
    intro l c h
    obtain ⟨hlen, _⟩ := h
    cases c with
    | nil => simp [scanonical, alj, aunlj]
    | cons a c' => simp at hlen
  | succ r ih =>
    intro l c h
    obtain ⟨hlen, hb⟩ := h
    cases c with
    | nil => simp at hlen
    | cons a c' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hb1 : l + (a + c'.sum) + r < u := by
        rcases hb with h0 | hb
        · omega
        · simpa [lsum] using hb
      have hb' : r = 0 ∨ (l + a + 1) + lsum c' + (r - 1) < u := by
        simp only [lsum]
        omega
      obtain ⟨hcan, hlj⟩ := ih (l + a + 1) c' ⟨hlen, hb'⟩
      refine ⟨⟨⟨by omega, by omega⟩, hcan⟩, ?_⟩
      simp only [aunlj, alj]
      have : l + a - l = a := by omega
      rw [this, hlj]

/-- BladeArrow.v `cSt`: the state of the compound arrow, the row chosen so far. -/
abbrev cSt := Option ℕ

/-- BladeArrow.v `c_heads`. -/
def c_heads (n m : ℕ) (M : ℕ → ℕ → Bool) : cSt → List ℕ
  | none => (List.range' 0 n).filter fun i => (List.range' 0 m).any (M i)
  | some i => (List.range' 0 m).filter (M i)

/-- BladeArrow.v `c_step`. -/
def c_step : cSt → ℕ → cSt
  | none, i => some i
  | some j, _ => some j

/-- BladeArrow.v `compound_arrow_denotes_mask`: the compound arrow enumerates exactly the true
cells of the mask. -/
theorem compound_arrow_denotes_mask (n m : ℕ) (M : ℕ → ℕ → Bool) (i j : ℕ) :
    canonA (c_heads n m M) c_step 2 none [i, j] ↔ (i < n ∧ j < m ∧ M i j = true) := by
  simp only [canonA, c_heads, c_step, List.mem_filter, List.mem_range'_1, List.any_eq_true,
    and_true]
  constructor
  · rintro ⟨⟨hi, _⟩, hj, hM⟩
    exact ⟨by omega, by omega, hM⟩
  · rintro ⟨hi, hj, hM⟩
    exact ⟨⟨by omega, j, by omega, hM⟩, by omega, hM⟩

end Blade.Arrow
