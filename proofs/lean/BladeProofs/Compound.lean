module

public import Mathlib
public import BladeProofs.DMWF
public import BladeProofs.Arrow

@[expose] public section

/-!
# BladeCompound.v: the rank-k compound (masked) arrow

At every positive rank the compound arrow enumerates exactly the true cells of the mask; the
wrapper `compound_enum` does so at every rank, zero included.

Encoding: the section variable `M` (the mask) is an explicit first argument; `existsb` is
`List.any`; `Forall2` is `List.Forall₂`.
-/

namespace Blade.Compound

open Blade.DMWF Blade.Arrow

/-- BladeCompound.v `has_completion`: does the prefix admit a true completion over the
remaining dimensions? This is FilteredIdx in executable form. -/
def has_completion (M : List ℕ → Bool) : List ℕ → List ℕ → Bool
  | [], pre => M pre
  | n :: dims, pre => (List.range' 0 n).any fun i => has_completion M dims (pre ++ [i])

/-- BladeCompound.v `ckSt`: remaining dimensions and the prefix chosen so far. -/
abbrev ckSt : Type := List ℕ × List ℕ

/-- BladeCompound.v `ck_heads`. -/
def ck_heads (M : List ℕ → Bool) : ckSt → List ℕ
  | ([], _) => []
  | (n :: dims, pre) => (List.range' 0 n).filter fun i => has_completion M dims (pre ++ [i])

/-- BladeCompound.v `ck_step`. -/
def ck_step (s : ckSt) (i : ℕ) : ckSt := (s.1.tail, s.2 ++ [i])

/-- BladeCompound.v `in_bounds`. -/
def in_bounds (t dims : List ℕ) : Prop := List.Forall₂ (fun i d => i < d) t dims

/-- BladeCompound.v `has_completion_witness`: a valid completion certifies the residual. -/
theorem has_completion_witness (M : List ℕ → Bool) : ∀ (dims pre t : List ℕ),
    in_bounds t dims → M (pre ++ t) = true → has_completion M dims pre = true := by
  intro dims
  induction dims with
  | nil =>
    intro pre t hF hM
    cases hF
    simpa [has_completion] using hM
  | cons n dims ih =>
    intro pre t hF hM
    cases hF with
    | cons hi ht =>
      rename_i i t'
      simp only [has_completion, List.any_eq_true, List.mem_range'_1]
      exact ⟨i, ⟨Nat.zero_le _, by omega⟩, ih (pre ++ [i]) t' ht (by simpa using hM)⟩

/-- BladeCompound.v `compoundk_sound`. -/
theorem compoundk_sound (M : List ℕ → Bool) : ∀ (dims : List ℕ) (n : ℕ) (pre t : List ℕ),
    canonA (ck_heads M) ck_step (n :: dims).length (n :: dims, pre) t →
      in_bounds t (n :: dims) ∧ M (pre ++ t) = true := by
  intro dims
  induction dims with
  | nil =>
    intro n pre t hc
    cases t with
    | nil => exact absurd hc (by simp [canonA])
    | cons i t' =>
      obtain ⟨hi, hc'⟩ := hc
      cases t' with
      | cons x xs => exact absurd hc' (by simp [canonA])
      | nil =>
        simp only [ck_heads, has_completion, List.mem_filter, List.mem_range'_1] at hi
        exact ⟨List.Forall₂.cons (by omega) List.Forall₂.nil, hi.2⟩
  | cons n' dims ih =>
    intro n pre t hc
    cases t with
    | nil => exact absurd hc (by simp [canonA])
    | cons i t' =>
      obtain ⟨hi, hc'⟩ := hc
      simp only [ck_heads, List.mem_filter, List.mem_range'_1] at hi
      obtain ⟨hF, hMt⟩ := ih n' (pre ++ [i]) t' hc'
      exact ⟨List.Forall₂.cons (by omega) hF, by simpa using hMt⟩

/-- BladeCompound.v `compoundk_complete`. -/
theorem compoundk_complete (M : List ℕ → Bool) : ∀ (dims pre t : List ℕ),
    in_bounds t dims → M (pre ++ t) = true →
      canonA (ck_heads M) ck_step dims.length (dims, pre) t := by
  intro dims
  induction dims with
  | nil =>
    intro pre t hF _
    cases hF
    trivial
  | cons n dims ih =>
    intro pre t hF hM
    cases hF with
    | cons hi ht =>
      rename_i i t'
      have hM' : M (pre ++ [i] ++ t') = true := by simpa using hM
      refine ⟨?_, ih (pre ++ [i]) t' ht hM'⟩
      simp only [ck_heads, List.mem_filter, List.mem_range'_1]
      exact ⟨⟨Nat.zero_le _, by omega⟩, has_completion_witness M dims (pre ++ [i]) t' ht hM'⟩

/-- BladeCompound.v `compoundk_NoDup`. -/
theorem compoundk_NoDup (M : List ℕ → Bool) (r : ℕ) (s : ckSt) :
    (enumA (ck_heads M) ck_step r s).Nodup := by
  refine enumA_NoDup _ _ ?_ r s
  rintro ⟨ds, pf⟩
  cases ds with
  | nil => simp [ck_heads]
  | cons n ds => exact List.Nodup.filter _ List.nodup_range'

/-- BladeCompound.v `compoundk_denotation`: at every positive rank the compound arrow
enumerates exactly the true cells of the mask. -/
theorem compoundk_denotation (M : List ℕ → Bool) (n : ℕ) (dims t : List ℕ) :
    t ∈ enumA (ck_heads M) ck_step (n :: dims).length (n :: dims, []) ↔
      (in_bounds t (n :: dims) ∧ M t = true) := by
  constructor
  · intro h
    have := compoundk_sound M dims n [] t (enumA_sound _ _ _ _ _ h)
    simpa using this
  · rintro ⟨hF, hM⟩
    exact enumA_complete _ _ _ _ _ (compoundk_complete M (n :: dims) [] t hF (by simpa using hM))

/-- BladeCompound.v `compound_enum`: the wrapper tests the mask on the one empty tuple at rank
zero and is the arrow at every positive rank. -/
def compound_enum (M : List ℕ → Bool) (dims : List ℕ) : List (List ℕ) :=
  match dims with
  | [] => if M [] then [[]] else []
  | _ :: _ => enumA (ck_heads M) ck_step dims.length (dims, [])

/-- BladeCompound.v `compound_enum_denotation`: the denotation at every rank. -/
theorem compound_enum_denotation (M : List ℕ → Bool) (dims t : List ℕ) :
    t ∈ compound_enum M dims ↔ (in_bounds t dims ∧ M t = true) := by
  cases dims with
  | nil =>
    simp only [compound_enum, in_bounds]
    constructor
    · intro h
      cases hM : M [] with
      | false => simp [hM] at h
      | true =>
        simp only [hM, ite_true, List.mem_singleton] at h
        subst h
        exact ⟨List.Forall₂.nil, hM⟩
    · rintro ⟨hF, hM⟩
      cases hF
      simp [hM]
  | cons n dims => exact compoundk_denotation M n dims t

/-- BladeCompound.v `compound_enum_NoDup`. -/
theorem compound_enum_NoDup (M : List ℕ → Bool) (dims : List ℕ) :
    (compound_enum M dims).Nodup := by
  cases dims with
  | nil =>
    simp only [compound_enum]
    split <;> simp
  | cons n dims => exact compoundk_NoDup M _ _

/-- BladeCompound.v `compound_enum_pos`: at positive rank the wrapper is the arrow. -/
theorem compound_enum_pos (M : List ℕ → Bool) (n : ℕ) (dims : List ℕ) :
    compound_enum M (n :: dims) =
      enumA (ck_heads M) ck_step (n :: dims).length (n :: dims, []) := rfl

/-- BladeCompound.v `compound_rank_zero_ignores_mask` (audit F05 regression): the bare arrow at
rank zero ignores an everywhere-false mask; the wrapper does not. -/
theorem compound_rank_zero_ignores_mask :
    enumA (ck_heads fun _ => false) ck_step 0 ([], []) = [[]] ∧
      compound_enum (fun _ => false) [] = [] ∧ compound_enum (fun _ => true) [] = [[]] :=
  ⟨rfl, rfl, rfl⟩

/-- BladeCompound.v `lift2`: a rank-2 mask as a mask on tuples. -/
def lift2 (M2 : ℕ → ℕ → Bool) : List ℕ → Bool
  | [i, j] => M2 i j
  | _ => false

/-- BladeCompound.v `rank2_subsumed`: BladeArrow's rank-2 masked instance is the
`dims = [n, m]` case of the rank-k arrow. -/
theorem rank2_subsumed (n m : ℕ) (M2 : ℕ → ℕ → Bool) (i j : ℕ) :
    canonA (c_heads n m M2) c_step 2 none [i, j] ↔
      canonA (ck_heads (lift2 M2)) ck_step 2 ([n, m], []) [i, j] := by
  constructor
  · intro h
    obtain ⟨hi, hj, hM⟩ := (compound_arrow_denotes_mask n m M2 i j).mp h
    exact compoundk_complete (lift2 M2) [n, m] [] [i, j]
      (List.Forall₂.cons hi (List.Forall₂.cons hj List.Forall₂.nil)) hM
  · intro h
    obtain ⟨hF, hM⟩ := compoundk_sound (lift2 M2) [m] n [] [i, j] h
    refine (compound_arrow_denotes_mask n m M2 i j).mpr ?_
    cases hF with
    | cons ha hrest =>
      cases hrest with
      | cons hb _ => exact ⟨ha, hb, hM⟩

end Blade.Compound
