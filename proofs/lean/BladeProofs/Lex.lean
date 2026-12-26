module

public import Mathlib
public import BladeProofs.DMWF
public import BladeProofs.Arrow
public import BladeProofs.Affine
public import BladeProofs.Compound

@[expose] public section

/-!
# BladeLex.v: every arrow enumerates in lexicographic order

Encoding: Rocq's `StronglySorted R l` is `List.Pairwise R l`. The plumbing lemmas `SS_app`,
`SS_flat_map`, `SS_seq`, `SS_filter`, `Forall_app_i` are Lean core / Mathlib theorems about
`List.Pairwise`. `lexlt` is kept as its own inductive (the Rocq constructors are cited by name);
`lexlt_iff_lex` ties it to Mathlib's `List.Lex`.
-/

namespace Blade.Lex

open Blade.DMWF Blade.Arrow Blade.Affine Blade.Compound

/-- BladeLex.v `lexlt`: the strict lexicographic order on index tuples. -/
inductive lexlt : List ℕ → List ℕ → Prop
  | lexlt_nil (y : ℕ) (t : List ℕ) : lexlt [] (y :: t)
  | lexlt_head (x y : ℕ) (s t : List ℕ) : x < y → lexlt (x :: s) (y :: t)
  | lexlt_tail (x : ℕ) (s t : List ℕ) : lexlt s t → lexlt (x :: s) (x :: t)

/-- Not in the Rocq file: `lexlt` is Mathlib's lexicographic order `List.Lex (· < ·)`. -/
theorem lexlt_iff_lex (s t : List ℕ) : lexlt s t ↔ List.Lex (· < ·) s t := by
  constructor
  · intro h
    induction h with
    | lexlt_nil y t => exact List.Lex.nil
    | lexlt_head x y s t h => exact List.Lex.rel h
    | lexlt_tail x s t _ ih => exact List.Lex.cons ih
  · intro h
    induction h with
    | nil => exact lexlt.lexlt_nil _ _
    | rel h => exact lexlt.lexlt_head _ _ _ _ h
    | cons _ ih => exact lexlt.lexlt_tail _ _ _ ih

/-- BladeLex.v `SS_map_cons`. -/
theorem SS_map_cons (i : ℕ) (L : List (List ℕ)) (h : L.Pairwise lexlt) :
    (L.map (List.cons i)).Pairwise lexlt :=
  h.map _ fun a b hab => lexlt.lexlt_tail i a b hab

/-- BladeLex.v `enumA_lex_sorted`: an arrow whose heads are strictly increasing enumerates in
strict lexicographic order. -/
theorem enumA_lex_sorted {St : Type} (heads : St → List ℕ) (step : St → ℕ → St)
    (hh : ∀ s, (heads s).Pairwise (· < ·)) :
    ∀ (r : ℕ) (s : St), (enumA heads step r s).Pairwise lexlt := by
  intro r
  induction r with
  | zero => intro s; simp [enumA]
  | succ r ih =>
    intro s
    rw [enumA, List.pairwise_flatMap]
    refine ⟨fun i _ => SS_map_cons i _ (ih _), (hh s).imp ?_⟩
    intro i j hij u hu v hv
    obtain ⟨su, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨sv, _, rfl⟩ := List.mem_map.mp hv
    exact lexlt.lexlt_head i j su sv hij

/-- BladeLex.v `enum_lex_sorted`. -/
theorem enum_lex_sorted (r l u : ℕ) : (enum r l u).Pairwise lexlt := by
  rw [← sym_arrow_correct u r l]
  exact enumA_lex_sorted _ _ (fun _ => List.pairwise_lt_range') r l

/-- BladeLex.v `affine_lex_sorted`. -/
theorem affine_lex_sorted (u delta r l : ℕ) :
    (enumA (d_heads u) (d_step delta) r l).Pairwise lexlt :=
  enumA_lex_sorted _ _ (fun _ => List.pairwise_lt_range') r l

/-- BladeLex.v `compoundk_lex_sorted`. -/
theorem compoundk_lex_sorted (M : List ℕ → Bool) (r : ℕ) (s : ckSt) :
    (enumA (ck_heads M) ck_step r s).Pairwise lexlt := by
  refine enumA_lex_sorted _ _ ?_ r s
  rintro ⟨ds, pf⟩
  cases ds with
  | nil => simp [ck_heads]
  | cons n ds => exact List.Pairwise.filter _ List.pairwise_lt_range'

/-- BladeLex.v `SS_nth`. -/
theorem SS_nth {A : Type} (R : A → A → Prop) (l : List A) (h : l.Pairwise R) (i j : ℕ) (d : A)
    (hij : i < j) (hj : j < l.length) : R (l.getD i d) (l.getD j d) := by
  have hi : i < l.length := by omega
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
  exact List.pairwise_iff_getElem.mp h i j hi hj hij

/-- BladeLex.v `enum_offset_respects_lex`: an earlier enumeration position is a
lexicographically smaller tuple, so offset order embeds lexicographic order. -/
theorem enum_offset_respects_lex (r l u i j : ℕ) (d : List ℕ) (hij : i < j)
    (hj : j < (enum r l u).length) :
    lexlt ((enum r l u).getD i d) ((enum r l u).getD j d) :=
  SS_nth lexlt _ (enum_lex_sorted r l u) i j d hij hj

end Blade.Lex
