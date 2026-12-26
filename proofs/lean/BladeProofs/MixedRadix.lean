module

public import Mathlib
public import BladeProofs.DMWF
public import BladeProofs.Binomial
public import BladeProofs.Shape

@[expose] public section

/-!
# BladeMixedRadix.v: the product-shape rank/unrank bijection

Mixed-radix composition of per-group ranks is a bijection between the canonical tuples of a
product of distinct identity groups and `[0, ∏ C(u_j - l_j + r_j - 1, r_j))`.

Encoding: Rocq's `pos x L` (the position of the first occurrence) is Mathlib's `List.idxOf`;
`nth i L []` is `L.getD i []`; `firstn`, `skipn` are `List.take`, `List.drop`;
`fold_right Nat.mul 1` is `List.prod`.
-/

namespace Blade.MixedRadix

open Blade.DMWF Blade.Binomial

/-- BladeMixedRadix.v `pos`: the position of the first occurrence of a tuple in an
enumeration. It is `List.idxOf`. -/
abbrev pos (x : List ℕ) (L : List (List ℕ)) : ℕ := L.idxOf x

/-- BladeMixedRadix.v `nth_pos`. -/
theorem nth_pos (L : List (List ℕ)) (x : List ℕ) (h : x ∈ L) : L.getD (pos x L) [] = x := by
  have hlt : L.idxOf x < L.length := List.idxOf_lt_length_of_mem h
  rw [List.getD_eq_getElem _ _ hlt]
  exact List.getElem_idxOf hlt

/-- BladeMixedRadix.v `pos_nth`. -/
theorem pos_nth (L : List (List ℕ)) (i : ℕ) (hnd : L.Nodup) (hi : i < L.length) :
    pos (L.getD i []) L = i := by
  rw [List.getD_eq_getElem _ _ hi]
  exact hnd.idxOf_getElem i hi

/-- BladeMixedRadix.v `enum_elem_length`. -/
theorem enum_elem_length (r l u : ℕ) (t : List ℕ) (h : t ∈ enum r l u) : t.length = r :=
  Blade.Shape.canonical_length r l u t (enum_sound r l u t h)

/-- BladeMixedRadix.v `enumShape_cons_inv`. -/
theorem enumShape_cons_inv (c : IxRec) (s : Blade.DMWF.Shape) (t : List ℕ)
    (h : t ∈ enumShape (c :: s)) :
    ∃ t1 t2, t = t1 ++ t2 ∧ t1 ∈ enumIx c ∧ t2 ∈ enumShape s := by
  simp only [enumShape, List.mem_flatMap, List.mem_map] at h
  obtain ⟨t1, h1, t2, h2, rfl⟩ := h
  exact ⟨t1, t2, rfl, h1, h2⟩

/-- BladeMixedRadix.v `enumShape_cons_intro`. -/
theorem enumShape_cons_intro (c : IxRec) (s : Blade.DMWF.Shape) (t1 t2 : List ℕ)
    (h1 : t1 ∈ enumIx c) (h2 : t2 ∈ enumShape s) : t1 ++ t2 ∈ enumShape (c :: s) := by
  simp only [enumShape, List.mem_flatMap, List.mem_map]
  exact ⟨t1, h1, t2, h2, rfl⟩

/-- BladeMixedRadix.v `groupCard`: the storage size of one group. -/
def groupCard (c : IxRec) : ℕ := mscard c.ix_r c.ix_l c.ix_u

/-- BladeMixedRadix.v `shapeCard`: the product of the per-group storage sizes. -/
def shapeCard (s : Blade.DMWF.Shape) : ℕ := (s.map groupCard).prod

/-- BladeMixedRadix.v `groupCard_length`. -/
theorem groupCard_length (c : IxRec) : groupCard c = (enumIx c).length :=
  (enum_length _ _ _).symm

/-- BladeMixedRadix.v `shapeCard_cons`. -/
theorem shapeCard_cons (c : IxRec) (s : Blade.DMWF.Shape) :
    shapeCard (c :: s) = groupCard c * shapeCard s := by
  simp [shapeCard]

/-- BladeMixedRadix.v `shapeCard_is_length`. -/
theorem shapeCard_is_length (s : Blade.DMWF.Shape) : shapeCard s = (enumShape s).length := by
  have h : groupCard = fun c => (enumIx c).length := funext groupCard_length
  rw [enumShape_length, shapeCard, h]

/-- BladeMixedRadix.v `shapeCard_binom`: the joint packed layout across distinct identity
groups has exactly `∏ C(u_j - l_j + r_j - 1, r_j)` cells. -/
theorem shapeCard_binom (s : Blade.DMWF.Shape) :
    shapeCard s = (s.map fun c => C (c.ix_u - c.ix_l + c.ix_r - 1) c.ix_r).prod := by
  have h : groupCard = fun c => C (c.ix_u - c.ix_l + c.ix_r - 1) c.ix_r :=
    funext fun c => mscard_binom _ _ _
  rw [shapeCard, h]

/-- BladeMixedRadix.v `srank`: per-group rank of each group's slice, composed row-major with
radix the cardinality of the remaining shape. -/
def srank : Blade.DMWF.Shape → List ℕ → ℕ
  | [], _ => 0
  | c :: s, t => pos (t.take c.ix_r) (enumIx c) * shapeCard s + srank s (t.drop c.ix_r)

/-- BladeMixedRadix.v `sunrank`: the div/mod decomposition, group by group. -/
def sunrank : Blade.DMWF.Shape → ℕ → List ℕ
  | [], _ => []
  | c :: s, i => (enumIx c).getD (i / shapeCard s) [] ++ sunrank s (i % shapeCard s)

/-- BladeMixedRadix.v `srank_cons`. -/
theorem srank_cons (c : IxRec) (s : Blade.DMWF.Shape) (t1 t2 : List ℕ) (h1 : t1 ∈ enumIx c) :
    srank (c :: s) (t1 ++ t2) = pos t1 (enumIx c) * shapeCard s + srank s t2 := by
  have hl : t1.length = c.ix_r := enum_elem_length _ _ _ _ h1
  simp only [srank, ← hl, List.take_left, List.drop_left]

/-- BladeMixedRadix.v `sunrank_cons`. -/
theorem sunrank_cons (c : IxRec) (s : Blade.DMWF.Shape) (i : ℕ) :
    sunrank (c :: s) i =
      (enumIx c).getD (i / shapeCard s) [] ++ sunrank s (i % shapeCard s) := rfl

/-- BladeMixedRadix.v `srank_in_range`: rank lands in `[0, shapeCard s)`. -/
theorem srank_in_range : ∀ (s : Blade.DMWF.Shape) (t : List ℕ),
    t ∈ enumShape s → srank s t < shapeCard s := by
  intro s
  induction s with
  | nil => intro t _; simp [srank, shapeCard]
  | cons c s ih =>
    intro t hin
    obtain ⟨t1, t2, rfl, h1, h2⟩ := enumShape_cons_inv c s t hin
    rw [srank_cons c s t1 t2 h1, shapeCard_cons]
    have p1 : pos t1 (enumIx c) < groupCard c := by
      rw [groupCard_length]
      exact List.idxOf_lt_length_of_mem h1
    have p2 : srank s t2 < shapeCard s := ih t2 h2
    have hm : (pos t1 (enumIx c) + 1) * shapeCard s ≤ groupCard c * shapeCard s :=
      Nat.mul_le_mul_right _ p1
    rw [Nat.add_mul, Nat.one_mul] at hm
    omega

/-- BladeMixedRadix.v `sunrank_srank`: unrank inverts rank on every canonical tuple. -/
theorem sunrank_srank : ∀ (s : Blade.DMWF.Shape) (t : List ℕ),
    t ∈ enumShape s → sunrank s (srank s t) = t := by
  intro s
  induction s with
  | nil =>
    intro t hin
    simp [enumShape] at hin
    subst hin
    rfl
  | cons c s ih =>
    intro t hin
    obtain ⟨t1, t2, rfl, h1, h2⟩ := enumShape_cons_inv c s t hin
    have hlt : srank s t2 < shapeCard s := srank_in_range s t2 h2
    have hpos : 0 < shapeCard s := by omega
    rw [srank_cons c s t1 t2 h1, sunrank_cons]
    have hdiv : (pos t1 (enumIx c) * shapeCard s + srank s t2) / shapeCard s =
        pos t1 (enumIx c) := by
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero]
    have hmod : (pos t1 (enumIx c) * shapeCard s + srank s t2) % shapeCard s = srank s t2 := by
      rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hlt]
    rw [hdiv, hmod, nth_pos _ _ h1, ih t2 h2]

/-- BladeMixedRadix.v `sunrank_in`: unrank lands in the canonical set. -/
theorem sunrank_in : ∀ (s : Blade.DMWF.Shape) (i : ℕ),
    i < shapeCard s → sunrank s i ∈ enumShape s := by
  intro s
  induction s with
  | nil => intro i _; simp [sunrank, enumShape]
  | cons c s ih =>
    intro i hi
    rw [shapeCard_cons] at hi
    have hnz : 0 < shapeCard s := by
      rcases Nat.eq_zero_or_pos (shapeCard s) with e | e
      · rw [e, Nat.mul_zero] at hi
        omega
      · exact e
    have hmod : i % shapeCard s < shapeCard s := Nat.mod_lt _ hnz
    have hdiv : i / shapeCard s < groupCard c :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
    rw [sunrank_cons]
    refine enumShape_cons_intro c s _ _ ?_ (ih _ hmod)
    rw [groupCard_length] at hdiv
    rw [List.getD_eq_getElem _ _ hdiv]
    exact List.getElem_mem hdiv

/-- BladeMixedRadix.v `srank_sunrank`: rank inverts unrank on every offset. -/
theorem srank_sunrank : ∀ (s : Blade.DMWF.Shape) (i : ℕ),
    i < shapeCard s → srank s (sunrank s i) = i := by
  intro s
  induction s with
  | nil =>
    intro i hi
    simp [shapeCard] at hi
    subst hi
    rfl
  | cons c s ih =>
    intro i hi
    rw [shapeCard_cons] at hi
    have hnz : 0 < shapeCard s := by
      rcases Nat.eq_zero_or_pos (shapeCard s) with e | e
      · rw [e, Nat.mul_zero] at hi
        omega
      · exact e
    have hmod : i % shapeCard s < shapeCard s := Nat.mod_lt _ hnz
    have hdiv : i / shapeCard s < groupCard c :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
    rw [groupCard_length] at hdiv
    have hin1 : (enumIx c).getD (i / shapeCard s) [] ∈ enumIx c := by
      rw [List.getD_eq_getElem _ _ hdiv]
      exact List.getElem_mem hdiv
    rw [sunrank_cons, srank_cons c s _ _ hin1, pos_nth (enumIx c) _ (enum_NoDup _ _ _) hdiv,
      ih _ hmod]
    exact Nat.div_add_mod' i (shapeCard s)

/-- BladeMixedRadix.v `srank_injective`: the layout is collision-free. -/
theorem srank_injective (s : Blade.DMWF.Shape) (t t' : List ℕ) (h : t ∈ enumShape s)
    (h' : t' ∈ enumShape s) (e : srank s t = srank s t') : t = t' := by
  rw [← sunrank_srank s t h, ← sunrank_srank s t' h', e]

/-- BladeMixedRadix.v `mixed_radix_bijection`: the packaged two-sided statement. -/
theorem mixed_radix_bijection (s : Blade.DMWF.Shape) :
    (∀ t, t ∈ enumShape s → srank s t < shapeCard s ∧ sunrank s (srank s t) = t) ∧
      (∀ i, i < shapeCard s → sunrank s i ∈ enumShape s ∧ srank s (sunrank s i) = i) :=
  ⟨fun t h => ⟨srank_in_range s t h, sunrank_srank s t h⟩,
    fun i h => ⟨sunrank_in s i h, srank_sunrank s i h⟩⟩

end Blade.MixedRadix
