module

public import BladeRep.Storage

@[expose] public section

/-! The natural-number enumerator is the feedback recursion from BladeDMWF.v
(gap 0) and the strict variant (gap 1). Relate the actual lists, not only
their cardinalities, to the Mathlib bases. -/

namespace BladeRep

def feedback (gap : ℕ) : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | k+1, lo, n => (List.range' lo (n-lo)).flatMap fun a =>
      (feedback gap k (a+gap) n).map (List.cons a)

private theorem heads (lo n : ℕ) :
    ((List.finRange n).filter fun a => lo ≤ a.val).map Fin.val = List.range' lo (n-lo) := by
  apply List.SortedLT.eq_of_mem_iff _ (List.pairwise_lt_range' 1).sortedLT
  · intro a
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, List.mem_range'_1]
    constructor
    · rintro ⟨i, hi, rfl⟩
      omega
    · exact fun h => ⟨⟨a, by omega⟩, h.1, rfl⟩
  · rw [List.sortedLT_iff_pairwise, List.pairwise_map]
    exact (List.pairwise_lt_finRange n).filter _

theorem feedback_eq (gap k lo n : ℕ) :
    feedback gap k lo n = (enumerate gap n k lo).map key := by
  induction k generalizing lo with
  | zero => simp [feedback, enumerate, key]
  | succ k ih =>
    rw [feedback, enumerate, ← heads, List.flatMap_map, List.map_flatMap]
    apply List.flatMap_congr
    intro a _
    simp only [ih, List.map_map, Function.comp_def, key_prepend]

theorem storage_sym (n k : ℕ) :
    feedback 0 k 0 n = List.ofFn fun i => key (repr ((symmetric n k).rank.symm i)) := by
  rw [feedback_eq, sym_enum]

theorem storage_ext (n k : ℕ) :
    feedback 1 k 0 n = List.ofFn fun i => key (exteriorRepr ((exterior n k).rank.symm i)) := by
  rw [feedback_eq, ext_enum]

variable {n k : ℕ}

/-- A packed index gives the offset of exactly this tuple in Blade storage. -/
theorem rank_offset {I : Type} [Fintype I] (L : Layout I n k) (gap : ℕ)
    (he : feedback gap k 0 n = List.ofFn fun i => key (L.word (L.rank.symm i))) (s : I) :
    (feedback gap k 0 n).idxOf (key (L.word s)) = (L.rank s).val := by
  have hn : (feedback gap k 0 n).Nodup := by
    rw [feedback_eq]
    exact (List.pairwise_map.mpr (enum_sorted ..)).sortedLT.nodup
  let i : Fin (feedback gap k 0 n).length := (L.rank s).cast (by simp [he])
  have hg : (feedback gap k 0 n).get i = key (L.word s) := by
    change (feedback gap k 0 n)[(L.rank s).val]'i.isLt = _
    simp [he]
  rw [← hg, List.get_idxOf hn]
  rfl

theorem sym_rank (s : SIdx n k) :
    (feedback 0 k 0 n).idxOf (key (repr s)) = ((symmetric n k).rank s).val :=
  rank_offset (symmetric n k) 0 (storage_sym n k) s

theorem ext_rank (s : EIdx n k) :
    (feedback 1 k 0 n).idxOf (key (exteriorRepr s)) = ((exterior n k).rank s).val :=
  rank_offset (exterior n k) 1 (storage_ext n k) s

/-- Repeated indices are excluded. On injections, forgetting order is precisely
quotienting by permutations of positions, before attaching the exterior sign. -/
theorem ext_orbit_iff (f g : Fin k ↪ Fin n) :
    Set.powersetCard.ofFinEmb k (Fin n) f = Set.powersetCard.ofFinEmb k (Fin n) g ↔
      ∃ e : Equiv.Perm (Fin k), ∀ i, g (e i) = f i := by
  rw [← orbit_eq_iff, Subtype.ext_iff, ← Finset.val_inj]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

end BladeRep
