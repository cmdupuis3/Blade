module

public import BladeRep.Basis

@[expose] public section

/-! Typed form of Blade's feedback enumeration (BladeDMWF.v and BladeLex.v).
The next lower bound is the emitted value plus the gap. -/

namespace BladeRep
variable {n k : ℕ}

def prepend (a : Fin n) (f : Word n k) : Word n (k+1) :=
  Fin.cons (α := fun _ => Fin n) a f

def enumerate (gap n : ℕ) : (k : ℕ) → ℕ → List (Word n k)
  | 0, _ => [Fin.elim0]
  | k+1, lo => ((List.finRange n).filter fun a => lo ≤ a.val).flatMap fun a =>
      (enumerate gap n k (a.val + gap)).map (prepend a)

theorem key_prepend (a : Fin n) (f : Word n k) :
    key (prepend a f) = a.val :: key f := by
  simp [key, List.ofFn_succ, prepend]

theorem enum_sorted (gap n k lo : ℕ) :
    (enumerate gap n k lo).Pairwise (fun a b => key a < key b) := by
  induction k generalizing lo with
  | zero => simp [enumerate]
  | succ k ih =>
    rw [enumerate, List.pairwise_flatMap]
    refine ⟨fun a _ => (ih _).map _ ?_,
      ((List.pairwise_lt_finRange n).filter _).imp ?_⟩
    · intro f g h
      rw [key_prepend, key_prepend]
      exact List.Lex.cons h
    · intro a b h f hf g hg
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg
      rw [key_prepend, key_prepend]
      exact List.Lex.rel h

theorem enum_spec (gap lo : ℕ) (f : Word n k) :
    f ∈ enumerate gap n k lo ↔
      (∀ i, lo ≤ (f i).val) ∧ (∀ i j, i < j → (f i).val + gap ≤ (f j).val) := by
  induction k generalizing lo with
  | zero =>
    simp [enumerate, Subsingleton.elim f (Fin.elim0 : Word n 0)]
  | succ k ih =>
    simp only [enumerate, List.mem_flatMap, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq, List.mem_map]
    constructor
    · rintro ⟨a, ha, g, hg, rfl⟩
      obtain ⟨hl, hs⟩ := (ih _ g).mp hg
      constructor
      · intro i
        cases i using Fin.cases with
        | zero => exact ha
        | succ i => simpa [prepend] using (ha.trans ((Nat.le_add_right _ gap).trans (hl i)))
      · intro i j hij
        cases j using Fin.cases with
        | zero => exact (Fin.not_lt_zero i hij).elim
        | succ j =>
          cases i using Fin.cases with
          | zero => simpa [prepend] using hl j
          | succ i => simpa [prepend] using hs i j (Fin.succ_lt_succ_iff.mp hij)
    · rintro ⟨hl, hs⟩
      refine ⟨f 0, hl 0, fun i => f i.succ, (ih _ _).mpr ⟨?_, ?_⟩, ?_⟩
      · exact fun i => hs 0 i.succ (Fin.succ_pos _)
      · exact fun i j h => hs _ _ (Fin.succ_lt_succ_iff.mpr h)
      · exact Fin.cons_self_tail f

theorem sym_mem (f : Word n k) : f ∈ enumerate 0 n k 0 ↔ Monotone f := by
  simp only [enum_spec, Nat.zero_le, implies_true, true_and, Nat.add_zero]
  exact monotone_iff_forall_lt.symm

theorem ext_mem (f : Word n k) : f ∈ enumerate 1 n k 0 ↔ StrictMono f := by
  simp only [enum_spec, Nat.zero_le, implies_true, true_and]
  exact ⟨fun h _ _ hij => h _ _ hij, fun h _ _ hij => h hij⟩

theorem repr_orbit {f : Word n k} (h : Monotone f) : repr (orbit f) = f := by
  apply List.ofFn_injective
  rw [repr_list]
  exact List.Perm.eq_of_sortedLE (Multiset.pairwise_sort _ _).sortedLE h.sortedLE_ofFn
    (Multiset.coe_eq_coe.mp (by rw [Multiset.sort_eq]; exact Fin.univ_val_map f))

theorem layout_enum {I : Type} [Fintype I] (L : Layout I n k) (gap : ℕ)
    (cover : ∀ f, f ∈ enumerate gap n k 0 ↔ ∃ s, L.word s = f) :
    (enumerate gap n k 0).map key = List.ofFn fun i => key (L.word (L.rank.symm i)) := by
  have hm : StrictMono (fun i => key (L.word (L.rank.symm i))) := by
    intro i j hij
    apply lt_of_not_ge
    intro h
    have := (L.le_iff _ _).mpr h
    simp only [Equiv.apply_symm_apply] at this
    exact (not_le_of_gt hij) this
  apply List.SortedLT.eq_of_mem_iff (List.pairwise_map.mpr (enum_sorted ..)).sortedLT
    hm.sortedLT_ofFn
  intro l
  rw [List.mem_map, List.mem_ofFn]
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨s, rfl⟩ := (cover f).mp hf
    exact ⟨L.rank s, by simp⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, (cover _).mpr ⟨L.rank.symm i, rfl⟩, rfl⟩

theorem sym_enum (n k : ℕ) : (enumerate 0 n k 0).map key =
    List.ofFn fun i => key (repr ((symmetric n k).rank.symm i)) := by
  apply layout_enum (symmetric n k) 0
  intro f
  rw [sym_mem]
  exact ⟨fun h => ⟨orbit f, repr_orbit h⟩, fun ⟨s, hs⟩ => hs ▸ repr_mono s⟩

theorem ext_enum (n k : ℕ) : (enumerate 1 n k 0).map key =
    List.ofFn fun i => key (exteriorRepr ((exterior n k).rank.symm i)) := by
  apply layout_enum (exterior n k) 1
  intro f
  rw [ext_mem]
  constructor
  · intro h
    let e : Fin k ↪o Fin n := ⟨⟨f, h.injective⟩, h.le_iff_le⟩
    exact ⟨Set.powersetCard.ofFinEmbEquiv e,
      congrArg DFunLike.coe (Set.powersetCard.ofFinEmbEquiv.symm_apply_apply e)⟩
  · rintro ⟨s, rfl⟩
    exact (exteriorRepr s).strictMono

def states (n k : ℕ) := (enumerate 0 n k 0).map orbit

theorem states_enum (n k : ℕ) :
    states n k = List.ofFn (symmetric n k).rank.symm := by
  apply List.map_injective_iff.mpr (key_inj.comp (Function.LeftInverse.injective orbit_repr))
  rw [states, List.map_map, List.map_ofFn]
  refine Eq.trans (List.map_congr_left ?_) (sym_enum n k)
  intro f hf
  simp only [Function.comp_apply, repr_orbit ((sym_mem f).mp hf)]

theorem states_sum {R : Type} [AddCommMonoid R] (v : SIdx n k → R) :
    ((states n k).map v).sum = ∑ s, v s := by
  rw [states_enum, List.map_ofFn, ← Equiv.sum_comp (symmetric n k).rank.symm v,
    Finset.sum_eq_multiset_sum, Fin.univ_val_map]
  rfl

end BladeRep
