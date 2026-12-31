/-
The orbit map and fibre equivalence adapt gln's cl, cl_perm and eqv in
SymmetricPowerTraces.lean. Blade supplies the sorted representatives and layout.
Source credit and changes in UPSTREAM.md. Apache-2.0 text in LICENSE-gln.
-/
module

public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Data.List.Lex
public import Mathlib.Order.Hom.PowersetCard
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! Canonical words and their zero-based storage addresses. No order instance is
exported on Sym or powersetCard. In particular the subset order is left intact. -/

namespace BladeRep

abbrev SIdx (n k : ℕ) := Sym (Fin n) k
abbrev EIdx (n k : ℕ) := ↥(Set.powersetCard (Fin n) k)
abbrev Word (n k : ℕ) := Fin k → Fin n

variable {n k : ℕ}

def orbit (f : Word n k) : SIdx n k :=
  ⟨Finset.univ.val.map f, by simp⟩

def repr (s : SIdx n k) : Word n k :=
  let l := s.val.sort (· ≤ ·)
  fun i => l.get (i.cast (by simp [l]))

theorem repr_list (s : SIdx n k) :
    List.ofFn (repr s) = s.val.sort (· ≤ ·) := by
  have h : (s.val.sort (· ≤ ·)).length = k := by simp
  exact (List.ofFn_congr h (s.val.sort (· ≤ ·)).get).symm.trans (List.ofFn_get _)

@[simp] theorem orbit_repr (s : SIdx n k) : orbit (repr s) = s := by
  apply Subtype.ext
  simp only [orbit, Fin.univ_val_map, repr_list, Multiset.sort_eq]

theorem repr_mono (s : SIdx n k) : Monotone (repr s) :=
  fun _ _ h => (s.val.pairwise_sort (· ≤ ·)).sortedLE.monotone_get h

theorem orbit_perm (f : Word n k) (e : Equiv.Perm (Fin k)) :
    orbit (f ∘ e) = orbit f := by
  apply Subtype.ext
  simp only [orbit, ← Multiset.map_map, Multiset.map_univ_val_equiv]

theorem orbit_eq_iff {f g : Word n k} :
    orbit f = orbit g ↔ ∃ e : Equiv.Perm (Fin k), ∀ i, g (e i) = f i := by
  constructor
  · intro h
    refine ⟨Equiv.ofFiberEquiv (f := f) (g := g)
      (fun a => Fintype.equivOfCardEq ?_), Equiv.ofFiberEquiv_map _⟩
    have hc := congrArg (Multiset.count a) (congrArg Subtype.val h)
    simp only [orbit, Multiset.count_map] at hc
    simp only [Fintype.card_subtype, eq_comm (b := a)]
    exact hc
  · rintro ⟨e, he⟩
    rw [show f = g ∘ e from funext fun i => (he i).symm, orbit_perm]

/-- Count the entries at or below the j-th threshold. This argument also
applies to the nonzero summands in the Leibniz formula for minors. -/
theorem matching_le {f g : Word n k} (hf : Monotone f) (hg : Monotone g)
    (e : Equiv.Perm (Fin k)) (h : ∀ i, f i ≤ g (e i)) : f ≤ g := by
  intro j
  apply (Tuple.lt_card_le_iff_apply_le_of_monotone hf).mp
  refine lt_of_lt_of_le ((Tuple.lt_card_le_iff_apply_le_of_monotone
    (j := j) hg).mpr (le_refl (g j))) ?_
  apply Finset.card_le_card_of_injOn e.symm _ e.symm.injective.injOn
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h _).trans ?_⟩
  rw [e.apply_symm_apply]
  exact (Finset.mem_filter.mp hi).2

def exteriorRepr (s : EIdx n k) : Fin k ↪o Fin n :=
  Set.powersetCard.ofFinEmbEquiv.symm s

theorem exterior_injective : Function.Injective (fun s : EIdx n k => (exteriorRepr s : Word n k)) :=
  fun _ _ h => Set.powersetCard.ofFinEmbEquiv.symm.injective (DFunLike.coe_injective h)

def key (f : Word n k) := List.ofFn fun i => (f i).val

theorem key_inj : Function.Injective (key (n := n) (k := k)) := by
  intro f g h
  exact funext fun i => Fin.ext (congrFun (List.ofFn_injective h) i)

theorem key_mono {f g : Word n k} (h : f ≤ g) : key f ≤ key g := by
  induction k with
  | zero => simp [key]
  | succ k ih =>
    rw [key, key, List.ofFn_succ, List.ofFn_succ]
    rcases lt_or_eq_of_le (h 0) with h0 | h0
    · exact le_of_lt (List.Lex.rel (show (f 0).val < (g 0).val from h0))
    · rw [h0]
      exact List.cons_le_cons _ (ih (f := fun i => f i.succ)
        (g := fun i => g i.succ) (fun i => h i.succ))

/-- A complete ranked basis, with an explicit inverse and the lexicographic order law. -/
structure Layout (I : Type) (n k : ℕ) [Fintype I] where
  word : I → Word n k
  rank : I ≃ Fin (Fintype.card I)
  le_iff : ∀ s t, rank s ≤ rank t ↔ key (word s) ≤ key (word t)

def layout {I : Type} [Fintype I] (w : I → Word n k) (hw : Function.Injective w) :
    Layout I n k :=
  letI := LinearOrder.lift' (key ∘ w) (key_inj.comp hw)
  let e := (Fintype.orderIsoFinOfCardEq I rfl).symm
  ⟨w, e.toEquiv, fun _ _ => e.le_iff_le⟩

def symmetric (n k : ℕ) : Layout (SIdx n k) n k :=
  layout repr (Function.LeftInverse.injective orbit_repr)

def exterior (n k : ℕ) : Layout (EIdx n k) n k :=
  layout (fun s => exteriorRepr s) exterior_injective

theorem sym_card (n k : ℕ) : Fintype.card (SIdx n k) = (n + k - 1).choose k := by
  rw [Sym.card_sym_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq]

theorem ext_card (n k : ℕ) : Fintype.card (EIdx n k) = n.choose k := by
  rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_fin]

end BladeRep
