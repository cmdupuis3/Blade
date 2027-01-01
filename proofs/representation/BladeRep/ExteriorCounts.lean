module

public import BladeRep.Multiplicity
public import BladeRep.Bridge
public import Mathlib.GroupTheory.SpecificGroups.Alternating

@[expose] public section

/-! Signed counts for independently antisymmetric blocks. A coordinate
collision produces a logical zero, even for a kernel that maps zero to one. -/

namespace BladeRep
open Equiv

variable {n k : ℕ}

abbrev Distinct (n k : ℕ) := {f : Word n k // Function.Injective f}

def rearrange (p : EIdx n k × Perm (Fin k)) : Distinct n k :=
  ⟨(exteriorRepr p.1) ∘ p.2, (exteriorRepr p.1).injective.comp p.2.injective⟩

theorem ext_unorder (s : EIdx n k) :
    Set.powersetCard.ofFinEmb k (Fin n) (exteriorRepr s).toEmbedding = s :=
  Set.powersetCard.ofFinEmbEquiv.apply_symm_apply _

theorem rearrange_bijective : Function.Bijective (rearrange (n := n) (k := k)) := by
  constructor
  · rintro ⟨s, p⟩ ⟨t, q⟩ h
    have hst : s = t := by
      calc
        s = _ := (ext_unorder s).symm
        _ = Set.powersetCard.ofFinEmb k (Fin n) (exteriorRepr t).toEmbedding := by
          refine (ext_orbit_iff _ _).mpr ⟨p.symm.trans q, fun i => ?_⟩
          have he : exteriorRepr s (p (p.symm i)) = exteriorRepr t (q (p.symm i)) :=
            congrFun (congrArg Subtype.val h) _
          rw [p.apply_symm_apply] at he
          exact he.symm
        _ = t := ext_unorder t
    subst t
    exact Prod.ext rfl (Equiv.ext fun i =>
      (exteriorRepr s).injective (congrFun (congrArg Subtype.val h) i))
  · rintro ⟨f,hf⟩
    let e : Fin k ↪ Fin n := ⟨f,hf⟩
    let s := Set.powersetCard.ofFinEmb k (Fin n) e
    obtain ⟨p,hp⟩ := (ext_orbit_iff e (exteriorRepr s).toEmbedding).mp (ext_unorder s).symm
    exact ⟨(s,p), Subtype.ext (funext hp)⟩

noncomputable def splitDistinct (n k : ℕ) : Distinct n k ≃ EIdx n k × Perm (Fin k) :=
  (Equiv.ofBijective rearrange rearrange_bijective).symm

/-- At rank zero or one there is no odd permutation. -/
def extCounts (k : ℕ) : Multiplicity :=
  if k < 2 then ⟨1,0⟩ else ⟨k.factorial / 2, k.factorial / 2⟩

theorem sign_sum {A : Type} [AddCommMonoid A] (k : ℕ) (f : Bool → A) :
    ∑ e : Perm (Fin k), f (decide (Perm.sign e ≠ 1)) = (extCounts k).eval f := by
  match k with
  | 0 => simp [extCounts, Multiplicity.eval, Subsingleton.elim (default : Perm (Fin 0)) 1]
  | 1 => simp [extCounts, Multiplicity.eval, Subsingleton.elim (default : Perm (Fin 1)) 1]
  | k+2 =>
    let P := fun e : Perm (Fin (k+2)) => Perm.sign e = 1
    have hc : Fintype.card { e // P e } = (k+2).factorial / 2 := by
      have h := card_alternatingGroup (α := Fin (k+2))
      rw [Fintype.card_fin] at h
      refine Eq.trans (Fintype.card_congr ?_) h
      exact Equiv.subtypeEquiv (Equiv.refl _) (fun _ => Perm.mem_alternatingGroup.symm)
    have hd : Fintype.card {e // ¬P e} = (k+2).factorial / 2 := by
      rw [Fintype.card_subtype_compl, hc, Fintype.card_perm, Fintype.card_fin]
      have h := two_mul_card_alternatingGroup (α := Fin (k+2))
      rw [card_alternatingGroup, Fintype.card_perm, Fintype.card_fin] at h
      omega
    rw [← Fintype.sum_subtype_add_sum_subtype P]
    have he (e : {e // P e}) : decide (Perm.sign e.val ≠ 1) = false :=
      decide_eq_false (not_not.mpr e.property)
    have ho (e : {e // ¬P e}) : decide (Perm.sign e.val ≠ 1) = true :=
      decide_eq_true e.property
    simp only [he, ho, Finset.sum_const, Finset.card_univ, hc, hd, extCounts,
      show ¬k+2 < 2 by omega, ite_false, Multiplicity.eval]

noncomputable def extCensus (n k : ℕ) : Census (Word n k) (EIdx n k) where
  locate f := if h : Function.Injective f then
    let pair := splitDistinct n k ⟨f,h⟩
    some (pair.1, decide (Perm.sign pair.2 ≠ 1))
    else none
  count _ := extCounts k
  zeros := n^k - n.choose k * k.factorial

theorem ext_valid (n k : ℕ) : (extCensus n k).Valid := by
  intro M _ f z
  have hc : Fintype.card (Distinct n k) = n.choose k * k.factorial := by
    rw [Fintype.card_congr (splitDistinct n k), Fintype.card_prod, ext_card,
      Fintype.card_perm, Fintype.card_fin]
  rw [← Fintype.sum_subtype_add_sum_subtype Function.Injective, add_comm]
  apply congrArg₂ (· + ·)
  · have hz (d : {g : Word n k // ¬ Function.Injective g}) :
        (extCensus n k).read f z d.val = z := by
      simp [Census.read, extCensus, d.property]
    simp only [hz, Finset.sum_const, Finset.card_univ, Fintype.card_subtype_compl]
    rw [hc]
    simp [Word, extCensus]
  · let g := fun p : EIdx n k × Perm (Fin k) => f p.1 (decide (Perm.sign p.2 ≠ 1))
    refine Eq.trans (Fintype.sum_equiv (splitDistinct n k) _ g ?_) ?_
    · intro d
      simp [Census.read, extCensus, d.property, g]
    · rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => sign_sum k (f i)

end BladeRep
