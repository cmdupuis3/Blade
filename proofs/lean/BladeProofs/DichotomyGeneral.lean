module

public import Mathlib.Data.List.Permutation
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.FiniteType
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import BladeProofs.Dichotomy
public import BladeProofs.DichotomyTies

@[expose] public section

/-!
# BladeDichotomyGeneral.v: the storage dichotomy at every rank `r`

At a free cell the minimal width of a scalar-access per-dimension-canonical scheme is `r!`: the
indicator tensors of the `r!` diagonal orbits through the cell evaluate to the identity matrix on
`r!` fiber points, so a scheme of width `m` factors the identity through `m` scalars.

Encoding: the ring given in Rocq by a `ring_theory` record is a Mathlib `CommRing K`; `ksumf f n`
is `∑ k ∈ Finset.range n, f k`; `fact r` is `r.factorial`; `fold_right Nat.add 0` is `List.sum`;
`combine` is `List.zip`; `Forall` is a bounded quantifier; a Boolean test `Nat.eqb`, `Nat.ltb` in an
`if` is the decidable proposition. The Rocq section assumes an integral domain with decidable
equality; the proofs here need `1 ≠ 0` only, because Mathlib proves that a commutative ring has no
injective linear map to a free module of smaller rank.
-/

namespace Blade.DichotomyGeneral

open Blade.Dichotomy Blade.DichotomyTies

/-! ## Part 1. Image-list permutations at general `r` -/

/-- BladeDichotomyGeneral.v `is_perm`: an image list of a permutation of `[0, r)`. -/
def is_perm (r : ℕ) (p : List ℕ) : Prop := p.Perm (List.range' 0 r)

/-- BladeDichotomyGeneral.v `is_perm_length`. -/
theorem is_perm_length (r : ℕ) (p : List ℕ) (h : is_perm r p) : p.length = r := by
  simpa using h.length_eq

/-- BladeDichotomyGeneral.v `is_perm_in`. -/
theorem is_perm_in (r : ℕ) (p : List ℕ) (k : ℕ) (h : is_perm r p) : k ∈ p ↔ k < r := by
  rw [h.mem_iff, List.mem_range'_1]
  omega

/-- BladeDichotomyGeneral.v `is_perm_nth`. -/
theorem is_perm_nth (r : ℕ) (p : List ℕ) (i : ℕ) (h : is_perm r p) (hi : i < r) :
    p.getD i 0 < r := by
  have hl : i < p.length := by rwa [is_perm_length r p h]
  rw [List.getD_eq_getElem _ _ hl]
  exact (is_perm_in r p _ h).mp (List.getElem_mem hl)

/-- BladeDichotomyGeneral.v `is_perm_NoDup`. -/
theorem is_perm_NoDup (r : ℕ) (p : List ℕ) (h : is_perm r p) : p.Nodup :=
  h.nodup_iff.mpr List.nodup_range'

/-- BladeDichotomyGeneral.v `is_perm_id`. -/
theorem is_perm_id (r : ℕ) : is_perm r (List.range' 0 r) := List.Perm.refl _

/-- BladeDichotomyGeneral.v `pact_length`. -/
theorem pact_length (p l : List ℕ) : (pact p l).length = p.length := List.length_map _

/-- BladeDichotomyGeneral.v `pact_nth`. -/
theorem pact_nth (p l : List ℕ) (i : ℕ) (hi : i < p.length) :
    (pact p l).getD i 0 = l.getD (p.getD i 0) 0 := by
  rw [List.getD_eq_getElem _ _ (by rwa [pact_length]), List.getD_eq_getElem p _ hi]
  simp [pact]

/-- Two lists of the same length with the same entries are equal. -/
theorem ext_getD (l l' : List ℕ) (hl : l.length = l'.length)
    (h : ∀ i, i < l.length → l.getD i 0 = l'.getD i 0) : l = l' := by
  refine List.ext_getElem hl fun i h1 h2 => ?_
  have := h i h1
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

/-- `nth` of `seq 0 r`. -/
theorem range'_getD (r i : ℕ) (hi : i < r) : (List.range' 0 r).getD i 0 = i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

/-- BladeDichotomyGeneral.v `pact_id`. -/
theorem pact_id (r : ℕ) (l : List ℕ) (hl : l.length = r) : pact (List.range' 0 r) l = l := by
  refine ext_getD _ _ (by simp [pact_length, hl]) fun i hi => ?_
  have hi' : i < r := by simpa [pact_length] using hi
  rw [pact_nth _ _ i (by simpa using hi'), range'_getD r i hi']

/-- BladeDichotomyGeneral.v `pact_seq`: a permutation applied to the identity tuple is its own
image list. -/
theorem pact_seq (r : ℕ) (p : List ℕ) (hp : is_perm r p) : pact p (List.range' 0 r) = p := by
  have hl := is_perm_length r p hp
  refine ext_getD _ _ (pact_length _ _) fun i hi => ?_
  rw [pact_length] at hi
  rw [pact_nth _ _ i hi, range'_getD r _ (is_perm_nth r p i hp (by omega))]

/-- BladeDichotomyGeneral.v `pact_assoc`: composition. -/
theorem pact_assoc (p q l : List ℕ) (hb : ∀ k, k ∈ p → k < q.length) :
    pact p (pact q l) = pact (pact p q) l := by
  have h : pact (pact p q) l = p.map fun k => l.getD (q.getD k 0) 0 := List.map_map
  rw [h]
  exact List.map_congr_left fun k hk => pact_nth q l k (hb k hk)

/-- BladeDichotomyGeneral.v `is_perm_pact`. -/
theorem is_perm_pact (r : ℕ) (p q : List ℕ) (hp : is_perm r p) (hq : is_perm r q) :
    is_perm r (pact p q) := by
  have h : (pact p q).Perm (pact (List.range' 0 r) q) := List.Perm.map _ hp
  rw [pact_id r q (is_perm_length r q hq)] at h
  exact h.trans hq

/-- BladeDichotomyGeneral.v `pos`: the position of `k` in `l`, the length if absent. -/
def pos (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: l => if x = k then 0 else pos k l + 1

/-- Bridge: `pos` is `List.idxOf`. -/
theorem pos_eq_idxOf (k : ℕ) (l : List ℕ) : pos k l = l.idxOf k := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [pos]
    split_ifs with h
    · rw [List.idxOf_cons_eq l h]
    · rw [List.idxOf_cons_ne l h, ih]

/-- BladeDichotomyGeneral.v `pos_lt`. -/
theorem pos_lt (k : ℕ) (l : List ℕ) (h : k ∈ l) : pos k l < l.length := by
  rw [pos_eq_idxOf]
  exact List.idxOf_lt_length_of_mem h

/-- BladeDichotomyGeneral.v `pos_nth`. -/
theorem pos_nth (k : ℕ) (l : List ℕ) (h : k ∈ l) : l.getD (pos k l) 0 = k := by
  rw [List.getD_eq_getElem _ _ (pos_lt k l h)]
  simp only [pos_eq_idxOf, List.getElem_idxOf]

/-- BladeDichotomyGeneral.v `nth_pos`. -/
theorem nth_pos (l : List ℕ) (i : ℕ) (hnd : l.Nodup) (hi : i < l.length) :
    pos (l.getD i 0) l = i := by
  have hm : l.getD i 0 ∈ l := by
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  have h := (List.getD_eq_getElem _ 0 (pos_lt _ l hm)).symm.trans
    ((pos_nth _ l hm).trans (List.getD_eq_getElem _ 0 hi))
  exact (hnd.getElem_inj_iff).mp h

/-- BladeDichotomyGeneral.v `inv_perm`: the inverse image list. -/
def inv_perm (r : ℕ) (p : List ℕ) : List ℕ := (List.range' 0 r).map fun k => pos k p

/-- BladeDichotomyGeneral.v `inv_perm_length`. -/
theorem inv_perm_length (r : ℕ) (p : List ℕ) : (inv_perm r p).length = r := by simp [inv_perm]

/-- BladeDichotomyGeneral.v `inv_perm_nth`. -/
theorem inv_perm_nth (r : ℕ) (p : List ℕ) (k : ℕ) (hk : k < r) :
    (inv_perm r p).getD k 0 = pos k p := by
  rw [List.getD_eq_getElem _ _ (by rwa [inv_perm_length])]
  simp [inv_perm]

/-- BladeDichotomyGeneral.v `pact_inv_l`. -/
theorem pact_inv_l (r : ℕ) (p : List ℕ) (hp : is_perm r p) :
    pact (inv_perm r p) p = List.range' 0 r := by
  refine ext_getD _ _ (by simp [pact_length, inv_perm_length]) fun i hi => ?_
  have hi' : i < r := by simpa [pact_length, inv_perm_length] using hi
  rw [pact_nth _ _ i (by rwa [inv_perm_length]), inv_perm_nth r p i hi',
    pos_nth i p ((is_perm_in r p i hp).mpr hi'), range'_getD r i hi']

/-- BladeDichotomyGeneral.v `pact_inv_r`. -/
theorem pact_inv_r (r : ℕ) (p : List ℕ) (hp : is_perm r p) :
    pact p (inv_perm r p) = List.range' 0 r := by
  have hl := is_perm_length r p hp
  refine ext_getD _ _ (by simp [pact_length, hl]) fun i hi => ?_
  rw [pact_length] at hi
  rw [pact_nth _ _ i hi, inv_perm_nth r p _ (is_perm_nth r p i hp (by omega)),
    nth_pos p i (is_perm_NoDup r p hp) hi, range'_getD r i (by omega)]

/-- BladeDichotomyGeneral.v `is_perm_inv`. -/
theorem is_perm_inv (r : ℕ) (p : List ℕ) (hp : is_perm r p) : is_perm r (inv_perm r p) := by
  have hl := is_perm_length r p hp
  have hnd : (inv_perm r p).Nodup := by
    refine List.Nodup.map_on (fun x hx y hy e => ?_) List.nodup_range'
    have hx' := (is_perm_in r p x hp).mpr ((is_perm_in r _ x (is_perm_id r)).mp hx)
    have hy' := (is_perm_in r p y hp).mpr ((is_perm_in r _ y (is_perm_id r)).mp hy)
    rw [← pos_nth x p hx', e, pos_nth y p hy']
  refine (hnd.subperm fun x hx => ?_).perm_of_length_le (by simp [inv_perm_length])
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
  have hk' := (is_perm_in r p k hp).mpr ((is_perm_in r _ k (is_perm_id r)).mp hk)
  have := pos_lt k p hk'
  exact (is_perm_in r _ _ (is_perm_id r)).mpr (by omega)

/-- BladeDichotomyGeneral.v `inv_perm_bound`. -/
theorem inv_perm_bound (r : ℕ) (p q : List ℕ) (hp : is_perm r p) (hq : q.length = r) (k : ℕ)
    (hk : k ∈ inv_perm r p) : k < q.length := by
  rw [hq]
  exact (is_perm_in r _ k (is_perm_inv r p hp)).mp hk

/-- Acting by `p` and then by its inverse does nothing. -/
theorem pact_inv_pact (r : ℕ) (p j : List ℕ) (hp : is_perm r p) (hj : j.length = r) :
    pact (inv_perm r p) (pact p j) = j := by
  rw [pact_assoc _ _ _ (inv_perm_bound r p p hp (is_perm_length r p hp)), pact_inv_l r p hp,
    pact_id r j hj]

/-- BladeDichotomyGeneral.v `pact_inj`. -/
theorem pact_inj (r : ℕ) (p j j' : List ℕ) (hp : is_perm r p) (hj : j.length = r)
    (hj' : j'.length = r) (e : pact p j = pact p j') : j = j' := by
  rw [← pact_inv_pact r p j hp hj, e, pact_inv_pact r p j' hp hj']

/-- BladeDichotomyGeneral.v `inbox`: the box `[0, n)^r`. -/
def inbox (n : ℕ) (l : List ℕ) : Prop := ∀ x, x ∈ l → x < n

/-- BladeDichotomyGeneral.v `inbox_seq`. -/
theorem inbox_seq (r n : ℕ) (h : r ≤ n) : inbox n (List.range' 0 r) := by
  intro x hx
  have := List.mem_range'_1.mp hx
  omega

/-- BladeDichotomyGeneral.v `inbox_pact`. -/
theorem inbox_pact (n r : ℕ) (p i : List ℕ) (hp : is_perm r p) (hi : i.length = r)
    (h : inbox n i) : inbox n (pact p i) := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
  have hk' : k < i.length := hi ▸ (is_perm_in r p k hp).mp hk
  rw [List.getD_eq_getElem _ _ hk']
  exact h _ (List.getElem_mem hk')

/-- BladeDichotomyGeneral.v `insert_everywhere`. -/
def insert_everywhere (x : ℕ) : List ℕ → List (List ℕ)
  | [] => [[x]]
  | y :: l => (x :: y :: l) :: (insert_everywhere x l).map (List.cons y)

/-- BladeDichotomyGeneral.v `all_perms`: all permutations of a list, by insertion. -/
def all_perms : List ℕ → List (List ℕ)
  | [] => [[]]
  | x :: l => (all_perms l).flatMap (insert_everywhere x)

/-- BladeDichotomyGeneral.v `perms`. -/
def perms (r : ℕ) : List (List ℕ) := all_perms (List.range' 0 r)

/-- Bridge: `insert_everywhere` is Mathlib's `List.permutations'Aux`. -/
theorem insert_everywhere_eq (x : ℕ) (l : List ℕ) :
    insert_everywhere x l = List.permutations'Aux x l := by
  induction l with
  | nil => rfl
  | cons y l ih => rw [insert_everywhere, List.permutations'Aux, ih]

/-- Bridge: `all_perms` is Mathlib's `List.permutations'`. -/
theorem all_perms_eq (l : List ℕ) : all_perms l = l.permutations' := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [all_perms, List.permutations', ih, show insert_everywhere x = List.permutations'Aux x from
      funext (insert_everywhere_eq x)]

/-- BladeDichotomyGeneral.v `insert_everywhere_length`. -/
theorem insert_everywhere_length (x : ℕ) (l : List ℕ) :
    (insert_everywhere x l).length = l.length + 1 := by
  rw [insert_everywhere_eq, List.length_permutations'Aux]

/-- BladeDichotomyGeneral.v `insert_everywhere_perm`. -/
theorem insert_everywhere_perm (x : ℕ) (l q : List ℕ) (hq : q ∈ insert_everywhere x l) :
    q.Perm (x :: l) := by
  rw [insert_everywhere_eq] at hq
  refine List.mem_permutations'.mp ?_
  rw [List.permutations', List.mem_flatMap]
  exact ⟨l, List.mem_permutations'.mpr (List.Perm.refl l), hq⟩

/-- BladeDichotomyGeneral.v `all_perms_perm`. -/
theorem all_perms_perm (l p : List ℕ) (hp : p ∈ all_perms l) : p.Perm l :=
  List.mem_permutations'.mp (all_perms_eq l ▸ hp)

/-- BladeDichotomyGeneral.v `length_flat_map_uniform`. -/
theorem length_flat_map_uniform {A B : Type} (f : A → List B) (l : List A) (c : ℕ)
    (h : ∀ x, x ∈ l → (f x).length = c) : (l.flatMap f).length = c * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, List.length_append, h x (by simp), ih fun y hy => h y (by simp [hy]),
      List.length_cons]
    ring

/-- BladeDichotomyGeneral.v `all_perms_length`. -/
theorem all_perms_length (l : List ℕ) : (all_perms l).length = l.length.factorial := by
  rw [all_perms_eq, ← (List.permutations_perm_permutations' l).length_eq, List.length_permutations]

/-- BladeDichotomyGeneral.v `in_insert_everywhere_app`. -/
theorem in_insert_everywhere_app (x : ℕ) (p1 p2 : List ℕ) :
    p1 ++ x :: p2 ∈ insert_everywhere x (p1 ++ p2) := by
  induction p1 with
  | nil => cases p2 <;> simp [insert_everywhere]
  | cons y p1 ih =>
    rw [List.cons_append, List.cons_append, insert_everywhere]
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem ih)

/-- BladeDichotomyGeneral.v `all_perms_complete`. -/
theorem all_perms_complete (l p : List ℕ) (hp : p.Perm l) : p ∈ all_perms l := by
  rw [all_perms_eq]
  exact List.mem_permutations'.mpr hp

/-- BladeDichotomyGeneral.v `NoDup_app_disjoint`. -/
theorem NoDup_app_disjoint {A : Type} (l1 l2 : List A) (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hd : ∀ y, y ∈ l1 → y ∈ l2 → False) : (l1 ++ l2).Nodup :=
  h1.append h2 fun _ hy hy' => hd _ hy hy'

/-- BladeDichotomyGeneral.v `NoDup_map_cons`. -/
theorem NoDup_map_cons (y : ℕ) (l : List (List ℕ)) (h : l.Nodup) : (l.map (List.cons y)).Nodup :=
  h.map List.cons_injective

/-- BladeDichotomyGeneral.v `insert_everywhere_NoDup`. -/
theorem insert_everywhere_NoDup (x : ℕ) (l : List ℕ) (h : x ∉ l) :
    (insert_everywhere x l).Nodup := by
  rw [insert_everywhere_eq]
  exact List.nodup_permutations'Aux_of_notMem l x h

/-- BladeDichotomyGeneral.v `remove_first`. -/
def remove_first (x : ℕ) : List ℕ → List ℕ
  | [] => []
  | y :: l => if y = x then l else y :: remove_first x l

/-- BladeDichotomyGeneral.v `remove_first_insert`. -/
theorem remove_first_insert (x : ℕ) (l q : List ℕ) (hn : x ∉ l) (hq : q ∈ insert_everywhere x l) :
    remove_first x q = l := by
  induction l generalizing q with
  | nil =>
    rw [insert_everywhere, List.mem_singleton] at hq
    subst hq
    simp [remove_first]
  | cons y l ih =>
    rw [insert_everywhere, List.mem_cons, List.mem_map] at hq
    rw [List.mem_cons, not_or] at hn
    rcases hq with rfl | ⟨q', hq', rfl⟩
    · simp [remove_first]
    · rw [remove_first, ih q' hn.2 hq']
      exact ite_eq_right (Ne.symm hn.1)

/-- BladeDichotomyGeneral.v `NoDup_flat_map_disjoint`. -/
theorem NoDup_flat_map_disjoint {A B : Type} (f : A → List B) (l : List A) (hnd : l.Nodup)
    (hf : ∀ a, a ∈ l → (f a).Nodup)
    (hdis : ∀ a b y, a ∈ l → b ∈ l → y ∈ f a → y ∈ f b → a = b) : (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    obtain ⟨hna, hnd⟩ := List.nodup_cons.mp hnd
    rw [List.flatMap_cons]
    refine NoDup_app_disjoint _ _ (hf a (by simp)) (ih hnd (fun b hb => hf b (by simp [hb]))
      fun b c y hb hc => hdis b c y (by simp [hb]) (by simp [hc])) fun y hy hy' => ?_
    obtain ⟨b, hb, hyb⟩ := List.mem_flatMap.mp hy'
    exact hna (hdis a b y (by simp) (by simp [hb]) hy hyb ▸ hb)

/-- BladeDichotomyGeneral.v `all_perms_NoDup`. -/
theorem all_perms_NoDup (l : List ℕ) (h : l.Nodup) : (all_perms l).Nodup := by
  induction l with
  | nil => exact List.nodup_singleton _
  | cons x l ih =>
    obtain ⟨hnx, hnd⟩ := List.nodup_cons.mp h
    have hn : ∀ p, p ∈ all_perms l → x ∉ p := fun p hp hx =>
      hnx ((all_perms_perm l p hp).mem_iff.mp hx)
    refine NoDup_flat_map_disjoint _ _ (ih hnd)
      (fun p hp => insert_everywhere_NoDup x p (hn p hp)) fun p p' q hp hp' hq hq' => ?_
    rw [← remove_first_insert x p q (hn p hp) hq, remove_first_insert x p' q (hn p' hp') hq']

/-- BladeDichotomyGeneral.v `perms_length`. -/
theorem perms_length (r : ℕ) : (perms r).length = r.factorial := by
  rw [perms, all_perms_length, List.length_range']

/-- BladeDichotomyGeneral.v `perms_NoDup`. -/
theorem perms_NoDup (r : ℕ) : (perms r).Nodup := all_perms_NoDup _ List.nodup_range'

/-- BladeDichotomyGeneral.v `perms_spec`: exactly the list of all permutations. -/
theorem perms_spec (r : ℕ) (p : List ℕ) : p ∈ perms r ↔ is_perm r p :=
  ⟨all_perms_perm _ p, all_perms_complete _ p⟩

/-- BladeDichotomyGeneral.v `perms_nth_perm`. -/
theorem perms_nth_perm (r i : ℕ) (hi : i < r.factorial) : is_perm r ((perms r).getD i []) := by
  have hl : i < (perms r).length := by rwa [perms_length]
  rw [← perms_spec, List.getD_eq_getElem _ _ hl]
  exact List.getElem_mem hl

/-- BladeDichotomyGeneral.v `perms_nth_inj`. -/
theorem perms_nth_inj (r i j : ℕ) (hi : i < r.factorial) (hj : j < r.factorial)
    (e : (perms r).getD i [] = (perms r).getD j []) : i = j := by
  rw [List.getD_eq_getElem _ _ (by rwa [perms_length]),
    List.getD_eq_getElem _ _ (by rwa [perms_length])] at e
  exact (perms_NoDup r).getElem_inj_iff.mp e

/-- BladeDichotomyGeneral.v `perms3_is_perm`. -/
theorem perms3_is_perm (p : List ℕ) (hp : p ∈ perms3) : is_perm 3 p := by
  rw [← perms_spec]
  revert p
  decide

/-- BladeDichotomyGeneral.v `perm3_in_perms3`. -/
theorem perm3_in_perms3 (p : List ℕ) (hp : is_perm 3 p) : p ∈ perms3 := by
  rw [← perms_spec] at hp
  revert p
  decide

/-- BladeDichotomyGeneral.v `perms_4_card`. -/
theorem perms_4_card : (perms 4).length = 24 := by decide +kernel

/-- BladeDichotomyGeneral.v `perms_5_card`. -/
theorem perms_5_card : (perms 5).length = 120 := by decide +kernel

/-! ## The model -/

/-- BladeDichotomyGeneral.v `diag_sym_box`: slot-pair symmetry on the box. -/
def diag_sym_box {V : Type} (r L M : ℕ) (T : List ℕ → List ℕ → V) : Prop :=
  ∀ p i j, is_perm r p → i.length = r → j.length = r → inbox L i → inbox M j →
    T (pact p i) (pact p j) = T i j

/-- BladeDichotomyGeneral.v `indic`: the indicator tensor of the diagonal orbit of
`((0..r-1), h)`. -/
def indic (r : ℕ) (h i j : List ℕ) : ℤ := if inb i (perms r) && nleqb j (pact i h) then 1 else 0

/-- BladeDichotomyGeneral.v `nleqb_iff`. -/
theorem nleqb_iff (a b : List ℕ) : nleqb a b = true ↔ a = b :=
  ⟨nleqb_eq a b, fun e => e ▸ nleqb_refl a⟩

/-- BladeDichotomyGeneral.v `inb_iff`. -/
theorem inb_iff (x : List ℕ) (l : List (List ℕ)) : inb x l = true ↔ x ∈ l :=
  ⟨inb_In x l, fun h => List.any_eq_true.mpr ⟨x, h, nleqb_refl x⟩⟩

/-- BladeDichotomyGeneral.v `inb_perms_pact`. -/
theorem inb_perms_pact (r : ℕ) (p i : List ℕ) (hp : is_perm r p) (hi : i.length = r) :
    inb (pact p i) (perms r) = inb i (perms r) := by
  rw [Bool.eq_iff_iff, inb_iff, inb_iff, perms_spec, perms_spec]
  refine ⟨fun h => ?_, is_perm_pact r p i hp⟩
  rw [← pact_inv_pact r p i hp hi]
  exact is_perm_pact r _ _ (is_perm_inv r p hp) h

/-- BladeDichotomyGeneral.v `nleqb_pact`. -/
theorem nleqb_pact (r : ℕ) (p i j h : List ℕ) (hp : is_perm r p) (hi : i.length = r)
    (hj : j.length = r) : nleqb (pact p j) (pact (pact p i) h) = nleqb j (pact i h) := by
  rw [← pact_assoc p i h fun k hk => hi ▸ (is_perm_in r p k hp).mp hk, Bool.eq_iff_iff, nleqb_iff,
    nleqb_iff]
  exact ⟨pact_inj r p j _ hp hj (by rw [pact_length, hi]), fun e => by rw [e]⟩

/-- BladeDichotomyGeneral.v `indic_sym`. -/
theorem indic_sym (r L M : ℕ) (h : List ℕ) : diag_sym_box r L M (indic r h) := by
  intro p i j hp hi hj _ _
  rw [indic, indic, inb_perms_pact r p i hp hi, nleqb_pact r p i j h hp hi hj]

/-- BladeDichotomyGeneral.v `indic_fiber`: at the fiber point `((0..r-1), g)` the indicator of
orbit `h` is a Kronecker delta. -/
theorem indic_fiber (r : ℕ) (g h : List ℕ) (_hg : is_perm r g) (hh : is_perm r h) :
    indic r h (List.range' 0 r) g = if nleqb g h then 1 else 0 := by
  rw [indic, (inb_iff _ _).mpr ((perms_spec r _).mpr (is_perm_id r)),
    pact_id r h (is_perm_length r h hh), Bool.true_and]

/-- BladeDichotomyGeneral.v `bounded_choice`. -/
theorem bounded_choice {A : Type} (d : A) (n : ℕ) (Q : ℕ → A → Prop)
    (h : ∀ i, i < n → ∃ a, Q i a) : ∃ F : ℕ → A, ∀ i, i < n → Q i (F i) := by
  classical
  exact ⟨fun i => if hi : i < n then (h i hi).choose else d, fun i hi => by
    simpa only [hi, dite_true] using (h i hi).choose_spec⟩

/-- BladeDichotomyGeneral.v `factorial_component_access`: the `r!` scheme as index algebra, for
values in any type, at every index of the box. -/
theorem factorial_component_access {V : Type} (r L M : ℕ) (T : List ℕ → List ℕ → V)
    (hT : diag_sym_box r L M T) (s t a b : List ℕ) (hs : is_perm r s) (ht : is_perm r t)
    (ha : a.length = r) (hb : b.length = r) (haL : inbox L a) (hbM : inbox M b) :
    T (pact s a) (pact t b) = T a (pact (pact (inv_perm r s) t) b) := by
  rw [← hT (inv_perm r s) (pact s a) (pact t b) (is_perm_inv r s hs)
      (by rw [pact_length, is_perm_length r s hs]) (by rw [pact_length, is_perm_length r t ht])
      (inbox_pact L r s a hs ha haL) (inbox_pact M r t b ht hb hbM),
    pact_inv_pact r s a hs ha,
    pact_assoc _ t b (inv_perm_bound r s t hs (is_perm_length r t ht))]

/-- BladeDichotomyGeneral.v `is_perm_read`. -/
theorem is_perm_read (r : ℕ) (s t : List ℕ) (hs : is_perm r s) (ht : is_perm r t) :
    is_perm r (pact (inv_perm r s) t) :=
  is_perm_pact r _ _ (is_perm_inv r s hs) ht

/-! ## Schemes over a ring -/

section Scheme

variable {K : Type} [CommRing K]

/-- BladeDichotomyGeneral.v `reconstructs`: a width-`m` scheme reads `T` on the fiber of the cell
`(a, b)` from `m` stored scalars, an arbitrary function of `T`. -/
def reconstructs (r m : ℕ) (eps : ℕ → List ℕ → List ℕ → K) (a b : List ℕ)
    (T : List ℕ → List ℕ → K) : Prop :=
  ∃ P : ℕ → K, ∀ s t, is_perm r s → is_perm r t →
    T (pact s a) (pact t b) = ∑ k ∈ Finset.range m, eps k s t * P k

/-- BladeDichotomyGeneral.v `sound_at`. -/
def sound_at (r L M m : ℕ) (eps : ℕ → List ℕ → List ℕ → K) (a b : List ℕ) : Prop :=
  ∀ T : List ℕ → List ℕ → K, diag_sym_box r L M T → reconstructs r m eps a b T

/-- BladeDichotomyGeneral.v `sound`. -/
def sound (r L M m : ℕ) (eps : ℕ → List ℕ → List ℕ → K) : Prop :=
  ∀ a b : List ℕ, a.length = r → b.length = r → inbox L a → inbox M b →
    sound_at r L M m eps a b

/-- A matrix with fewer rows than columns over a nontrivial commutative ring kills a nonzero
vector. -/
theorem kernel_vector (one_ne : (1 : K) ≠ 0) (m n : ℕ) (b : ℕ → ℕ → K) (h : m < n) :
    ∃ u : ℕ → K, (∃ l, l < n ∧ u l ≠ 0) ∧
      ∀ j, j < m → ∑ l ∈ Finset.range n, b j l * u l = 0 := by
  have : Nontrivial K := ⟨1, 0, one_ne⟩
  let A : Matrix (Fin m) (Fin n) K := fun j l => b j l
  have hni : ¬Function.Injective A.mulVecLin := fun hi =>
    absurd (le_of_fin_injective K A.mulVecLin hi) (by omega)
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hni
  push Not at hni
  obtain ⟨v, hv, hne⟩ := hni
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hne
  refine ⟨fun l => if hl : l < n then v ⟨l, hl⟩ else 0, ⟨l, l.2, by simpa using hl⟩, ?_⟩
  intro j hj
  have h0 : ∑ l : Fin n, b j l * v l = 0 := congrFun (LinearMap.mem_ker.mp hv) ⟨j, hj⟩
  rw [Finset.sum_range]
  simpa using h0

/-- BladeDichotomyGeneral.v `free_cell_needs_factorial`: at a free cell no scheme narrower than
`r!` reconstructs every 0/1 symmetric tensor. -/
theorem free_cell_needs_factorial (one_ne : (1 : K) ≠ 0) (r L M m : ℕ)
    (eps : ℕ → List ℕ → List ℕ → K) (_hL : r ≤ L) (_hM : r ≤ M) (hm : m < r.factorial)
    (hsound : ∀ T : List ℕ → List ℕ → ℤ, diag_sym_box r L M T →
      ∃ P : ℕ → K, ∀ s t, is_perm r s → is_perm r t →
        emb (T (pact s (List.range' 0 r)) (pact t (List.range' 0 r))) =
          ∑ k ∈ Finset.range m, eps k s t * P k) : False := by
  have hstore : ∀ hi, hi < r.factorial → ∃ P : ℕ → K, ∀ gi, gi < r.factorial →
      (if gi = hi then 1 else 0) =
        ∑ k ∈ Finset.range m, eps k (List.range' 0 r) ((perms r).getD gi []) * P k := by
    intro hi hhi
    obtain ⟨P, hP⟩ := hsound _ (indic_sym r L M ((perms r).getD hi []))
    refine ⟨P, fun gi hgi => ?_⟩
    have hg := perms_nth_perm r gi hgi
    rw [← hP _ _ (is_perm_id r) hg, pact_id r _ (List.length_range'), pact_seq r _ hg,
      indic_fiber r _ _ hg (perms_nth_perm r hi hhi)]
    by_cases e : gi = hi
    · simp [e, nleqb_refl, emb]
    · have hn : ¬nleqb ((perms r).getD gi []) ((perms r).getD hi []) = true := fun h =>
        e (perms_nth_inj r gi hi hgi hhi (nleqb_eq _ _ h))
      rw [ite_eq_right e, ite_eq_right hn]
      simp [emb]
  obtain ⟨Pm, hPm⟩ := bounded_choice (fun _ => (0 : K)) _ _ hstore
  obtain ⟨u, ⟨l0, hl0, hu0⟩, hsol⟩ := kernel_vector one_ne m r.factorial (fun k hi => Pm hi k) hm
  apply hu0
  calc u l0 = ∑ hi ∈ Finset.range r.factorial, (if l0 = hi then 1 else 0) * u hi := by
        simp [hl0]
    _ = ∑ hi ∈ Finset.range r.factorial, ∑ k ∈ Finset.range m,
          eps k (List.range' 0 r) ((perms r).getD l0 []) * (Pm hi k * u hi) := by
        refine Finset.sum_congr rfl fun hi hhi => ?_
        rw [hPm hi (Finset.mem_range.mp hhi) l0 hl0, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
    _ = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [← Finset.mul_sum, hsol k (Finset.mem_range.mp hk), mul_zero]

/-- BladeDichotomyGeneral.v `free_cell_width_bound`: a sound scheme at the free cell has width at
least `r!`. -/
theorem free_cell_width_bound (one_ne : (1 : K) ≠ 0) (r L M m : ℕ)
    (eps : ℕ → List ℕ → List ℕ → K) (hL : r ≤ L) (hM : r ≤ M)
    (hs : sound_at r L M m eps (List.range' 0 r) (List.range' 0 r)) : r.factorial ≤ m := by
  by_contra hlt
  refine free_cell_needs_factorial one_ne r L M m eps hL hM (Nat.lt_of_not_le hlt) fun T hT => ?_
  exact hs (fun i j => emb (T i j)) fun p i j hp hi hj hiL hjM =>
    congrArg emb (hT p i j hp hi hj hiL hjM)

/-- BladeDichotomyGeneral.v `feps`: the weights of the `r!` scheme. -/
def feps (r k : ℕ) (s t : List ℕ) : K :=
  if nleqb ((perms r).getD k []) (pact (inv_perm r s) t) then 1 else 0

/-- BladeDichotomyGeneral.v `factorial_scheme_sound`: the `r!` scheme is sound at every cell. -/
theorem factorial_scheme_sound (r L M : ℕ) : sound r L M r.factorial (feps (K := K) r) := by
  intro a b ha hb haL hbM T hT
  refine ⟨fun k => T a (pact ((perms r).getD k []) b), fun s t hs ht => ?_⟩
  obtain ⟨mi, hmi, emi⟩ := List.getElem_of_mem ((perms_spec r _).mpr (is_perm_read r s t hs ht))
  have emi' : (perms r).getD mi [] = pact (inv_perm r s) t := by
    rw [List.getD_eq_getElem _ _ hmi, emi]
  rw [perms_length] at hmi
  rw [Finset.sum_eq_single_of_mem mi (Finset.mem_range.mpr hmi), feps, emi', nleqb_refl,
    factorial_component_access r L M T hT s t a b hs ht ha hb haL hbM]
  · change _ = (if true = true then 1 else 0) * T a (pact ((perms r).getD mi []) b)
    rw [emi', ite_eq_left rfl, one_mul]
  · intro i hi hne
    have hn : ¬nleqb ((perms r).getD i []) (pact (inv_perm r s) t) = true := fun h =>
      hne (perms_nth_inj r i mi (Finset.mem_range.mp hi) hmi ((nleqb_eq _ _ h).trans emi'.symm))
    rw [feps, ite_eq_right hn, zero_mul]

/-- BladeDichotomyGeneral.v `minimal_width_is_factorial`: at a free cell the minimal width is
exactly `r!`. -/
theorem minimal_width_is_factorial (one_ne : (1 : K) ≠ 0) (r L M : ℕ) (hL : r ≤ L)
    (hM : r ≤ M) :
    (∀ (m : ℕ) (eps : ℕ → List ℕ → List ℕ → K),
        sound_at r L M m eps (List.range' 0 r) (List.range' 0 r) → r.factorial ≤ m) ∧
      sound r L M r.factorial (feps (K := K) r) :=
  ⟨fun m eps => free_cell_width_bound one_ne r L M m eps hL hM, factorial_scheme_sound r L M⟩

/-- BladeDichotomyGeneral.v `ksum_pad`. -/
theorem ksum_pad (f : ℕ → K) (m m' : ℕ) (hle : m ≤ m') (hz : ∀ k, m ≤ k → k < m' → f k = 0) :
    ∑ k ∈ Finset.range m', f k = ∑ k ∈ Finset.range m, f k :=
  (Finset.sum_subset (Finset.range_subset_range.mpr hle) fun k hk hk' =>
    hz k (by simpa using hk') (Finset.mem_range.mp hk)).symm

/-- BladeDichotomyGeneral.v `sound_pad`: padding a scheme with zero weights. -/
theorem sound_pad (r L M m m' : ℕ) (eps : ℕ → List ℕ → List ℕ → K) (hle : m ≤ m')
    (hs : sound r L M m eps) :
    sound r L M m' (fun k s t => if k < m then eps k s t else 0) := by
  intro a b ha hb haL hbM T hT
  obtain ⟨P, hP⟩ := hs a b ha hb haL hbM T hT
  refine ⟨P, fun s t hst htt => ?_⟩
  rw [hP s t hst htt, ksum_pad _ m m' hle]
  · exact Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.mp hk]
  · intro k hk _
    simp [Nat.not_lt.mpr hk]

/-- BladeDichotomyGeneral.v `fact_le_2_iff`. -/
theorem fact_le_2_iff (r : ℕ) : r.factorial ≤ 2 ↔ r ≤ 2 := by
  constructor
  · intro h
    by_contra hr
    have h3 : Nat.factorial 3 ≤ r.factorial := Nat.factorial_le (by omega)
    have : Nat.factorial 3 = 6 := rfl
    omega
  · exact fun h => Nat.factorial_le h

/-- BladeDichotomyGeneral.v `width2_iff_rank_le_2`: two scalars per cell suffice exactly when
`r ≤ 2`. -/
theorem width2_iff_rank_le_2 (one_ne : (1 : K) ≠ 0) (r L M : ℕ) (hL : r ≤ L) (hM : r ≤ M) :
    (∃ eps : ℕ → List ℕ → List ℕ → K, sound r L M 2 eps) ↔ r ≤ 2 := by
  constructor
  · rintro ⟨eps, hs⟩
    refine (fact_le_2_iff r).mp (free_cell_width_bound one_ne r L M 2 eps hL hM ?_)
    exact hs _ _ List.length_range' List.length_range' (inbox_seq r L hL) (inbox_seq r M hM)
  · exact fun hr => ⟨_, sound_pad r L M r.factorial 2 (feps r) ((fact_le_2_iff r).mpr hr)
      (factorial_scheme_sound r L M)⟩

/-- BladeDichotomyGeneral.v `width2_refuted_at_every_rank_ge_3`. -/
theorem width2_refuted_at_every_rank_ge_3 (one_ne : (1 : K) ≠ 0) (r L M : ℕ)
    (eps : ℕ → List ℕ → List ℕ → K) (hr : 3 ≤ r) (hL : r ≤ L) (hM : r ≤ M)
    (hs : sound_at r L M 2 eps (List.range' 0 r) (List.range' 0 r)) : False := by
  have := (fact_le_2_iff r).mp (free_cell_width_bound one_ne r L M 2 eps hL hM hs)
  omega

/-- BladeDichotomyGeneral.v `cells6_shape`. -/
theorem cells6_shape (n : ℕ) (x : List ℕ) (hx : x ∈ cells6 n) :
    ∃ a b c d e f, x = [a, b, c, d, e, f] ∧
      a < n ∧ b < n ∧ c < n ∧ d < n ∧ e < n ∧ f < n := by
  simp only [cells6, List.mem_flatMap, List.mem_map, List.mem_range'_1] at hx
  obtain ⟨a, ha, b, hb, c, hc, d, hd, e, he, f, hf, rfl⟩ := hx
  exact ⟨a, b, c, d, e, f, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- BladeDichotomyGeneral.v `inbox3`. -/
theorem inbox3 (n a b c : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) : inbox n [a, b, c] := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

/-- BladeDichotomyGeneral.v `diag_symb3_of_box`: a tensor symmetric on the (3, 3, 3) box, read as a
6-list tensor, passes `BladeDichotomy.v`'s Boolean symmetry census. -/
theorem diag_symb3_of_box (T : List ℕ → List ℕ → ℤ) (hT : diag_sym_box 3 3 3 T) :
    diag_symb 3 (fun x => T (x.take 3) (x.drop 3)) = true := by
  refine List.all_eq_true.mpr fun x hx => List.all_eq_true.mpr fun p hp => decide_eq_true ?_
  obtain ⟨a, b, c, d, e, f, rfl, ha, hb, hc, hd, he, hf⟩ := cells6_shape 3 x hx
  have hp3 := perms3_is_perm p hp
  have hl3 : (pact p [a, b, c]).length = 3 := by rw [pact_length, is_perm_length 3 p hp3]
  change T ((pact p [a, b, c] ++ pact p [d, e, f]).take 3)
    ((pact p [a, b, c] ++ pact p [d, e, f]).drop 3) = _
  rw [List.take_left' hl3, List.drop_left' hl3]
  exact hT p [a, b, c] [d, e, f] hp3 rfl rfl (inbox3 3 a b c ha hb hc) (inbox3 3 d e f hd he hf)

/-- BladeDichotomyGeneral.v `part_b_hypothesis_refuted_via_general`: `BladeDichotomy.v`'s width-2
refusal, from the general theorem at `r = 3`, `m = 2`. -/
theorem part_b_hypothesis_refuted_via_general (one_ne : (1 : K) ≠ 0)
    (eps1 eps2 : List ℕ → List ℕ → K)
    (hsound : ∀ T : List ℕ → ℤ, diag_symb 3 T = true →
      ∃ p q : K, ∀ s t, s ∈ perms3 → t ∈ perms3 →
        emb (T (pact s [0, 1, 2] ++ pact t [0, 1, 2])) = eps1 s t * p + eps2 s t * q) :
    False := by
  refine free_cell_needs_factorial one_ne 3 3 3 2
    (fun k s t => if k = 0 then eps1 s t else eps2 s t) (by omega) (by omega) (by decide)
    fun T hT => ?_
  obtain ⟨p, q, hpq⟩ := hsound _ (diag_symb3_of_box T hT)
  refine ⟨fun k => if k = 0 then p else q, fun s t hs ht => ?_⟩
  have h := hpq s t (perm3_in_perms3 s hs) (perm3_in_perms3 t ht)
  have hl3 : (pact s [0, 1, 2]).length = 3 := by rw [pact_length, is_perm_length 3 s hs]
  rw [List.take_left' hl3, List.drop_left' hl3] at h
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  exact h

end Scheme

/-! ## The integers -/

/-- BladeDichotomyGeneral.v `minimal_width_over_Z`. -/
theorem minimal_width_over_Z (r L M : ℕ) (hL : r ≤ L) (hM : r ≤ M) :
    (∀ (m : ℕ) (eps : ℕ → List ℕ → List ℕ → ℤ),
        sound_at r L M m eps (List.range' 0 r) (List.range' 0 r) → r.factorial ≤ m) ∧
      sound r L M r.factorial (feps (K := ℤ) r) :=
  minimal_width_is_factorial one_ne_zero r L M hL hM

/-- BladeDichotomyGeneral.v `width2_iff_rank_le_2_over_Z`. -/
theorem width2_iff_rank_le_2_over_Z (r L M : ℕ) (hL : r ≤ L) (hM : r ≤ M) :
    (∃ eps : ℕ → List ℕ → List ℕ → ℤ, sound r L M 2 eps) ↔ r ≤ 2 :=
  width2_iff_rank_le_2 one_ne_zero r L M hL hM

/-! ## Part 5. Cell accounting through the general definitions -/

/-- BladeDichotomyGeneral.v `tuples`. -/
def tuples : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | r + 1, n => (List.range' 0 n).flatMap fun x => (tuples r n).map (List.cons x)

/-- BladeDichotomyGeneral.v `sorted_tuples`. -/
def sorted_tuples (r n : ℕ) : List (List ℕ) := (tuples r n).filter fun l => nleqb (sort_nat l) l

/-- BladeDichotomyGeneral.v `stabr`: the stabilizer of a tuple. -/
def stabr (r : ℕ) (a : List ℕ) : List (List ℕ) := (perms r).filter fun p => nleqb (pact p a) a

/-- BladeDichotomyGeneral.v `dcosetr`: the double coset of `mu`, named by the sorted, deduplicated
index set of its members. -/
def dcosetr (r : ℕ) (alpha beta : List (List ℕ)) (mu : List ℕ) : List ℕ :=
  dedup_nat (sort_nat
    (alpha.flatMap fun x => beta.map fun y => idx_of (pact (pact y mu) x) (perms r)))

/-- BladeDichotomyGeneral.v `ndcr`. -/
def ndcr (r : ℕ) (alpha beta : List (List ℕ)) : ℕ :=
  (dedup_ll ((perms r).map (dcosetr r alpha beta))).length

/-- BladeDichotomyGeneral.v `dc_sumr`. -/
def dc_sumr (r nL nM : ℕ) : ℕ :=
  ((sorted_tuples r nL).flatMap fun a =>
    (sorted_tuples r nM).map fun b => ndcr r (stabr r a) (stabr r b)).sum

/-- BladeDichotomyGeneral.v `orbit_namer`. -/
def orbit_namer (nM : ℕ) (i j : List ℕ) : List ℕ :=
  sort_nat ((i.zip j).map fun ij => nM * ij.1 + ij.2)

/-- BladeDichotomyGeneral.v `orbit_countr`. -/
def orbit_countr (r nL nM : ℕ) : ℕ :=
  (dedup_ll ((tuples r nL).flatMap fun i =>
    (tuples r nM).map fun j => orbit_namer nM i j)).length

/-- BladeDichotomyGeneral.v `tuples_card`. -/
theorem tuples_card : (tuples 4 2).length = 16 ∧ (sorted_tuples 4 2).length = 5 ∧
    (sorted_tuples 3 3).length = 10 := by decide +kernel

/-! ### A cheaper reading of the double-coset count

`dcosetr` sorts `|Stab a| * |Stab b|` indices for every permutation, too much for the kernel at
`r = 4`. Two permutations name the same double coset exactly when they align the two tuples in the
same way, so the count is a count of sorted pair-code lists. -/

/-- `insert_nat` is `List.orderedInsert`. -/
theorem insert_nat_eq (x : ℕ) (l : List ℕ) : insert_nat x l = l.orderedInsert (· ≤ ·) x := by
  induction l with
  | nil => rw [insert_nat, List.orderedInsert_nil]
  | cons y l ih =>
    rw [insert_nat, List.orderedInsert_cons, ih]
    simp only [Nat.ble_eq]

/-- `sort_nat` is `List.insertionSort`. -/
theorem sort_nat_eq (l : List ℕ) : sort_nat l = l.insertionSort (· ≤ ·) := by
  induction l with
  | nil => rw [sort_nat, List.insertionSort_nil]
  | cons x l ih => rw [sort_nat, List.insertionSort_cons, ih, insert_nat_eq]

/-- `sort_nat` is a complete invariant of permutation. -/
theorem sort_nat_eq_iff (l l' : List ℕ) : sort_nat l = sort_nat l' ↔ l.Perm l' := by
  rw [sort_nat_eq, sort_nat_eq]
  refine ⟨fun h => ((List.perm_insertionSort _ l).symm.trans (List.Perm.of_eq h)).trans
    (List.perm_insertionSort _ l'), fun h => ?_⟩
  exact (((List.perm_insertionSort _ l).trans h).trans (List.perm_insertionSort _ l').symm
    ).eq_of_pairwise' (List.pairwise_insertionSort _ l) (List.pairwise_insertionSort _ l')

/-- `dedup_nat` keeps the members. -/
theorem mem_dedup_nat (k : ℕ) (l : List ℕ) : k ∈ dedup_nat l ↔ k ∈ l := by
  fun_induction dedup_nat l with
  | case1 => rfl
  | case2 => rfl
  | case3 x y l h ih =>
    obtain rfl := Nat.eq_of_beq_eq_true h
    rw [ih]
    simp
  | case4 x y l h ih => rw [List.mem_cons, ih, List.mem_cons (l := y :: l)]

/-- `dedup_nat` of a sorted list is strictly sorted. -/
theorem dedup_nat_lt (l : List ℕ) (h : l.Pairwise (· ≤ ·)) :
    (dedup_nat l).Pairwise (· < ·) := by
  fun_induction dedup_nat l with
  | case1 => exact List.Pairwise.nil
  | case2 x => exact List.pairwise_singleton _ _
  | case3 x y l _ ih => exact ih (List.pairwise_cons.mp h).2
  | case4 x y l hne ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih h2⟩
    rw [mem_dedup_nat] at hz
    have hxy := h1 y (by simp)
    have hn : x ≠ y := fun e => hne (e ▸ Nat.beq_refl x)
    rcases List.mem_cons.mp hz with rfl | hz
    · omega
    · have := (List.pairwise_cons.mp h2).1 z hz
      omega

/-- A sorted deduplicated list is determined by its members. -/
theorem dedup_sort_eq_iff (l l' : List ℕ) :
    dedup_nat (sort_nat l) = dedup_nat (sort_nat l') ↔ ∀ k, k ∈ l ↔ k ∈ l' := by
  have hm : ∀ (l : List ℕ) k, k ∈ dedup_nat (sort_nat l) ↔ k ∈ l := fun l k => by
    rw [mem_dedup_nat, sort_nat_eq, (List.perm_insertionSort _ l).mem_iff]
  have hs : ∀ l : List ℕ, (dedup_nat (sort_nat l)).Pairwise (· < ·) := fun l =>
    dedup_nat_lt _ (sort_nat_eq l ▸ List.pairwise_insertionSort _ l)
  refine ⟨fun h k => by rw [← hm l, h, hm l'], fun h => ?_⟩
  refine List.Perm.eq_of_pairwise' (r := (· < ·)) (hs l) (hs l') ?_
  exact (List.perm_ext_iff_of_nodup ((hs l).imp Nat.ne_of_lt) ((hs l').imp Nat.ne_of_lt)).mpr
    fun k => by rw [hm, hm, h]

/-- `idx_of` is `List.idxOf`. -/
theorem idx_of_eq (p : List ℕ) (l : List (List ℕ)) : idx_of p l = l.idxOf p := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [idx_of]
    by_cases h : q = p
    · rw [List.idxOf_cons_eq l h, h, nleqb_refl, ite_eq_left rfl]
    · rw [List.idxOf_cons_ne l h, ih, ite_eq_right fun e => h ((nleqb_eq _ _ e).symm)]

/-- Membership in the stabilizer. -/
theorem mem_stabr (r : ℕ) (a p : List ℕ) : p ∈ stabr r a ↔ is_perm r p ∧ pact p a = a := by
  rw [stabr, List.mem_filter, perms_spec, nleqb_iff]

/-- A permutation of a mapped list comes from a permutation of the list. -/
theorem perm_map_lift {A B : Type} (f : A → B) (p : List B) (L : List A)
    (h : p.Perm (L.map f)) : ∃ L' : List A, L'.Perm L ∧ p = L'.map f := by
  have hL : List.Forall₂ (fun b x => b = f x) (L.map f) L :=
    List.forall₂_map_left_iff.mpr (List.forall₂_same.mpr fun _ _ => rfl)
  obtain ⟨u, hu, hp⟩ := List.perm_comp_forall₂ h hL
  exact ⟨u, hp, List.forall₂_eq_eq_eq ▸ List.forall₂_map_right_iff.mpr hu⟩

/-- Pairing two tuples and acting on both. -/
theorem zip_pact (y u b : List ℕ) :
    (pact y u).zip (pact y b) = y.map fun k => (u.getD k 0, b.getD k 0) := by
  rw [pact, pact, List.zip_map']

/-- Pairs of tuples that agree up to a permutation of the slots differ by the action of an image
list that fixes the second. -/
theorem zip_perm_iff (r : ℕ) (u v b : List ℕ) (hu : u.length = r) (hv : v.length = r)
    (hb : b.length = r) :
    (v.zip b).Perm (u.zip b) ↔ ∃ y, is_perm r y ∧ pact y b = b ∧ pact y u = v := by
  have hz : ∀ w : List ℕ, w.length = r →
      w.zip b = (List.range' 0 r).map fun k => (w.getD k 0, b.getD k 0) := fun w hw => by
    rw [← zip_pact, pact_id r w hw, pact_id r b hb]
  constructor
  · intro h
    rw [hz u hu] at h
    obtain ⟨y, hy, e⟩ := perm_map_lift _ _ _ h
    rw [← zip_pact] at e
    have hyl := is_perm_length r y hy
    have e1 := congrArg (List.map Prod.fst) e
    have e2 := congrArg (List.map Prod.snd) e
    rw [List.map_fst_zip (by omega), List.map_fst_zip (by simp [pact_length])] at e1
    rw [List.map_snd_zip (by omega), List.map_snd_zip (by simp [pact_length])] at e2
    exact ⟨y, hy, e2.symm, e1.symm⟩
  · rintro ⟨y, hy, e1, rfl⟩
    conv_lhs => rw [← e1]
    rw [zip_pact, hz u hu]
    exact List.Perm.map _ hy

/-- Two permutations name the same double coset exactly when they align the tuples alike. -/
theorem dcosetr_eq_iff (r : ℕ) (a b mu nu : List ℕ) (ha : a.length = r) (hb : b.length = r)
    (hmu : is_perm r mu) (hnu : is_perm r nu) :
    dcosetr r (stabr r a) (stabr r b) mu = dcosetr r (stabr r a) (stabr r b) nu ↔
      ((pact mu a).zip b).Perm ((pact nu a).zip b) := by
  have la : ∀ {p}, is_perm r p → (pact p a).length = r := fun hp => by
    rw [pact_length, is_perm_length r _ hp]
  have bd : ∀ {p q : List ℕ}, is_perm r p → is_perm r q → ∀ k, k ∈ p → k < q.length :=
    fun hp hq k hk => is_perm_length r _ hq ▸ (is_perm_in r _ k hp).mp hk
  have bl : ∀ {p l : List ℕ}, is_perm r p → l.length = r → ∀ k, k ∈ p → k < l.length :=
    fun hp hl k hk => hl ▸ (is_perm_in r _ k hp).mp hk
  -- one inclusion, from an alignment
  have key : ∀ mu nu, is_perm r mu → is_perm r nu →
      ((pact nu a).zip b).Perm ((pact mu a).zip b) → ∀ k,
      k ∈ (stabr r a).flatMap (fun x => (stabr r b).map fun y =>
        idx_of (pact (pact y nu) x) (perms r)) →
      k ∈ (stabr r a).flatMap (fun x => (stabr r b).map fun y =>
        idx_of (pact (pact y mu) x) (perms r)) := by
    intro mu nu hmu hnu h k hk
    obtain ⟨y, hy, hyb, hya⟩ := (zip_perm_iff r _ _ b (la hmu) (la hnu) hb).mp h
    have hym := is_perm_pact r y mu hy hmu
    have hinv := is_perm_inv r _ hym
    -- `x = (y mu)⁻¹ nu` fixes `a`
    have hx : is_perm r (pact (inv_perm r (pact y mu)) nu) := is_perm_pact r _ _ hinv hnu
    have hxa : pact (pact (inv_perm r (pact y mu)) nu) a = a := by
      rw [← pact_assoc _ _ _ (bd hinv hnu), ← hya, pact_assoc y mu a (bd hy hmu),
        pact_inv_pact r _ a hym ha]
    have hnx : pact (pact y mu) (pact (inv_perm r (pact y mu)) nu) = nu := by
      rw [pact_assoc _ _ _ (bd hym hinv), pact_inv_r r _ hym,
        pact_id r nu (is_perm_length r nu hnu)]
    obtain ⟨x', hx', hk⟩ := List.mem_flatMap.mp hk
    obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hk
    obtain ⟨hx'p, hx'a⟩ := (mem_stabr r a x').mp hx'
    obtain ⟨hy'p, hy'b⟩ := (mem_stabr r b y').mp hy'
    refine List.mem_flatMap.mpr ⟨pact (pact (inv_perm r (pact y mu)) nu) x',
      (mem_stabr r a _).mpr ⟨is_perm_pact r _ _ hx hx'p, ?_⟩,
      List.mem_map.mpr ⟨pact y' y, (mem_stabr r b _).mpr ⟨is_perm_pact r _ _ hy'p hy, ?_⟩, ?_⟩⟩
    · rw [← pact_assoc _ _ _ (bd hx hx'p), hx'a, hxa]
    · rw [← pact_assoc _ _ _ (bd hy'p hy), hyb, hy'b]
    · congr 1
      rw [← pact_assoc y' y mu (bd hy'p hy),
        ← pact_assoc y' (pact y mu) _ (bd hy'p hym),
        pact_assoc (pact y mu) _ x' (bd hym hx), hnx, pact_assoc y' nu x' (bd hy'p hnu)]
  rw [dcosetr, dcosetr, dedup_sort_eq_iff]
  constructor
  · intro h
    have hid : ∀ l : List ℕ, l.length = r → List.range' 0 r ∈ stabr r l := fun l hl =>
      (mem_stabr r l _).mpr ⟨is_perm_id r, pact_id r l hl⟩
    have hm := (h (idx_of nu (perms r))).mpr (List.mem_flatMap.mpr ⟨_, hid a ha,
      List.mem_map.mpr ⟨_, hid b hb, by
        rw [pact_id r nu (is_perm_length r nu hnu), pact_seq r nu hnu]⟩⟩)
    obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨y, hy, e⟩ := List.mem_map.mp hm
    obtain ⟨hxp, hxa⟩ := (mem_stabr r a x).mp hx
    obtain ⟨hyp, hyb⟩ := (mem_stabr r b y).mp hy
    have hym := is_perm_pact r y mu hyp hmu
    rw [idx_of_eq, idx_of_eq] at e
    have e' : pact (pact y mu) x = nu :=
      (List.idxOf_inj ((perms_spec r _).mpr (is_perm_pact r _ _ hym hxp))).mp e
    refine ((zip_perm_iff r _ _ b (la hmu) (la hnu) hb).mpr ⟨y, hyp, hyb, ?_⟩).symm
    rw [← e', ← pact_assoc _ _ _ (bd hym hxp), hxa, pact_assoc y mu a (bd hyp hmu)]
  · exact fun h k => ⟨key nu mu hnu hmu h k, key mu nu hmu hnu h.symm k⟩

/-- The duplicate test of `dedup_ll` is membership. -/
theorem any_nleqb_iff (x : List ℕ) (l : List (List ℕ)) : l.any (nleqb x) = true ↔ x ∈ l :=
  inb_iff x l

/-- The number of distinct names depends only on which entries share a name. -/
theorem dedup_ll_length_congr {A : Type} (f g : A → List ℕ) (l : List A)
    (h : ∀ x y, x ∈ l → y ∈ l → (f x = f y ↔ g x = g y)) :
    (dedup_ll (l.map f)).length = (dedup_ll (l.map g)).length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have ih' := ih fun y z hy hz => h y z (by simp [hy]) (by simp [hz])
    have e : f x ∈ l.map f ↔ g x ∈ l.map g := by
      simp only [List.mem_map]
      exact exists_congr fun y => and_congr_right fun hy => h y x (by simp [hy]) (by simp)
    rw [List.map_cons, List.map_cons, dedup_ll, dedup_ll]
    simp only [any_nleqb_iff]
    by_cases hf : f x ∈ l.map f
    · rw [ite_eq_left hf, ite_eq_left (e.mp hf), ih']
    · rw [ite_eq_right hf, ite_eq_right fun hg => hf (e.mpr hg), List.length_cons,
        List.length_cons, ih']

/-- Members of `tuples`. -/
theorem mem_tuples (r n : ℕ) (t : List ℕ) (h : t ∈ tuples r n) : t.length = r ∧ inbox n t := by
  induction r generalizing t with
  | zero =>
    rw [tuples, List.mem_singleton] at h
    subst h
    exact ⟨rfl, fun x hx => absurd hx List.not_mem_nil⟩
  | succ r ih =>
    rw [tuples, List.mem_flatMap] at h
    obtain ⟨x, hx, h⟩ := h
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp h
    obtain ⟨h1, h2⟩ := ih t' ht'
    refine ⟨by rw [List.length_cons, h1], fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · have := List.mem_range'_1.mp hx
      omega
    · exact h2 y hy

/-- Equal pair-code lists are permutations of the same pairs. -/
theorem orbit_namer_eq_iff (M : ℕ) (u v b : List ℕ) (hb : inbox M b) :
    orbit_namer M u b = orbit_namer M v b ↔ (u.zip b).Perm (v.zip b) := by
  rw [orbit_namer, orbit_namer, sort_nat_eq_iff]
  refine ⟨fun h => ?_, fun h => h.map _⟩
  have hd : ∀ w : List ℕ, ((w.zip b).map fun ij => M * ij.1 + ij.2).map
      (fun c => (c / M, c % M)) = w.zip b := fun w => by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (w.zip b)]
    refine List.map_congr_left fun p hp => ?_
    have hlt : p.2 < M := hb _ (List.of_mem_zip (a := p.1) (b := p.2) hp).2
    exact Prod.ext (by simp [Nat.mul_add_div (by omega : 0 < M), Nat.div_eq_of_lt hlt])
      (by simp [Nat.mod_eq_of_lt hlt])
  have h' := h.map fun c => (c / M, c % M)
  rwa [hd, hd] at h'

/-- The double-coset sum, counted through sorted pair-code lists. -/
theorem dc_sumr_eq (r nL nM : ℕ) :
    dc_sumr r nL nM = ((sorted_tuples r nL).flatMap fun a => (sorted_tuples r nM).map fun b =>
      (dedup_ll ((perms r).map fun mu => orbit_namer nM (pact mu a) b)).length).sum := by
  rw [dc_sumr, List.flatMap_def, List.flatMap_def]
  congr 2
  refine List.map_congr_left fun a ha => List.map_congr_left fun b hb => ?_
  obtain ⟨la, _⟩ := mem_tuples r nL a (List.mem_filter.mp ha).1
  obtain ⟨lb, hbM⟩ := mem_tuples r nM b (List.mem_filter.mp hb).1
  refine dedup_ll_length_congr _ _ _ fun mu nu hmu hnu => ?_
  rw [orbit_namer_eq_iff nM _ _ b hbM]
  exact dcosetr_eq_iff r a b mu nu la lb ((perms_spec r mu).mp hmu) ((perms_spec r nu).mp hnu)

/-- BladeDichotomyGeneral.v `cell_accounting_general_3_3_3`: `BladeDichotomy.v`'s
`cell_accounting_3_3`, recovered. -/
theorem cell_accounting_general_3_3_3 :
    dc_sumr 3 3 3 = 165 ∧ orbit_countr 3 3 3 = 165 ∧ Cb 11 3 = 165 := by
  rw [dc_sumr_eq]
  decide +kernel

/-- BladeDichotomyGeneral.v `cell_accounting_4_2_2`. -/
theorem cell_accounting_4_2_2 :
    dc_sumr 4 2 2 = 35 ∧ orbit_countr 4 2 2 = 35 ∧ Cb 7 4 = 35 := by
  rw [dc_sumr_eq]
  decide +kernel

/-- BladeDichotomyGeneral.v `cell_accounting_4_2_3`. -/
theorem cell_accounting_4_2_3 :
    dc_sumr 4 2 3 = 126 ∧ orbit_countr 4 2 3 = 126 ∧ Cb 9 4 = 126 := by
  rw [dc_sumr_eq]
  decide +kernel

end Blade.DichotomyGeneral
