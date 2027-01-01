module

public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import BladeProofs.DMWF
public import BladeProofs.Binomial
public import BladeProofs.MixedRadix
public import BladeProofs.Shape
public import BladeProofs.Compute
public import BladeProofs.Lowering
public import BladeProofs.Completeness
public import BladeProofs.Optimal
public import BladeProofs.Arrow
public import BladeProofs.Object
public import BladeProofs.Surface

@[expose] public section

/-!
# BladeAttain.v: the orbit bound at proper subgroups

`BladeOptimal.v` proves the orbit bound against every program and attains it at `H = S_R` and at
the sign character for `r = 2`. This file attains it at proper subgroups (a kernel commutative only
inside declared blocks, composed with the cut a binding makes) and at the sign character for every
`r`, over one array. The attaining program is the object's program over the meet shape.

Encoding: `seq a n` is `List.range' a n`, `nth i l d` is `l.getD i d`, `concat` is `List.flatten`,
`fold_right Nat.mul 1` is `List.foldr (· * ·) 1`, `reflect P b` is `b = true ↔ P`, `existsb` is
`List.any`, `Z.opp` is `fun z => -z`. The variables of a Rocq section are explicit arguments, and
its hypotheses are arguments of the theorems that use them.
-/

namespace Blade.Attain

open Blade.DMWF Blade.Binomial Blade.MixedRadix Blade.Shape Blade.Compute Blade.Lowering
  Blade.Completeness Blade.Optimal Blade.Arrow Blade.Object Blade.Surface

/-! ## Part A. A kernel commutative only in declared blocks -/

/-- BladeAttain.v `lab_pres`: a position map that keeps every position inside its block. -/
def lab_pres (R : ℕ) (lab s : ℕ → ℕ) : Prop := ∀ p, p < R → lab (s p) = lab p

/-- BladeAttain.v `Klab`: the law class of a position labelling. -/
def Klab (R : ℕ) (lab : ℕ → ℕ) (f : (ℕ → ℕ) → ℕ) : Prop :=
  (∀ v v' : ℕ → ℕ, (∀ p, p < R → v p = v' p) → f v = f v') ∧
    (∀ s s', perm_pair R s s' → lab_pres R lab s → invariant_under f s)

/-- BladeAttain.v `ltab`: the label-tagged tabulation of a value tuple. -/
def ltab (R : ℕ) (lab v : ℕ → ℕ) : List ℕ := tab R fun p => cD (lab p) (v p)

/-- BladeAttain.v `lcls`: the class of a value tuple, its sorted label-tagged tabulation. -/
def lcls (R : ℕ) (lab v : ℕ → ℕ) : List ℕ := isort (ltab R lab v)

/-- BladeAttain.v `Klcls`: constant on classes. -/
def Klcls (R : ℕ) (lab : ℕ → ℕ) (f : (ℕ → ℕ) → ℕ) : Prop :=
  ∀ v v', lcls R lab v = lcls R lab v' → f v = f v'

/-- BladeAttain.v `cD_inj2`. -/
theorem cD_inj2 (a i b k : ℕ) (e : cD a i = cD b k) : a = b ∧ i = k :=
  Prod.mk.inj (to_nat_inj (a, i) (b, k) e)

/-- Tabulations of functions that agree below `r` are equal. -/
theorem tab_congr (r : ℕ) (v v' : ℕ → ℕ) (h : ∀ p, p < r → v p = v' p) : tab r v = tab r v' := by
  refine List.map_congr_left fun a ha => h a ?_
  have := List.mem_range'_1.mp ha
  omega

/-- BladeAttain.v `lcls_local`. -/
theorem lcls_local (R : ℕ) (lab v v' : ℕ → ℕ) (h : ∀ p, p < R → v p = v' p) :
    lcls R lab v = lcls R lab v' :=
  congrArg isort (tab_congr R _ _ fun p hp => by rw [h p hp])

/-- BladeAttain.v `lcls_perm`. -/
theorem lcls_perm (R : ℕ) (lab s s' : ℕ → ℕ) (hp : perm_pair R s s') (hl : lab_pres R lab s)
    (v : ℕ → ℕ) : lcls R lab (fun p => v (s p)) = lcls R lab v := by
  refine isort_respects _ _ ?_
  have h : ltab R lab (fun p => v (s p)) =
      ((List.range' 0 R).map s).map fun q => cD (lab q) (v q) := by
    rw [List.map_map]
    exact tab_congr R _ _ fun p hp => by simp only [Function.comp_apply, hl p hp]
  rw [h]
  exact (map_s_perm R s s' hp).map _

/-- BladeAttain.v `Klcls_Klab`. -/
theorem Klcls_Klab (R : ℕ) (lab : ℕ → ℕ) (f : (ℕ → ℕ) → ℕ) (h : Klcls R lab f) : Klab R lab f :=
  ⟨fun v v' hv => h v v' (lcls_local R lab v v' hv),
    fun s s' hp hl v => h _ _ (lcls_perm R lab s s' hp hl v)⟩

/-- BladeAttain.v `Klab_Klcls`: the converse. A permutation of tagged tabulations is a position
permutation that keeps every position inside its block. -/
theorem Klab_Klcls (R : ℕ) (lab : ℕ → ℕ) (f : (ℕ → ℕ) → ℕ) (h : Klab R lab f) :
    Klcls R lab f := by
  obtain ⟨hloc, hinv⟩ := h
  intro v v' e
  obtain ⟨g, g', hg, hgv⟩ := perm_pair_of_perm R (fun p => cD (lab p) (v p))
    (fun p => cD (lab p) (v' p)) (perm_of_isort_eq _ _ e)
  have hpt : ∀ p, p < R → lab p = lab (g p) ∧ v p = v' (g p) := fun p hp =>
    cD_inj2 _ _ _ _ (hgv p hp)
  exact (hloc v (fun p => v' (g p)) fun p hp => (hpt p hp).2).trans
    (hinv g g' hg (fun p hp => (hpt p hp).1.symm) v')

/-- BladeAttain.v `Klab_ext`. -/
theorem Klab_ext (R : ℕ) (lab lab' : ℕ → ℕ) (f : (ℕ → ℕ) → ℕ)
    (e : ∀ p, p < R → lab p = lab' p) (h : Klab R lab f) : Klab R lab' f :=
  ⟨h.1, fun s s' hp hl => h.2 s s' hp fun p hq => by
    rw [e (s p) (hp.1 p hq), e p hq]
    exact hl p hq⟩

/-- BladeAttain.v `Klab_const_is_Ksym`: a constant labelling is the full symmetric group. -/
theorem Klab_const_is_Ksym (R a : ℕ) (f : (ℕ → ℕ) → ℕ) : Klab R (fun _ => a) f ↔ Ksym R f :=
  ⟨fun h => ⟨h.1, fun s s' hp => h.2 s s' hp fun _ _ => rfl⟩,
    fun h => ⟨h.1, fun s s' hp _ => h.2 s s' hp⟩⟩

/-- BladeAttain.v `blk`: the block of a position, for blocks of the given sizes. -/
def blk : List ℕ → ℕ → ℕ
  | [], _ => 0
  | b :: bs, p => if p < b then 0 else blk bs (p - b) + 1

/-- BladeAttain.v `Kblock`: a kernel commutative inside consecutive blocks of sizes `bs`. -/
def Kblock (bs : List ℕ) (f : (ℕ → ℕ) → ℕ) : Prop := Klab (lsum bs) (blk bs) f

/-- BladeAttain.v `Kblock_single_is_Ksym`: one block of size `r` is the full symmetric group. -/
theorem Kblock_single_is_Ksym (r : ℕ) (f : (ℕ → ℕ) → ℕ) : Kblock [r] f ↔ Ksym r f := by
  have e : ∀ p, p < r → blk [r] p = 0 := fun p hp => by simp [blk, hp]
  rw [Kblock, show lsum [r] = r by simp [lsum], ← Klab_const_is_Ksym r 0 f]
  exact ⟨Klab_ext r _ _ f e, Klab_ext r _ _ f fun p hp => (e p hp).symm⟩

/-- BladeAttain.v `bshape`: the block shape of declared blocks over one index space `[0, n)`. -/
def bshape (bs : List ℕ) (n : ℕ) : Blade.DMWF.Shape := bs.map fun b => ⟨b, 0, n⟩

/-- BladeAttain.v `sgrp_shift`. -/
theorem sgrp_shift (s : Blade.DMWF.Shape) (j p : ℕ) : sgrp j s p = j + sgrp 0 s p := by
  induction s generalizing j p with
  | nil => rfl
  | cons c s ih =>
    simp only [sgrp]
    split_ifs
    · rfl
    · rw [ih (j + 1), ih (0 + 1)]
      omega

/-- BladeAttain.v `sgrp_bshape`. -/
theorem sgrp_bshape (bs : List ℕ) (n p : ℕ) : sgrp 0 (bshape bs n) p = blk bs p := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih =>
    rw [bshape, List.map_cons, sgrp, blk]
    split_ifs
    · rfl
    · rw [sgrp_shift]
      change 0 + 1 + sgrp 0 (bshape bs n) (p - b) = _
      rw [ih]
      omega

/-- Arity of a cons. -/
theorem arity_cons (c : IxRec) (s : Blade.DMWF.Shape) : arity (c :: s) = c.ix_r + arity s := by
  simp [arity, lsum]

/-- BladeAttain.v `arity_bshape`. -/
theorem arity_bshape (bs : List ℕ) (n : ℕ) : arity (bshape bs n) = lsum bs := by
  rw [arity, bshape, List.map_map]
  exact congrArg lsum (List.map_id bs)

/-- BladeAttain.v `bshape_card`. -/
theorem bshape_card (bs : List ℕ) (n : ℕ) :
    shapeCard (bshape bs n) = (bs.map fun b => C (n + b - 1) b).foldr (· * ·) 1 := by
  rw [shapeCard_binom, bshape, List.map_map]
  rfl

/-! ### The meet: record `j` is a run of positions reading one array inside one kernel block -/

/-- BladeAttain.v `perm_app_split`: splitting a permutation of two-part lists along a separating
predicate. -/
theorem perm_app_split (P : ℕ → Prop) (l1 l2 l1' l2' : List ℕ) (h1 : ∀ x, x ∈ l1 → P x)
    (h1' : ∀ x, x ∈ l1' → P x) (h2 : ∀ x, x ∈ l2 → ¬P x) (h2' : ∀ x, x ∈ l2' → ¬P x)
    (hp : (l1 ++ l2).Perm (l1' ++ l2')) : l1.Perm l1' ∧ l2.Perm l2' := by
  classical
  have a1 : ∀ l : List ℕ, (∀ x, x ∈ l → P x) → l.filter (fun x => decide (P x)) = l :=
    fun l h => List.filter_eq_self.mpr fun x hx => by simpa using h x hx
  have a2 : ∀ l : List ℕ, (∀ x, x ∈ l → P x) → l.filter (fun x => !decide (P x)) = [] :=
    fun l h => List.filter_eq_nil_iff.mpr fun x hx => by simpa using h x hx
  have a3 : ∀ l : List ℕ, (∀ x, x ∈ l → ¬P x) → l.filter (fun x => decide (P x)) = [] :=
    fun l h => List.filter_eq_nil_iff.mpr fun x hx => by simpa using h x hx
  have a4 : ∀ l : List ℕ, (∀ x, x ∈ l → ¬P x) → l.filter (fun x => !decide (P x)) = l :=
    fun l h => List.filter_eq_self.mpr fun x hx => by simpa using h x hx
  have f1 := hp.filter fun x => decide (P x)
  have f2 := hp.filter fun x => !decide (P x)
  rw [List.filter_append, List.filter_append, a1 _ h1, a1 _ h1', a3 _ h2, a3 _ h2',
    List.append_nil, List.append_nil] at f1
  rw [List.filter_append, List.filter_append, a2 _ h1, a2 _ h1', a4 _ h2, a4 _ h2',
    List.nil_append, List.nil_append] at f2
  exact ⟨f1, f2⟩

/-- BladeAttain.v `svals_in`. -/
theorem svals_in (D : ℕ → ℕ → ℕ) (s : Blade.DMWF.Shape) (j : ℕ) (t : List ℕ) (x : ℕ)
    (hx : x ∈ svals D j s t) : ∃ a i, (j ≤ a ∧ a < j + s.length) ∧ x = D a i := by
  induction s generalizing j t with
  | nil => simp [svals] at hx
  | cons c s ih =>
    rw [svals, List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact ⟨j, i, by simp, rfl⟩
    · obtain ⟨a, i, ha, rfl⟩ := ih _ _ hx
      exact ⟨a, i, by rw [List.length_cons]; omega, rfl⟩

/-- BladeAttain.v `svals_sep_gen`: separation for data that is injective per record and disjoint
across records, with no global group decoder. -/
theorem svals_sep_gen (D : ℕ → ℕ → ℕ) (s : Blade.DMWF.Shape) (j : ℕ) (t t' : List ℕ)
    (hinj : ∀ a b i k, (j ≤ a ∧ a < j + s.length) → (j ≤ b ∧ b < j + s.length) →
      D a i = D b k → a = b ∧ i = k)
    (ht : t ∈ enumShape s) (ht' : t' ∈ enumShape s)
    (hp : (svals D j s t).Perm (svals D j s t')) : t = t' := by
  induction s generalizing j t t' with
  | nil =>
    simp only [enumShape, List.mem_singleton] at ht ht'
    rw [ht, ht']
  | cons c s ih =>
    obtain ⟨t1, t2, rfl, h1, h2⟩ := enumShape_cons_inv c s t ht
    obtain ⟨t1', t2', rfl, h1', h2'⟩ := enumShape_cons_inv c s t' ht'
    rw [svals_cons D j c s t1 t2 (enum_elem_length _ _ _ _ h1),
      svals_cons D j c s t1' t2' (enum_elem_length _ _ _ _ h1')] at hp
    rw [List.length_cons] at hinj
    have hin : ∀ (tt : List ℕ) (x : ℕ), x ∈ tt.map (D j) → ∃ i, x = D j i := by
      intro tt x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact ⟨i, rfl⟩
    have hout : ∀ (tt : List ℕ) (x : ℕ), x ∈ svals D (j + 1) s tt → ¬∃ i, x = D j i := by
      rintro tt x hx ⟨i, rfl⟩
      obtain ⟨a, k, ha, e⟩ := svals_in D s _ _ _ hx
      have := (hinj j a i k (by omega) (by omega) e).1
      omega
    obtain ⟨hp1, hp2⟩ := perm_app_split (fun x => ∃ i, x = D j i) _ _ _ _ (hin t1) (hin t1')
      (hout t2) (hout t2') hp
    rw [canon_perm_eq _ _ _ _ _ (enum_sound _ _ _ _ h1) (enum_sound _ _ _ _ h1')
        (perm_map_inj (D j) (fun i k e => (hinj j j i k (by omega) (by omega) e).2) _ _ hp1),
      ih (j + 1) t2 t2' (fun a b i k ha hb e => hinj a b i k (by omega) (by omega) e) h2 h2' hp2]

/-- BladeAttain.v `mR`: the rank of the meet. -/
def mR (s : Blade.DMWF.Shape) : ℕ := arity s

/-- BladeAttain.v `mlab`: the kernel's blocks, by position. -/
def mlab (s : Blade.DMWF.Shape) (kb : ℕ → ℕ) (p : ℕ) : ℕ := kb (sgrp 0 s p)

/-- BladeAttain.v `marr`: the binding, by position. -/
def marr (s : Blade.DMWF.Shape) (arr : ℕ → ℕ) (p : ℕ) : ℕ := arr (sgrp 0 s p)

/-- BladeAttain.v `margs`: the call site; position `p` reads array `marr p` at the cell's index
`p`. -/
def margs (s : Blade.DMWF.Shape) (arr : ℕ → ℕ) (D : ℕ → ℕ → ℕ) (t : List ℕ) : ℕ → ℕ :=
  fun p => D (marr s arr p) (t.getD p 0)

/-- BladeAttain.v `margs_is_Out`. -/
theorem margs_is_Out (s : Blade.DMWF.Shape) (arr : ℕ → ℕ) (D : ℕ → ℕ → ℕ)
    (f : (ℕ → ℕ) → ℕ) (t : List ℕ) :
    f (margs s arr D t) = Out f (marr s arr) D (fun p => t.getD p 0) := rfl

/-- BladeAttain.v `mD`: the data of record `j`, tagged with its kernel block. -/
def mD (kb arr : ℕ → ℕ) (D : ℕ → ℕ → ℕ) (j i : ℕ) : ℕ := cD (kb j) (D (arr j) i)

/-- BladeAttain.v `ltab_margs`: the tagged tabulation of a cell's argument tuple is a `svals`. -/
theorem ltab_margs (s : Blade.DMWF.Shape) (kb arr : ℕ → ℕ) (D : ℕ → ℕ → ℕ) (t : List ℕ)
    (hd : sdense s t) :
    ltab (mR s) (mlab s kb) (margs s arr D t) = svals (mD kb arr D) 0 s t := by
  rw [← tab_nth_r (svals (mD kb arr D) 0 s t) 0 (mR s) (svals_length _ s 0 t hd)]
  exact tab_congr (mR s) _ _ fun p hp => (svals_nth (mD kb arr D) s 0 t p hd hp).symm

/-- BladeAttain.v `mD_inj`. -/
theorem mD_inj (s : Blade.DMWF.Shape) (kb arr : ℕ → ℕ) (D : ℕ → ℕ → ℕ)
    (meet_inj : ∀ a b, a < s.length → b < s.length → kb a = kb b → arr a = arr b → a = b)
    (D_gen : ∀ a b i k, a < s.length → b < s.length → D (arr a) i = D (arr b) k →
      arr a = arr b ∧ i = k) (a b i k : ℕ) (ha : 0 ≤ a ∧ a < 0 + s.length)
    (hb : 0 ≤ b ∧ b < 0 + s.length) (e : mD kb arr D a i = mD kb arr D b k) : a = b ∧ i = k := by
  obtain ⟨e1, e2⟩ := cD_inj2 _ _ _ _ e
  obtain ⟨e3, e4⟩ := D_gen a b i k (by omega) (by omega) e2
  exact ⟨meet_inj a b (by omega) (by omega) e1 e3, e4⟩

/-- BladeAttain.v `mcls_inj`. -/
theorem mcls_inj (s : Blade.DMWF.Shape) (kb arr : ℕ → ℕ) (D : ℕ → ℕ → ℕ)
    (meet_inj : ∀ a b, a < s.length → b < s.length → kb a = kb b → arr a = arr b → a = b)
    (D_gen : ∀ a b i k, a < s.length → b < s.length → D (arr a) i = D (arr b) k →
      arr a = arr b ∧ i = k) (t t' : List ℕ) (ht : t ∈ enumShape s) (ht' : t' ∈ enumShape s)
    (e : lcls (mR s) (mlab s kb) (margs s arr D t) =
      lcls (mR s) (mlab s kb) (margs s arr D t')) : t = t' := by
  rw [lcls, lcls, ltab_margs s kb arr D t (enumShape_dense s t ht),
    ltab_margs s kb arr D t' (enumShape_dense s t' ht')] at e
  exact svals_sep_gen (mD kb arr D) s 0 t t' (mD_inj s kb arr D meet_inj D_gen) ht ht'
    (perm_of_isort_eq _ _ e)

/-- BladeAttain.v `meet_perturbable`. -/
theorem meet_perturbable (s : Blade.DMWF.Shape) (kb arr : ℕ → ℕ) (D : ℕ → ℕ → ℕ)
    (x : List ℕ) :
    perturbable (lcls (mR s) (mlab s kb)) (Klab (mR s) (mlab s kb)) (margs s arr D) x := by
  refine ⟨fun k v => if lcls (mR s) (mlab s kb) v = lcls (mR s) (mlab s kb) (margs s arr D x)
    then k v + 1 else k v, ?_, ?_, ?_⟩
  · intro k hk
    refine Klcls_Klab _ _ _ fun v v' e => ?_
    simp only [e, Klab_Klcls _ _ k hk v v' e]
  · intro k v hne
    simp [hne]
  · intro k
    simp

/-- BladeAttain.v `meet_lower_bound` (T1 at `G = H ∩ Stab` for a proper `H`): the card of the meet
is forced. -/
theorem meet_lower_bound (s : Blade.DMWF.Shape) (kb arr : ℕ → ℕ) (D : ℕ → ℕ → ℕ)
    (meet_inj : ∀ a b, a < s.length → b < s.length → kb a = kb b → arr a = arr b → a = b)
    (D_gen : ∀ a b i k, a < s.length → b < s.length → D (arr a) i = D (arr b) k →
      arr a = arr b ∧ i = k) {O : Type} (out : O → List ℕ → ℕ) (P : prog (ℕ → ℕ) ℕ O)
    (hcor : ∀ f, Klab (mR s) (mlab s kb) f → ∀ t, t ∈ enumShape s →
      out (run P f) t = f (margs s arr D t))
    (f : (ℕ → ℕ) → ℕ) (hf : Klab (mR s) (mlab s kb) f) : shapeCard s ≤ (trace P f).length := by
  rw [shapeCard_is_length]
  exact orbit_lower_bound (lcls (mR s) (mlab s kb)) (Klab (mR s) (mlab s kb)) (margs s arr D) out
    (enumShape s) P
    ((enumShape_NoDup s).map_on fun x hx y hy e =>
      mcls_inj s kb arr D meet_inj D_gen x y hx hy e)
    (fun x _ => meet_perturbable s kb arr D x) hcor f hf

/-- BladeAttain.v `meet_storage_bound` (T1'): the same count bounds any opaque-cell store. -/
theorem meet_storage_bound (s : Blade.DMWF.Shape) (kb arr : ℕ → ℕ) (D : ℕ → ℕ → ℕ)
    (meet_inj : ∀ a b, a < s.length → b < s.length → kb a = kb b → arr a = arr b → a = b)
    (D_gen : ∀ a b i k, a < s.length → b < s.length → D (arr a) i = D (arr b) k →
      arr a = arr b ∧ i = k) (cells : List (ℕ → ℕ)) (acc : List ℕ → ℕ)
    (hread : ∀ f, Klab (mR s) (mlab s kb) f → ∀ t, t ∈ enumShape s →
      (cells.map f).getD (acc t) 0 = f (margs s arr D t)) : shapeCard s ≤ cells.length := by
  rw [shapeCard_is_length]
  exact orbit_storage_bound (lcls (mR s) (mlab s kb)) (Klab (mR s) (mlab s kb)) (margs s arr D)
    (enumShape s) cells acc 0 (fun _ => 0) (Klcls_Klab _ _ _ fun _ _ _ => rfl)
    ((enumShape_NoDup s).map_on fun x hx y hy e =>
      mcls_inj s kb arr D meet_inj D_gen x y hx hy e)
    (fun x _ => meet_perturbable s kb arr D x) hread

/-- BladeAttain.v `meet_prog`: the object's program over the meet. -/
def meet_prog (s : Blade.DMWF.Shape) (arr : ℕ → ℕ) (D : ℕ → ℕ → ℕ) :
    prog (ℕ → ℕ) ℕ (List ℕ) :=
  ask_all ((enumShape s).map (margs s arr D)) []

/-- BladeAttain.v `meet_out`: read a dense cell at its blockwise canonical form. -/
def meet_out (s : Blade.DMWF.Shape) (o t : List ℕ) : ℕ :=
  o.getD (index_of (scanon s t) (enumShape s)) 0

/-- BladeAttain.v `meet_attained` (T2): the object's program over the meet attains the bound and
serves every dense cell. -/
theorem meet_attained (s : Blade.DMWF.Shape) (kb arr : ℕ → ℕ) (D : ℕ → ℕ → ℕ) :
    (∀ f, Klab (mR s) (mlab s kb) f → ∀ t, sdense s t →
        meet_out s (run (meet_prog s arr D) f) t = f (margs s arr D t)) ∧
      (∀ f, (trace (meet_prog s arr D) f).length = shapeCard s) := by
  constructor
  · intro f hf t hd
    unfold meet_out meet_prog
    rw [ask_all_run, List.reverse_nil, List.nil_append, List.map_map]
    have hin := scanon_in s t hd
    refine (nth_index_of (f ∘ margs s arr D) 0 _ _ hin).trans ?_
    refine Klab_Klcls _ _ f hf _ _ ?_
    rw [lcls, lcls, ltab_margs s kb arr D _ (enumShape_dense s _ hin), ltab_margs s kb arr D t hd]
    exact isort_respects _ _ (scanon_vals _ s 0 t hd)
  · intro f
    rw [meet_prog, ask_all_trace, List.length_map, shapeCard_is_length]

/-- BladeAttain.v `meet_prog_is_object_prog`: the attaining program is the object's program, read
through the binding. -/
theorem meet_prog_is_object_prog (s : Blade.DMWF.Shape) (arr : ℕ → ℕ) (D : ℕ → ℕ → ℕ)
    (f : (ℕ → ℕ) → ℕ) :
    run (meet_prog s arr D) f = run (object_prog s) (fun t => f (margs s arr D t)) ∧
      trace (meet_prog s arr D) f =
        (trace (object_prog s) (fun t => f (margs s arr D t))).map (margs s arr D) := by
  constructor
  · rw [meet_prog, ask_all_run, object_prog_run, veval, List.reverse_nil, List.nil_append,
      List.map_map]
    rfl
  · rw [meet_prog, ask_all_trace, object_prog_trace]

/-- BladeAttain.v `uniform_optimality_meet`. -/
theorem uniform_optimality_meet (s : Blade.DMWF.Shape) (kb arr : ℕ → ℕ) (D : ℕ → ℕ → ℕ)
    (meet_inj : ∀ a b, a < s.length → b < s.length → kb a = kb b → arr a = arr b → a = b)
    (D_gen : ∀ a b i k, a < s.length → b < s.length → D (arr a) i = D (arr b) k →
      arr a = arr b ∧ i = k) {O : Type} (out : O → List ℕ → ℕ) (P : prog (ℕ → ℕ) ℕ O)
    (hcor : ∀ f, Klab (mR s) (mlab s kb) f → ∀ t, t ∈ enumShape s →
      out (run P f) t = f (margs s arr D t))
    (f : (ℕ → ℕ) → ℕ) (hf : Klab (mR s) (mlab s kb) f) :
    (trace (meet_prog s arr D) f).length ≤ (trace P f).length := by
  rw [(meet_attained s kb arr D).2 f]
  exact meet_lower_bound s kb arr D meet_inj D_gen out P hcor f hf

/-! ### Instance 1: the kernel cut alone -/

/-- BladeAttain.v `Kblock_meet`. -/
theorem Kblock_meet (bs : List ℕ) (n : ℕ) (f : (ℕ → ℕ) → ℕ) :
    Kblock bs f ↔ Klab (mR (bshape bs n)) (mlab (bshape bs n) fun j => j) f := by
  rw [Kblock, mR, arity_bshape]
  exact ⟨Klab_ext _ _ _ f fun p _ => (sgrp_bshape bs n p).symm,
    Klab_ext _ _ _ f fun p _ => sgrp_bshape bs n p⟩

/-- BladeAttain.v `bshape_length`. -/
theorem bshape_length (bs : List ℕ) (n : ℕ) : (bshape bs n).length = bs.length :=
  List.length_map _

/-- BladeAttain.v `sdense_bshape`. -/
theorem sdense_bshape (bs : List ℕ) (n : ℕ) (t : List ℕ) (hl : t.length = lsum bs)
    (hb : ∀ x, x ∈ t → x < n) : sdense (bshape bs n) t := by
  induction bs generalizing t with
  | nil => trivial
  | cons b bs ih =>
    have hl' : t.length = b + lsum bs := by simpa [lsum] using hl
    refine ⟨?_, fun x hx => ⟨Nat.zero_le x, hb x (List.mem_of_mem_take hx)⟩,
      ih _ ?_ fun x hx => hb x (List.mem_of_mem_drop hx)⟩
    · change (t.take b).length = b
      rw [List.length_take]
      omega
    · change (t.drop b).length = _
      rw [List.length_drop]
      omega

/-- BladeAttain.v `block_prog`. -/
def block_prog (bs : List ℕ) (dat : ℕ → ℕ) (n : ℕ) : prog (ℕ → ℕ) ℕ (List ℕ) :=
  meet_prog (bshape bs n) (fun _ => 0) (fun _ i => dat i)

/-- BladeAttain.v `block_out`. -/
def block_out (bs : List ℕ) (n : ℕ) : List ℕ → List ℕ → ℕ := meet_out (bshape bs n)

/-- BladeAttain.v `block_meet_inj`. -/
theorem block_meet_inj (bs : List ℕ) (n a b : ℕ) (_ha : a < (bshape bs n).length)
    (_hb : b < (bshape bs n).length) (e : (fun j : ℕ => j) a = (fun j : ℕ => j) b)
    (_e : (fun _ : ℕ => 0) a = (fun _ : ℕ => 0) b) : a = b := e

/-- BladeAttain.v `block_D_gen`. -/
theorem block_D_gen (bs : List ℕ) (dat : ℕ → ℕ) (dat_inj : ∀ i j, dat i = dat j → i = j)
    (n a b i k : ℕ) (_ha : a < (bshape bs n).length) (_hb : b < (bshape bs n).length)
    (e : (fun _ i => dat i : ℕ → ℕ → ℕ) ((fun _ : ℕ => 0) a) i =
      (fun _ i => dat i : ℕ → ℕ → ℕ) ((fun _ : ℕ => 0) b) k) :
    (fun _ : ℕ => 0) a = (fun _ : ℕ => 0) b ∧ i = k := ⟨rfl, dat_inj i k e⟩

/-- BladeAttain.v `block_lower_bound` (T1 for a proper subgroup). -/
theorem block_lower_bound (bs : List ℕ) (dat : ℕ → ℕ) (dat_inj : ∀ i j, dat i = dat j → i = j)
    (n : ℕ) {O : Type} (out : O → List ℕ → ℕ) (P : prog (ℕ → ℕ) ℕ O)
    (hcor : ∀ f, Kblock bs f → ∀ t, t ∈ enumShape (bshape bs n) →
      out (run P f) t = f (argsOf dat t))
    (f : (ℕ → ℕ) → ℕ) (hf : Kblock bs f) : shapeCard (bshape bs n) ≤ (trace P f).length :=
  meet_lower_bound (bshape bs n) (fun j => j) (fun _ => 0) (fun _ i => dat i)
    (block_meet_inj bs n) (block_D_gen bs dat dat_inj n) out P
    (fun k hk t ht => hcor k ((Kblock_meet bs n k).mpr hk) t ht) f ((Kblock_meet bs n f).mp hf)

/-- BladeAttain.v `block_attained` (T2): attained, serving every index tuple of the right length
over `[0, n)` by the blockwise sort. -/
theorem block_attained (bs : List ℕ) (dat : ℕ → ℕ) (n : ℕ) :
    (∀ f, Kblock bs f → ∀ t : List ℕ, t.length = lsum bs → (∀ x, x ∈ t → x < n) →
        block_out bs n (run (block_prog bs dat n) f) t = f (argsOf dat t)) ∧
      (∀ f, (trace (block_prog bs dat n) f).length = shapeCard (bshape bs n)) :=
  have h := meet_attained (bshape bs n) (fun j => j) (fun _ => 0) (fun _ i => dat i)
  ⟨fun f hf t hl hb => h.1 f ((Kblock_meet bs n f).mp hf) t (sdense_bshape bs n t hl hb), h.2⟩

/-- BladeAttain.v `uniform_optimality_block`. -/
theorem uniform_optimality_block (bs : List ℕ) (dat : ℕ → ℕ)
    (dat_inj : ∀ i j, dat i = dat j → i = j) (n : ℕ) {O : Type} (out : O → List ℕ → ℕ)
    (P : prog (ℕ → ℕ) ℕ O)
    (hcor : ∀ f, Kblock bs f → ∀ t, t ∈ enumShape (bshape bs n) →
      out (run P f) t = f (argsOf dat t))
    (f : (ℕ → ℕ) → ℕ) (hf : Kblock bs f) :
    (trace (block_prog bs dat n) f).length ≤ (trace P f).length := by
  rw [(block_attained bs dat n).2 f]
  exact block_lower_bound bs dat dat_inj n out P hcor f hf

/-- BladeAttain.v `uniform_optimality_block_nat`: closed, the identity is generic data for one
array. -/
theorem uniform_optimality_block_nat (bs : List ℕ) (n : ℕ) {O : Type} (out : O → List ℕ → ℕ)
    (P : prog (ℕ → ℕ) ℕ O)
    (hcor : ∀ f, Kblock bs f → ∀ t, t ∈ enumShape (bshape bs n) →
      out (run P f) t = f (argsOf (fun i => i) t))
    (f : (ℕ → ℕ) → ℕ) (hf : Kblock bs f) :
    (bs.map fun b => C (n + b - 1) b).foldr (· * ·) 1 ≤ (trace P f).length ∧
      (trace (block_prog bs (fun i => i) n) f).length =
        (bs.map fun b => C (n + b - 1) b).foldr (· * ·) 1 := by
  rw [← bshape_card]
  exact ⟨block_lower_bound bs (fun i => i) (fun _ _ e => e) n out P hcor f hf,
    (block_attained bs (fun i => i) n).2 f⟩

/-! ### Instance 2: both cuts, closed -/

/-- BladeAttain.v `uniform_optimality_subgroup`: the meet with generic data. -/
theorem uniform_optimality_subgroup (s : Blade.DMWF.Shape) (kb arr : ℕ → ℕ)
    (hinj : ∀ a b, a < s.length → b < s.length → kb a = kb b → arr a = arr b → a = b)
    {O : Type} (out : O → List ℕ → ℕ) (P : prog (ℕ → ℕ) ℕ O)
    (hcor : ∀ f, Klab (mR s) (mlab s kb) f → ∀ t, t ∈ enumShape s →
      out (run P f) t = f (margs s arr cD t))
    (f : (ℕ → ℕ) → ℕ) (hf : Klab (mR s) (mlab s kb) f) :
    shapeCard s ≤ (trace P f).length ∧
      (trace (meet_prog s arr cD) f).length = shapeCard s ∧
      (∀ t, sdense s t → meet_out s (run (meet_prog s arr cD) f) t = f (margs s arr cD t)) :=
  ⟨meet_lower_bound s kb arr cD hinj (fun _ _ _ _ _ _ e => cD_inj2 _ _ _ _ e) out P hcor f hf,
    (meet_attained s kb arr cD).2 f, (meet_attained s kb arr cD).1 f hf⟩

/-- BladeAttain.v `meet_full_kernel_is_Ksym`: the data cut alone. -/
theorem meet_full_kernel_is_Ksym (s : Blade.DMWF.Shape) (a : ℕ) (f : (ℕ → ℕ) → ℕ) :
    Klab (mR s) (mlab s fun _ => a) f ↔ Ksym (arity s) f :=
  Klab_const_is_Ksym (arity s) a f

/-- BladeAttain.v `margs_id_is_shargs`: with record `j` reading array `j`, the meet reads what the
Young nest of `BladeOptimal.v` reads. -/
theorem margs_id_is_shargs (D : ℕ → ℕ → ℕ) (s : Blade.DMWF.Shape) (t : List ℕ) (p : ℕ)
    (hd : sdense s t) (hp : p < arity s) : margs s (fun j => j) D t p = shargs D s t p :=
  (svals_nth D s 0 t p hd hp).symm

/-- BladeAttain.v `block_card_2_1`: blocks `[2, 1]` over `n = 4`. -/
theorem block_card_2_1 : shapeCard (bshape [2, 1] 4) = 40 := by decide

/-- BladeAttain.v `block_card_vs_sym_dense`: declared fully commutative, 20 cells; declared
nowhere, 64. -/
theorem block_card_vs_sym_dense :
    shapeCard (bshape [3] 4) = 20 ∧ shapeCard (bshape [1, 1, 1] 4) = 64 := by decide

/-- BladeAttain.v `meet_ex`: kernel blocks `[3, 2]` bound to `(A, A, B | B, B)`. -/
def meet_ex (n : ℕ) : Blade.DMWF.Shape := [⟨2, 0, n⟩, ⟨1, 0, n⟩, ⟨2, 0, n⟩]

/-- BladeAttain.v `meet_ex_kb`. -/
def meet_ex_kb : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | _ => 1

/-- BladeAttain.v `meet_ex_arr`. -/
def meet_ex_arr : ℕ → ℕ
  | 0 => 0
  | _ => 1

/-- BladeAttain.v `meet_ex_inj`. -/
theorem meet_ex_inj (n a b : ℕ) (ha : a < (meet_ex n).length) (hb : b < (meet_ex n).length)
    (e1 : meet_ex_kb a = meet_ex_kb b) (e2 : meet_ex_arr a = meet_ex_arr b) : a = b := by
  simp only [meet_ex, List.length_cons, List.length_nil] at ha hb
  interval_cases a <;> interval_cases b <;> simp_all [meet_ex_kb, meet_ex_arr]

/-- BladeAttain.v `meet_ex_card`. -/
theorem meet_ex_card : shapeCard (meet_ex 4) = 400 := by decide

/-- BladeAttain.v `meet_ex_law`: the law class of the meet example is the declared blocks
`[3, 2]`. -/
theorem meet_ex_law (n : ℕ) (f : (ℕ → ℕ) → ℕ) :
    Klab (mR (meet_ex n)) (mlab (meet_ex n) meet_ex_kb) f ↔ Kblock [3, 2] f := by
  have e : ∀ p, p < 5 → mlab (meet_ex n) meet_ex_kb p = blk [3, 2] p := by
    intro p hp
    interval_cases p <;> rfl
  exact ⟨Klab_ext 5 _ _ f e, Klab_ext 5 _ _ f fun p hp => (e p hp).symm⟩

/-- BladeAttain.v `meet_ex_forced`: 400 questions are forced there, and attained. -/
theorem meet_ex_forced {O : Type} (out : O → List ℕ → ℕ) (P : prog (ℕ → ℕ) ℕ O)
    (hcor : ∀ f, Kblock [3, 2] f → ∀ t, t ∈ enumShape (meet_ex 4) →
      out (run P f) t = f (margs (meet_ex 4) meet_ex_arr cD t))
    (f : (ℕ → ℕ) → ℕ) (hf : Kblock [3, 2] f) :
    400 ≤ (trace P f).length ∧
      (trace (meet_prog (meet_ex 4) meet_ex_arr cD) f).length = 400 := by
  obtain ⟨b1, b2, _⟩ := uniform_optimality_subgroup (meet_ex 4) meet_ex_kb meet_ex_arr
    (meet_ex_inj 4) out P (fun k hk => hcor k ((meet_ex_law 4 k).mp hk)) f
    ((meet_ex_law 4 f).mpr hf)
  rw [meet_ex_card] at b1 b2
  exact ⟨b1, b2⟩

/-! ### The surface rule agrees -/

/-- BladeAttain.v `rank1`: every operand of the binding is one rank-1 record. -/
def rank1 (b : List (ℕ × Blade.DMWF.Shape)) : Prop :=
  ∀ x, x ∈ b → ∃ c, x.2 = [c] ∧ c.ix_r = 1

/-- BladeAttain.v `rle_in`. -/
theorem rle_in (b : List (ℕ × Blade.DMWF.Shape)) (g : grp) (hg : g ∈ rle b) :
    (g.g_name, g.g_shape) ∈ b := by
  rw [← rle_expand b]
  exact List.mem_flatten.mpr ⟨expand g, List.mem_map_of_mem hg,
    List.mem_replicate.mpr ⟨rle_mult_pos b g hg, rfl⟩⟩

/-- BladeAttain.v `grank1`. -/
def grank1 (g : grp) : Prop := ∃ c, g.g_shape = [c] ∧ c.ix_r = 1

/-- BladeAttain.v `group_shape_rank1`. -/
theorem group_shape_rank1 (g : grp) (h : grank1 g) :
    ∃ c : IxRec, group_shape true g = [⟨g.g_mult, c.ix_l, c.ix_u⟩] := by
  obtain ⟨c, hs, hr⟩ := h
  exact ⟨c, group_shape_grouped true g c (by simp [grouped, hs, hr]) hs⟩

/-- BladeAttain.v `gshape`. -/
def gshape (gs : List grp) : Blade.DMWF.Shape := (gs.map (group_shape true)).flatten

/-- BladeAttain.v `gshape_facts`. -/
theorem gshape_facts (gs : List grp) (hr1 : ∀ g, g ∈ gs → grank1 g) :
    (gshape gs).length = gs.length ∧
      arity (gshape gs) = lsum (gs.map grp.g_mult) ∧
      ((gs.map expand).flatten).length = lsum (gs.map grp.g_mult) ∧
      (∀ p, p < lsum (gs.map grp.g_mult) →
        (((gs.map expand).flatten).getD p (0, [])).1 =
          (gs.getD (sgrp 0 (gshape gs) p) ⟨0, [], 0⟩).g_name) := by
  induction gs with
  | nil => exact ⟨rfl, rfl, rfl, fun p hp => absurd hp (Nat.not_lt_zero p)⟩
  | cons g gs ih =>
    obtain ⟨c, ec⟩ := group_shape_rank1 g (hr1 g (by simp))
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih fun g' hg' => hr1 g' (by simp [hg'])
    have es : gshape (g :: gs) = ⟨g.g_mult, c.ix_l, c.ix_u⟩ :: gshape gs := by
      rw [gshape, List.map_cons, List.flatten_cons, ec]
      rfl
    have lx : (expand g).length = g.g_mult := List.length_replicate
    have el : lsum ((g :: gs).map grp.g_mult) = g.g_mult + lsum (gs.map grp.g_mult) := by
      simp [lsum]
    rw [es, el, arity_cons, List.map_cons, List.flatten_cons, List.length_append, lx, ih3, ih2]
    refine ⟨by rw [List.length_cons, ih1, List.length_cons], rfl, rfl, fun p hp => ?_⟩
    rw [sgrp]
    split_ifs with h
    · have h' : p < g.g_mult := h
      rw [List.getD_append _ _ _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      simp [expand]
    · have h' : ¬p < g.g_mult := h
      rw [List.getD_append_right _ _ _ _ (by omega), lx, sgrp_shift, Nat.zero_add, Nat.add_comm 1]
      exact ih4 _ (by omega)

/-- BladeAttain.v `rle_length`. -/
theorem rle_length (b : List (ℕ × Blade.DMWF.Shape)) :
    b.length = lsum ((rle b).map grp.g_mult) := by
  conv_lhs => rw [← rle_expand b]
  rw [List.length_flatten, List.map_map]
  exact congrArg lsum (List.map_congr_left fun g _ => List.length_replicate)

/-- BladeAttain.v `sarr`: the array read by record `j` of `out_shape`, the name of identity group
`j`. -/
def sarr (b : List (ℕ × Blade.DMWF.Shape)) (j : ℕ) : ℕ := ((rle b).getD j ⟨0, [], 0⟩).g_name

/-- The identity groups of a rank-1 binding are rank 1. -/
theorem rle_grank1 (b : List (ℕ × Blade.DMWF.Shape)) (hr : rank1 b) (g : grp) (hg : g ∈ rle b) :
    grank1 g := hr _ (rle_in b g hg)

/-- BladeAttain.v `out_shape_reads`. -/
theorem out_shape_reads (b : List (ℕ × Blade.DMWF.Shape)) (hr : rank1 b) :
    arity (out_shape true b) = b.length ∧
      (∀ p, p < b.length → sarr b (sgrp 0 (out_shape true b) p) = (b.getD p (0, [])).1) := by
  obtain ⟨_, f2, _, f4⟩ := gshape_facts (rle b) (rle_grank1 b hr)
  rw [rle_expand, ← rle_length] at f4
  exact ⟨f2.trans (rle_length b).symm, fun p hp => (f4 p hp).symm⟩

/-- BladeAttain.v `out_shape_is_meet`: under `comm`, `out_shape` is the meet with a constant kernel
block, when the identity groups have pairwise distinct names. -/
theorem out_shape_is_meet (b : List (ℕ × Blade.DMWF.Shape)) (hr : rank1 b)
    (hnd : ((rle b).map grp.g_name).Nodup) :
    arity (out_shape true b) = b.length ∧
      (∀ a a', a < (out_shape true b).length → a' < (out_shape true b).length →
        (fun _ : ℕ => 0) a = (fun _ : ℕ => 0) a' → sarr b a = sarr b a' → a = a') ∧
      (∀ p, p < b.length → sarr b (sgrp 0 (out_shape true b) p) = (b.getD p (0, [])).1) := by
  obtain ⟨r1, r2⟩ := out_shape_reads b hr
  refine ⟨r1, fun a a' ha ha' _ e => ?_, r2⟩
  have hlen : (out_shape true b).length = (rle b).length :=
    (gshape_facts (rle b) (rle_grank1 b hr)).1
  rw [hlen] at ha ha'
  rw [sarr, sarr, List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ ha'] at e
  exact (hnd.getElem_inj_iff (hi := by simpa using ha) (hj := by simpa using ha')).mp
    (by simpa using e)

/-- BladeAttain.v `surface_comm_optimal`: the surface rule is optimal for bindings whose identity
groups have distinct names. -/
theorem surface_comm_optimal (f : kernel) (b : List (ℕ × Blade.DMWF.Shape)) (hwf : kwf f)
    (hc : f.k_comm = true) (ha : f.k_arity = b.length) (hr : rank1 b)
    (hnd : ((rle b).map grp.g_name).Nodup) {O : Type} (out : O → List ℕ → ℕ)
    (P : prog (ℕ → ℕ) ℕ O)
    (hcor : ∀ k, Ksym b.length k → ∀ t, t ∈ enumShape (out_shape true b) →
      out (run P k) t = k (margs (out_shape true b) (sarr b) cD t)) :
    shapeCard (out_shape true b) ≤ (trace P f.k_body).length ∧
      (trace (meet_prog (out_shape true b) (sarr b) cD) f.k_body).length =
        shapeCard (out_shape true b) ∧
      (∀ t, sdense (out_shape true b) t →
        meet_out (out_shape true b)
            (run (meet_prog (out_shape true b) (sarr b) cD) f.k_body) t =
          f.k_body (margs (out_shape true b) (sarr b) cD t)) ∧
      (∀ t p, p < b.length →
        margs (out_shape true b) (sarr b) cD t p = cD (b.getD p (0, [])).1 (t.getD p 0)) := by
  obtain ⟨a1, a2, a3⟩ := out_shape_is_meet b hr hnd
  have hlaw : ∀ k, Klab (mR (out_shape true b)) (mlab (out_shape true b) fun _ => 0) k ↔
      Ksym b.length k := fun k => by rw [meet_full_kernel_is_Ksym, a1]
  obtain ⟨b1, b2, b3⟩ := uniform_optimality_subgroup (out_shape true b) (fun _ => 0) (sarr b) a2
    out P (fun k hk => hcor k ((hlaw k).mp hk)) f.k_body
    ((hlaw f.k_body).mpr (ha ▸ kwf_Ksym f hwf hc))
  refine ⟨b1, b2, b3, fun t p hp => ?_⟩
  rw [margs, marr, a3 p hp]

/-- BladeAttain.v `vals_cantor`. -/
theorem vals_cantor (ro : ℕ → Arr ℕ) (b : List (ℕ × Blade.DMWF.Shape)) (hr : rank1 b)
    (hsh : ∀ x s, (x, s) ∈ b → (ro x).1 = s)
    (hdat : ∀ x s, (x, s) ∈ b → ∀ c, (ro x).2 c = cD x (c.headD 0)) (t : List ℕ) (p : ℕ)
    (hp : p < b.length) :
    (vals (as_of ro b) t).getD p 0 = cD (b.getD p (0, [])).1 (t.getD p 0) := by
  induction b generalizing t p with
  | nil => exact absurd hp (Nat.not_lt_zero p)
  | cons q b ih =>
    obtain ⟨x, s⟩ := q
    obtain ⟨c, hs, hc⟩ := hr (x, s) (by simp)
    simp only at hs
    subst hs
    have w : swidth (ro x).1 = 1 := by
      rw [hsh x [c] (by simp)]
      simp [swidth, hc]
    rw [as_of_cons, vals, w]
    cases p with
    | zero =>
      rw [List.getD_cons_zero, List.getD_cons_zero, hdat x [c] (by simp)]
      cases t <;> rfl
    | succ p =>
      rw [List.getD_cons_succ, List.getD_cons_succ,
        ih (fun y hy => hr y (by simp [hy])) (fun y s' h => hsh y s' (by simp [h]))
          (fun y s' h => hdat y s' (by simp [h])) _ p (by simpa using hp)]
      cases t <;> simp

/-- BladeAttain.v `surface_data_bridge`: with Cantor data, `apply_kernel` is the kernel at the call
site the bound quantifies over. -/
theorem surface_data_bridge (f : kernel) (ro : ℕ → Arr ℕ) (b : List (ℕ × Blade.DMWF.Shape))
    (t : List ℕ) (hwf : kwf f) (har : f.k_arity = b.length) (hr : rank1 b)
    (hsh : ∀ x s, (x, s) ∈ b → (ro x).1 = s)
    (hdat : ∀ x s, (x, s) ∈ b → ∀ c, (ro x).2 c = cD x (c.headD 0)) :
    apply_kernel f (as_of ro b) t = f.k_body (margs (out_shape true b) (sarr b) cD t) := by
  refine hwf.1 _ _ fun p hp => ?_
  rw [har] at hp
  rw [vals_cantor ro b hr hsh hdat t p hp, margs, marr, (out_shape_reads b hr).2 p hp]

/-- BladeAttain.v `surface_den_is_call_site`: the denotation of a well-typed application in a
Cantor-data environment is the kernel at the call site of `surface_comm_optimal`. -/
theorem surface_den_is_call_site (G : tenv) (rho : venv) (xs : List ℕ) (f : kernel)
    (s' : Blade.DMWF.Shape) (b : List (ℕ × Blade.DMWF.Shape)) (hok : env_ok G rho)
    (ht : has_ty G (.EAppM (.EMethod xs) f) (.TComp s')) (hb : bind_names G xs = some b)
    (hr : rank1 b) (hdat : ∀ x s, (x, s) ∈ b → ∀ c, (rd rho x).2 c = cD x (c.headD 0))
    (t : List ℕ) :
    (den rho (.EAppM (.EMethod xs) f)).2 t =
      f.k_body (margs (out_shape true b) (sarr b) cD t) := by
  obtain ⟨b', hb', hwf, har, _⟩ := ty_appM_method _ _ _ _ ht
  obtain rfl : b = b' := Option.some.inj (hb.symm.trans hb')
  simp only [den, bind_arrs_as_of G rho xs b hok hb]
  exact surface_data_bridge f (rd rho) b t hwf har hr (binding_shapes G rho xs b hok hb) hdat

/-- BladeAttain.v `dense_rank1_facts`. -/
theorem dense_rank1_facts (b : List (ℕ × Blade.DMWF.Shape)) (hr : rank1 b) :
    (dense_shape b).length = b.length ∧ arity (dense_shape b) = b.length ∧
      (∀ p, p < b.length → sgrp 0 (dense_shape b) p = p) := by
  induction b with
  | nil => exact ⟨rfl, rfl, fun p hp => absurd hp (Nat.not_lt_zero p)⟩
  | cons q b ih =>
    obtain ⟨x, s⟩ := q
    obtain ⟨c, hs, hc⟩ := hr (x, s) (by simp)
    simp only at hs
    subst hs
    obtain ⟨i1, i2, i3⟩ := ih fun y hy => hr y (by simp [hy])
    have e : dense_shape ((x, [c]) :: b) = c :: dense_shape b := rfl
    rw [e, arity_cons, List.length_cons, i1, i2, hc, List.length_cons]
    refine ⟨rfl, Nat.add_comm _ _, fun p hp => ?_⟩
    rw [sgrp, hc]
    split_ifs with h
    · omega
    · rw [sgrp_shift, i3 _ (by omega)]
      omega

/-- BladeAttain.v `surface_nocomm_optimal`: without `comm` the dense shape is forced, and attained,
for the class of all local kernels. -/
theorem surface_nocomm_optimal (b : List (ℕ × Blade.DMWF.Shape)) (hr : rank1 b) {O : Type}
    (out : O → List ℕ → ℕ) (P : prog (ℕ → ℕ) ℕ O)
    (hcor : ∀ k : (ℕ → ℕ) → ℕ,
      (∀ v v' : ℕ → ℕ, (∀ p, p < b.length → v p = v' p) → k v = k v') →
      ∀ t, t ∈ enumShape (out_shape false b) →
        out (run P k) t =
          k (margs (out_shape false b) (fun j => (b.getD j (0, [])).1) cD t))
    (f : (ℕ → ℕ) → ℕ)
    (hf : ∀ v v' : ℕ → ℕ, (∀ p, p < b.length → v p = v' p) → f v = f v') :
    out_shape false b = dense_shape b ∧
      shapeCard (dense_shape b) ≤ (trace P f).length ∧
      (trace (meet_prog (dense_shape b) (fun j => (b.getD j (0, [])).1) cD) f).length =
        shapeCard (dense_shape b) ∧
      (∀ t, sdense (dense_shape b) t →
        meet_out (dense_shape b)
            (run (meet_prog (dense_shape b) (fun j => (b.getD j (0, [])).1) cD) f) t =
          f (margs (dense_shape b) (fun j => (b.getD j (0, [])).1) cD t)) := by
  rw [comm_license_needed] at *
  obtain ⟨_, d2, d3⟩ := dense_rank1_facts b hr
  have hlaw : ∀ k : (ℕ → ℕ) → ℕ, Klab (mR (dense_shape b)) (mlab (dense_shape b) fun j => j) k ↔
      ∀ v v' : ℕ → ℕ, (∀ p, p < b.length → v p = v' p) → k v = k v' := by
    intro k
    rw [mR, d2]
    refine ⟨fun h => h.1, fun hloc => ⟨hloc, fun s s' hp hl v => hloc _ _ fun p hq => ?_⟩⟩
    have := hl p hq
    simp only [mlab] at this
    rw [d3 p hq, d3 (s p) (hp.1 p hq)] at this
    rw [this]
  exact ⟨rfl, uniform_optimality_subgroup (dense_shape b) (fun j => j)
    (fun j => (b.getD j (0, [])).1) (fun _ _ _ _ e _ => e) out P
    (fun k hk => hcor k ((hlaw k).mp hk)) f ((hlaw f).mpr hf)⟩

/-! ### The boundary of the surface rule: `(A, B, A)` -/

/-- BladeAttain.v `aba_args`. -/
def aba_args (t : List ℕ) : ℕ → ℕ :=
  fun p => cD (match p with | 1 => 1 | _ => 0) (t.getD p 0)

/-- BladeAttain.v `aba_cell`: the reordered call. -/
def aba_cell (c : List ℕ) : List ℕ := [c.getD 0 0, c.getD 2 0, c.getD 1 0]

/-- BladeAttain.v `aba_prog`. -/
def aba_prog (n : ℕ) : prog (ℕ → ℕ) ℕ (List ℕ) :=
  ask_all ((enumShape [⟨2, 0, n⟩, ⟨1, 0, n⟩]).map fun c => aba_args (aba_cell c)) []

/-- BladeAttain.v `aba_out`. -/
def aba_out (n : ℕ) (o t : List ℕ) : ℕ :=
  o.getD (index_of (scanon [⟨2, 0, n⟩, ⟨1, 0, n⟩] (aba_cell t))
    (enumShape [⟨2, 0, n⟩, ⟨1, 0, n⟩])) 0

/-- The card of the meet `[2, 1]`. -/
theorem aba_card (n : ℕ) :
    shapeCard [(⟨2, 0, n⟩ : IxRec), ⟨1, 0, n⟩] = n * C (n + 1) 2 := by
  rw [shapeCard_binom]
  simp [Nat.mul_comm]

/-- BladeAttain.v `aba_beats_surface_rule`: the reordering program is correct on every dense cell
with `n * C(n + 1, 2)` questions, where the surface rule stores `n ^ 3` cells. -/
theorem aba_beats_surface_rule (n : ℕ) :
    (∀ f, Ksym 3 f → ∀ t : List ℕ, t.length = 3 → (∀ x, x ∈ t → x < n) →
        aba_out n (run (aba_prog n) f) t = f (aba_args t)) ∧
      (∀ f, (trace (aba_prog n) f).length = n * C (n + 1) 2) ∧
      shapeCard (out_shape true [(0, [⟨1, 0, n⟩]), (1, [⟨1, 0, n⟩]), (0, [⟨1, 0, n⟩])]) =
        n * (n * n) := by
  refine ⟨?_, fun f => ?_, ?_⟩
  · intro f hf t hl hb
    unfold aba_out aba_prog
    rw [ask_all_run, List.reverse_nil, List.nil_append, List.map_map]
    obtain ⟨i, j, k, rfl⟩ := List.length_eq_three.mp hl
    have hi : i < n := hb i (by simp)
    have hj : j < n := hb j (by simp)
    have hk : k < n := hb k (by simp)
    have hd : sdense [⟨2, 0, n⟩, ⟨1, 0, n⟩] (aba_cell [i, j, k]) := by
      simp [sdense, aba_cell, hi, hj, hk]
    refine (nth_index_of (f ∘ fun c => aba_args (aba_cell c)) 0 _ _ (scanon_in _ _ hd)).trans ?_
    refine Ksym_Kcls 3 f hf _ _ (isort_respects _ _ ?_)
    have es : scanon [⟨2, 0, n⟩, ⟨1, 0, n⟩] (aba_cell [i, j, k]) =
        if i ≤ k then [i, k, j] else [k, i, j] := by
      simp only [aba_cell, scanon, List.getD_cons_zero, List.getD_cons_succ, List.take, List.drop,
        isort, Optimal.insert]
      split_ifs <;> rfl
    rw [es]
    split_ifs
    · exact List.Perm.refl _
    · exact List.reverse_perm [cD 0 i, cD 1 j, cD 0 k]
  · rw [aba_prog, ask_all_trace, List.length_map, ← shapeCard_is_length, aba_card]
  · rw [aba_unlicensed, shapeCard_binom]
    simp

/-- BladeAttain.v `aba_gap_4`. -/
theorem aba_gap_4 : 4 * C (4 + 1) 2 = 40 ∧ 4 * (4 * 4) = 64 := by decide

/-- BladeAttain.v `C2_closed`. -/
theorem C2_closed (n : ℕ) : 2 * C (n + 1) 2 = n * (n + 1) := by
  have h := Nat.triangle_succ n
  have e : C (n + 1) 2 = (n + 1) * n / 2 := Nat.choose_two_right (n + 1)
  have hd : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
  rw [e, Nat.mul_comm (n + 1) n]
  exact Nat.mul_div_cancel' hd

/-- BladeAttain.v `aba_gap_strict`: the gap is strict for every `n ≥ 2`. -/
theorem aba_gap_strict (n : ℕ) (hn : 2 ≤ n) : n * C (n + 1) 2 < n * (n * n) := by
  have e := C2_closed n
  have h : C (n + 1) 2 < n * n := by nlinarith
  exact Nat.mul_lt_mul_of_pos_left h (by omega)

/-- BladeAttain.v `b_aba`: the binding `(A, B, A)`. -/
def b_aba (n : ℕ) : List (ℕ × Blade.DMWF.Shape) :=
  [(0, [⟨1, 0, n⟩]), (1, [⟨1, 0, n⟩]), (0, [⟨1, 0, n⟩])]

/-- BladeAttain.v `aba_args_is_call_site`. -/
theorem aba_args_is_call_site (n : ℕ) (t : List ℕ) (p : ℕ) (hp : p < 3) :
    aba_args t p = margs (out_shape true (b_aba n)) (sarr (b_aba n)) cD t p := by
  interval_cases p <;> rfl

/-- BladeAttain.v `aba_orbit_count_forced`: `n * C(n + 1, 2)` is forced for `(A, B, A)`. -/
theorem aba_orbit_count_forced (n : ℕ) {O : Type} (out : O → List ℕ → ℕ)
    (P : prog (ℕ → ℕ) ℕ O)
    (hcor : ∀ f, Ksym 3 f → ∀ t : List ℕ, t.length = 3 → (∀ x, x ∈ t → x < n) →
      out (run P f) t = f (aba_args t))
    (f : (ℕ → ℕ) → ℕ) (hf : Ksym 3 f) : n * C (n + 1) 2 ≤ (trace P f).length := by
  have hlaw : ∀ k, Klab (mR [⟨2, 0, n⟩, ⟨1, 0, n⟩]) (mlab [⟨2, 0, n⟩, ⟨1, 0, n⟩] fun _ => 0) k ↔
      Ksym 3 k := fun k => meet_full_kernel_is_Ksym [⟨2, 0, n⟩, ⟨1, 0, n⟩] 0 k
  rw [← aba_card]
  refine (uniform_optimality_subgroup [⟨2, 0, n⟩, ⟨1, 0, n⟩] (fun _ => 0) (fun j => j)
    (fun _ _ _ _ _ e => e) (fun o c => out o (aba_cell c)) P ?_ f ((hlaw f).mpr hf)).1
  intro k hk t ht
  have hk := (hlaw k).mp hk
  have hl : t.length = 3 := enumShape_tuple_length _ _ ht
  have hd := enumShape_dense _ _ ht
  obtain ⟨i, j, k', rfl⟩ := List.length_eq_three.mp hl
  simp only [sdense, List.take, List.drop, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hd
  rw [hcor k hk _ rfl (by simp [aba_cell]; omega)]
  refine Ksym_Kcls 3 k hk _ _ (isort_respects _ _ ?_)
  exact (List.Perm.swap (cD 0 j) (cD 1 k') []).cons (cD 0 i)

/-! ## Part B. The signed bound at general `r` -/

/-- BladeAttain.v `sw`: the transposition of positions `i` and `i + 1`. -/
def sw (i p : ℕ) : ℕ := if p = i then i + 1 else if p = i + 1 then i else p

/-- BladeAttain.v `Kalt`: local, and anti-invariant under every adjacent transposition below
`r`. -/
def Kalt (r : ℕ) (f : (ℕ → ℕ) → ℤ) : Prop :=
  (∀ v v' : ℕ → ℕ, (∀ p, p < r → v p = v' p) → f v = f v') ∧
    (∀ i, i + 1 < r → antiinvariant_under f (fun z => -z) (sw i))

/-- BladeAttain.v `sw_lo`. -/
theorem sw_lo (i p : ℕ) (h : p < i) : sw i p = p := by
  rw [sw, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- BladeAttain.v `sw_hi`. -/
theorem sw_hi (i p : ℕ) (h : i + 1 < p) : sw i p = p := by
  rw [sw, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- BladeAttain.v `sw_i`. -/
theorem sw_i (i : ℕ) : sw i i = i + 1 := ite_eq_left rfl

/-- BladeAttain.v `sw_Si`. -/
theorem sw_Si (i : ℕ) : sw i (i + 1) = i := by
  rw [sw, ite_eq_right (by omega), ite_eq_left rfl]

/-- BladeAttain.v `sw_invol`. -/
theorem sw_invol (i p : ℕ) : sw i (sw i p) = p := by
  simp only [sw]
  split_ifs <;> omega

/-- BladeAttain.v `sw_perm_pair`. -/
theorem sw_perm_pair (r i : ℕ) (hi : i + 1 < r) : perm_pair r (sw i) (sw i) := by
  have h : ∀ p, p < r → sw i p < r := by
    intro p hp
    rw [sw]
    split_ifs <;> omega
  exact ⟨h, h, fun p _ => sw_invol i p, fun p _ => sw_invol i p⟩

/-- The value of an alternating kernel at a swapped tuple. -/
theorem Kalt_sw {r : ℕ} {f : (ℕ → ℕ) → ℤ} (hf : Kalt r f) (i : ℕ) (hi : i + 1 < r) (v : ℕ → ℕ) :
    f (fun p => v (sw i p)) = -f v := hf.2 i hi v

/-- BladeAttain.v `alt_adjacent_zero`. -/
theorem alt_adjacent_zero (r : ℕ) (f : (ℕ → ℕ) → ℤ) (hf : Kalt r f) (v : ℕ → ℕ) (i : ℕ)
    (hi : i + 1 < r) (e : v i = v (i + 1)) : f v = 0 := by
  have h := Kalt_sw hf i hi v
  have hv : (fun p => v (sw i p)) = v := by
    funext p
    simp only [sw]
    split_ifs with h1 h2
    · rw [h1, e]
    · rw [h2, e]
    · rfl
  rw [hv] at h
  omega

/-- BladeAttain.v `alt_vanishes`: an alternating kernel vanishes on any tuple with two equal
entries. -/
theorem alt_vanishes (r : ℕ) (f : (ℕ → ℕ) → ℤ) (hf : Kalt r f) (v : ℕ → ℕ) (a b : ℕ)
    (hab : a < b ∧ b < r) (e : v a = v b) : f v = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, b = a + 1 + m := ⟨b - (a + 1), by omega⟩
  induction m generalizing v with
  | zero => exact alt_adjacent_zero r f hf v a hab.2 e
  | succ m ih =>
    have hw := ih (fun p => v (sw (a + 1 + m) p)) (by omega) (by
      rw [sw_lo _ a (by omega), sw_i]
      exact e)
    have h := Kalt_sw hf (a + 1 + m) (by omega) v
    omega

/-- BladeAttain.v `par`: the sign of a parity. -/
def par (m : ℕ) : ℤ := if m % 2 = 0 then 1 else -1

/-- BladeAttain.v `par_S`. -/
theorem par_S (m : ℕ) : par (m + 1) = -par m := by
  simp only [par]
  split_ifs <;> first | rfl | omega

/-- Bridge: `par m` is `(-1) ^ m`. -/
theorem par_eq_pow (m : ℕ) : par m = (-1) ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [par_S, ih, pow_succ, mul_neg_one]

/-- BladeAttain.v `par_add`. -/
theorem par_add (a b : ℕ) : par (a + b) = par a * par b := by
  rw [par_eq_pow, par_eq_pow, par_eq_pow, pow_add]

/-- BladeAttain.v `par_nonzero`. -/
theorem par_nonzero (m : ℕ) : par m ≠ 0 := by
  rw [par]
  split_ifs <;> decide

/-- BladeAttain.v `cntlt`: how many entries lie below `x`. -/
def cntlt (x : ℕ) (l : List ℕ) : ℕ := (l.filter fun y => decide (y < x)).length

/-- BladeAttain.v `inv`: the inversion count. -/
def inv : List ℕ → ℕ
  | [] => 0
  | x :: l => cntlt x l + inv l

/-- BladeAttain.v `nodupb`: a duplicate test that computes. -/
def nodupb : List ℕ → Bool
  | [] => true
  | x :: l => !(l.any fun y => x == y) && nodupb l

/-- BladeAttain.v `nodupb_spec`. -/
theorem nodupb_spec (l : List ℕ) : nodupb l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [nodupb]
  | cons x l ih =>
    simp only [nodupb, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq, ih,
      List.nodup_cons]
    exact and_congr_left fun _ => ⟨fun h hx => h x hx rfl, fun h y hy e => h (e ▸ hy)⟩

/-- BladeAttain.v `sgn`: the sign of a list, 0 when an entry repeats. -/
def sgn (l : List ℕ) : ℤ := if nodupb l then par (inv l) else 0

/-- BladeAttain.v `cntlt_perm`. -/
theorem cntlt_perm (x : ℕ) (l l' : List ℕ) (h : l.Perm l') : cntlt x l = cntlt x l' :=
  (h.filter _).length_eq

/-- BladeAttain.v `par_flip`. -/
theorem par_flip (m m' : ℕ) (h : m = m' + 1 ∨ m' = m + 1) : par m = -par m' := by
  rcases h with rfl | rfl
  · exact par_S m'
  · rw [par_S, neg_neg]

/-- An adjacent swap is a permutation. -/
theorem swap_mid_perm (pre : List ℕ) (a b : ℕ) (post : List ℕ) :
    (pre ++ b :: a :: post).Perm (pre ++ a :: b :: post) :=
  (List.Perm.swap a b post).append_left pre

/-- BladeAttain.v `par_inv_swap`. -/
theorem par_inv_swap (pre : List ℕ) (a b : ℕ) (post : List ℕ) (hab : a ≠ b) :
    par (inv (pre ++ b :: a :: post)) = -par (inv (pre ++ a :: b :: post)) := by
  induction pre with
  | nil =>
    refine par_flip _ _ ?_
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · left
      simp only [List.nil_append, inv, cntlt, List.filter_cons, h, h.not_gt, decide_true,
        decide_false, ite_true, List.length_cons, Bool.false_eq_true, ite_false]
      omega
    · right
      simp only [List.nil_append, inv, cntlt, List.filter_cons, h, h.not_gt, decide_true,
        decide_false, ite_true, List.length_cons, Bool.false_eq_true, ite_false]
      omega
  | cons x pre ih =>
    rw [List.cons_append, List.cons_append, inv, inv, par_add, par_add, ih,
      cntlt_perm x _ _ (swap_mid_perm pre a b post), mul_neg]

/-- BladeAttain.v `sgn_swap`: the sign flips under every adjacent swap. -/
theorem sgn_swap (pre : List ℕ) (a b : ℕ) (post : List ℕ) :
    sgn (pre ++ b :: a :: post) = -sgn (pre ++ a :: b :: post) := by
  have hp := swap_mid_perm pre a b post
  simp only [sgn, nodupb_spec, hp.nodup_iff]
  split_ifs with h
  · refine par_inv_swap pre a b post ?_
    rintro rfl
    have := (List.nodup_append.mp h).2.1
    simp at this
  · rfl

/-- BladeAttain.v `tab_split`: a tabulation around an adjacent pair of positions. -/
theorem tab_split (r i : ℕ) (v : ℕ → ℕ) (hi : i + 1 < r) :
    tab r v = (List.range' 0 i).map v ++
      v i :: v (i + 1) :: (List.range' (i + 2) (r - (i + 2))).map v := by
  have e : List.range' 0 r =
      List.range' 0 i ++ i :: (i + 1) :: List.range' (i + 2) (r - (i + 2)) := by
    conv_lhs => rw [show r = i + (r - (i + 2) + 1 + 1) by omega, ← List.range'_append_1]
    rw [Nat.zero_add, List.range'_succ, List.range'_succ]
  rw [tab, e, List.map_append, List.map_cons, List.map_cons]

/-- BladeAttain.v `tab_sw`. -/
theorem tab_sw (r i : ℕ) (v : ℕ → ℕ) (hi : i + 1 < r) :
    tab r (fun p => v (sw i p)) = (List.range' 0 i).map v ++
      v (i + 1) :: v i :: (List.range' (i + 2) (r - (i + 2))).map v := by
  rw [tab_split r i _ hi, sw_i, sw_Si]
  congr 1
  · refine List.map_congr_left fun p hp => ?_
    have := List.mem_range'_1.mp hp
    rw [sw_lo i p (by omega)]
  · congr 2
    refine List.map_congr_left fun p hp => ?_
    have := List.mem_range'_1.mp hp
    rw [sw_hi i p (by omega)]

/-- BladeAttain.v `sgn_tab_sw`. -/
theorem sgn_tab_sw (r i : ℕ) (v : ℕ → ℕ) (hi : i + 1 < r) :
    sgn (tab r fun p => v (sw i p)) = -sgn (tab r v) := by
  rw [tab_sw r i v hi, tab_split r i v hi]
  exact sgn_swap _ _ _ _

/-- BladeAttain.v `strict`: the strict enumeration, `BladeArrow.v`'s antisymmetric arrow. -/
def strict (n r : ℕ) : List (List ℕ) := enumA (anti_heads n) anti_step r 0

/-- BladeAttain.v `enumA_anti_cons`. -/
theorem enumA_anti_cons (n r l : ℕ) (hl : l < n) :
    enumA (anti_heads n) anti_step (r + 1) l =
      (enumA (anti_heads n) anti_step r (l + 1)).map (List.cons l) ++
        enumA (anti_heads n) anti_step (r + 1) (l + 1) := by
  rw [enumA, enumA, anti_heads, anti_heads, show n - l = n - (l + 1) + 1 by omega,
    List.range'_succ, List.flatMap_cons]
  rfl

/-- BladeAttain.v `strict_length_gen`. -/
theorem strict_length_gen (n k r l : ℕ) (hk : n - l = k) :
    (enumA (anti_heads n) anti_step r l).length = C k r := by
  induction k generalizing r l with
  | zero =>
    cases r with
    | zero => rfl
    | succ r =>
      rw [enumA, anti_heads, hk]
      rfl
  | succ k ih =>
    cases r with
    | zero => simp [enumA]
    | succ r =>
      rw [enumA_anti_cons n r l (by omega), List.length_append, List.length_map,
        ih r (l + 1) (by omega), ih (r + 1) (l + 1) (by omega)]
      exact (Nat.choose_succ_succ k r).symm

/-- BladeAttain.v `strict_length`. -/
theorem strict_length (n r : ℕ) : (strict n r).length = C n r := strict_length_gen n n r 0 rfl

/-- BladeAttain.v `scanonical_canonical`. -/
theorem scanonical_canonical (u r l : ℕ) (t : List ℕ) (h : scanonical u r l t) :
    canonical r l u t := by
  induction r generalizing l t with
  | zero =>
    cases t with
    | nil => trivial
    | cons i t => exact h.elim
  | succ r ih =>
    cases t with
    | nil => exact h.elim
    | cons i t => exact ⟨h.1, canonical_weaken r (i + 1) i u t (ih _ _ h.2) (by omega)⟩

/-- BladeAttain.v `scanonical_bounds`. -/
theorem scanonical_bounds (u r l : ℕ) (t : List ℕ) (h : scanonical u r l t) (x : ℕ)
    (hx : x ∈ t) : l ≤ x ∧ x < u :=
  have hc := scanonical_canonical u r l t h
  ⟨canonical_lb r l u t hc x hx, canonical_ub r l u t hc x hx⟩

/-- BladeAttain.v `scanonical_NoDup`. -/
theorem scanonical_NoDup (u r l : ℕ) (t : List ℕ) (h : scanonical u r l t) : t.Nodup := by
  induction r generalizing l t with
  | zero =>
    cases t with
    | nil => exact List.nodup_nil
    | cons i t => exact h.elim
  | succ r ih =>
    cases t with
    | nil => exact h.elim
    | cons i t =>
      refine List.nodup_cons.mpr ⟨fun hin => ?_, ih _ _ h.2⟩
      have := (scanonical_bounds u r (i + 1) t h.2 i hin).1
      omega

/-- BladeAttain.v `scanonical_length`. -/
theorem scanonical_length (u r l : ℕ) (t : List ℕ) (h : scanonical u r l t) : t.length = r :=
  canonical_length r l u t (scanonical_canonical u r l t h)

/-- BladeAttain.v `ins_sw`: the adjacent swaps one insertion performs. -/
def ins_sw (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: l => if x ≤ y then 0 else ins_sw x l + 1

/-- BladeAttain.v `isort_sw`: the adjacent swaps insertion sort performs. -/
def isort_sw : List ℕ → ℕ
  | [] => 0
  | x :: l => ins_sw x (isort l) + isort_sw l

/-- BladeAttain.v `nondecr_cons`. -/
theorem nondecr_cons (y : ℕ) (L : List ℕ) (hL : nondecr L)
    (h : ∀ a L', L = a :: L' → y ≤ a) : nondecr (y :: L) := by
  cases L with
  | nil => trivial
  | cons a L' => exact ⟨h a L' rfl, hL⟩

/-- Bridge: `nondecr` is pairwise `≤`. -/
theorem nondecr_iff_pairwise (l : List ℕ) : nondecr l ↔ l.Pairwise (· ≤ ·) := by
  induction l with
  | nil => exact ⟨fun _ => List.Pairwise.nil, fun _ => trivial⟩
  | cons x l ih =>
    rw [List.pairwise_cons, ← ih]
    exact ⟨fun h => ⟨nondecr_lb x l h, nondecr_tail x l h⟩,
      fun h => nondecr_cons x l h.2 fun a L' e => h.1 a (by simp [e])⟩

/-- BladeAttain.v `insert_nondecr`. -/
theorem insert_nondecr (x : ℕ) (s : List ℕ) (h : nondecr s) : nondecr (Optimal.insert x s) := by
  rw [nondecr_iff_pairwise] at h ⊢
  rw [insert_eq_orderedInsert]
  exact h.orderedInsert x

/-- BladeAttain.v `isort_nondecr`. -/
theorem isort_nondecr (l : List ℕ) : nondecr (isort l) :=
  (nondecr_iff_pairwise _).mpr (isort_pairwise l)

/-- BladeAttain.v `ins_sw_cnt`. -/
theorem ins_sw_cnt (x : ℕ) (s : List ℕ) (h : nondecr s) : ins_sw x s = cntlt x s := by
  induction s with
  | nil => rfl
  | cons y s ih =>
    rw [ins_sw, cntlt, List.filter_cons]
    split_ifs with h1 h2 h2
    · have := of_decide_eq_true h2
      omega
    · have e : s.filter (fun z => decide (z < x)) = [] :=
        List.filter_eq_nil_iff.mpr fun z hz => by
          have := nondecr_lb y s h z hz
          simp only [decide_eq_true_eq]
          omega
      rw [e, List.length_nil]
    · rw [ih (nondecr_tail y s h), List.length_cons, cntlt]
    · exact absurd (decide_eq_true (by omega : y < x)) h2

/-- BladeAttain.v `isort_sw_inv`: the swap count of insertion sort is the inversion count. -/
theorem isort_sw_inv (l : List ℕ) : isort_sw l = inv l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [isort_sw, inv, ih, ins_sw_cnt x _ (isort_nondecr l), cntlt_perm x _ _ (isort_perm l)]

/-- BladeAttain.v `nth_sw_mid`: `nth` around an adjacent swap in the middle of a list. -/
theorem nth_sw_mid (pre : List ℕ) (a b : ℕ) (post : List ℕ) (p : ℕ) :
    (pre ++ a :: b :: post).getD (sw pre.length p) 0 = (pre ++ b :: a :: post).getD p 0 := by
  rcases Nat.lt_or_ge p pre.length with h | h
  · rw [sw_lo _ _ h, List.getD_append _ _ _ _ h, List.getD_append _ _ _ _ h]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [List.getD_append_right _ _ _ _ h, Nat.add_sub_cancel_left]
    match m with
    | 0 =>
      rw [Nat.add_zero, sw_i, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
      rfl
    | 1 =>
      rw [sw_Si, List.getD_append_right _ _ _ _ (by omega), Nat.sub_self]
      rfl
    | m + 2 =>
      rw [sw_hi _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
        Nat.add_sub_cancel_left]
      rfl

/-- BladeAttain.v `FL`: the kernel at the tuple a list names. -/
def FL (f : (ℕ → ℕ) → ℤ) (g : ℕ → ℕ) (l : List ℕ) : ℤ := f fun p => g (l.getD p 0)

/-- BladeAttain.v `FL_swap`. -/
theorem FL_swap (r : ℕ) (f : (ℕ → ℕ) → ℤ) (hf : Kalt r f) (g : ℕ → ℕ) (pre : List ℕ) (a b : ℕ)
    (post : List ℕ) (hl : (pre ++ a :: b :: post).length = r) :
    FL f g (pre ++ b :: a :: post) = -FL f g (pre ++ a :: b :: post) := by
  rw [List.length_append, List.length_cons, List.length_cons] at hl
  have h := Kalt_sw hf pre.length (by omega) fun p => g ((pre ++ a :: b :: post).getD p 0)
  simp only [nth_sw_mid] at h
  exact h

/-- BladeAttain.v `FL_insert`. -/
theorem FL_insert (r : ℕ) (f : (ℕ → ℕ) → ℤ) (hf : Kalt r f) (g : ℕ → ℕ) (x : ℕ)
    (l pre : List ℕ) (hl : (pre ++ x :: l).length = r) :
    FL f g (pre ++ x :: l) = par (ins_sw x l) * FL f g (pre ++ Optimal.insert x l) := by
  induction l generalizing pre with
  | nil => exact (one_mul _).symm
  | cons y l ih =>
    rw [ins_sw, Optimal.insert]
    split_ifs
    · exact (one_mul _).symm
    · have h1 := FL_swap r f hf g pre y x l (by simpa using hl)
      have h2 := ih (pre ++ [y]) (by simpa using hl)
      simp only [List.append_assoc, List.singleton_append] at h2
      rw [h1, h2, par_S, neg_mul]

/-- BladeAttain.v `FL_isort`. -/
theorem FL_isort (r : ℕ) (f : (ℕ → ℕ) → ℤ) (hf : Kalt r f) (g : ℕ → ℕ) (l pre : List ℕ)
    (hl : (pre ++ l).length = r) :
    FL f g (pre ++ l) = par (isort_sw l) * FL f g (pre ++ isort l) := by
  induction l generalizing pre with
  | nil => exact (one_mul _).symm
  | cons x l ih =>
    have h := ih (pre ++ [x]) (by simpa using hl)
    simp only [List.append_assoc, List.singleton_append] at h
    rw [h, FL_insert r f hf g x (isort l) pre (by simpa [isort_length] using hl), isort_sw, isort,
      par_add]
    ring

/-- BladeAttain.v `alt_sort_sign`: an alternating kernel at any tuple is the inversion sign times
its value at the sorted tuple. -/
theorem alt_sort_sign (r : ℕ) (f : (ℕ → ℕ) → ℤ) (hf : Kalt r f) (g : ℕ → ℕ) (l : List ℕ)
    (hl : l.length = r) : FL f g l = par (inv l) * FL f g (isort l) := by
  rw [← isort_sw_inv]
  exact FL_isort r f hf g l [] hl

/-- BladeAttain.v `strict_of_sorted`. -/
theorem strict_of_sorted (u : ℕ) (t : List ℕ) (l : ℕ) (hs : nondecr t) (hn : t.Nodup)
    (hb : ∀ x, x ∈ t → l ≤ x ∧ x < u) : scanonical u t.length l t := by
  induction t generalizing l with
  | nil => trivial
  | cons i t ih =>
    obtain ⟨hni, hn'⟩ := List.nodup_cons.mp hn
    refine ⟨hb i (by simp), ih (i + 1) (nondecr_tail i t hs) hn' fun x hx => ?_⟩
    have h1 := nondecr_lb i t hs x hx
    have h2 : i ≠ x := fun e => hni (e ▸ hx)
    exact ⟨by omega, (hb x (by simp [hx])).2⟩

/-- BladeAttain.v `not_NoDup_dup`. -/
theorem not_NoDup_dup (l : List ℕ) (h : ¬l.Nodup) :
    ∃ a b, (a < b ∧ b < l.length) ∧ l.getD a 0 = l.getD b 0 := by
  rw [List.nodup_iff_getElem?_ne_getElem?] at h
  push Not at h
  obtain ⟨a, b, hab, hb, e⟩ := h
  exact ⟨a, b, ⟨hab, hb⟩, by rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, e]⟩

/-- The classes of the strict cells are pairwise distinct. -/
theorem strict_classes_nodup (r : ℕ) (dat : ℕ → ℕ) (dat_inj : ∀ i j, dat i = dat j → i = j)
    (n : ℕ) : ((strict n r).map fun x => scls r (argsOf dat x)).Nodup :=
  (antisym_enum_NoDup n r 0).map_on fun x hx y hy e =>
    scls_args_inj r dat dat_inj n x y (scanonical_canonical _ _ _ _ (antisym_enum_sound _ _ _ _ hx))
      (scanonical_canonical _ _ _ _ (antisym_enum_sound _ _ _ _ hy)) e

/-- BladeAttain.v `alt_perturbable`: the class of a strict tuple can be perturbed by the inversion
sign. -/
theorem alt_perturbable (r : ℕ) (dat : ℕ → ℕ) (dat_inj : ∀ i j, dat i = dat j → i = j)
    (n : ℕ) (x : List ℕ) (hx : x ∈ strict n r) :
    perturbable (scls r) (Kalt r) (argsOf dat) x := by
  have hx := antisym_enum_sound _ _ _ _ hx
  refine ⟨fun k v => k v + if scls r v = scls r (argsOf dat x) then sgn (tab r v) else 0,
    ?_, ?_, ?_⟩
  · rintro k ⟨hloc, hanti⟩
    refine ⟨fun v v' hv => ?_, fun i hi v => ?_⟩
    · simp only [hloc v v' hv, scls_local r v v' hv, tab_congr r v v' hv]
    · simp only [scls_perm r (sw i) (sw i) (sw_perm_pair r i hi) v, sgn_tab_sw r i v hi,
        hanti i hi v]
      split_ifs <;> omega
  · intro k v hne
    simp [hne]
  · intro k
    have hn : (x.map dat).Nodup :=
      (scanonical_NoDup _ _ _ _ hx).map fun a b e => dat_inj a b e
    have hs : sgn (tab r (argsOf dat x)) ≠ 0 := by
      rw [tab_argsOf r dat x (scanonical_length _ _ _ _ hx), sgn,
        ite_eq_left ((nodupb_spec _).mpr hn)]
      exact par_nonzero _
    simpa using hs

/-- BladeAttain.v `antisym_lower_bound_r` (T1, signed, general `r`): `C(n, r)` queries are
forced. -/
theorem antisym_lower_bound_r (r : ℕ) (dat : ℕ → ℕ) (dat_inj : ∀ i j, dat i = dat j → i = j)
    (n : ℕ) {O : Type} (out : O → List ℕ → ℤ) (P : prog (ℕ → ℕ) ℤ O)
    (hcor : ∀ f, Kalt r f → ∀ x, x ∈ strict n r → out (run P f) x = f (argsOf dat x))
    (f : (ℕ → ℕ) → ℤ) (hf : Kalt r f) : C n r ≤ (trace P f).length := by
  rw [← strict_length]
  exact orbit_lower_bound (scls r) (Kalt r) (argsOf dat) out (strict n r) P
    (strict_classes_nodup r dat dat_inj n) (alt_perturbable r dat dat_inj n) hcor f hf

/-- BladeAttain.v `antisym_storage_bound_r` (T1', signed): the same count bounds any opaque-cell
store. -/
theorem antisym_storage_bound_r (r : ℕ) (dat : ℕ → ℕ) (dat_inj : ∀ i j, dat i = dat j → i = j)
    (n : ℕ) (cells : List (ℕ → ℕ)) (acc : List ℕ → ℕ)
    (hread : ∀ f, Kalt r f → ∀ x, x ∈ strict n r →
      (cells.map f).getD (acc x) 0 = f (argsOf dat x)) : C n r ≤ cells.length := by
  rw [← strict_length]
  exact orbit_storage_bound (scls r) (Kalt r) (argsOf dat) (strict n r) cells acc 0 (fun _ => 0)
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩ (strict_classes_nodup r dat dat_inj n)
    (alt_perturbable r dat dat_inj n) hread

/-- BladeAttain.v `alt_prog`: ask every strict tuple. -/
def alt_prog (r : ℕ) (dat : ℕ → ℕ) (n : ℕ) : prog (ℕ → ℕ) ℤ (List ℤ) :=
  ask_all ((strict n r).map (argsOf dat)) []

/-- BladeAttain.v `alt_out`: sort the index tuple, look it up, multiply by the parity of its
inversions; a repeated index is 0. -/
def alt_out (r n : ℕ) (o : List ℤ) (ix : List ℕ) : ℤ :=
  if nodupb ix then par (inv ix) * o.getD (index_of (isort ix) (strict n r)) 0 else 0

/-- BladeAttain.v `antisym_attained_r` (T2, signed, general `r`): the strict enumeration attains
the bound and serves every cell of the dense box. -/
theorem antisym_attained_r (r : ℕ) (dat : ℕ → ℕ) (n : ℕ) :
    (∀ f, Kalt r f → ∀ ix : List ℕ, ix.length = r → (∀ x, x ∈ ix → x < n) →
        alt_out r n (run (alt_prog r dat n) f) ix = f (argsOf dat ix)) ∧
      (∀ f, (trace (alt_prog r dat n) f).length = C n r) := by
  constructor
  · intro f hf ix hl hb
    unfold alt_out alt_prog
    rw [ask_all_run, List.reverse_nil, List.nil_append, List.map_map]
    split_ifs with h
    · have hn := (nodupb_spec ix).mp h
      have hin : isort ix ∈ strict n r := by
        refine antisym_enum_complete _ _ _ _ ?_
        have hs := strict_of_sorted n (isort ix) 0 (isort_nondecr ix)
          ((isort_perm ix).nodup_iff.mp hn)
          fun x hx => ⟨Nat.zero_le x, hb x ((isort_perm ix).mem_iff.mpr hx)⟩
        rwa [isort_length, hl] at hs
      rw [nth_index_of (f ∘ argsOf dat) 0 _ _ hin]
      exact (alt_sort_sign r f hf dat ix hl).symm
    · obtain ⟨a, b, hab, e⟩ := not_NoDup_dup ix fun hn => h ((nodupb_spec ix).mpr hn)
      exact (alt_vanishes r f hf (argsOf dat ix) a b ⟨hab.1, by omega⟩
        (congrArg dat e)).symm
  · intro f
    rw [alt_prog, ask_all_trace, List.length_map, strict_length]

/-- BladeAttain.v `uniform_optimality_alt`. -/
theorem uniform_optimality_alt (r : ℕ) (dat : ℕ → ℕ) (dat_inj : ∀ i j, dat i = dat j → i = j)
    (n : ℕ) {O : Type} (out : O → List ℕ → ℤ) (P : prog (ℕ → ℕ) ℤ O)
    (hcor : ∀ f, Kalt r f → ∀ x, x ∈ strict n r → out (run P f) x = f (argsOf dat x))
    (f : (ℕ → ℕ) → ℤ) (hf : Kalt r f) :
    (trace (alt_prog r dat n) f).length ≤ (trace P f).length := by
  rw [(antisym_attained_r r dat n).2 f]
  exact antisym_lower_bound_r r dat dat_inj n out P hcor f hf

/-- BladeAttain.v `uniform_optimality_alt_nat`: closed, the identity is generic data. -/
theorem uniform_optimality_alt_nat (r n : ℕ) {O : Type} (out : O → List ℕ → ℤ)
    (P : prog (ℕ → ℕ) ℤ O)
    (hcor : ∀ f, Kalt r f → ∀ x, x ∈ strict n r →
      out (run P f) x = f (argsOf (fun i => i) x))
    (f : (ℕ → ℕ) → ℤ) (hf : Kalt r f) :
    C n r ≤ (trace P f).length ∧ (trace (alt_prog r (fun i => i) n) f).length = C n r :=
  ⟨antisym_lower_bound_r r (fun i => i) (fun _ _ e => e) n out P hcor f hf,
    (antisym_attained_r r (fun i => i) n).2 f⟩

/-- BladeAttain.v `Kalt_2_is_Kanti`: at `r = 2` the alternating class is `BladeOptimal.v`'s
`Kanti`. -/
theorem Kalt_2_is_Kanti (f : (ℕ → ℕ) → ℤ) : Kalt 2 f ↔ Kanti f := by
  constructor
  · intro hf
    refine ⟨fun v v' e0 e1 => hf.1 v v' fun p hp => ?_, fun v => ?_⟩
    · interval_cases p
      · exact e0
      · exact e1
    · refine (hf.1 _ (fun p => v (sw 0 p)) fun p hp => ?_).trans (Kalt_sw hf 0 (by omega) v)
      interval_cases p <;> rfl
  · intro hf
    refine ⟨fun v v' h => hf.1 v v' (h 0 (by omega)) (h 1 (by omega)), fun i hi v => ?_⟩
    obtain rfl : i = 0 := by omega
    exact (hf.1 _ (fun p => v (swap p)) rfl rfl).trans (hf.2 v)

/-- BladeAttain.v `seq_canonical`. -/
theorem seq_canonical (r l : ℕ) : canonical r l (l + r) (List.range' l r) := by
  induction r generalizing l with
  | zero => trivial
  | succ r ih =>
    refine ⟨⟨Nat.le_refl l, by omega⟩, canonical_weaken r (l + 1) l _ _ ?_ (by omega)⟩
    have h := ih (l + 1)
    rwa [show l + 1 + r = l + (r + 1) by omega] at h

/-- BladeAttain.v `nth_map_seq`. -/
theorem nth_map_seq (s : ℕ → ℕ) (r p : ℕ) (hp : p < r) :
    ((List.range' 0 r).map s).getD p 0 = s p := nth_tab r s p hp

/-- BladeAttain.v `Kalt_sign_character`: `Kalt` is the sign character on every position
permutation. -/
theorem Kalt_sign_character (r : ℕ) (f : (ℕ → ℕ) → ℤ) (hf : Kalt r f) (s s' : ℕ → ℕ)
    (hp : perm_pair r s s') (v : ℕ → ℕ) :
    f (fun p => v (s p)) = par (inv ((List.range' 0 r).map s)) * f v := by
  have h := alt_sort_sign r f hf v ((List.range' 0 r).map s) (by simp)
  have hs : isort ((List.range' 0 r).map s) = List.range' 0 r := by
    rw [isort_respects _ _ (map_s_perm r s s' hp)]
    refine isort_canonical r 0 r _ ?_
    have hc := seq_canonical r 0
    rwa [Nat.zero_add] at hc
  rw [hs] at h
  have e1 : FL f v ((List.range' 0 r).map s) = f fun p => v (s p) :=
    hf.1 _ _ fun p hq => by rw [nth_map_seq s r p hq]
  have e2 : FL f v (List.range' 0 r) = f v := hf.1 _ _ fun p hq => by
    rw [List.getD_eq_getElem _ _ (by simpa using hq)]
    simp
  rwa [e1, e2] at h

/-! ### Members of the classes -/

/-- BladeAttain.v `fb`: commutative in positions `(0, 1)` and not with position 2. -/
def fb (v : ℕ → ℕ) : ℕ := (v 0 + v 1) * 1000 + v 2

/-- BladeAttain.v `fb_in_Kblock`. -/
theorem fb_in_Kblock : Kblock [2, 1] fb := by
  refine ⟨fun v v' h => ?_, fun s s' hp hl v => ?_⟩
  · change ∀ p, p < 3 → _ at h
    rw [fb, fb, h 0 (by omega), h 1 (by omega), h 2 (by omega)]
  · change perm_pair 3 s s' at hp
    change ∀ p, p < 3 → blk [2, 1] (s p) = blk [2, 1] p at hl
    obtain ⟨hs, _, hi, _⟩ := hp
    have b : ∀ q, q < 3 → blk [2, 1] q = if q < 2 then 0 else 1 := by
      intro q hq
      interval_cases q <;> rfl
    have h2 := hl 2 (by omega)
    have h1 := hl 1 (by omega)
    have h0 := hl 0 (by omega)
    rw [b _ (hs 2 (by omega)), b 2 (by omega)] at h2
    rw [b _ (hs 1 (by omega)), b 1 (by omega)] at h1
    rw [b _ (hs 0 (by omega)), b 0 (by omega)] at h0
    have s2 := hs 2 (by omega)
    have hne : s 0 ≠ s 1 := by
      intro e
      have i0 := hi 0 (by omega)
      rw [e, hi 1 (by omega)] at i0
      omega
    have e2 : s 2 = 2 := by split_ifs at h2 <;> omega
    have e0 : s 0 < 2 := by split_ifs at h0 <;> omega
    have e1 : s 1 < 2 := by split_ifs at h1 <;> omega
    rw [fb, fb, e2]
    have : (s 0 = 0 ∧ s 1 = 1) ∨ (s 0 = 1 ∧ s 1 = 0) := by omega
    rcases this with ⟨e, e'⟩ | ⟨e, e'⟩
    · rw [e, e']
    · rw [e, e', Nat.add_comm (v 1)]

/-- BladeAttain.v `fb_not_Ksym`. -/
theorem fb_not_Ksym : ¬Ksym 3 fb := by
  intro h
  have := h.2 (sw 1) (sw 1) (sw_perm_pair 3 1 (by omega)) fun p => p
  revert this
  decide

/-- BladeAttain.v `vdm`: the Vandermonde product at `r = 3`. -/
def vdm (v : ℕ → ℕ) : ℤ :=
  (((v 1 : ℤ) - (v 0 : ℤ)) * ((v 2 : ℤ) - (v 0 : ℤ))) * ((v 2 : ℤ) - (v 1 : ℤ))

/-- BladeAttain.v `vdm_in_Kalt`. -/
theorem vdm_in_Kalt : Kalt 3 vdm := by
  refine ⟨fun v v' h => ?_, fun i hi v => ?_⟩
  · rw [vdm, vdm, h 0 (by omega), h 1 (by omega), h 2 (by omega)]
  · have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp [vdm, sw] <;> ring

/-- BladeAttain.v `vdat`: non-monotone data. -/
def vdat : ℕ → ℕ
  | 0 => 7
  | 1 => 2
  | 2 => 9
  | _ => 4

/-- BladeAttain.v `alt_read_pin`: the signed read computes, for an odd order, an even order and a
repeated index. -/
theorem alt_read_pin :
    alt_out 3 4 (run (alt_prog 3 vdat 4) vdm) [2, 0, 3] = vdm (argsOf vdat [2, 0, 3]) ∧
      vdm (argsOf vdat [2, 0, 3]) = -30 ∧
      alt_out 3 4 (run (alt_prog 3 vdat 4) vdm) [3, 0, 1] = vdm (argsOf vdat [3, 0, 1]) ∧
      alt_out 3 4 (run (alt_prog 3 vdat 4) vdm) [1, 3, 1] = 0 ∧
      vdm (argsOf vdat [1, 3, 1]) = 0 := by decide

/-- BladeAttain.v `C_5_3`. -/
theorem C_5_3 : C 5 3 = 10 := by decide

/-- BladeAttain.v `strict_5_3`. -/
theorem strict_5_3 : (strict 5 3).length = 10 := by decide

end Blade.Attain
