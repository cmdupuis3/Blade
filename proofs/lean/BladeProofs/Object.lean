module

public import Mathlib
public import BladeProofs.DMWF
public import BladeProofs.Shape
public import BladeProofs.TrinityAsym
public import BladeProofs.Binomial
public import BladeProofs.Compute
public import BladeProofs.Monad
public import BladeProofs.MixedRadix
public import BladeProofs.Optimal

@[expose] public section

/-!
# BladeObject.v: the one model, the DMWF is the quotient

The feedback of the double metamorphism enumerates exactly one representative of every orbit of
the symmetric group on the dense box; blockwise, for shapes, of the Young action. Arrays live on
that transversal and every read canonicalizes first; as an oracle program the object asks one
question per orbit, and no correct program asks fewer.

Encoding: `Forall P t` is `∀ x, x ∈ t → P x`; `fold_right Nat.mul 1` is `List.prod`; `firstn` and
`skipn` are `List.take` and `List.drop`. The list helpers `firstn_app_exact` and
`skipn_app_exact` are Lean core's `List.take_left'` and `List.drop_left'`.
-/

namespace Blade.Object

open Blade.DMWF Blade.Shape Blade.TrinityAsym Blade.Binomial Blade.Compute Blade.Monad
  Blade.MixedRadix Blade.Optimal

/-! ## Part A. The dense box and the sorted characterization of the DMWF -/

/-- BladeObject.v `dense_tuple`: `r` indices, each in `[l, u)`, in any order. -/
def dense_tuple (r l u : ℕ) (t : List ℕ) : Prop :=
  t.length = r ∧ ∀ x, x ∈ t → l ≤ x ∧ x < u

/-- BladeObject.v `box`: the dense box `[l, u)^r`, enumerated. -/
def box : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | r + 1, l, u => (List.range' l (u - l)).flatMap fun i => (box r l u).map (List.cons i)

/-- BladeObject.v `box_spec`. -/
theorem box_spec (r l u : ℕ) (t : List ℕ) : t ∈ box r l u ↔ dense_tuple r l u t := by
  induction r generalizing t with
  | zero =>
    simp only [box, List.mem_singleton, dense_tuple]
    constructor
    · rintro rfl
      simp
    · rintro ⟨h, _⟩
      exact List.length_eq_zero_iff.mp h
  | succ r ih =>
    simp only [box, List.mem_flatMap, List.mem_map, List.mem_range'_1]
    constructor
    · rintro ⟨i, hi, t', ht', rfl⟩
      obtain ⟨hl, hf⟩ := (ih t').mp ht'
      refine ⟨by simp [hl], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact hf x hx
    · rintro ⟨hl, hf⟩
      cases t with
      | nil => simp at hl
      | cons i t' =>
        have hi := hf i (by simp)
        exact ⟨i, by omega, t', (ih t').mpr ⟨by simpa using hl, fun x hx => hf x (by simp [hx])⟩,
          rfl⟩

/-- BladeObject.v `box_NoDup`. -/
theorem box_NoDup (r l u : ℕ) : (box r l u).Nodup := by
  induction r with
  | zero => simp [box]
  | succ r ih =>
    rw [box, List.nodup_flatMap]
    refine ⟨fun i _ => ih.map List.cons_injective, ?_⟩
    refine List.Nodup.pairwise_of_forall_ne List.nodup_range' ?_
    intro a _ b _ hab
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro t ⟨ta, _, rfl⟩ ⟨tb, _, h⟩
    exact hab (List.cons.inj h).1.symm

/-- BladeObject.v `box_length`. -/
theorem box_length (r l u : ℕ) : (box r l u).length = (u - l) ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [box, List.length_flatMap, List.length_map, ih]
    rw [List.map_const', List.sum_replicate_nat, List.length_range', pow_succ, Nat.mul_comm]

/-- BladeObject.v `nondecr`: nondecreasing. -/
def nondecr : List ℕ → Prop
  | a :: b :: t => a ≤ b ∧ nondecr (b :: t)
  | _ => True

/-- BladeObject.v `nondecr_tail`. -/
theorem nondecr_tail (a : ℕ) (t : List ℕ) (h : nondecr (a :: t)) : nondecr t := by
  cases t with
  | nil => trivial
  | cons b t => exact h.2

/-- BladeObject.v `nondecr_lb`. -/
theorem nondecr_lb (a : ℕ) (t : List ℕ) (h : nondecr (a :: t)) : ∀ x, x ∈ t → a ≤ x := by
  induction t generalizing a with
  | nil => intro x hx; simp at hx
  | cons b t ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact Nat.le_trans h.1 (ih b h.2 x hx)

/-- BladeObject.v `canonical_iff_nondecr`: the DMWF's canonical tuples are exactly the dense
tuples that are nondecreasing. -/
theorem canonical_iff_nondecr (r l u : ℕ) (t : List ℕ) :
    canonical r l u t ↔ dense_tuple r l u t ∧ nondecr t := by
  induction r generalizing l t with
  | zero =>
    cases t with
    | nil => simp [canonical, dense_tuple, nondecr]
    | cons i t' => simp [canonical, dense_tuple]
  | succ r ih =>
    cases t with
    | nil => simp [canonical, dense_tuple]
    | cons i t' =>
      simp only [canonical, ih i t', dense_tuple]
      constructor
      · rintro ⟨hb, ⟨hl, hf⟩, hnd⟩
        refine ⟨⟨by simp [hl], fun x hx => ?_⟩, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact hb
          · have := hf x hx
            omega
        · cases t' with
          | nil => trivial
          | cons j t'' => exact ⟨(hf j (by simp)).1, hnd⟩
      · rintro ⟨⟨hl, hf⟩, hnd⟩
        exact ⟨hf i (by simp), ⟨by simpa using hl, fun x hx =>
          ⟨nondecr_lb i t' hnd x hx, (hf x (by simp [hx])).2⟩⟩, nondecr_tail i t' hnd⟩

/-! ## Part B. The transversal theorem: one representative per orbit -/

/-- BladeObject.v `dense_perm`: the box is closed under the action. -/
theorem dense_perm (r l u : ℕ) (t t' : List ℕ) (h : dense_tuple r l u t) (hp : t.Perm t') :
    dense_tuple r l u t' :=
  ⟨hp.length_eq.symm.trans h.1, fun x hx => h.2 x (hp.mem_iff.mpr hx)⟩

/-- BladeObject.v `isort_canonical_of_dense`. -/
theorem isort_canonical_of_dense (t : List ℕ) (l u : ℕ) (h : ∀ x, x ∈ t → l ≤ x ∧ x < u) :
    canonical t.length l u (isort t) :=
  isort_canon_gen l u t h

/-- BladeObject.v `enum_hits_every_orbit`: every dense tuple is a permutation of a canonical
one, its insertion sort. -/
theorem enum_hits_every_orbit (r l u : ℕ) (t : List ℕ) (h : dense_tuple r l u t) :
    isort t ∈ enum r l u ∧ t.Perm (isort t) := by
  obtain ⟨rfl, hf⟩ := h
  exact ⟨enum_complete _ _ _ _ (isort_canonical_of_dense t l u hf), isort_perm t⟩

/-- BladeObject.v `enum_hits_each_orbit_once`: two canonical tuples in one orbit are equal. -/
theorem enum_hits_each_orbit_once (r l u : ℕ) (c c' : List ℕ) (hc : c ∈ enum r l u)
    (hc' : c' ∈ enum r l u) (hp : c.Perm c') : c = c' :=
  canon_perm_eq r l u c c' (enum_sound _ _ _ _ hc) (enum_sound _ _ _ _ hc') hp

/-- BladeObject.v `isort_fibres_are_orbits`: the canonical-form map's fibres are exactly the
orbits. -/
theorem isort_fibres_are_orbits (t t' : List ℕ) : isort t = isort t' ↔ t.Perm t' :=
  ⟨perm_of_isort_eq t t', isort_respects t t'⟩

/-- BladeObject.v `enum_is_quotient`: the DMWF's enumeration is the image of the dense box under
the canonical-form map. -/
theorem enum_is_quotient (r l u : ℕ) (c : List ℕ) :
    c ∈ enum r l u ↔ ∃ t, t ∈ box r l u ∧ isort t = c := by
  constructor
  · intro hc
    have hc := enum_sound _ _ _ _ hc
    exact ⟨c, (box_spec _ _ _ _).mpr ((canonical_iff_nondecr r l u c).mp hc).1,
      isort_canonical r l u c hc⟩
  · rintro ⟨t, ht, rfl⟩
    exact (enum_hits_every_orbit r l u t ((box_spec _ _ _ _).mp ht)).1

/-- BladeObject.v `orbit_count`: the cardinality closed form counts orbits. -/
theorem orbit_count (r l u : ℕ) : (enum r l u).length = C (u - l + r - 1) r :=
  enum_length_binom r l u

/-! ## Part C. Shapes: the Young action permutes within each record's block -/

/-- BladeObject.v `shape_dense`: the dense box of a shape. -/
def shape_dense : Blade.DMWF.Shape → List ℕ → Prop
  | [], t => t = []
  | c :: s, t => dense_tuple c.ix_r c.ix_l c.ix_u (t.take c.ix_r) ∧ shape_dense s (t.drop c.ix_r)

/-- BladeObject.v `shape_box`: the same, enumerated. -/
def shape_box : Blade.DMWF.Shape → List (List ℕ)
  | [] => [[]]
  | c :: s => sprod (box c.ix_r c.ix_l c.ix_u) (shape_box s)

/-- BladeObject.v `block_perm`: the orbit relation of the Young action. -/
def block_perm : Blade.DMWF.Shape → List ℕ → List ℕ → Prop
  | [], t, t' => t = t'
  | c :: s, t, t' => (t.take c.ix_r).Perm (t'.take c.ix_r) ∧
      block_perm s (t.drop c.ix_r) (t'.drop c.ix_r)

/-- BladeObject.v `shape_box_spec`. -/
theorem shape_box_spec (s : Blade.DMWF.Shape) (t : List ℕ) : t ∈ shape_box s ↔ shape_dense s t := by
  induction s generalizing t with
  | nil => simp [shape_box, shape_dense]
  | cons c s ih =>
    rw [shape_box, in_sprod, shape_dense]
    constructor
    · rintro ⟨t1, t2, h1, h2, rfl⟩
      have h1 := (box_spec _ _ _ _).mp h1
      rw [List.take_left' h1.1, List.drop_left' h1.1]
      exact ⟨h1, (ih t2).mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨_, _, (box_spec _ _ _ _).mpr h1, (ih _).mpr h2, (List.take_append_drop _ t).symm⟩

/-- BladeObject.v `sprod_length`. -/
theorem sprod_length (l1 l2 : List (List ℕ)) : (sprod l1 l2).length = l1.length * l2.length := by
  simp [sprod, List.length_flatMap, List.map_const']

/-- BladeObject.v `shape_box_length`. -/
theorem shape_box_length (s : Blade.DMWF.Shape) :
    (shape_box s).length = (s.map fun c => (c.ix_u - c.ix_l) ^ c.ix_r).prod := by
  induction s with
  | nil => rfl
  | cons c s ih => rw [shape_box, sprod_length, box_length, ih, List.map_cons, List.prod_cons]

/-- BladeObject.v `canonical_dense`. -/
theorem canonical_dense (r l u : ℕ) (t : List ℕ) (h : canonical r l u t) : dense_tuple r l u t :=
  ((canonical_iff_nondecr r l u t).mp h).1

/-- BladeObject.v `enumShape_shape_dense`: canonical tuples of a shape are dense tuples of it. -/
theorem enumShape_shape_dense (s : Blade.DMWF.Shape) (t : List ℕ) (h : t ∈ enumShape s) :
    shape_dense s t := by
  induction s generalizing t with
  | nil => exact List.mem_singleton.mp h
  | cons c s ih =>
    obtain ⟨t1, t2, rfl, h1, h2⟩ := enumShape_cons_inv c s t h
    have hd := canonical_dense _ _ _ _ (enum_sound _ _ _ _ h1)
    rw [shape_dense, List.take_left' hd.1, List.drop_left' hd.1]
    exact ⟨hd, ih t2 h2⟩

/-- BladeObject.v `shape_dense_sdense`. -/
theorem shape_dense_sdense (s : Blade.DMWF.Shape) (t : List ℕ) (h : shape_dense s t) :
    sdense s t := by
  induction s generalizing t with
  | nil => trivial
  | cons c s ih => exact ⟨h.1.1, h.1.2, ih _ h.2⟩

/-- BladeObject.v `scanon_in_shape`: the blockwise canonical form lands in the transversal. -/
theorem scanon_in_shape (s : Blade.DMWF.Shape) (t : List ℕ) (h : shape_dense s t) :
    scanon s t ∈ enumShape s :=
  scanon_in s t (shape_dense_sdense s t h)

/-- BladeObject.v `scanon_block_perm`: and is in the tuple's orbit. -/
theorem scanon_block_perm (s : Blade.DMWF.Shape) (t : List ℕ) (h : shape_dense s t) :
    block_perm s t (scanon s t) := by
  induction s generalizing t with
  | nil => exact h
  | cons c s ih =>
    have hl : (isort (t.take c.ix_r)).length = c.ix_r := (isort_length _).trans h.1.1
    rw [block_perm, scanon, List.take_left' hl, List.drop_left' hl]
    exact ⟨isort_perm _, ih _ h.2⟩

/-- BladeObject.v `enumShape_hits_each_orbit_once`. -/
theorem enumShape_hits_each_orbit_once (s : Blade.DMWF.Shape) (c c' : List ℕ)
    (hc : c ∈ enumShape s) (hc' : c' ∈ enumShape s) (hp : block_perm s c c') : c = c' := by
  induction s generalizing c c' with
  | nil => exact hp
  | cons r s ih =>
    obtain ⟨t1, t2, rfl, h1, h2⟩ := enumShape_cons_inv r s c hc
    obtain ⟨t1', t2', rfl, h1', h2'⟩ := enumShape_cons_inv r s c' hc'
    have l1 := enum_elem_length _ _ _ _ h1
    have l1' := enum_elem_length _ _ _ _ h1'
    rw [block_perm, List.take_left' l1, List.drop_left' l1, List.take_left' l1',
      List.drop_left' l1'] at hp
    rw [enum_hits_each_orbit_once _ _ _ _ _ h1 h1' hp.1, ih t2 t2' h2 h2' hp.2]

/-- BladeObject.v `scanon_fixes`. -/
theorem scanon_fixes (s : Blade.DMWF.Shape) (c : List ℕ) (hc : c ∈ enumShape s) :
    scanon s c = c := by
  induction s generalizing c with
  | nil => simpa [enumShape, scanon, eq_comm] using hc
  | cons r s ih =>
    obtain ⟨t1, t2, rfl, h1, h2⟩ := enumShape_cons_inv r s c hc
    have l1 := enum_elem_length _ _ _ _ h1
    rw [scanon, List.take_left' l1, List.drop_left' l1,
      isort_canonical _ _ _ _ (enum_sound _ _ _ _ h1), ih t2 h2]

/-- BladeObject.v `block_perm_sym`. -/
theorem block_perm_sym (s : Blade.DMWF.Shape) (t t' : List ℕ) (h : block_perm s t t') :
    block_perm s t' t := by
  induction s generalizing t t' with
  | nil => exact Eq.symm h
  | cons c s ih => exact ⟨h.1.symm, ih _ _ h.2⟩

/-- BladeObject.v `block_perm_trans`. -/
theorem block_perm_trans (s : Blade.DMWF.Shape) (t t' t'' : List ℕ) (h : block_perm s t t')
    (h' : block_perm s t' t'') : block_perm s t t'' := by
  induction s generalizing t t' t'' with
  | nil => exact Eq.trans h h'
  | cons c s ih => exact ⟨h.1.trans h'.1, ih _ _ _ h.2 h'.2⟩

/-- BladeObject.v `block_perm_scanon_eq`. -/
theorem block_perm_scanon_eq (s : Blade.DMWF.Shape) (t t' : List ℕ) (h : block_perm s t t') :
    scanon s t = scanon s t' := by
  induction s generalizing t t' with
  | nil => rfl
  | cons c s ih => rw [scanon, scanon, isort_respects _ _ h.1, ih _ _ h.2]

/-- BladeObject.v `scanon_fibres_are_orbits`: the blockwise canonical form's fibres are exactly
the Young orbits. -/
theorem scanon_fibres_are_orbits (s : Blade.DMWF.Shape) (t t' : List ℕ) (hd : shape_dense s t)
    (hd' : shape_dense s t') : scanon s t = scanon s t' ↔ block_perm s t t' := by
  constructor
  · intro e
    refine block_perm_trans s _ _ _ (scanon_block_perm s t hd) ?_
    rw [e]
    exact block_perm_sym s _ _ (scanon_block_perm s t' hd')
  · exact block_perm_scanon_eq s t t'

/-- BladeObject.v `enumShape_is_quotient`: the quotient, for every shape. -/
theorem enumShape_is_quotient (s : Blade.DMWF.Shape) (c : List ℕ) :
    c ∈ enumShape s ↔ ∃ t, t ∈ shape_box s ∧ scanon s t = c := by
  constructor
  · intro hc
    exact ⟨c, (shape_box_spec s c).mpr (enumShape_shape_dense s c hc), scanon_fixes s c hc⟩
  · rintro ⟨t, ht, rfl⟩
    exact scanon_in_shape s t ((shape_box_spec s t).mp ht)

/-- BladeObject.v `shapeCard_is_orbit_count`: the orbit count of the Young action. -/
theorem shapeCard_is_orbit_count (s : Blade.DMWF.Shape) : shapeCard s = (enumShape s).length :=
  shapeCard_is_length s

/-! ## Part D. Arrays on the quotient -/

/-- BladeObject.v `qread`: the canonicalizing read, `A(3, 1) = A(1, 3)`. -/
def qread {U : Type} (A : Arr U) (t : List ℕ) : U := A.2 (scanon A.1 t)

/-- BladeObject.v `qread_invariant`: constant on orbits. -/
theorem qread_invariant {U : Type} (A : Arr U) (t t' : List ℕ) (hd : shape_dense A.1 t)
    (hd' : shape_dense A.1 t') (hp : block_perm A.1 t t') : qread A t = qread A t' :=
  congrArg A.2 ((scanon_fibres_are_orbits A.1 t t' hd hd').mpr hp)

/-- BladeObject.v `qread_fixes_transversal`. -/
theorem qread_fixes_transversal {U : Type} (A : Arr U) (c : List ℕ) (hc : c ∈ enumShape A.1) :
    qread A c = A.2 c :=
  congrArg A.2 (scanon_fixes A.1 c hc)

/-- BladeObject.v `qread_is_storage`: the read equals the lookup at the canonical tuple's
position in the materialized list. -/
theorem qread_is_storage {U : Type} (A : Arr U) (d : U) (t : List ℕ) (hd : shape_dense A.1 t) :
    (veval A).getD (index_of (scanon A.1 t) (enumShape A.1)) d = qread A t :=
  nth_index_of A.2 d _ _ (scanon_in_shape A.1 t hd)

/-- BladeObject.v `veval_one_per_orbit`: one cell per orbit. -/
theorem veval_one_per_orbit {U : Type} (A : Arr U) : (veval A).length = shapeCard A.1 := by
  rw [veval, List.length_map, shapeCard_is_length]

/-! ## Part E. The object as a program -/

/-- BladeObject.v `object_prog`: ask the kernel at every canonical tuple and nowhere else. -/
def object_prog {U : Type} (s : Blade.DMWF.Shape) : prog (List ℕ) U (List U) :=
  ask_all (enumShape s) []

/-- BladeObject.v `object_prog_run`: its result is the materialized semantics. -/
theorem object_prog_run {U : Type} (s : Blade.DMWF.Shape) (k : List ℕ → U) :
    run (object_prog s) k = veval (s, k) := by
  rw [object_prog, ask_all_run]
  rfl

/-- BladeObject.v `object_prog_trace`: its questions are the transversal. -/
theorem object_prog_trace {U : Type} (s : Blade.DMWF.Shape) (k : List ℕ → U) :
    trace (object_prog s) k = enumShape s :=
  ask_all_trace _ _ _

/-- BladeObject.v `object_work`: it asks exactly `shapeCard s` questions. -/
theorem object_work {U : Type} (s : Blade.DMWF.Shape) (k : List ℕ → U) :
    (trace (object_prog s) k).length = shapeCard s := by
  rw [object_prog_trace, shapeCard_is_length]

/-- BladeObject.v `young_prog_is_object_prog`: BladeOptimal's attaining program is the object's
program read through the data. -/
theorem young_prog_is_object_prog (D : ℕ → ℕ → ℕ) (s : Blade.DMWF.Shape) (f : (ℕ → ℕ) → ℕ) :
    run (young_prog D s) f = run (object_prog s) (fun t => f (shargs D s t)) ∧
      trace (young_prog D s) f =
        (trace (object_prog s) fun t => f (shargs D s t)).map (shargs D s) := by
  constructor
  · rw [young_prog, ask_all_run, object_prog_run, veval, List.map_map]
    rfl
  · rw [young_prog, ask_all_trace, object_prog_trace]

/-- BladeObject.v `object_is_optimal`: no program correct for every kernel in the law class asks
fewer questions than the object, and the object asks exactly as many as it has orbits. -/
theorem object_is_optimal (s : Blade.DMWF.Shape) {O : Type} (out : O → List ℕ → ℕ)
    (P : prog (ℕ → ℕ) ℕ O)
    (hcor : ∀ f, Ksym (arity s) f → ∀ t, t ∈ enumShape s → out (run P f) t = f (shargs cD s t))
    (f : (ℕ → ℕ) → ℕ) (hf : Ksym (arity s) f) :
    shapeCard s ≤ (trace P f).length ∧
      ∀ (U : Type) (k : List ℕ → U), (trace (object_prog s) k).length = shapeCard s :=
  ⟨(uniform_optimality_young_nat s out P hcor f hf).1, fun _ k => object_work s k⟩

end Blade.Object
