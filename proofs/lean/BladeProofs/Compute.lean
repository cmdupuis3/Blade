module

public import Mathlib
public import BladeProofs.DMWF
public import BladeProofs.Shape
public import BladeProofs.TrinityAsym
public import BladeProofs.Lowering

@[expose] public section

/-!
# BladeCompute.v: plans, values and evaluation

Encoding: Rocq's `nth i X d` is `X.getD i d`, `hd d t` is `t.headD d`, `firstn` is `List.take`,
`skipn` is `List.drop`. The section variables of `Apply2` and of the two `DeducedCommutativity`
sections are arguments.
-/

namespace Blade.Compute

open Blade.DMWF Blade.Shape Blade.TrinityAsym Blade.Lowering

/-- BladeCompute.v `seq_shift'`. -/
theorem seq_shift' (len start : ℕ) :
    (List.range' start len).map Nat.succ = List.range' (start + 1) len := by
  rw [List.range'_succ_left]

/-- BladeCompute.v `nth_seq_id`. -/
theorem nth_seq_id {U : Type} (d : U) (X : List U) :
    (List.range' 0 X.length).map (fun i => X.getD i d) = X := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    rw [List.length_cons, List.range'_succ, List.map_cons, Nat.zero_add,
      List.range'_succ_left, List.map_map]
    simpa [Function.comp_def] using ih

/-- BladeCompute.v `Arr`: a plan, a shape and a kernel on its tuples. -/
abbrev Arr (U : Type) : Type := Blade.DMWF.Shape × (List ℕ → U)

/-- BladeCompute.v `veval`: evaluation of a plan. -/
def veval {U : Type} (p : Arr U) : List U := (enumShape p.1).map p.2

/-- BladeCompute.v `pval`: a value as a rank-1 lookup plan. -/
def pval {U : Type} (d : U) (X : List U) : Arr U :=
  ([⟨1, 0, X.length⟩], fun t => X.getD (t.headD 0) d)

/-- BladeCompute.v `enumShape_single_eq`. -/
theorem enumShape_single_eq (c : IxRec) : enumShape [c] = enumIx c := by
  simp [enumShape]

/-- BladeCompute.v `enum1_singletons`. -/
theorem enum1_singletons (l u : ℕ) :
    enum 1 l u = (List.range' l (u - l)).map fun i => [i] := by
  simp [enum, List.map_eq_flatMap]

/-- BladeCompute.v `veval_pval`: evaluation after embedding is the identity (the checked core
of Theorem 2.1). -/
theorem veval_pval {U : Type} (d : U) (X : List U) : veval (pval d X) = X := by
  unfold veval pval
  simp only [enumShape_single_eq, enumIx, enum1_singletons, List.map_map, Nat.sub_zero]
  exact nth_seq_id d X

/-- BladeCompute.v `veval_not_injective`: evaluation forgets computational content
(Theorem 12.7's core). -/
theorem veval_not_injective : ∃ p q : Arr ℕ, p ≠ q ∧ veval p = veval q := by
  refine ⟨([⟨1, 0, 1⟩], fun _ => 0), ([⟨1, 0, 1⟩], fun t => t.headD 0), ?_, ?_⟩
  · intro e
    have e3 : (0 : ℕ) = 1 := congrArg (fun p : Arr ℕ => p.2 [1]) e
    omega
  · rfl

/-- BladeCompute.v `swidth`: the tuple width of a shape. -/
def swidth (s : Blade.DMWF.Shape) : ℕ := s.foldr (fun c acc => c.ix_r + acc) 0

/-- BladeCompute.v `enumShape_tuple_length`. -/
theorem enumShape_tuple_length : ∀ (s : Blade.DMWF.Shape) (t : List ℕ),
    t ∈ enumShape s → t.length = swidth s := by
  intro s
  induction s with
  | nil =>
    intro t h
    simp [enumShape] at h
    subst h
    rfl
  | cons c s ih =>
    intro t h
    simp only [enumShape, List.mem_flatMap, List.mem_map] at h
    obtain ⟨th, hth, tr, htr, rfl⟩ := h
    have := canonical_length _ _ _ _ (enum_sound _ _ _ _ hth)
    rw [List.length_append, this, ih tr htr]
    rfl

/-- BladeCompute.v `fuse2`: the fused primitive over the joint shape. -/
def fuse2 {T1 T2 U : Type} (f : T1 → T2 → U) (A : Arr T1) (B : Arr T2) : Arr U :=
  (A.1 ++ B.1, fun t => f (A.2 (t.take (swidth A.1))) (B.2 (t.drop (swidth A.1))))

/-- BladeCompute.v `margs2`: reify the arguments, then apply (the method route). -/
def margs2 {T1 T2 : Type} (A : Arr T1) (B : Arr T2) : List (T1 × T2) :=
  (enumShape (A.1 ++ B.1)).map fun t =>
    (A.2 (t.take (swidth A.1)), B.2 (t.drop (swidth A.1)))

/-- BladeCompute.v `rank0_convergence` (Theorem 12.2, value level): the two routes coincide. -/
theorem rank0_convergence {T1 T2 U : Type} (f : T1 → T2 → U) (A : Arr T1) (B : Arr T2) :
    (margs2 A B).map (fun p => f p.1 p.2) = veval (fuse2 f A B) := by
  simp [margs2, veval, fuse2]

/-- BladeCompute.v `fuse2_pairs`: fused evaluation equals the pairwise product evaluation. -/
theorem fuse2_pairs {T1 T2 U : Type} (f : T1 → T2 → U) (A : Arr T1) (B : Arr T2) :
    veval (fuse2 f A B) =
      (enumShape A.1).flatMap fun t1 => (enumShape B.1).map fun t2 => f (A.2 t1) (B.2 t2) := by
  simp only [veval, fuse2, enumShape_monoid_hom, sprod, List.map_flatMap, List.map_map]
  refine List.flatMap_congr fun t1 ht1 => ?_
  have hl : t1.length = swidth A.1 := enumShape_tuple_length _ _ ht1
  refine List.map_congr_left fun t2 _ => ?_
  simp [← hl]

/-- BladeCompute.v `pipe`: kernel-slot composition (`>>@`, elementwise fragment). -/
def pipe {U W : Type} (p : Arr U) (g : U → W) : Arr W := (p.1, fun t => g (p.2 t))

/-- BladeCompute.v `compose_apply_duality` (Theorem 12.1): compose then evaluate is evaluate
then compose. -/
theorem compose_apply_duality {U W : Type} (p : Arr U) (g : U → W) :
    veval (pipe p g) = (veval p).map g := by
  simp [veval, pipe, Function.comp_def]

/-- BladeCompute.v `slot_interchange`: both slot compositions agree under evaluation. -/
theorem slot_interchange {U W : Type} (d : U) (p : Arr U) (g : U → W) :
    veval (pipe (pval d (veval p)) g) = veval (pipe p g) := by
  rw [compose_apply_duality, compose_apply_duality, veval_pval]

/-- BladeCompute.v `wrap0`: a rank-0 value as a plan. -/
def wrap0 {U : Type} (v : U) : Arr U := ([], fun _ => v)

/-- BladeCompute.v `veval_wrap0`. -/
theorem veval_wrap0 {U : Type} (v : U) : veval (wrap0 v) = [v] := rfl

/-- BladeCompute.v `unwrap_wrap0`. -/
theorem unwrap_wrap0 {U : Type} (d v : U) : (veval (wrap0 v)).headD d = v := rfl

/-- BladeCompute.v `wrap0_idempotent` (Corollary 12.3). -/
theorem wrap0_idempotent {U : Type} (d v : U) :
    wrap0 ((veval (wrap0 v)).headD d) = wrap0 v := by
  rw [unwrap_wrap0]

/-- BladeCompute.v `vzero`: the empty computation. -/
def vzero {U : Type} : List U := []

/-- BladeCompute.v `vplus`: concatenation of results. -/
def vplus {U : Type} (X Y : List U) : List U := X ++ Y

/-- BladeCompute.v `vplus_zero_l`. -/
theorem vplus_zero_l {U : Type} (X : List U) : vplus vzero X = X := rfl

/-- BladeCompute.v `vplus_zero_r`. -/
theorem vplus_zero_r {U : Type} (X : List U) : vplus X vzero = X := List.append_nil X

/-- BladeCompute.v `vplus_assoc`. -/
theorem vplus_assoc {U : Type} (X Y Z : List U) : vplus (vplus X Y) Z = vplus X (vplus Y Z) :=
  List.append_assoc X Y Z

/-- BladeCompute.v `pipe_distributes`: pipelining distributes over plus. -/
theorem pipe_distributes {U W : Type} (g : U → W) (X Y : List U) :
    (vplus X Y).map g = vplus (X.map g) (Y.map g) := List.map_append

/-- BladeCompute.v `raise_compose` (Corollary 9.19): any `g` composed with a symmetric accessor
is commutative. -/
theorem raise_compose {T W : Type} (Sy : ℕ → ℕ → T) (HSy : ∀ i j, Sy i j = Sy j i)
    (g : T → W) : invariant_under (fun v : ℕ → ℕ => g (Sy (v 0) (v 1))) swap :=
  fun v => congrArg g (HSy (v 1) (v 0))

/-- BladeCompute.v `deduced_commutativity` (Theorem 9.20): `S(i,j) * A(i) * A(j)` is
commutative in `(i, j)` for a commutative, associative `*`. -/
theorem deduced_commutativity {W : Type} (op : W → W → W) (Hc : ∀ x y, op x y = op y x)
    (Ha : ∀ x y z, op (op x y) z = op x (op y z)) (Sy : ℕ → ℕ → W)
    (HSy : ∀ i j, Sy i j = Sy j i) (A : ℕ → W) :
    invariant_under (fun v : ℕ → ℕ => op (op (Sy (v 0) (v 1)) (A (v 0))) (A (v 1))) swap := by
  intro v
  show op (op (Sy (v 1) (v 0)) (A (v 1))) (A (v 0)) = op (op (Sy (v 0) (v 1)) (A (v 0))) (A (v 1))
  rw [HSy (v 1) (v 0), Ha, Ha, Hc (A (v 1))]

end Blade.Compute
