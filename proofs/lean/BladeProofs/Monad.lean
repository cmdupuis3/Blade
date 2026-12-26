module

public import Mathlib
public import BladeProofs.DMWF
public import BladeProofs.Shape
public import BladeProofs.TrinityAsym
public import BladeProofs.Compute

@[expose] public section

/-!
# BladeMonad.v: the computation monad, plan-level plus, rank-changing pipelines

The computation monad is the list monad: `vret` is the singleton and `vbind` is `List.flatMap`.
Its three laws are Lean core theorems (`List.flatMap_singleton`, `List.flatMap_singleton'`,
`List.flatMap_assoc`; Mathlib packages them as `LawfulMonad List`) and are not restated.

Encoding: Rocq's `Permutation` is `List.Perm`, `concat` is `List.flatten`, `firstn`/`skipn` are
`List.take`/`List.drop`.
-/

namespace Blade.Monad

open Blade.DMWF Blade.Shape Blade.TrinityAsym Blade.Compute

/-- BladeMonad.v `vret`. -/
abbrev vret {A : Type} (x : A) : List A := [x]

/-- BladeMonad.v `vbind`. -/
abbrev vbind {A B : Type} (m : List A) (k : A → List B) : List B := m.flatMap k

/-- BladeMonad.v `vbind_zero_l`: left zero. -/
theorem vbind_zero_l {A B : Type} (k : A → List B) : vbind vzero k = vzero := rfl

/-- BladeMonad.v `vbind_zero_r`: right zero. -/
theorem vbind_zero_r {A B : Type} (m : List A) : vbind m (fun _ : A => (vzero : List B)) = vzero := by
  simp [vbind, vzero]

/-- BladeMonad.v `vbind_plus_l`: left distribution. -/
theorem vbind_plus_l {A B : Type} (m n : List A) (k : A → List B) :
    vbind (vplus m n) k = vplus (vbind m k) (vbind n k) :=
  List.flatMap_append

/-- BladeMonad.v `MPlan`: a bag of plans. -/
abbrev MPlan (U : Type) : Type := List (Arr U)

/-- BladeMonad.v `mveval`. -/
def mveval {U : Type} (P : MPlan U) : List U := P.flatMap veval

/-- BladeMonad.v `pzero`. -/
def pzero {U : Type} : MPlan U := []

/-- BladeMonad.v `pplus`. -/
def pplus {U : Type} (P Q : MPlan U) : MPlan U := P ++ Q

/-- BladeMonad.v `mpipe`. -/
def mpipe {U W : Type} (P : MPlan U) (g : U → W) : MPlan W := P.map fun p => pipe p g

/-- BladeMonad.v `mveval_zero`. -/
theorem mveval_zero (U : Type) : mveval (pzero : MPlan U) = vzero := rfl

/-- BladeMonad.v `mveval_plus_hom`: evaluation is a monoid homomorphism from plan plus to value
plus. -/
theorem mveval_plus_hom {U : Type} (P Q : MPlan U) :
    mveval (pplus P Q) = vplus (mveval P) (mveval Q) :=
  List.flatMap_append

/-- BladeMonad.v `mpipe_hom`: pipelining distributes over a bag of plans. -/
theorem mpipe_hom {U W : Type} (P : MPlan U) (g : U → W) :
    mveval (mpipe P g) = (mveval P).map g := by
  simp only [mpipe, mveval, List.flatMap_map, List.map_flatMap, compose_apply_duality]

/-- BladeMonad.v `veval_blocks`: fused evaluation is the block-major traversal of inner-slice
evaluations. -/
theorem veval_blocks {U : Type} (s1 s2 : Blade.DMWF.Shape) (k : List ℕ → U) :
    veval ((s1 ++ s2, k) : Arr U) =
      (enumShape s1).flatMap fun t => (enumShape s2).map fun tc => k (t ++ tc) := by
  simp only [veval, enumShape_monoid_hom, sprod, List.map_flatMap, List.map_map]
  rfl

/-- BladeMonad.v `curry_concat`: the curried blocks concatenate back to the full
evaluation. -/
theorem curry_concat {U : Type} (s1 s2 : Blade.DMWF.Shape) (k : List ℕ → U) :
    ((enumShape s1).map fun t => (enumShape s2).map fun tc => k (t ++ tc)).flatten =
      veval ((s1 ++ s2, k) : Arr U) := by
  rw [veval_blocks, List.flatMap_def]

/-- BladeMonad.v `pipeT`: rank-changing `>>@`, the second stage consumes materialized inner
slices of the first. -/
def pipeT {U W : Type} (s1 s2 : Blade.DMWF.Shape) (k : List ℕ → U) (h : List U → W) : Arr W :=
  (s1, fun t => h ((enumShape s2).map fun tc => k (t ++ tc)))

/-- BladeMonad.v `rank_changing_pipe`. -/
theorem rank_changing_pipe {U W : Type} (s1 s2 : Blade.DMWF.Shape) (k : List ℕ → U)
    (h : List U → W) :
    veval (pipeT s1 s2 k h) =
      ((enumShape s1).map fun t => (enumShape s2).map fun tc => k (t ++ tc)).map h := by
  simp only [veval, pipeT, List.map_map]
  rfl

/-- BladeMonad.v `pipe_pipe`: associativity of `>>` at the value level. -/
theorem pipe_pipe {U V W : Type} (p : Arr U) (g : U → V) (h : V → W) :
    veval (pipe (pipe p g) h) = veval (pipe p fun x => h (g x)) := by
  rw [compose_apply_duality, compose_apply_duality, compose_apply_duality, List.map_map]
  rfl

/-- BladeMonad.v `in_sprod`. -/
theorem in_sprod (L1 L2 : List (List ℕ)) (x : List ℕ) :
    x ∈ sprod L1 L2 ↔ ∃ t1 t2, t1 ∈ L1 ∧ t2 ∈ L2 ∧ x = t1 ++ t2 := by
  simp only [sprod, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨t1, h1, t2, h2, rfl⟩
    exact ⟨t1, t2, h1, h2, rfl⟩
  · rintro ⟨t1, t2, h1, h2, rfl⟩
    exact ⟨t1, h1, t2, h2, rfl⟩

/-- BladeMonad.v `in_enumShape_app`. -/
theorem in_enumShape_app (s1 s2 : Blade.DMWF.Shape) (x : List ℕ) :
    x ∈ enumShape (s1 ++ s2) ↔
      ∃ t1 t2, t1 ∈ enumShape s1 ∧ t2 ∈ enumShape s2 ∧ x = t1 ++ t2 := by
  rw [enumShape_monoid_hom, in_sprod]

/-- BladeMonad.v `parallel_associative`: parallel composition is associative, exactly. -/
theorem parallel_associative (s1 s2 s3 : Blade.DMWF.Shape) :
    enumShape ((s1 ++ s2) ++ s3) = enumShape (s1 ++ (s2 ++ s3)) := by
  rw [List.append_assoc]

/-- BladeMonad.v `segswap`: the segment swap. -/
def segswap (w : ℕ) (t : List ℕ) : List ℕ := t.drop w ++ t.take w

/-- BladeMonad.v `parallel_commutative`: parallel composition is commutative up to tuple
reordering, and the reindexing map is the segment swap. -/
theorem parallel_commutative (s1 s2 : Blade.DMWF.Shape) :
    (enumShape (s1 ++ s2)).Perm ((enumShape (s2 ++ s1)).map (segswap (swidth s2))) := by
  have hseg : ∀ t1 t2 : List ℕ, t2 ∈ enumShape s2 → segswap (swidth s2) (t2 ++ t1) = t1 ++ t2 := by
    intro t1 t2 h2
    have l2 : t2.length = swidth s2 := enumShape_tuple_length _ _ h2
    simp only [segswap, ← l2, List.drop_left, List.take_left]
  have hnd : ((enumShape (s2 ++ s1)).map (segswap (swidth s2))).Nodup := by
    refine List.Nodup.map_on ?_ (enumShape_NoDup _)
    intro t ht t' ht' e
    obtain ⟨a2, a1, ha2, ha1, rfl⟩ := (in_enumShape_app s2 s1 t).mp ht
    obtain ⟨b2, b1, hb2, hb1, rfl⟩ := (in_enumShape_app s2 s1 t').mp ht'
    rw [hseg a1 a2 ha2, hseg b1 b2 hb2] at e
    have la : a1.length = b1.length := by
      rw [enumShape_tuple_length _ _ ha1, enumShape_tuple_length _ _ hb1]
    have e1 := List.append_inj_left e la
    have e2 := List.append_inj_right e la
    rw [e1, e2]
  refine (List.perm_ext_iff_of_nodup (enumShape_NoDup _) hnd).mpr fun x => ?_
  constructor
  · intro h
    obtain ⟨t1, t2, h1, h2, rfl⟩ := (in_enumShape_app s1 s2 x).mp h
    exact List.mem_map.mpr ⟨t2 ++ t1, (in_enumShape_app s2 s1 _).mpr ⟨t2, t1, h2, h1, rfl⟩,
      hseg t1 t2 h2⟩
  · intro h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
    obtain ⟨t2, t1, h2, h1, rfl⟩ := (in_enumShape_app s2 s1 t).mp ht
    rw [hseg t1 t2 h2]
    exact (in_enumShape_app s1 s2 _).mpr ⟨t1, t2, h1, h2, rfl⟩

/-- BladeMonad.v `application_not_commutative`. -/
theorem application_not_commutative :
    ∃ (p : Arr ℕ) (f g : ℕ → ℕ), veval (pipe (pipe p f) g) ≠ veval (pipe (pipe p g) f) :=
  ⟨wrap0 0, Nat.succ, fun x => 2 * x, by decide⟩

end Blade.Monad
