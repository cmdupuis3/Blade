module

public import Mathlib.Tactic.NormNum
public import BladeProofs.StructuralIdentity
public import BladeProofs.StructuralCalls
public import BladeProofs.RelativeAction
public import BladeProofs.SharedTransform
public import BladeProofs.OrbitEmission
public import BladeProofs.Materialization

/-!
# BladeStructuralAB.v

A changes eligibility before elaboration. B is a private realization of an already fixed dense
contract. They have different hypotheses.

Encoding: `oriented_dec` is the derived `DecidableEq oriented`; `nth_error` is `l[i]?`; the test
`(i <? n) && (j <? n)` of `private_read` is the decidable proposition `i < n ∧ j < n`; the Rocq
section variable `default` is `dflt`; section hypotheses are explicit arguments.
-/

@[expose] public section

namespace Blade.StructuralAB

open Blade.StructuralIdentity Blade.StructuralCalls Blade.RelativeAction Blade.SharedTransform

/-- At a fixed sort and rank, intern the oriented view, not the spelling. An opaque position
still receives a fresh label from `classify`. -/
structure input where
  Input ::
  spelling_id : identity
  version : ℕ
  ops : List op
deriving DecidableEq, Repr

export input (Input)

structure oriented where
  Oriented ::
  backing : root
  generation : ℕ
  projection : List ℕ
  effect : action
deriving DecidableEq, Repr

export oriented (Oriented)

def key (rank : ℕ) (x : input) : oriented :=
  let (p, a) := summarize rank x.ops
  Oriented (strip x.spelling_id) x.version p a

/-- Helper (not a Rocq result): `key` with the pair of `summarize` projected. -/
theorem key_eq (rank : ℕ) (x : input) :
    key rank x =
      Oriented (strip x.spelling_id) x.version (summarize rank x.ops).1
        (summarize rank x.ops).2 := by
  unfold key
  cases summarize rank x.ops
  rfl

def known (rank : ℕ) (x : Option input) : Option oriented := x.map (key rank)
def labels (rank : ℕ) (xs : List (Option input)) : List ℕ :=
  classify (A := oriented) [] (xs.map (known rank))
def same (rank : ℕ) (x y : input) : Bool :=
  if key rank x = key rank y then true else false

/-- BladeStructuralAB.v `sharing_exact`. -/
theorem sharing_exact (rank : ℕ) (xs : List (Option input)) (i j : ℕ) (x y : input)
    (X : xs[i]? = some (some x)) (Y : xs[j]? = some (some y)) :
    (labels rank xs)[i]? = (labels rank xs)[j]? ↔ same rank x y = true := by
  unfold labels same
  rw [classes_exact (xs.map (known rank)) i j (key rank x) (key rank y) (by simp [X, known])
    (by simp [Y, known])]
  simp

def layoutA (rank : ℕ) (eligible : Bool) (x y : input) : pair_layout :=
  if eligible && same rank x y then SymmetricPair else DensePair

/-- BladeStructuralAB.v `share_version`. -/
theorem share_version (rank : ℕ) (x y : input) (H : same rank x y = true) :
    strip x.spelling_id = strip y.spelling_id ∧ x.version = y.version := by
  have E : key rank x = key rank y := by
    by_contra h
    simp [same, h] at H
  rw [key_eq, key_eq] at E
  simp only [oriented.Oriented.injEq] at E
  exact ⟨E.1, E.2.1⟩

/-- BladeStructuralAB.v `neutral_key`. -/
theorem neutral_key (rank : ℕ) (r : identity) (v : ℕ) (os : List op)
    (H : neutral rank os = true) : key rank (Input r v os) = key rank (Input r v []) := by
  unfold neutral at H
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at H
  obtain ⟨⟨P, N⟩, C⟩ := H
  have P' := (perm_test rank os []).mp P
  rw [key_eq, key_eq]
  simp only [summarize_correct, P', parity, N, C]
  rfl

/-- BladeStructuralAB.v `replace_argument`. -/
theorem replace_argument (rank : ℕ) (x y z : input) (eligible : Bool)
    (H : key rank x = key rank y) :
    layoutA rank eligible x z = layoutA rank eligible y z := by
  unfold layoutA same
  rw [H]

/-- BladeStructuralAB.v `a_and_b_differ`. -/
theorem a_and_b_differ :
    let q := Base (VariableRoot 0)
    let t := [Swap 0 1, Swap 0 1]
    layoutA 2 true (Input q 0 []) (Input q 0 t) = SymmetricPair ∧
      layoutA 2 false (Input q 0 []) (Input q 0 t) = DensePair ∧
      layoutA 2 true (Input q 0 []) (Input q 1 t) = DensePair ∧
      layoutA 2 true (Input q 0 []) (Input q 0 [Neg]) = DensePair := by
  decide

section Calls

variable {V B : Type} (neg conj : V → V) (rank : ℕ) (cells : root → ℕ → List ℕ → Option V)
  (coord : ℕ → ℕ → ℕ)

def readA (x : input) (i : ℕ) : Option V :=
  structural_read neg conj rank (cells (strip x.spelling_id) x.version) x.ops (coord i)

/-- BladeStructuralAB.v `key_read`. -/
theorem key_read (neg2 : ∀ x, neg (neg x) = x) (conj2 : ∀ x, conj (conj x) = x)
    (commute : ∀ x, neg (conj x) = conj (neg x)) (x y : input) (E : key rank x = key rank y)
    (i : ℕ) : readA neg conj rank cells coord x i = readA neg conj rank cells coord y i := by
  rw [key_eq, key_eq, summarize_correct, summarize_correct] at E
  simp only [oriented.Oriented.injEq, parity, action.Action.injEq] at E
  obtain ⟨R, T, P, N, C⟩ := E
  unfold readA structural_read
  rw [R, T]
  have hx : (axes rank).map (fun k => coord i (perm x.ops k)) =
      ((axes rank).map (perm x.ops)).map (coord i) := by rw [List.map_map]; rfl
  have hy : (axes rank).map (fun k => coord i (perm y.ops k)) =
      ((axes rank).map (perm y.ops)).map (coord i) := by rw [List.map_map]; rfl
  rw [hx, hy, P]
  congr 1
  funext v
  rw [payload_parity neg conj neg2 conj2 commute x.ops v,
    payload_parity neg conj neg2 conj2 commute y.ops v, N, C]

variable (kernel : Option V → Option V → B)

def direct (x y : input) (i j : ℕ) : B :=
  kernel (readA neg conj rank cells coord x i) (readA neg conj rank cells coord y j)

def canonicalA (eligible : Bool) (x y : input) (i j : ℕ) : B :=
  match layoutA rank eligible x y with
  | SymmetricPair =>
    if i ≤ j then direct neg conj rank cells coord kernel x y i j
    else direct neg conj rank cells coord kernel x y j i
  | DensePair => direct neg conj rank cells coord kernel x y i j

/-- BladeStructuralAB.v `substituteA`. No commutativity premise. These are two canonical
evaluations. -/
theorem substituteA (neg2 : ∀ x, neg (neg x) = x) (conj2 : ∀ x, conj (conj x) = x)
    (commute : ∀ x, neg (conj x) = conj (neg x)) (x y x' y' : input) (eligible : Bool)
    (i j : ℕ) (L : key rank x = key rank x') (R : key rank y = key rank y') :
    layoutA rank eligible x y = layoutA rank eligible x' y' ∧
      canonicalA neg conj rank cells coord kernel eligible x y i j =
        canonicalA neg conj rank cells coord kernel eligible x' y' i j := by
  have hl : layoutA rank eligible x y = layoutA rank eligible x' y' := by
    unfold layoutA same
    rw [L, R]
  refine ⟨hl, ?_⟩
  unfold canonicalA direct
  rw [hl]
  simp only [key_read neg conj rank cells coord neg2 conj2 commute x x' L,
    key_read neg conj rank cells coord neg2 conj2 commute y y' R]

/-- BladeStructuralAB.v `exactA`. -/
theorem exactA (neg2 : ∀ x, neg (neg x) = x) (conj2 : ∀ x, conj (conj x) = x)
    (commute : ∀ x, neg (conj x) = conj (neg x)) (H : ∀ u v, kernel u v = kernel v u)
    (e : Bool) (x y : input) (i j : ℕ) :
    canonicalA neg conj rank cells coord kernel e x y i j =
      direct neg conj rank cells coord kernel x y i j := by
  unfold canonicalA layoutA
  by_cases h : (e && same rank x y) = true
  · simp only [h, ↓reduceIte]
    split_ifs with hij
    · rfl
    · have E : key rank x = key rank y := by
        simp only [Bool.and_eq_true] at h
        by_contra hne
        simp [same, hne] at h
      unfold direct
      rw [key_read neg conj rank cells coord neg2 conj2 commute x y E j,
        key_read neg conj rank cells coord neg2 conj2 commute x y E i]
      exact H _ _
  · simp [h]

/-! B needs an exact exchange law. A relative action is insufficient. The buffer stores actual
representative evaluations in DMWF order. -/

variable (base : List ℕ → Option V) (l r : List op) (a : action) (mirror : B → B)

def dense (ij : ℕ × ℕ) : B :=
  kernel (structural_read neg conj rank base l (coord ij.1))
    (structural_read neg conj rank base r (coord ij.2))

def stream (n : ℕ) : List (ℕ × B) :=
  OrbitEmission.emit (dense neg conj rank coord kernel base l r) 0 (OrbitEmission.triangle n)

variable (dflt : B)

def private_read (n : ℕ) (ij : ℕ × ℕ) : B :=
  match ij with
  | (i, j) =>
    let fetch := fun (p : ℕ × ℕ) =>
      ((stream neg conj rank coord kernel base l r n).map Prod.snd).getD
        (OrbitEmission.rank n p) dflt
    if i < n ∧ j < n then
      if i ≤ j then fetch (i, j) else mirror (fetch (j, i))
    else dense neg conj rank coord kernel base l r (i, j)

/-- BladeStructuralAB.v `b_forward`. -/
theorem b_forward (n : ℕ) :
    (stream neg conj rank coord kernel base l r n).map Prod.fst =
      List.range (n * (n + 1) / 2) := by
  unfold stream
  rw [(OrbitEmission.forward_contiguous _ _ 0).1, ← List.range_eq_range',
    ← OrbitEmission.stream_length n, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

/-- BladeStructuralAB.v `b_exchange`. -/
theorem b_exchange (neg2 : ∀ x, neg (neg x) = x) (conj2 : ∀ x, conj (conj x) = x)
    (commute : ∀ x, neg (conj x) = conj (neg x)) (related : relative_test rank l r = some a)
    (exchange : law (Option.map (acting neg conj a)) kernel mirror) (i j : ℕ) :
    dense neg conj rank coord kernel base l r (j, i) =
      mirror (dense neg conj rank coord kernel base l r (i, j)) := by
  unfold dense
  rw [relative_correspondence] at related
  simp only [relative_sound neg conj neg2 conj2 commute rank l r a base _ related]
  exact exchange _ _

/-- BladeStructuralAB.v `b_exact`. -/
theorem b_exact (neg2 : ∀ x, neg (neg x) = x) (conj2 : ∀ x, conj (conj x) = x)
    (commute : ∀ x, neg (conj x) = conj (neg x)) (related : relative_test rank l r = some a)
    (exchange : law (Option.map (acting neg conj a)) kernel mirror) (n : ℕ) (ij : ℕ × ℕ) :
    private_read neg conj rank coord kernel base l r mirror dflt n ij =
      dense neg conj rank coord kernel base l r ij := by
  obtain ⟨i, j⟩ := ij
  unfold private_read stream
  simp only
  split_ifs with E Lij
  · rw [(OrbitEmission.forward_contiguous _ _ 0).2]
    exact OrbitEmission.slot_readback _ _ n i j _ Lij E.2
  · rw [(OrbitEmission.forward_contiguous _ _ 0).2,
      OrbitEmission.slot_readback _ _ n j i _ (by omega) E.1]
    exact (b_exchange neg conj rank coord kernel base l r a mirror neg2 conj2 commute related
      exchange j i).symm
  · rfl

/-- BladeStructuralAB.v `b_context`. Preserve the dense key for any consumer in the
materialization calculus, including snapshots, failures, ordered writes and prints. -/
theorem b_context (neg2 : ∀ x, neg (neg x) = x) (conj2 : ∀ x, conj (conj x) = x)
    (commute : ∀ x, neg (conj x) = conj (neg x)) (related : relative_test rank l r = some a)
    (exchange : law (Option.map (acting neg conj a)) kernel mirror) (n : ℕ)
    (program : Materialization.program (ℕ × ℕ) B)
    (before after : Materialization.retention_policy (ℕ × ℕ) B)
    (env : Materialization.environment (ℕ × ℕ) B) (name : value_key)
    (store : Materialization.store B) :
    Materialization.run_program dflt before program
        (Materialization.bind env name (dense neg conj rank coord kernel base l r)) store =
      Materialization.run_program dflt after program
        (Materialization.bind env name
          (private_read neg conj rank coord kernel base l r mirror dflt n)) store :=
  Materialization.program_policy_equivalence dflt program before after _ _ store
    (Materialization.bind_congruent _ _ name _ _ (Materialization.env_equiv_refl env)
      (fun ij => (b_exact neg conj rank coord kernel base l r a mirror dflt neg2 conj2 commute
        related exchange n ij).symm))

end Calls

end Blade.StructuralAB
