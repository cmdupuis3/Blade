module

public import BladeProofs.Basic

/-!
# BladeCompositionalOptimization.v

A standalone development for compositional optimization. No compiler implementation is assumed
verified. The state is the complete continuation interface. Its equality must preserve available
continuations and their incremental costs. This is a substantive instantiation obligation, not
something proved here for Blade's compiler. The theorem is relative to the supplied transition
system at each fixed depth. It is not hardware-time optimality.

The implementation's cost model (`src/CostModel.fs`) mirrors `cost` and `compose` field for
field. Its model v2 ranks two costs by `work + w * traffic` alongside `peak`; that objective is
monotone in `cost_le` for every `w ≥ 0`, so it is an instance of the `objective` the frontier
theorem quantifies over.

Encoding: the Rocq module `StructuralReindex` is the namespace
`Blade.CompositionalOptimization.StructuralReindex`; `cost_le_dec`, `dominates_dec` and the
section parameter `state_eq_dec` are `Decidable` / `DecidableEq` instances; `incl xs ys` is
`xs ⊆ ys`; `In` is `∈`; `seq s n` is `List.range' s n`; section hypotheses are explicit
arguments; the binder `prefix` of `contextual_cost_replacement` is `pre` (a Lean keyword); the section
parameter `admit` is `admission` (the audit refuses the word in a source file).
-/

@[expose] public section

namespace Blade.CompositionalOptimization

/-! Structural functions are pointwise read transformations. This formalizes the read and
unsigned packing laws, not a complete typed AST or decidable normalization of arbitrary
coordinate functions. -/
namespace StructuralReindex

def reindex {X Y V : Type} (pi : Y → X) (f : X → V) : Y → V := fun y => f (pi y)

/-- BladeCompositionalOptimization.v `reindex_composes`. -/
theorem reindex_composes (X Y Z V : Type) (pi : Y → X) (sigma : Z → Y) (f : X → V) (z : Z) :
    reindex sigma (reindex pi f) z = reindex (fun z => pi (sigma z)) f z := rfl

/-- BladeCompositionalOptimization.v `reindex_inverse`. -/
theorem reindex_inverse (X Y V : Type) (pi : Y → X) (rho : X → Y) (f : X → V)
    (H : ∀ x, pi (rho x) = x) (x : X) : reindex rho (reindex pi f) x = f x := by
  unfold reindex; rw [H]

/-- BladeCompositionalOptimization.v `canonical_transpose_read`. The producer's
canonicalization remains inside the transported read. -/
theorem canonical_transpose_read (X Y R V : Type) (canon : X → R) (cells : R → V) (pi : Y → X)
    (y : Y) : reindex pi (fun x => cells (canon x)) y = cells (canon (pi y)) := rfl

/-- BladeCompositionalOptimization.v `transported_canonical_invariance`. A target
representative need not be the transported source representative. It suffices to land in the
same source orbit. -/
theorem transported_canonical_invariance (X Y R V : Type) (canonX : X → R) (canonY : Y → Y)
    (pi : Y → X) (cells : R → V) (H : ∀ y, canonX (pi (canonY y)) = canonX (pi y)) (y : Y) :
    reindex pi (fun x => cells (canonX x)) (canonY y) =
      reindex pi (fun x => cells (canonX x)) y := by
  show cells (canonX (pi (canonY y))) = cells (canonX (pi y))
  rw [H]

section Packing

variable {X R Slot V : Type} (embed : R → X) (canon : X → R) (rank : R → Slot)
  (enumerate : Slot → R) (f : X → V)

def pack (k : Slot) : V := f (embed (enumerate k))
def unpack (p : Slot → V) (x : X) : V := p (rank (canon x))

/-- BladeCompositionalOptimization.v `pack_readback`. -/
theorem pack_readback (enumerate_rank : ∀ r, enumerate (rank r) = r)
    (reconstruction : ∀ x, f (embed (canon x)) = f x) (x : X) :
    unpack canon rank (pack embed enumerate f) x = f x := by
  unfold unpack pack
  rw [enumerate_rank]
  exact reconstruction x

/-- BladeCompositionalOptimization.v `packing_emits_in_slot_order`. `Slot` may be a finite
ordinal, including an empty one. A finite slot traversal in order gives exactly that output
order. -/
theorem packing_emits_in_slot_order (rank_enumerate : ∀ k, rank (enumerate k) = k)
    (slots : List Slot) : (slots.map enumerate).map rank = slots := by
  induction slots with
  | nil => rfl
  | cons k ks ih => simp only [List.map_cons, rank_enumerate, ih]

end Packing

/-- BladeCompositionalOptimization.v `forward_segments_compose`. Ordered segments of one
canonical slot traversal compose. -/
theorem forward_segments_compose (k j : ℕ) :
    List.range' 0 k ++ List.range' k j = List.range' 0 (k + j) := by
  have h := List.range'_append_1 (s := 0) (m := k) (n := j)
  simpa using h

end StructuralReindex

structure cost where
  mkCost ::
  work : ℕ
  traffic : ℕ
  peak : ℕ
deriving DecidableEq, Repr

export cost (mkCost)

def cost_le (a b : cost) : Prop :=
  a.work ≤ b.work ∧ a.traffic ≤ b.traffic ∧ a.peak ≤ b.peak

def zero_cost : cost := mkCost 0 0 0

/-- `peak b` is the absolute live footprint during the continuation or step, including incoming
resident values. It is not just new allocations. -/
def compose (a b : cost) : cost :=
  mkCost (a.work + b.work) (a.traffic + b.traffic) (max a.peak b.peak)

/-- BladeCompositionalOptimization.v `cost_le_refl`. -/
theorem cost_le_refl (c : cost) : cost_le c c := ⟨le_rfl, le_rfl, le_rfl⟩

/-- BladeCompositionalOptimization.v `cost_le_trans`. -/
theorem cost_le_trans (a b c : cost) (h1 : cost_le a b) (h2 : cost_le b c) : cost_le a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

instance cost_le_dec (a b : cost) : Decidable (cost_le a b) := by
  unfold cost_le; infer_instance

/-- BladeCompositionalOptimization.v `compose_monotone`. -/
theorem compose_monotone (a a' b b' : cost) (h1 : cost_le a a') (h2 : cost_le b b') :
    cost_le (compose a b) (compose a' b') := by
  obtain ⟨Hw, Ht, Hp⟩ := h1
  obtain ⟨Hw', Ht', Hp'⟩ := h2
  refine ⟨?_, ?_, ?_⟩
  · show a.work + b.work ≤ a'.work + b'.work
    omega
  · show a.traffic + b.traffic ≤ a'.traffic + b'.traffic
    omega
  · show max a.peak b.peak ≤ max a'.peak b'.peak
    omega

/-- BladeCompositionalOptimization.v `compose_assoc`. -/
theorem compose_assoc (a b c : cost) : compose (compose a b) c = compose a (compose b c) := by
  simp only [compose, Nat.add_assoc, max_assoc]

/-- BladeCompositionalOptimization.v `continuation_preserves_dominance`. A fixed continuation,
summarized by `k`, cannot reverse dominance. -/
theorem continuation_preserves_dominance (a b k : cost) (h : cost_le a b) :
    cost_le (compose a k) (compose b k) :=
  compose_monotone a b k k h (cost_le_refl k)

/-- BladeCompositionalOptimization.v `contextual_cost_replacement`. -/
theorem contextual_cost_replacement (pre local_best local_old suffix : cost)
    (H : cost_le local_best local_old) :
    cost_le (compose (compose pre local_best) suffix)
      (compose (compose pre local_old) suffix) :=
  compose_monotone _ _ _ _ (compose_monotone _ _ _ _ (cost_le_refl pre) H) (cost_le_refl suffix)

/-! For use by a concrete lowerer: admission is an executable filter, and `admissible_sound`
must establish semantic and structural traversal legality. Completeness relative to all legal
actions is a separate obligation. -/
section CertifiedSuccessors

variable {state : Type} (candidates : state → List (state × cost))
  (admission : state → state × cost → Bool) (legal : state → state × cost → Prop)

def certified_successors (s : state) : List (state × cost) :=
  (candidates s).filter (admission s)

/-- BladeCompositionalOptimization.v `certified_successors_legal`. -/
theorem certified_successors_legal
    (admissible_sound : ∀ s edge, edge ∈ candidates s → admission s edge = true → legal s edge)
    (s : state) (edge : state × cost) (H : edge ∈ certified_successors candidates admission s) :
    legal s edge := by
  unfold certified_successors at H
  rw [List.mem_filter] at H
  exact admissible_sound s edge H.1 H.2

end CertifiedSuccessors

section Frontier

variable {state : Type} [DecidableEq state]

abbrev label (state : Type) := state × cost

def dominates (a b : label state) : Prop := a.1 = b.1 ∧ cost_le a.2 b.2

omit [DecidableEq state] in
/-- BladeCompositionalOptimization.v `dominates_refl`. -/
theorem dominates_refl (a : label state) : dominates a a := ⟨rfl, cost_le_refl _⟩

omit [DecidableEq state] in
/-- BladeCompositionalOptimization.v `dominates_trans`. -/
theorem dominates_trans (a b c : label state) (h1 : dominates a b) (h2 : dominates b c) :
    dominates a c :=
  ⟨h1.1.trans h2.1, cost_le_trans _ _ _ h1.2 h2.2⟩

instance dominates_dec (a b : label state) : Decidable (dominates a b) := by
  unfold dominates; infer_instance

def dominatesb (a b : label state) : Bool := if dominates a b then true else false

/-- BladeCompositionalOptimization.v `dominatesb_true`. -/
theorem dominatesb_true (a b : label state) : dominatesb a b = true ↔ dominates a b := by
  unfold dominatesb
  split_ifs with h <;> simp [h]

/-- Ties keep the old representative. If nothing dominates `x`, insert `x` and remove those old
labels that `x` dominates. -/
def insert (x : label state) (xs : List (label state)) : List (label state) :=
  if xs.any (fun y => dominatesb y x) then xs
  else x :: xs.filter (fun y => !(dominatesb x y))

def prune : List (label state) → List (label state)
  | [] => []
  | x :: rest => insert x (prune rest)

def covers (xs ys : List (label state)) : Prop :=
  ∀ y, y ∈ ys → ∃ x, x ∈ xs ∧ dominates x y

omit [DecidableEq state] in
/-- BladeCompositionalOptimization.v `covers_refl`. -/
theorem covers_refl (xs : List (label state)) : covers xs xs :=
  fun y hy => ⟨y, hy, dominates_refl y⟩

omit [DecidableEq state] in
/-- BladeCompositionalOptimization.v `covers_trans`. -/
theorem covers_trans (xs ys zs : List (label state)) (Hxy : covers xs ys) (Hyz : covers ys zs) :
    covers xs zs := by
  intro z hz
  obtain ⟨y, hy, hdy⟩ := Hyz z hz
  obtain ⟨x, hx, hdx⟩ := Hxy y hy
  exact ⟨x, hx, dominates_trans _ _ _ hdx hdy⟩

/-- BladeCompositionalOptimization.v `insert_sound`. -/
theorem insert_sound (x : label state) (xs : List (label state)) (z : label state)
    (H : z ∈ insert x xs) : z ∈ x :: xs := by
  unfold insert at H
  split_ifs at H
  · exact List.mem_cons_of_mem _ H
  · rcases List.mem_cons.mp H with h | h
    · exact List.mem_cons.mpr (Or.inl h)
    · exact List.mem_cons_of_mem _ (List.mem_filter.mp h).1

/-- BladeCompositionalOptimization.v `insert_covers`. -/
theorem insert_covers (x : label state) (xs : List (label state)) :
    covers (insert x xs) (x :: xs) := by
  intro y hy
  unfold insert
  by_cases he : xs.any (fun z => dominatesb z x) = true
  · simp only [he, ↓reduceIte]
    obtain ⟨z, hz, hd⟩ := List.any_eq_true.mp he
    rcases List.mem_cons.mp hy with h | h
    · subst h
      exact ⟨z, hz, (dominatesb_true _ _).mp hd⟩
    · exact ⟨y, h, dominates_refl y⟩
  · simp only [he]
    rcases List.mem_cons.mp hy with h | h
    · subst h
      exact ⟨y, List.mem_cons_self, dominates_refl y⟩
    · by_cases hd : dominatesb x y = true
      · exact ⟨x, List.mem_cons_self, (dominatesb_true _ _).mp hd⟩
      · refine ⟨y, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨h, ?_⟩), dominates_refl y⟩
        simpa using hd

/-- BladeCompositionalOptimization.v `prune_sound`. -/
theorem prune_sound (xs : List (label state)) : prune xs ⊆ xs := by
  induction xs with
  | nil => intro z hz; simp [prune] at hz
  | cons x xs ih =>
    intro z hz
    rcases List.mem_cons.mp (insert_sound x (prune xs) z hz) with h | h
    · exact List.mem_cons.mpr (Or.inl h)
    · exact List.mem_cons_of_mem _ (ih h)

/-- BladeCompositionalOptimization.v `prune_covers`. -/
theorem prune_covers (xs : List (label state)) : covers (prune xs) xs := by
  induction xs with
  | nil => intro y hy; simp at hy
  | cons x xs ih =>
    intro y hy
    rcases List.mem_cons.mp hy with h | h
    · subst h
      exact insert_covers y (prune xs) y List.mem_cons_self
    · obtain ⟨z, hz, hd⟩ := ih y h
      obtain ⟨w, hw, hdw⟩ := insert_covers x (prune xs) z (List.mem_cons_of_mem _ hz)
      exact ⟨w, hw, dominates_trans _ _ _ hdw hd⟩

/-! A compiler instantiation must retain whatever the continuation needs. `succ` contains only
certified steps satisfying the structural traversal contract. Costs depend on this state
alone. -/

variable (succ : state → List (state × cost))

def advance (xs : List (label state)) : List (label state) :=
  xs.flatMap (fun sc => (succ sc.1).map (fun edge => (edge.1, compose sc.2 edge.2)))

omit [DecidableEq state] in
/-- BladeCompositionalOptimization.v `advance_in`. -/
theorem advance_in (xs : List (label state)) (z : label state) :
    z ∈ advance succ xs ↔
      ∃ p edge, p ∈ xs ∧ edge ∈ succ p.1 ∧ z = (edge.1, compose p.2 edge.2) := by
  unfold advance
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨p, hp, edge, he, hz⟩
    exact ⟨p, edge, hp, he, hz.symm⟩
  · rintro ⟨p, edge, hp, he, hz⟩
    exact ⟨p, hp, edge, he, hz.symm⟩

omit [DecidableEq state] in
/-- BladeCompositionalOptimization.v `advance_sound`. -/
theorem advance_sound (xs ys : List (label state)) (H : xs ⊆ ys) :
    advance succ xs ⊆ advance succ ys := by
  intro z hz
  obtain ⟨p, edge, hp, hi, he⟩ := (advance_in succ xs z).mp hz
  exact (advance_in succ ys z).mpr ⟨p, edge, H hp, hi, he⟩

omit [DecidableEq state] in
/-- BladeCompositionalOptimization.v `advance_covers`. -/
theorem advance_covers (xs ys : List (label state)) (H : covers xs ys) :
    covers (advance succ xs) (advance succ ys) := by
  intro z hz
  obtain ⟨p, edge, hp, hi, he⟩ := (advance_in succ ys z).mp hz
  obtain ⟨q, hq, hs, hc⟩ := H p hp
  refine ⟨(edge.1, compose q.2 edge.2), ?_, ?_⟩
  · exact (advance_in succ xs _).mpr ⟨q, edge, hq, by rw [hs]; exact hi, rfl⟩
  · subst he
    exact ⟨rfl, compose_monotone _ _ _ _ hc (cost_le_refl _)⟩

variable (start : state) (initial_cost : cost)

def exhaustive : ℕ → List (label state)
  | 0 => [(start, initial_cost)]
  | k + 1 => advance succ (exhaustive k)

def frontier : ℕ → List (label state)
  | 0 => [(start, initial_cost)]
  | k + 1 => prune (advance succ (frontier k))

/-- BladeCompositionalOptimization.v `frontier_sound`. -/
theorem frontier_sound (n : ℕ) :
    frontier succ start initial_cost n ⊆ exhaustive succ start initial_cost n := by
  induction n with
  | zero => intro z hz; exact hz
  | succ n ih =>
    intro z hz
    exact advance_sound succ _ _ ih (prune_sound _ hz)

/-- BladeCompositionalOptimization.v `frontier_complete_up_to_dominance`. -/
theorem frontier_complete_up_to_dominance (n : ℕ) :
    covers (frontier succ start initial_cost n) (exhaustive succ start initial_cost n) := by
  induction n with
  | zero => exact covers_refl _
  | succ n ih =>
    exact covers_trans _ _ _ (prune_covers _) (advance_covers succ _ _ ih)

/-- BladeCompositionalOptimization.v `optimal_frontier_is_globally_optimal`. -/
theorem optimal_frontier_is_globally_optimal (terminal : state → Prop) (objective : cost → ℕ)
    (objective_monotone : ∀ a b, cost_le a b → objective a ≤ objective b) (n : ℕ)
    (best : label state) (Hb : best ∈ frontier succ start initial_cost n)
    (_Hbt : terminal best.1)
    (Hmin : ∀ q, q ∈ frontier succ start initial_cost n → terminal q.1 →
      objective best.2 ≤ objective q.2) :
    best ∈ exhaustive succ start initial_cost n ∧
      ∀ p, p ∈ exhaustive succ start initial_cost n → terminal p.1 →
        objective best.2 ≤ objective p.2 := by
  refine ⟨frontier_sound succ start initial_cost n Hb, ?_⟩
  intro p hp hpt
  obtain ⟨q, hq, hs, hc⟩ := frontier_complete_up_to_dominance succ start initial_cost n p hp
  have hqt : terminal q.1 := by rw [hs]; exact hpt
  exact (Hmin q hq hqt).trans (objective_monotone _ _ hc)

/-! Cost optimality alone says nothing about result correctness. A separate invariant
establishes semantic soundness of every step. -/

omit [DecidableEq state] in
/-- BladeCompositionalOptimization.v `advance_invariant`. -/
theorem advance_invariant (invariant : state → Prop)
    (step_sound : ∀ s edge, invariant s → edge ∈ succ s → invariant edge.1)
    (xs : List (label state)) (H : ∀ p, p ∈ xs → invariant p.1) (q : label state)
    (Hq : q ∈ advance succ xs) : invariant q.1 := by
  obtain ⟨p, edge, hp, hi, he⟩ := (advance_in succ xs q).mp Hq
  subst he
  exact step_sound p.1 edge (H p hp) hi

omit [DecidableEq state] in
/-- BladeCompositionalOptimization.v `exhaustive_invariant`. -/
theorem exhaustive_invariant (invariant : state → Prop) (initial_sound : invariant start)
    (step_sound : ∀ s edge, invariant s → edge ∈ succ s → invariant edge.1) (n : ℕ)
    (p : label state) (Hp : p ∈ exhaustive succ start initial_cost n) : invariant p.1 := by
  induction n generalizing p with
  | zero =>
    simp only [exhaustive, List.mem_singleton] at Hp
    subst Hp
    exact initial_sound
  | succ n ih => exact advance_invariant succ invariant step_sound _ ih p Hp

/-- BladeCompositionalOptimization.v `frontier_invariant`. -/
theorem frontier_invariant (invariant : state → Prop) (initial_sound : invariant start)
    (step_sound : ∀ s edge, invariant s → edge ∈ succ s → invariant edge.1) (n : ℕ)
    (p : label state) (Hp : p ∈ frontier succ start initial_cost n) : invariant p.1 :=
  exhaustive_invariant succ start initial_cost invariant initial_sound step_sound n p
    (frontier_sound succ start initial_cost n Hp)

end Frontier

/-- BladeCompositionalOptimization.v `interface_collision_refutes_cost_factorization`. A
concrete necessary condition for using an abstract interface as the sole input to the
continuation-cost model. One collision refutes it. -/
theorem interface_collision_refutes_cost_factorization (concrete abstract : Type)
    (summary : concrete → abstract) (future_cost : concrete → ℕ) (x y : concrete)
    (He : summary x = summary y) (Hne : future_cost x ≠ future_cost y) :
    ¬ ∃ predicted : abstract → ℕ, ∀ s, predicted (summary s) = future_cost s := by
  rintro ⟨predicted, Hp⟩
  apply Hne
  rw [← Hp x, ← Hp y, He]

/-- Failure of ignoring the continuation interface: same logical result, different resident
layout or cache state, different future work. -/
inductive mode where
  | CheapLayout
  | ReusableLayout
deriving DecidableEq, Repr

def prefix_cost (m : mode) : ℕ :=
  match m with
  | .CheapLayout => 1
  | .ReusableLayout => 2

def suffix_cost (m : mode) : ℕ :=
  match m with
  | .CheapLayout => 10
  | .ReusableLayout => 0

/-- BladeCompositionalOptimization.v `locally_cheapest_is_globally_worse`. -/
theorem locally_cheapest_is_globally_worse :
    prefix_cost .CheapLayout < prefix_cost .ReusableLayout ∧
      prefix_cost .ReusableLayout + suffix_cost .ReusableLayout <
        prefix_cost .CheapLayout + suffix_cost .CheapLayout := by
  decide

/-- BladeCompositionalOptimization.v `a_scalar_cannot_select_both_resource_minima`. -/
theorem a_scalar_cannot_select_both_resource_minima :
    let p := mkCost 1 0 10
    let q := mkCost 2 0 1
    ¬ cost_le p q ∧ ¬ cost_le q p := by
  decide

end Blade.CompositionalOptimization
