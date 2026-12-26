module

public import Mathlib
public import BladeProofs.BorrowExecution
public import BladeProofs.BorrowIR

/-!
# BladeBorrowEffects.v

Extend the projection to multiple read channels and write targets. These relations describe how
a lowered event can be reached. Finite frontiers are checked; no fuel bound is trusted.

Encoding: Rocq's `nat * nat * nat` is `(ℕ × ℕ) × ℕ`; `Forall P events` is `∀ e ∈ events, P e`;
`=?` is `==`. The edge map Rocq calls `none` is the protected `BorrowEffects.none`.
-/

@[expose] public section

namespace Blade.BorrowEffects

open Blade.BorrowExecution Blade.BorrowIR

structure graph where
  Graph ::
  /-- direct reads, including captured binders -/
  direct : edges
  /-- slice, projection, alias or may-share compute -/
  views : edges
  /-- copied node to original producer -/
  splice : edges
  /-- expressions embedded in types -/
  extent : edges
  /-- resolved calls and callback candidates -/
  callees : edges
  /-- local and actualized mut-parameter writes -/
  stores : edges
  bound : ℕ

export graph (Graph)

def dependencies (g : graph) : edges := fun x =>
  g.direct x ++ (g.views x ++ (g.splice x ++ (g.extent x ++ g.callees x)))
def read_set (g : graph) (b : ℕ) : List ℕ := close (dependencies g) [b] g.bound
def load_summary (g : graph) (b : ℕ) : footprint :=
  if closed (dependencies g) (read_set g b) then Roots (read_set g b) else AllRoots
def read_path (g : graph) (b x : ℕ) : Prop := reaches (dependencies g) [b] x

/-- BladeBorrowEffects.v `read_extend`. -/
theorem read_extend (g : graph) (b x y : ℕ) (E : read_path g b x)
    (H : y ∈ g.direct x ∨ y ∈ g.views x ∨ y ∈ g.splice x ∨ y ∈ g.extent x ∨ y ∈ g.callees x) :
    read_path g b y := by
  refine .Follow x y E ?_
  simp only [dependencies, List.mem_append]
  exact H

/-- BladeBorrowEffects.v `load_complete`. -/
theorem load_complete (g : graph) (b a : ℕ) (H : read_path g b a) :
    affected (load_summary g b) (some a) = true := by
  unfold load_summary
  by_cases C : closed (dependencies g) (read_set g b) = true
  · simp only [C, ↓reduceIte]
    exact (member_iff _ _).mpr ((worklist_exact _ _ _ C a).mpr H)
  · simp [C, affected]

/-- Storage identity under a view need not be invertible. The maps below may gather, repeat or
drop indices. An indirect address expression is evaluated in the same read tree. -/
inductive query where
  | Leaf (root slot : ℕ)
  | Gather (root : ℕ) (index : query)
  | Combine (f : ℕ → ℕ → ℕ) (l r : query)

def sources (q : query) : List ℕ :=
  match q with
  | .Leaf a _ => [a]
  | .Gather a i => a :: sources i
  | .Combine _ l r => sources l ++ sources r

abbrev pools := ℕ → ℕ → ℕ

def evaluate (m : pools) (q : query) : ℕ :=
  match q with
  | .Leaf a k => m a k
  | .Gather a i => m a (evaluate m i)
  | .Combine f l r => f (evaluate m l) (evaluate m r)

/-- BladeBorrowEffects.v `query_congruent`. -/
theorem query_congruent (q : query) (m n : pools)
    (H : ∀ a, a ∈ sources q → ∀ k, m a k = n a k) : evaluate m q = evaluate n q := by
  induction q with
  | Leaf a k => exact H a (by simp [sources]) k
  | Gather a i ih =>
    simp only [evaluate]
    rw [ih (fun x hx => H x (by simp [sources, hx]))]
    exact H a (by simp [sources]) _
  | Combine f l r ihl ihr =>
    simp only [evaluate]
    rw [ihl (fun x hx => H x (by simp [sources, hx])),
      ihr (fun x hx => H x (by simp [sources, hx]))]

/-! A concrete write may travel down calls, then through a view or mutable argument. Unknown
call targets must use the wildcard. -/

def callset (g : graph) (f : ℕ) : List ℕ := close g.callees [f] g.bound
def targets (g : graph) (f : ℕ) : List ℕ := (callset g f).flatMap g.stores
def writeset (g : graph) (f : ℕ) : List ℕ := close g.views (targets g f) g.bound
def known (g : graph) (f : ℕ) : Bool :=
  closed g.callees (callset g f) && closed g.views (writeset g f)
def touches_root (g : graph) (f a : ℕ) : Prop :=
  ∃ x y, reaches g.callees [f] x ∧ y ∈ g.stores x ∧ reaches g.views [y] a

/-- BladeBorrowEffects.v `widen_seed`. -/
theorem widen_seed (next : edges) (x : ℕ) (xs : List ℕ) (a : ℕ) (X : x ∈ xs)
    (H : reaches next [x] a) : reaches next xs a := by
  induction H with
  | Seed w hw =>
    simp only [List.mem_singleton] at hw
    subst hw
    exact .Seed _ X
  | Follow u w _ hw ih => exact .Follow u w ih hw

/-- BladeBorrowEffects.v `writes_complete`. -/
theorem writes_complete (g : graph) (f a : ℕ) (H : known g f = true) :
    a ∈ writeset g f ↔ touches_root g f a := by
  unfold known at H
  rw [Bool.and_eq_true] at H
  obtain ⟨C, W⟩ := H
  unfold writeset at W ⊢
  rw [worklist_exact _ _ _ W]
  constructor
  · intro P
    induction P with
    | Seed x hx =>
      unfold targets at hx
      obtain ⟨j, J, T⟩ := List.mem_flatMap.mp hx
      exact ⟨j, x, (worklist_exact _ _ _ C j).mp J, T, .Seed x (by simp)⟩
    | Follow x y _ hy ih =>
      obtain ⟨j, k, R, T, A⟩ := ih
      exact ⟨j, k, R, T, .Follow x y A hy⟩
  · rintro ⟨x, y, R, T, A⟩
    refine widen_seed _ y _ a ?_ A
    exact List.mem_flatMap.mpr ⟨x, (worklist_exact _ _ _ C x).mpr R, T⟩

def may_conflict (g : graph) (f b : ℕ) : Bool :=
  if known g f then (writeset g f).any (fun a => affected (load_summary g b) (some a))
  else true

/-- BladeBorrowEffects.v `conflict_complete`. -/
theorem conflict_complete (g : graph) (f b a : ℕ) (R : read_path g b a)
    (W : touches_root g f a) : may_conflict g f b = true := by
  unfold may_conflict
  by_cases K : known g f = true
  · simp only [K, ↓reduceIte]
    rw [List.any_eq_true]
    exact ⟨a, (writes_complete g f a K).mpr W, load_complete g b a R⟩
  · simp [K]

/-- A call can perform any finite sequence of covered writes. -/
def put (m : pools) (e : (ℕ × ℕ) × ℕ) : pools :=
  fun a k => if (a == e.1.1) && (k == e.1.2) then e.2 else m a k

/-- BladeBorrowEffects.v `call_preserves_read`. -/
theorem call_preserves_read (g : graph) (f b : ℕ) (q : query)
    (R : ∀ a, a ∈ sources q → read_path g b a) (N : may_conflict g f b = false)
    (events : List ((ℕ × ℕ) × ℕ)) (E : ∀ e ∈ events, touches_root g f e.1.1) (m : pools) :
    evaluate (events.foldl put m) q = evaluate m q := by
  induction events generalizing m with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨⟨a, k⟩, v⟩ := e
    simp only [List.foldl_cons]
    rw [ih (fun e he => E e (List.mem_cons_of_mem _ he))]
    apply query_congruent
    intro r P j
    simp only [put]
    by_cases A : r = a
    · subst A
      have h := conflict_complete g f b r (R r P) (E ((r, k), v) (by simp))
      rw [N] at h
      exact Bool.noConfusion h
    · simp [A]

/-- Project a call summary to the existing dirty bit. -/
def mark_call (g : graph) (f : ℕ) (d : facts) : facts :=
  fun b => dirty_if (d b) (may_conflict g f b)

/-- BladeBorrowEffects.v `accepted_call_read`. -/
theorem accepted_call_read (g : graph) (f b : ℕ) (d : facts) (q : query) (L : d b ≠ Off)
    (U : usable (mark_call g f d) b = true) (R : ∀ a, a ∈ sources q → read_path g b a)
    (events : List ((ℕ × ℕ) × ℕ)) (E : ∀ e ∈ events, touches_root g f e.1.1) (m : pools) :
    evaluate (events.foldl put m) q = evaluate m q := by
  refine call_preserves_read g f b q R ?_ events E m
  unfold usable mark_call at U
  cases hd : d b <;> cases hc : may_conflict g f b <;> simp_all [dirty_if]

def singleton_edge (i j : ℕ) : edges := fun n => if n = i then [j] else []
protected def none : edges := fun _ => []
def chain : graph :=
  Graph (singleton_edge 4 5) (singleton_edge 6 5) (singleton_edge 2 3) (singleton_edge 3 4)
    (singleton_edge 7 8) (singleton_edge 8 6) 5

/-- BladeBorrowEffects.v `indirect_conflict`. -/
theorem indirect_conflict : may_conflict chain 7 2 = true ∧ may_conflict chain 7 9 = false := by
  decide

/-- BladeBorrowEffects.v `unresolved_frontier_fails_closed`. -/
theorem unresolved_frontier_fails_closed :
    let g := Graph BorrowEffects.none BorrowEffects.none BorrowEffects.none BorrowEffects.none
      (singleton_edge 1 2) BorrowEffects.none 0
    may_conflict g 1 9 = true := by
  decide

end Blade.BorrowEffects
