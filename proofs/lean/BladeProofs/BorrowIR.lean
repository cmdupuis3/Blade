module

public import Mathlib
public import BladeProofs.BorrowExecution

/-!
# BladeBorrowIR.v

A projection of `Lowering.judgeBorrowsTables` for top-level, pure maps with static shapes,
aliases, detached copies and scalar reads. All IDs inhabit one namespace. An eager stored array
owns its root. The model is the legality judgment, not scalar evaluation.

Encoding: `existsb (Nat.eqb x) xs` is `xs.any (fun y => x == y)`; `nodup Nat.eq_dec` is
`List.dedup` (both keep the last occurrence); `flat_map` is `List.flatMap`; `In` is `∈`;
`i =? x` in `lookup` is the decidable proposition `i = x`. The constructors of `form` are not
exported: write `form.Stored`.
-/

@[expose] public section

namespace Blade.BorrowIR

open Blade.BorrowExecution
open Blade.Materialization (descriptor)

def member (x : ℕ) (xs : List ℕ) : Bool := xs.any (fun y => x == y)

/-- BladeBorrowIR.v `member_iff`. -/
theorem member_iff (x : ℕ) (xs : List ℕ) : member x xs = true ↔ x ∈ xs := by
  simp [member]

/-! Compute a closure by rounds. The implementation uses worklists. A final check that the
frontier is empty supplies the bound even for cyclic inputs. There is no trusted fuel bound. -/

abbrev edges := ℕ → List ℕ

inductive reaches (next : edges) (start : List ℕ) : ℕ → Prop where
  | Seed (x : ℕ) : x ∈ start → reaches next start x
  | Follow (x y : ℕ) : reaches next start x → y ∈ next x → reaches next start y

def expand (next : edges) (seen : List ℕ) : List ℕ :=
  (seen ++ seen.flatMap next).dedup

def close (next : edges) (start : List ℕ) : ℕ → List ℕ
  | 0 => start
  | n + 1 => expand next (close next start n)

def closed (next : edges) (seen : List ℕ) : Bool :=
  seen.all (fun x => (next x).all (fun y => member y seen))

/-- BladeBorrowIR.v `close_seed`. -/
theorem close_seed (next : edges) (start : List ℕ) (n x : ℕ) (H : x ∈ start) :
    x ∈ close next start n := by
  induction n with
  | zero => exact H
  | succ n ih =>
    simp only [close, expand, List.mem_dedup, List.mem_append]
    exact Or.inl ih

/-- BladeBorrowIR.v `close_path`. -/
theorem close_path (next : edges) (start : List ℕ) (n x : ℕ) (H : x ∈ close next start n) :
    reaches next start x := by
  induction n generalizing x with
  | zero => exact .Seed x H
  | succ n ih =>
    simp only [close, expand, List.mem_dedup, List.mem_append, List.mem_flatMap] at H
    rcases H with A | ⟨y, Y, hx⟩
    · exact ih x A
    · exact .Follow y x (ih y Y) hx

/-- BladeBorrowIR.v `worklist_exact`. -/
theorem worklist_exact (next : edges) (start : List ℕ) (n : ℕ)
    (C : closed next (close next start n) = true) (x : ℕ) :
    x ∈ close next start n ↔ reaches next start x := by
  constructor
  · exact close_path next start n x
  · intro P
    induction P with
    | Seed x hx => exact close_seed next start n x hx
    | Follow x y _ hy ih =>
      unfold closed at C
      rw [List.all_eq_true] at C
      have h := C x ih
      rw [List.all_eq_true] at h
      exact (member_iff _ _).mp (h y hy)

/-- The F# table builds MENTIONS by a reverse search from each borrower. Forward reachability
from a reference has the identical relation. -/
def reverse_on (ids : List ℕ) (next : edges) : edges :=
  fun y => ids.filter (fun x => member y (next x))

/-- BladeBorrowIR.v `prepend_edge`. -/
theorem prepend_edge (next : edges) (x y z : ℕ) (E : y ∈ next x) (H : reaches next [y] z) :
    reaches next [x] z := by
  induction H with
  | Seed w hw =>
    simp only [List.mem_singleton] at hw
    subst hw
    exact .Follow x w (.Seed x (by simp)) E
  | Follow u w _ hw ih => exact .Follow u w ih hw

/-- BladeBorrowIR.v `reverse_mentions`. -/
theorem reverse_mentions (ids : List ℕ) (next : edges) (H : ∀ x y, y ∈ next x → x ∈ ids)
    (a b : ℕ) : reaches next [a] b ↔ reaches (reverse_on ids next) [b] a := by
  constructor
  · intro R
    induction R with
    | Seed x hx =>
      simp only [List.mem_singleton] at hx
      subst hx
      exact .Seed x (by simp)
    | Follow x y _ hy ih =>
      refine prepend_edge _ y x a ?_ ih
      simp only [reverse_on, List.mem_filter]
      exact ⟨H x y hy, (member_iff _ _).mpr hy⟩
  · intro R
    induction R with
    | Seed x hx =>
      simp only [List.mem_singleton] at hx
      subst hx
      exact .Seed x (by simp)
    | Follow x y _ hy ih =>
      simp only [reverse_on, List.mem_filter] at hy
      exact prepend_edge _ y x b ((member_iff _ _).mp hy.2) ih

/-- Input constructors retain variable references, not transitive summaries. A callable
contributes reads of its body and captures to dependency analysis, but its kernel-private reads
do not force prints. Map operands here are named arrays. Alias is an array `IRVar`. -/
inductive form where
  | Stored
  | Callable (refs : List ℕ)
  | ApplyMap (arrays : List ℕ) (kernel : ℕ)
  | AliasOf (src : ℕ)
  | Compute (src : ℕ)
  | Index (src : ℕ)
  | Assign (root : ℕ)
deriving DecidableEq, Repr

abbrev program := List (ℕ × form)

def ids (p : program) : List ℕ := p.map Prod.fst

def lookup (p : program) (i : ℕ) : form :=
  match p with
  | [] => .Stored
  | (x, v) :: rest => if i = x then v else lookup rest i

def deferred (p : program) (i : ℕ) : Bool :=
  match lookup p i with
  | .ApplyMap _ _ | .AliasOf _ => true
  | _ => false

def refs_of (v : form) : List ℕ :=
  match v with
  | .Callable xs => xs
  | .ApplyMap xs k => k :: xs
  | .AliasOf a => [a]
  | _ => []

def refs (p : program) : edges := fun i => refs_of (lookup p i)
def closure (p : program) (next : edges) (start : List ℕ) : List ℕ := close next start p.length
def mentions (p : program) (i : ℕ) : List ℕ := (closure p (refs p) [i]).filter (deferred p)
def footprint_of (p : program) (i : ℕ) : footprint := Roots (closure p (refs p) (refs p i))

/-- BladeBorrowIR.v `refs_in_domain`. -/
theorem refs_in_domain (p : program) (i j : ℕ) (H : j ∈ refs p i) : i ∈ ids p := by
  induction p with
  | nil => simp [refs, lookup, refs_of] at H
  | cons row p ih =>
    obtain ⟨x, v⟩ := row
    simp only [refs, lookup] at H
    simp only [ids, List.map_cons, List.mem_cons]
    by_cases E : i = x
    · exact Or.inl E
    · right
      simp only [E, ↓reduceIte] at H
      exact ih H

/-- BladeBorrowIR.v `mentions_correspond`. -/
theorem mentions_correspond (p : program) (i : ℕ)
    (H : closed (refs p) (closure p (refs p) [i]) = true) (b : ℕ) :
    b ∈ mentions p i ↔
      deferred p b = true ∧ reaches (reverse_on (ids p) (refs p)) [b] i := by
  unfold mentions closure at *
  rw [List.mem_filter, worklist_exact _ _ _ H, reverse_mentions _ _ (refs_in_domain p)]
  exact and_comm

/-- BladeBorrowIR.v `reads_cover`. -/
theorem reads_cover (p : program) (b : ℕ)
    (H : closed (refs p) (closure p (refs p) (refs p b)) = true) (a : ℕ) :
    affected (footprint_of p b) (some a) = true ↔ reaches (refs p) (refs p b) a := by
  show member a (closure p (refs p) (refs p b)) = true ↔ _
  rw [member_iff]
  exact worklist_exact _ _ _ H a

/-! The print worklist starts with forced and materialized names. Only forced names and
positive-length dependency paths print. Alias class expansion follows, once. There are no tuple
projections here. -/

def children (p : program) : edges := fun i => (refs p i).filter (deferred p)
def force_seed (v : form) : List ℕ := match v with | .Index a => [a] | _ => []
def materialize_seed (v : form) : List ℕ := match v with | .Compute a => [a] | _ => []
def seeds (p : program) (f : form → List ℕ) : List ℕ :=
  (p.flatMap (fun pair => f pair.2)).filter (deferred p)
def forced (p : program) : List ℕ := seeds p force_seed
def materialized (p : program) : List ℕ := seeds p materialize_seed
def print_start (p : program) : List ℕ := forced p ++ (materialized p).flatMap (children p)
def parent (p : program) : edges := fun i =>
  match lookup p i with
  | .AliasOf a => [a]
  | _ => []
def same_class (p : program) (a b : ℕ) : Bool :=
  (closure p (parent p) [a]).any (fun k => member k (closure p (parent p) [b]))
def prints (p : program) : List ℕ :=
  (ids p).filter (fun b => (closure p (children p) (print_start p)).any (same_class p b))
def print_uses (p : program) : List ℕ := (prints p).flatMap (mentions p)

/-- BladeBorrowIR.v `print_correspond`. -/
theorem print_correspond (p : program)
    (C : closed (children p) (closure p (children p) (print_start p)) = true)
    (A : ∀ a, closed (parent p) (closure p (parent p) [a]) = true) (b : ℕ) :
    b ∈ prints p ↔
      b ∈ ids p ∧ ∃ a, reaches (children p) (print_start p) a ∧
        ∃ k, reaches (parent p) [b] k ∧ reaches (parent p) [a] k := by
  unfold prints
  rw [List.mem_filter, List.any_eq_true]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨a, P, Q⟩
    refine ⟨a, (worklist_exact _ _ _ C a).mp P, ?_⟩
    unfold same_class at Q
    rw [List.any_eq_true] at Q
    obtain ⟨k, E, F⟩ := Q
    exact ⟨k, (worklist_exact _ _ _ (A b) k).mp E,
      (worklist_exact _ _ _ (A a) k).mp ((member_iff _ _).mp F)⟩
  · rintro ⟨a, P, k, E, F⟩
    refine ⟨a, (worklist_exact _ _ _ C a).mpr P, ?_⟩
    unfold same_class
    rw [List.any_eq_true]
    exact ⟨k, (worklist_exact _ _ _ (A b) k).mpr E,
      (member_iff _ _).mpr ((worklist_exact _ _ _ (A a) k).mpr F)⟩

/-- A set of mentions projects to a sequence of uses. Each `Use` is a legality check, with no
commitment to evaluating a cell per edge. -/
def uses (xs : List ℕ) : code ℕ Unit :=
  match xs with
  | [] => .Skip
  | b :: rest => .Seq (.Use b ()) (uses rest)

/-- BladeBorrowIR.v `check_uses`. -/
theorem check_uses (xs : List ℕ) (r : ℕ → footprint) (d : facts) :
    check r (uses xs) d = if xs.all (usable d) then some d else none := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [uses, check, List.all_cons]
    by_cases U : usable d a = true <;> simp [U, ih]

def walk_binding (p : program) (row : ℕ × form) : code ℕ Unit :=
  match row with
  | (b, v) =>
    match v with
    | .ApplyMap _ _ | .AliasOf _ => .Bind b
    | .Assign a => .Write false a 1
    | .Compute a | .Index a => uses (mentions p a)
    | .Stored | .Callable _ => .Skip

def walk (p : program) : code ℕ Unit :=
  p.foldr (fun row tail => .Seq (walk_binding p row) tail) .Skip

def lowered (p : program) : code ℕ Unit := .Seq (walk p) (uses (print_uses p))

def accepts (p : program) : Bool :=
  match check (footprint_of p) (lowered p) empty with
  | some _ => true
  | none => false

/-- BladeBorrowIR.v `print_gate`. -/
theorem print_gate (p : program) (d : facts)
    (H : check (footprint_of p) (walk p) empty = some d) :
    accepts p = true ↔ ∀ a b, a ∈ prints p → b ∈ mentions p a → d b ≠ Dirty := by
  have E : (print_uses p).all (usable d) = true ↔
      ∀ a b, a ∈ prints p → b ∈ mentions p a → d b ≠ Dirty := by
    rw [List.all_eq_true]
    unfold print_uses usable
    constructor
    · intro A a b P B
      have h := A b (List.mem_flatMap.mpr ⟨a, P, B⟩)
      cases hd : d b <;> simp_all
    · intro A b B
      obtain ⟨a, P, B⟩ := List.mem_flatMap.mp B
      have h := A a b P B
      cases hd : d b <;> simp_all
  rw [← E]
  have hc : check (footprint_of p) (lowered p) empty =
      if (print_uses p).all (usable d) then some d else none := by
    show (match check (footprint_of p) (walk p) empty with
      | some e => check (footprint_of p) (uses (print_uses p)) e
      | none => none) = _
    rw [H]
    exact check_uses _ _ _
  unfold accepts
  rw [hc]
  cases (print_uses p).all (usable d) <;> simp

/-- The executable certificate checks closed frontiers on all referenced names as well as alias
chains and the force worklist. -/
def complete (p : program) : Bool :=
  closed (children p) (closure p (children p) (print_start p)) &&
    (ids p).all (fun i =>
      closed (refs p) (closure p (refs p) [i]) &&
        closed (refs p) (closure p (refs p) (refs p i)) &&
        closed (parent p) (closure p (parent p) [i]))

/-- BladeBorrowIR.v `outside`. -/
theorem outside (p : program) (i : ℕ) (H : i ∉ ids p) : lookup p i = .Stored := by
  induction p with
  | nil => rfl
  | cons row p ih =>
    obtain ⟨x, v⟩ := row
    simp only [ids, List.map_cons, List.mem_cons, not_or] at H
    simp only [lookup, H.1, ↓reduceIte]
    exact ih H.2

/-- BladeBorrowIR.v `parent_complete`. -/
theorem parent_complete (p : program) (H : complete p = true) (b : ℕ) :
    closed (parent p) (closure p (parent p) [b]) = true := by
  unfold complete at H
  rw [Bool.and_eq_true, List.all_eq_true] at H
  obtain ⟨_, H⟩ := H
  by_cases B : b ∈ ids p
  · have h := H b B
    simp only [Bool.and_eq_true] at h
    exact h.2
  · have E : ∀ n y, y ∈ close (parent p) [b] n → y = b := by
      intro n
      induction n with
      | zero => intro y Y; simpa [close] using Y
      | succ n ih =>
        intro y Y
        simp only [close, expand, List.mem_dedup, List.mem_append, List.mem_flatMap] at Y
        rcases Y with Y | ⟨z, Z, A⟩
        · exact ih y Y
        · have hz := ih z Z
          subst hz
          simp [parent, outside p _ B] at A
    unfold closed
    rw [List.all_eq_true]
    intro x X
    have hx := E _ x X
    subst hx
    simp [parent, outside p _ B]

/-- BladeBorrowIR.v `certified_summary`. -/
theorem certified_summary (p : program) (H : complete p = true) :
    (∀ i, i ∈ ids p →
      (∀ b, b ∈ mentions p i ↔
        deferred p b = true ∧ reaches (reverse_on (ids p) (refs p)) [b] i) ∧
      (∀ a, affected (footprint_of p i) (some a) = true ↔ reaches (refs p) (refs p i) a)) ∧
    (∀ b, b ∈ prints p ↔
      b ∈ ids p ∧ ∃ a, reaches (children p) (print_start p) a ∧
        ∃ k, reaches (parent p) [b] k ∧ reaches (parent p) [a] k) := by
  have P := parent_complete p H
  unfold complete at H
  rw [Bool.and_eq_true, List.all_eq_true] at H
  obtain ⟨C, H⟩ := H
  refine ⟨?_, print_correspond p C P⟩
  intro i I
  have h := H i I
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨M, R⟩, _⟩ := h
  exact ⟨mentions_correspond p i M, reads_cover p i R⟩

/-! Connect the graph to pure execution. Evaluate the direct expression for a producer as a
finite read tree. A `Stored` or `Compute` dependency reads its own root, a transparent node
evaluates its children. The consumer combines the resulting values by an arbitrary total
function. Fuel specifies expression depth. This does not infer termination of recursive IR or
attach a meaning to a truncated source expression. -/
section Cells

variable {V : Type} (zero : V) (p : program) (combine : ℕ → ℕ → List V → V)

def eval_node (fuel : ℕ) (m : ℕ → V) (i k : ℕ) : V :=
  match lookup p i with
  | .Stored | .Compute _ => m i
  | _ =>
    match fuel with
    | 0 => zero
    | n + 1 => combine i k ((refs p i).map (fun a => eval_node n m a k))

def recipe (b : ℕ) (m : ℕ → V) (k : ℕ) : V :=
  combine b k ((refs p b).map (fun a => eval_node zero p combine p.length m a k))

/-- BladeBorrowIR.v `eval_depends`. -/
theorem eval_depends (n : ℕ) (m u : ℕ → V) (i k : ℕ)
    (H : ∀ a, reaches (refs p) [i] a → m a = u a) :
    eval_node zero p combine n m i k = eval_node zero p combine n u i k := by
  induction n generalizing i with
  | zero =>
    unfold eval_node
    split
    all_goals first
      | exact H i (.Seed i (by simp))
      | rfl
  | succ n ih =>
    unfold eval_node
    split
    all_goals first
      | exact H i (.Seed i (by simp))
      | (simp only
         congr 1
         apply List.map_congr_left
         intro y Y
         exact ih y (fun a A => H a (prepend_edge _ _ _ _ Y A)))

/-- BladeBorrowIR.v `recipe_depends`. -/
theorem recipe_depends (b : ℕ) (m u : ℕ → V) (k : ℕ)
    (H : ∀ a, reaches (refs p) (refs p b) a → m a = u a) :
    recipe zero p combine b m k = recipe zero p combine b u k := by
  unfold recipe
  congr 1
  apply List.map_congr_left
  intro i I
  apply eval_depends
  intro a A
  apply H
  induction A with
  | Seed x hx =>
    simp only [List.mem_singleton] at hx
    subst hx
    exact .Seed _ I
  | Follow x y _ hy ih => exact .Follow x y ih hy

/-- BladeBorrowIR.v `footprint_adequate`. -/
theorem footprint_adequate (C : complete p = true) (b : ℕ) (B : b ∈ ids p) (m : ℕ → V)
    (k : ℕ) :
    produce zero (footprint_of p) (recipe zero p combine) b m k =
      recipe zero p combine b m k := by
  unfold produce
  apply recipe_depends
  intro a A
  have E := (((certified_summary p C).1 b B).2 a).mpr A
  simp only [footprint_of, affected] at E
  simp only [footprint_of, restrict, E, ↓reduceIte]

end Cells

/-- BladeBorrowIR.v `projected_elimination`. Here outputs trace the uses in the projection,
including implicit print checks. This is not an interpretation of Blade's output text. -/
theorem projected_elimination (p : program) (H : accepts p = true)
    (layout : ℕ → descriptor Unit ℕ) (m : ℕ → ℕ) (left right : ℕ → Bool)
    (combine : ℕ → ℕ → List ℕ → ℕ) :
    let f := recipe 0 p combine
    visible_state (run 0 layout (footprint_of p) f left (lowered p) (initial m)) =
      visible_state (run 0 layout (footprint_of p) f right (lowered p) (initial m)) := by
  intro f
  unfold accepts at H
  cases E : check (footprint_of p) (lowered p) empty with
  | none => simp [E] at H
  | some e =>
    refine borrow_elimination 0 layout (footprint_of p) f ?_ (lowered p) m e left right E
    intro b a u A k
    exact recipe_depends 0 p combine b a u k (fun x _ => A x)

end Blade.BorrowIR
