module

public import Mathlib
public import BladeProofs.Materialization

/-!
# BladeBorrowExecution.v

P2. Simulation at the boundary of `Lowering.judgeBorrows`. The input already names the borrowers
and the roots reached via aliases, captures and calls. The model has `Live`, the domain of
`Dirty` and the presence of a hit; it omits diagnostic provenance.

Encoding: Rocq's module alias `M` is the namespace `Blade.Materialization`; `Nat.eq_dec` is
`Nat.decEq`; `existsb (Nat.eqb r) rs` is `rs.any (fun a => r == a)`; `tt` is `()`. The section
hypothesis `respects` is an explicit argument of the theorems that use it.
-/

@[expose] public section

namespace Blade.BorrowExecution

open Blade.Materialization (descriptor)

inductive status where
  | Off
  | Clean
  | Dirty
deriving DecidableEq, Repr

export status (Off Clean Dirty)

abbrev facts := ℕ → status

def update {T : Type} (f : ℕ → T) (x : ℕ) (v : T) (y : ℕ) : T :=
  if y = x then v else f y

def join_one (a b : status) : status :=
  match a, b with
  | Dirty, _ | _, Dirty => Dirty
  | Clean, _ | _, Clean => Clean
  | _, _ => Off

def join (a b : facts) : facts := fun x => join_one (a x) (b x)

/-- A known write affects the reverse readers of that root and every `ReadsAnything` borrower.
An unknown write affects all live borrowers. -/
inductive footprint where
  | AllRoots
  | Roots (rs : List ℕ)
deriving DecidableEq, Repr

export footprint (AllRoots Roots)

def affected (reads : footprint) (target : Option ℕ) : Bool :=
  match reads, target with
  | Roots rs, some r => rs.any (fun a => r == a)
  | _, _ => true

def dirty_if (s : status) (hit : Bool) : status :=
  match s with
  | Off => Off
  | _ => if hit then Dirty else s

def mark (reads : ℕ → footprint) (s : facts) (target : Option ℕ) : facts :=
  fun b => dirty_if (s b) (affected (reads b) target)

def usable (s : facts) (b : ℕ) : Bool :=
  match s b with
  | Dirty => false
  | _ => true

/-- One cache per deferred binder. `none` recomputes at use time. A snapshot is an independent
finite list. `slots` counts payload writes, including rebindings. -/
structure state (V : Type) where
  State ::
  memory : ℕ → V
  cache : ℕ → Option (List V)
  frozen : ℕ → List V
  outputs : List V
  slots : ℕ

inductive code (V X : Type) where
  | Skip
  | Bind (b : ℕ)
  | Write (unknown : Bool) (address : ℕ) (v : V)
  | Use (b : ℕ) (x : X)
  | Snapshot (b : ℕ)
  | Saved (b : ℕ) (x : X)
  | Seq (first second : code V X)
  | Branch (taken : Bool) (yes no : code V X)

export code (Skip Bind Write Use Snapshot Saved Seq Branch)

section Execution

variable {V X : Type} (zero : V) (layout : ℕ → descriptor X V) (reads : ℕ → footprint)

/-- The cell function receives only the roots in the footprint. -/
def restrict (r : footprint) (m : ℕ → V) : ℕ → V :=
  match r with
  | AllRoots => m
  | Roots rs => fun a => if rs.any (fun x => a == x) then m a else zero

variable (cell : ℕ → (ℕ → V) → ℕ → V)

def produce (b : ℕ) (m : ℕ → V) : ℕ → V := cell b (restrict zero (reads b) m)
def size (b : ℕ) : ℕ := (layout b).slot_count
def pack (b : ℕ) (m : ℕ → V) : List V :=
  Materialization.buffer (size layout b) (produce zero reads cell b m)
def unpack (b : ℕ) (buf : List V) : X → V :=
  Materialization.reconstruct zero (layout b) (fun k => buf.getD k zero)
def live (b : ℕ) (m : ℕ → V) : X → V :=
  Materialization.reconstruct zero (layout b) (produce zero reads cell b m)

/-- BladeBorrowExecution.v `read_pack`. -/
theorem read_pack (b : ℕ) (m : ℕ → V) (x : X) :
    unpack zero layout b (pack zero layout reads cell b m) x = live zero layout reads cell b m x :=
  Materialization.packed_read_equals_virtual zero _ _ x

/-- BladeBorrowExecution.v `unaffected`. `respects`: cell functions are extensional in their
backing reads. -/
theorem unaffected
    (respects : ∀ b (m n : ℕ → V), (∀ a, m a = n a) → ∀ k, cell b m k = cell b n k)
    (b : ℕ) (m : ℕ → V) (address : ℕ) (value : V)
    (H : affected (reads b) (some address) = false) (x : X) :
    live zero layout reads cell b (Materialization.write_store m address value) x =
      live zero layout reads cell b m x := by
  have E : ∀ a, restrict zero (reads b) (Materialization.write_store m address value) a =
      restrict zero (reads b) m a := by
    intro a
    cases hr : reads b with
    | AllRoots => rw [hr] at H; simp [affected] at H
    | Roots rs =>
      rw [hr] at H
      simp only [affected] at H
      simp only [restrict, Materialization.write_store]
      by_cases ha : a = address
      · subst ha; rw [H]; simp
      · simp only [ha, ↓reduceIte]
  simp only [live, Materialization.reconstruct, produce]
  cases (layout b).locate x with
  | none => rfl
  | some p =>
    obtain ⟨k, f⟩ := p
    simp only [respects b _ _ E k]

def current (s : state V) (b : ℕ) : X → V :=
  match s.cache b with
  | some buf => unpack zero layout b buf
  | none => live zero layout reads cell b s.memory

def matching (s : state V) (b : ℕ) : Prop :=
  ∀ x, current zero layout reads cell s b x = live zero layout reads cell b s.memory x

def valid (d : facts) (s : state V) : Prop :=
  ∀ b,
    match d b with
    | Off => s.cache b = none
    | Clean => matching zero layout reads cell s b
    | Dirty => True

def visible_state (s : state V) : (ℕ → V) × (ℕ → List V) × List V :=
  (s.memory, s.frozen, s.outputs)

def simulation (d : facts) (s t : state V) : Prop :=
  valid zero layout reads cell d s ∧ valid zero layout reads cell d t ∧
    visible_state s = visible_state t

/-- BladeBorrowExecution.v `usable_read`. -/
theorem usable_read (d : facts) (s : state V) (b : ℕ) (H : valid zero layout reads cell d s)
    (U : usable d b = true) : matching zero layout reads cell s b := by
  have Hb := H b
  unfold usable at U
  cases hd : d b with
  | Off =>
    simp only [hd] at Hb
    intro x
    simp only [current, Hb]
  | Clean => simp only [hd] at Hb; exact Hb
  | Dirty => simp [hd] at U

/-- BladeBorrowExecution.v `valid_join_l`. -/
theorem valid_join_l (d e : facts) (s : state V) (H : valid zero layout reads cell d s) :
    valid zero layout reads cell (join d e) s := by
  intro b
  have Hb := H b
  unfold join
  cases hd : d b <;> cases he : e b <;> simp only [hd, join_one] at Hb ⊢ <;>
    first
    | trivial
    | (intro x; simp only [current, Hb])

/-- BladeBorrowExecution.v `valid_join_r`. -/
theorem valid_join_r (d e : facts) (s : state V) (H : valid zero layout reads cell e s) :
    valid zero layout reads cell (join d e) s := by
  intro b
  have Hb := H b
  unfold join
  cases hd : d b <;> cases he : e b <;> simp only [he, join_one] at Hb ⊢ <;>
    first
    | trivial
    | (intro x; simp only [current, Hb])

def bind (keep : Bool) (b : ℕ) (s : state V) : state V :=
  ⟨s.memory,
    update s.cache b (if keep then some (pack zero layout reads cell b s.memory) else none),
    s.frozen, s.outputs, s.slots + if keep then size layout b else 0⟩

/-- BladeBorrowExecution.v `valid_bind`. -/
theorem valid_bind (d : facts) (s : state V) (keep : Bool) (b : ℕ)
    (H : valid zero layout reads cell d s) :
    valid zero layout reads cell (update d b Clean) (bind zero layout reads cell keep b s) := by
  intro a
  have Ha := H a
  by_cases hab : a = b
  · subst hab
    simp only [update, ↓reduceIte]
    intro x
    cases keep
    · simp [current, bind, update]
    · simp only [current, bind, update, ↓reduceIte]
      exact read_pack zero layout reads cell a s.memory x
  · simp only [update, hab, ↓reduceIte]
    have hc : (bind zero layout reads cell keep b s).cache a = s.cache a := by
      simp [bind, update, hab]
    cases hd : d a with
    | Off => simp only [hd] at Ha ⊢; rw [hc]; exact Ha
    | Clean =>
      simp only [hd] at Ha ⊢
      intro x
      have hx := Ha x
      simp only [current, hc] at hx ⊢
      exact hx
    | Dirty => trivial

def write (address : ℕ) (value : V) (s : state V) : state V :=
  ⟨Materialization.write_store s.memory address value, s.cache, s.frozen, s.outputs, s.slots⟩

/-- BladeBorrowExecution.v `valid_write`. -/
theorem valid_write
    (respects : ∀ b (m n : ℕ → V), (∀ a, m a = n a) → ∀ k, cell b m k = cell b n k)
    (d : facts) (s : state V) (unknown : Bool) (address : ℕ) (value : V)
    (H : valid zero layout reads cell d s) :
    valid zero layout reads cell (mark reads d (if unknown then none else some address))
      (write address value s) := by
  intro b
  have Hb := H b
  simp only [mark]
  cases hd : d b with
  | Off => simp only [hd, dirty_if] at Hb ⊢; exact Hb
  | Dirty => simp only [dirty_if, ite_self]
  | Clean =>
    simp only [hd] at Hb
    simp only [dirty_if]
    cases E : affected (reads b) (if unknown then none else some address) with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases unknown with
      | true =>
        simp only [↓reduceIte] at E
        cases hr : reads b <;> simp [hr, affected] at E
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at E
        intro x
        have Hx := Hb x
        simp only [current, write] at Hx ⊢
        cases hc : s.cache b with
        | some buf =>
          simp only [hc] at Hx ⊢
          rw [Hx]
          exact (unaffected zero layout reads cell respects b _ address value E x).symm
        | none => rfl

/-- Snapshot consumes the deferred source, leaving the original borrower and its invalidation
state intact. -/
def save (b : ℕ) (s : state V) : state V :=
  ⟨s.memory, s.cache, update s.frozen b (pack zero layout reads cell b s.memory), s.outputs,
    s.slots + size layout b⟩

def emit (v : V) (s : state V) : state V :=
  ⟨s.memory, s.cache, s.frozen, v :: s.outputs, s.slots⟩

def check (p : code V X) (d : facts) : Option facts :=
  match p with
  | Skip | Saved _ _ => some d
  | Bind b => some (update d b Clean)
  | Write unknown a _ => some (mark reads d (if unknown then none else some a))
  | Use b _ | Snapshot b => if usable d b then some d else none
  | Seq l r =>
    match check l d with
    | some e => check r e
    | none => none
  | Branch _ l r =>
    match check l d, check r d with
    | some e, some f => some (join e f)
    | _, _ => none

def run (keep : ℕ → Bool) (p : code V X) (s : state V) : state V :=
  match p with
  | Skip => s
  | Bind b => bind zero layout reads cell (keep b) b s
  | Write _ a v => write a v s
  | Use b x => emit (current zero layout reads cell s b x) s
  | Snapshot b => save zero layout reads cell b s
  | Saved b x => emit (unpack zero layout b (s.frozen b) x) s
  | Seq l r => run keep r (run keep l s)
  | Branch taken l r => if taken then run keep l s else run keep r s

/-- BladeBorrowExecution.v `sim_emit`. -/
theorem sim_emit (d : facts) (s t : state V) (v w : V)
    (S : simulation zero layout reads cell d s t) (h : v = w) :
    simulation zero layout reads cell d (emit v s) (emit w t) := by
  subst h
  obtain ⟨A, B, H⟩ := S
  refine ⟨A, B, ?_⟩
  simp only [visible_state, emit, Prod.mk.injEq] at H ⊢
  obtain ⟨h1, h2, h3⟩ := H
  simp [h1, h2, h3]

/-- BladeBorrowExecution.v `checked_execution`. -/
theorem checked_execution
    (respects : ∀ b (m n : ℕ → V), (∀ a, m a = n a) → ∀ k, cell b m k = cell b n k)
    (p : code V X) (d e : facts) (s t : state V) (left right : ℕ → Bool)
    (H : check reads p d = some e) (S : simulation zero layout reads cell d s t) :
    simulation zero layout reads cell e (run zero layout reads cell left p s)
      (run zero layout reads cell right p t) := by
  induction p generalizing d e s t with
  | Skip => simp only [check, Option.some.injEq] at H; subst H; exact S
  | Bind b =>
    simp only [check, Option.some.injEq] at H; subst H
    obtain ⟨A, B, K⟩ := S
    exact ⟨valid_bind zero layout reads cell d s _ b A,
      valid_bind zero layout reads cell d t _ b B, K⟩
  | Write u a v =>
    simp only [check, Option.some.injEq] at H; subst H
    obtain ⟨A, B, K⟩ := S
    refine ⟨valid_write zero layout reads cell respects d s u a v A,
      valid_write zero layout reads cell respects d t u a v B, ?_⟩
    simp only [visible_state, Prod.mk.injEq] at K ⊢
    obtain ⟨h1, h2, h3⟩ := K
    simp [run, write, h1, h2, h3]
  | Use b x =>
    simp only [check] at H
    cases U : usable d b with
    | false => simp [U] at H
    | true =>
      simp only [U, ↓reduceIte, Option.some.injEq] at H; subst H
      refine sim_emit zero layout reads cell d s t _ _ S ?_
      obtain ⟨A, B, K⟩ := S
      rw [usable_read zero layout reads cell d s b A U x,
        usable_read zero layout reads cell d t b B U x]
      simp only [visible_state, Prod.mk.injEq] at K
      rw [K.1]
  | Snapshot b =>
    simp only [check] at H
    cases U : usable d b with
    | false => simp [U] at H
    | true =>
      simp only [U, ↓reduceIte, Option.some.injEq] at H; subst H
      obtain ⟨A, B, K⟩ := S
      refine ⟨A, B, ?_⟩
      simp only [visible_state, Prod.mk.injEq] at K ⊢
      obtain ⟨h1, h2, h3⟩ := K
      simp [run, save, h1, h2, h3]
  | Saved b x =>
    simp only [check, Option.some.injEq] at H; subst H
    refine sim_emit zero layout reads cell d s t _ _ S ?_
    obtain ⟨_, _, K⟩ := S
    simp only [visible_state, Prod.mk.injEq] at K
    rw [K.2.1]
  | Seq l r ihl ihr =>
    simp only [check] at H
    cases L : check reads l d with
    | none => simp [L] at H
    | some m =>
      simp only [L] at H
      exact ihr m e _ _ H (ihl d m s t L S)
  | Branch c l r ihl ihr =>
    simp only [check] at H
    cases L : check reads l d with
    | none => simp [L] at H
    | some m =>
      cases R : check reads r d with
      | none => simp [L, R] at H
      | some n =>
        simp only [L, R, Option.some.injEq] at H; subst H
        cases c with
        | true =>
          obtain ⟨A, B, K⟩ := ihl d m s t L S
          exact ⟨valid_join_l zero layout reads cell m n _ A,
            valid_join_l zero layout reads cell m n _ B, K⟩
        | false =>
          obtain ⟨A, B, K⟩ := ihr d n s t R S
          exact ⟨valid_join_r zero layout reads cell m n _ A,
            valid_join_r zero layout reads cell m n _ B, K⟩

def initial (m : ℕ → V) : state V := ⟨m, fun _ => none, fun _ => [], [], 0⟩
def empty : facts := fun _ => Off

/-- BladeBorrowExecution.v `borrow_elimination`. -/
theorem borrow_elimination
    (respects : ∀ b (m n : ℕ → V), (∀ a, m a = n a) → ∀ k, cell b m k = cell b n k)
    (p : code V X) (m : ℕ → V) (e : facts) (left right : ℕ → Bool)
    (H : check reads p empty = some e) :
    visible_state (run zero layout reads cell left p (initial m)) =
      visible_state (run zero layout reads cell right p (initial m)) := by
  have S : simulation zero layout reads cell empty (initial m) (initial m) :=
    ⟨fun _ => rfl, fun _ => rfl, rfl⟩
  exact (checked_execution zero layout reads cell respects p _ _ _ _ left right H S).2.2

/-- Account for the actual finite materializations along the executed path. Explicit detached
snapshots always pay for their own slots. -/
def traffic (keep : ℕ → Bool) (p : code V X) : ℕ :=
  match p with
  | Bind b => if keep b then size layout b else 0
  | Snapshot b => size layout b
  | Seq l r => traffic keep l + traffic keep r
  | Branch c l r => if c then traffic keep l else traffic keep r
  | _ => 0

/-- BladeBorrowExecution.v `written_slots`. -/
theorem written_slots (keep : ℕ → Bool) (p : code V X) (s : state V) :
    (run zero layout reads cell keep p s).slots = s.slots + traffic layout keep p := by
  induction p generalizing s with
  | Seq l r ihl ihr => simp only [run, traffic]; rw [ihr, ihl]; omega
  | Branch c l r ihl ihr => cases c <;> simp [run, traffic, ihl, ihr]
  | _ => simp [run, traffic, bind, write, emit, save]

/-- BladeBorrowExecution.v `elision_saves_slots`. -/
theorem elision_saves_slots (p : code V X) (keep : ℕ → Bool) :
    traffic layout (fun _ => false) p ≤ traffic layout keep p := by
  induction p with
  | Seq l r ihl ihr => simp only [traffic]; omega
  | Branch c l r ihl ihr => cases c <;> simp [traffic, ihl, ihr]
  | _ => simp [traffic]

/-- A private compute temporary. Its scratch borrower `b` stands for the source recipe at this
program point. Reserve `b` across an arbitrary intervening fragment, so no rebind can launder the
dirty bit. -/
def reserved (b : ℕ) (p : code V X) : Bool :=
  match p with
  | Bind a => !(a == b)
  | Seq l r | Branch _ l r => reserved b l && reserved b r
  | _ => true

/-- BladeBorrowExecution.v `cache_survives`. -/
theorem cache_survives (p : code V X) (b : ℕ) (keep : ℕ → Bool) (s : state V)
    (E : reserved b p = true) :
    (run zero layout reads cell keep p s).cache b = s.cache b := by
  induction p generalizing s with
  | Bind a =>
    simp only [reserved, Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq] at E
    have hba : ¬ b = a := fun h => E h.symm
    simp [run, bind, update, hba]
  | Seq l r ihl ihr =>
    simp only [reserved, Bool.and_eq_true] at E
    simp only [run]
    rw [ihr _ E.2, ihl _ E.1]
  | Branch c l r ihl ihr =>
    simp only [reserved, Bool.and_eq_true] at E
    cases c <;> simp [run, ihl _ E.1, ihr _ E.2]
  | _ => rfl

/-- BladeBorrowExecution.v `private_compute_elimination`. The early read is from a finite list
created before `p`; the late one reads the final store. -/
theorem private_compute_elimination
    (respects : ∀ b (m n : ℕ → V), (∀ a, m a = n a) → ∀ k, cell b m k = cell b n k)
    (b : ℕ) (p : code V X) (d e : facts) (s : state V) (left right : ℕ → Bool)
    (H : valid zero layout reads cell d s) (R : reserved b p = true)
    (C : check reads p (update d b Clean) = some e) (U : usable e b = true) :
    let before := pack zero layout reads cell b s.memory
    let early := run zero layout reads cell left p (bind zero layout reads cell true b s)
    let late := run zero layout reads cell right p (bind zero layout reads cell false b s)
    visible_state early = visible_state late ∧
      (∀ x, unpack zero layout b before x = live zero layout reads cell b late.memory x) ∧
      early.slots = s.slots + before.length + traffic layout left p ∧
      late.slots = s.slots + traffic layout right p := by
  intro before early late
  have S : simulation zero layout reads cell (update d b Clean)
      (bind zero layout reads cell true b s) (bind zero layout reads cell false b s) :=
    ⟨valid_bind zero layout reads cell d s true b H,
      valid_bind zero layout reads cell d s false b H, rfl⟩
  obtain ⟨A, B, K⟩ := checked_execution zero layout reads cell respects p _ _ _ _ left right C S
  refine ⟨K, ?_, ?_, ?_⟩
  · intro x
    have E := usable_read zero layout reads cell e _ b A U x
    simp only [current] at E
    rw [cache_survives zero layout reads cell p b left _ R] at E
    simp [bind, update] at E
    have hm : early.memory = late.memory := by
      simp only [visible_state, Prod.mk.injEq] at K
      exact K.1
    rw [← hm]
    exact E
  · show (run zero layout reads cell left p (bind zero layout reads cell true b s)).slots = _
    rw [written_slots]
    simp [before, pack, Materialization.buffer_cardinality, bind]
  · show (run zero layout reads cell right p (bind zero layout reads cell false b s)).slots = _
    rw [written_slots]
    simp [bind]

/-- BladeBorrowExecution.v `detached_read_after_write`. -/
theorem detached_read_after_write (b : ℕ) (s : state V) (a : ℕ) (v : V) (x : X) :
    unpack zero layout b ((write a v (save zero layout reads cell b s)).frozen b) x =
      live zero layout reads cell b s.memory x := by
  have h : (write a v (save zero layout reads cell b s)).frozen b =
      pack zero layout reads cell b s.memory := by
    simp [write, save, update]
  rw [h]
  exact read_pack zero layout reads cell b s.memory x

end Execution

/-- The first cell of deferred-borrow/003 and /004. The mutable root changes from 1 to 5. A
detached copy keeps 2, a live read returns 10. -/
def one_slot : descriptor Unit ℕ :=
  ⟨1, fun _ => some (0, fun x => x), by intro x k f H; cases H; exact Nat.one_pos⟩

def demo_reads (_ : ℕ) : footprint := Roots [0]

def demo (keep : Bool) (p : code ℕ Unit) : state ℕ :=
  run 0 (fun _ => one_slot) demo_reads (fun _ m _ => 2 * m 0) (fun _ => keep) p
    (initial (fun _ => 1))

def between_reads : code ℕ Unit :=
  Seq (Bind 0) (Seq (Use 0 ()) (Seq (Write false 0 5) (Use 0 ())))

/-- BladeBorrowExecution.v `dirty_use_witness`. -/
theorem dirty_use_witness :
    check demo_reads between_reads empty = none ∧
      (demo true between_reads).outputs.reverse = [2, 2] ∧
      (demo false between_reads).outputs.reverse = [2, 10] :=
  ⟨rfl, rfl, rfl⟩

def detached : code ℕ Unit :=
  Seq (Bind 0) (Seq (Snapshot 0) (Seq (Write false 0 5) (Saved 0 ())))

/-- BladeBorrowExecution.v `snapshot_witness`. -/
theorem snapshot_witness :
    (∃ e, check demo_reads detached empty = some e) ∧
      (demo false detached).outputs = [2] ∧
      (demo true detached).slots = 2 ∧ (demo false detached).slots = 1 ∧
      check demo_reads (Seq detached (Use 0 ())) empty = none :=
  ⟨⟨_, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- BladeBorrowExecution.v `rebinding_loses_old_version`. -/
theorem rebinding_loses_old_version :
    let p : code ℕ Unit := Seq (Write false 0 5) (Bind 0)
    reserved 0 p = false ∧
      (∃ e, check demo_reads p (update empty 0 Clean) = some e ∧ usable e 0 = true) ∧
      (demo true (Seq (Bind 0) (Seq p (Use 0 ())))).outputs = [10] :=
  ⟨rfl, ⟨_, rfl, rfl⟩, rfl⟩

end Blade.BorrowExecution
