module

public import Mathlib
public import BladeProofs.StructuralIdentity

/-!
# BladeMaterialization.v

Materialization elimination for finite canonical producer graphs. Nodes have frozen semantic
keys, descriptors, and scalar expression trees. A retained node stores a real finite list; an
eliminated node retains a reader over its lexical predecessor environment.

Scope, as in the Rocq file: scalar operations are pure total functions. Effectful or partial
kernels stay opaque obligations. Snapshot readers capture immutable mathematical stores. Type
correctness, source-to-graph lowering, storage availability, legal traversal and resource costs
remain compiler obligations.

Encoding: the section parameters `Coord`, `Value` are explicit type arguments of the types
defined here; `nth k l d` is `l.getD k d`; `seq 0 n` is `List.range n`; `key_eq_dec` is the
derived `DecidableEq value_key`.
-/

@[expose] public section

namespace Blade.Materialization

open Blade.StructuralIdentity (value_key)

section Materialization

variable {Coord Value : Type} (zero : Value)

abbrev reader (Coord Value : Type) := Coord → Value
abbrev environment (Coord Value : Type) := value_key → reader Coord Value

def env_equiv (a b : environment Coord Value) : Prop := ∀ key x, a key x = b key x

/-- BladeMaterialization.v `env_equiv_refl`. -/
theorem env_equiv_refl (env : environment Coord Value) : env_equiv env env :=
  fun _ _ => rfl

def bind (env : environment Coord Value) (key : value_key) (value : reader Coord Value) :
    environment Coord Value :=
  fun other => if other = key then value else env other

/-- BladeMaterialization.v `bind_congruent`. -/
theorem bind_congruent (a b : environment Coord Value) (key : value_key)
    (u v : reader Coord Value) (H : env_equiv a b) (Hu : ∀ x, u x = v x) :
    env_equiv (bind a key u) (bind b key v) := by
  intro other x
  unfold bind
  split_ifs
  · exact Hu x
  · exact H other x

/-- The finite payload is separate from the complete logical read. Actions are applied only to
stored representatives, never to structural zeros. -/
structure descriptor (Coord Value : Type) where
  Descriptor ::
  slot_count : ℕ
  locate : Coord → Option (ℕ × (Value → Value))
  locate_bound : ∀ x k action, locate x = some (k, action) → k < slot_count

def reconstruct (d : descriptor Coord Value) (cells : ℕ → Value) (x : Coord) : Value :=
  match d.locate x with
  | none => zero
  | some (k, action) => action (cells k)

def buffer (n : ℕ) (cells : ℕ → Value) : List Value := (List.range n).map cells

omit zero in
/-- BladeMaterialization.v `nth_tabulation`. -/
theorem nth_tabulation (n start k : ℕ) (cells : ℕ → Value) (default : Value) (h : k < n) :
    ((List.range' start n).map cells).getD k default = cells (start + k) := by
  simp [List.getD_eq_getElem?_getD, h]

/-- BladeMaterialization.v `buffer_readback`. -/
theorem buffer_readback (n : ℕ) (cells : ℕ → Value) (k : ℕ) (h : k < n) :
    (buffer n cells).getD k zero = cells k := by
  simp [buffer, List.getD_eq_getElem?_getD, h]

omit zero in
/-- BladeMaterialization.v `buffer_cardinality`. -/
theorem buffer_cardinality (n : ℕ) (cells : ℕ → Value) : (buffer n cells).length = n := by
  simp [buffer]

def packed_read (d : descriptor Coord Value) (cells : ℕ → Value) : Coord → Value :=
  reconstruct zero d (fun k => (buffer d.slot_count cells).getD k zero)

/-- BladeMaterialization.v `packed_read_equals_virtual`. -/
theorem packed_read_equals_virtual (d : descriptor Coord Value) (cells : ℕ → Value) (x : Coord) :
    packed_read zero d cells x = reconstruct zero d cells x := by
  unfold packed_read reconstruct
  cases E : d.locate x with
  | none => rfl
  | some p =>
    obtain ⟨k, action⟩ := p
    simp only [buffer_readback zero _ _ _ (d.locate_bound x k action E)]

/-- BladeMaterialization.v `structural_zero_survives_elimination`. -/
theorem structural_zero_survives_elimination (d : descriptor Coord Value) (cells : ℕ → Value)
    (x : Coord) (H : d.locate x = none) :
    packed_read zero d cells x = zero ∧ reconstruct zero d cells x = zero := by
  simp [packed_read, reconstruct, H]

/-- BladeMaterialization.v `elimination_under_reindex`. -/
theorem elimination_under_reindex (Target : Type) (pi : Target → Coord)
    (d : descriptor Coord Value) (cells : ℕ → Value) (x : Target) :
    packed_read zero d cells (pi x) = reconstruct zero d cells (pi x) :=
  packed_read_equals_virtual zero d cells (pi x)

/-- Exact finite scalar trees: no reassociation or new canonical evaluation. `DynamicRead` and
`Choose` include value-dependent indexing and branching. -/
inductive scalar (Coord Value : Type) where
  | Literal : Value → scalar Coord Value
  | Read : value_key → Coord → scalar Coord Value
  | DynamicRead : value_key → (Value → Coord) → scalar Coord Value → scalar Coord Value
  | Unary : (Value → Value) → scalar Coord Value → scalar Coord Value
  | Binary : (Value → Value → Value) → scalar Coord Value → scalar Coord Value →
      scalar Coord Value
  | Choose : (Value → Bool) → scalar Coord Value → scalar Coord Value → scalar Coord Value →
      scalar Coord Value

def eval_scalar (t : scalar Coord Value) (env : environment Coord Value) : Value :=
  match t with
  | .Literal v => v
  | .Read key x => env key x
  | .DynamicRead key index t => env key (index (eval_scalar t env))
  | .Unary f t => f (eval_scalar t env)
  | .Binary f l r => f (eval_scalar l env) (eval_scalar r env)
  | .Choose test condition yes no =>
    if test (eval_scalar condition env) then eval_scalar yes env else eval_scalar no env

/-- BladeMaterialization.v `scalar_congruent`. -/
theorem scalar_congruent (t : scalar Coord Value) (a b : environment Coord Value)
    (H : env_equiv a b) : eval_scalar t a = eval_scalar t b := by
  induction t with
  | Literal v => rfl
  | Read key x => exact H key x
  | DynamicRead key index t ih => simp only [eval_scalar, ih]; exact H _ _
  | Unary f t ih => simp only [eval_scalar, ih]
  | Binary f l r ihl ihr => simp only [eval_scalar, ihl, ihr]
  | Choose test c y n ihc ihy ihn => simp only [eval_scalar, ihc, ihy, ihn]

structure node (Coord Value : Type) where
  Node ::
  result_key : value_key
  result_descriptor : descriptor Coord Value
  canonical_body : ℕ → scalar Coord Value

def cells (env : environment Coord Value) (n : node Coord Value) (k : ℕ) : Value :=
  eval_scalar (n.canonical_body k) env

def realize (retain : Bool) (env : environment Coord Value) (n : node Coord Value) :
    reader Coord Value :=
  if retain then packed_read zero n.result_descriptor (cells env n)
  else reconstruct zero n.result_descriptor (cells env n)

/-- BladeMaterialization.v `realization_policy_irrelevant`. -/
theorem realization_policy_irrelevant (retain : Bool) (env : environment Coord Value)
    (n : node Coord Value) (x : Coord) :
    realize zero retain env n x = reconstruct zero n.result_descriptor (cells env n) x := by
  cases retain
  · rfl
  · exact packed_read_equals_virtual zero _ _ x

/-- BladeMaterialization.v `realization_congruent`. -/
theorem realization_congruent (retain1 retain2 : Bool) (a b : environment Coord Value)
    (n : node Coord Value) (H : env_equiv a b) (x : Coord) :
    realize zero retain1 a n x = realize zero retain2 b n x := by
  rw [realization_policy_irrelevant, realization_policy_irrelevant]
  unfold reconstruct
  cases n.result_descriptor.locate x with
  | none => rfl
  | some p =>
    obtain ⟨k, action⟩ := p
    simp only [cells, scalar_congruent (n.canonical_body k) a b H]

abbrev retention_policy (Coord Value : Type) := node Coord Value → Bool
def retain_all : retention_policy Coord Value := fun _ => true
def eliminate_all : retention_policy Coord Value := fun _ => false

def run_graph (policy : retention_policy Coord Value) (graph : List (node Coord Value))
    (env : environment Coord Value) : environment Coord Value :=
  match graph with
  | [] => env
  | n :: rest => run_graph policy rest (bind env n.result_key (realize zero (policy n) env n))

/-- BladeMaterialization.v `graph_policy_equivalence`. -/
theorem graph_policy_equivalence (graph : List (node Coord Value))
    (p q : retention_policy Coord Value) (a b : environment Coord Value) (H : env_equiv a b) :
    env_equiv (run_graph zero p graph a) (run_graph zero q graph b) := by
  induction graph generalizing a b with
  | nil => exact H
  | cons n rest ih =>
    simp only [run_graph]
    exact ih _ _ (bind_congruent _ _ _ _ _ H (realization_congruent zero _ _ a b n H))

/-- BladeMaterialization.v `graph_concatenation`. -/
theorem graph_concatenation (first second : List (node Coord Value))
    (policy : retention_policy Coord Value) (env : environment Coord Value) :
    run_graph zero policy (first ++ second) env =
      run_graph zero policy second (run_graph zero policy first env) := by
  induction first generalizing env with
  | nil => rfl
  | cons n rest ih => simp only [List.cons_append, run_graph, ih]

abbrev query (Coord : Type) := value_key × Coord

def observe (env : environment Coord Value) (queries : List (query Coord)) : List Value :=
  queries.map (fun q => env q.1 q.2)

/-- BladeMaterialization.v `observations_congruent`. -/
theorem observations_congruent (a b : environment Coord Value) (queries : List (query Coord))
    (H : env_equiv a b) : observe a queries = observe b queries := by
  unfold observe
  exact List.map_congr_left (fun q _ => H q.1 q.2)

/-- BladeMaterialization.v `pure_graph_materialization_elimination`. -/
theorem pure_graph_materialization_elimination (graph : List (node Coord Value))
    (policy : retention_policy Coord Value) (env : environment Coord Value)
    (queries : List (query Coord)) :
    observe (run_graph zero retain_all graph env) queries =
      observe (run_graph zero policy graph env) queries :=
  observations_congruent _ _ _ (graph_policy_equivalence zero _ _ _ _ _ (env_equiv_refl env))

/-! An explicit, unchanged effect skeleton. Logical snapshots capture the store at this point.
Their backing storage and lifetime are not modeled. -/

abbrev store (Value : Type) := ℕ → Value

def write_store (s : store Value) (address : ℕ) (v : Value) : store Value :=
  fun other => if other = address then v else s other

inductive event (Value : Type) where
  | Output : Value → event Value
  | StoreWrite : ℕ → Value → event Value
  | SnapshotTaken : value_key → event Value
  | Failure : ℕ → event Value

inductive result (Value : Type) where
  | Returned : List Value → result Value
  | Aborted : ℕ → result Value

structure observation (Value : Type) where
  Observation ::
  final_store : store Value
  trace : List (event Value)
  answer : result Value

def prefix_event (e : event Value) (o : observation Value) : observation Value :=
  ⟨o.final_store, e :: o.trace, o.answer⟩

inductive program (Coord Value : Type) where
  | Return : List (query Coord) → program Coord Value
  | PureBlock : List (node Coord Value) → program Coord Value → program Coord Value
  | Emit : query Coord → program Coord Value → program Coord Value
  | Write : ℕ → query Coord → program Coord Value → program Coord Value
  | Snapshot : value_key → (Coord → ℕ) → program Coord Value → program Coord Value
  | Check : query Coord → (Value → Bool) → ℕ → program Coord Value → program Coord Value
  | Abort : ℕ → program Coord Value

def run_program (policy : retention_policy Coord Value) (p : program Coord Value)
    (env : environment Coord Value) (s : store Value) : observation Value :=
  match p with
  | .Return queries => ⟨s, [], .Returned (observe env queries)⟩
  | .PureBlock graph rest => run_program policy rest (run_graph zero policy graph env) s
  | .Emit (key, x) rest => prefix_event (.Output (env key x)) (run_program policy rest env s)
  | .Write address (key, x) rest =>
    prefix_event (.StoreWrite address (env key x))
      (run_program policy rest env (write_store s address (env key x)))
  | .Snapshot key address rest =>
    prefix_event (.SnapshotTaken key)
      (run_program policy rest (bind env key (fun x => s (address x))) s)
  | .Check (key, x) predicate error rest =>
    if predicate (env key x) then run_program policy rest env s
    else ⟨s, [.Failure error], .Aborted error⟩
  | .Abort error => ⟨s, [.Failure error], .Aborted error⟩

/-- BladeMaterialization.v `program_policy_equivalence`. -/
theorem program_policy_equivalence (p : program Coord Value)
    (policy1 policy2 : retention_policy Coord Value) (a b : environment Coord Value)
    (s : store Value) (H : env_equiv a b) :
    run_program zero policy1 p a s = run_program zero policy2 p b s := by
  induction p generalizing a b s with
  | Return queries => simp only [run_program, observations_congruent a b queries H]
  | PureBlock graph rest ih =>
    simp only [run_program]
    exact ih _ _ s (graph_policy_equivalence zero graph policy1 policy2 a b H)
  | Emit q rest ih =>
    obtain ⟨key, x⟩ := q
    simp only [run_program, H key x, ih a b s H]
  | Write address q rest ih =>
    obtain ⟨key, x⟩ := q
    simp only [run_program, H key x, ih a b _ H]
  | Snapshot key address rest ih =>
    simp only [run_program]
    rw [ih _ _ s (bind_congruent a b key _ _ H (fun _ => rfl))]
  | Check q predicate error rest ih =>
    obtain ⟨key, x⟩ := q
    simp only [run_program, H key x, ih a b s H]
  | Abort error => rfl

/-- BladeMaterialization.v `materialization_elimination`. -/
theorem materialization_elimination (program : program Coord Value)
    (policy : retention_policy Coord Value) (env : environment Coord Value) (s : store Value) :
    run_program zero retain_all program env s = run_program zero policy program env s :=
  program_policy_equivalence zero program _ _ env env s (env_equiv_refl env)

/-- BladeMaterialization.v `elimination_preserves_effect_trace`. -/
theorem elimination_preserves_effect_trace (program : program Coord Value)
    (policy : retention_policy Coord Value) (env : environment Coord Value) (s : store Value) :
    (run_program zero retain_all program env s).trace =
      (run_program zero policy program env s).trace := by
  rw [materialization_elimination zero program policy]

/-- BladeMaterialization.v `elimination_preserves_result_and_failure`. -/
theorem elimination_preserves_result_and_failure (program : program Coord Value)
    (policy : retention_policy Coord Value) (env : environment Coord Value) (s : store Value) :
    (run_program zero retain_all program env s).answer =
      (run_program zero policy program env s).answer := by
  rw [materialization_elimination zero program policy]

/-- BladeMaterialization.v `snapshot_read_preserved_by_later_write`. -/
theorem snapshot_read_preserved_by_later_write (s : store Value) (key : value_key)
    (address : Coord → ℕ) (env : environment Coord Value)
    (policy : retention_policy Coord Value) (target : ℕ) (q : query Coord) (value : Coord) :
    (run_program zero policy
      (.Snapshot key address (.Write target q (.Return [(key, value)]))) env s).answer =
      .Returned [s (address value)] := by
  obtain ⟨source, coordinate⟩ := q
  simp [run_program, prefix_event, observe, bind]

/-- BladeMaterialization.v `unconsumed_failure_cannot_be_erased`. -/
theorem unconsumed_failure_cannot_be_erased (policy : retention_policy Coord Value)
    (env : environment Coord Value) (s : store Value) (error : ℕ) :
    (run_program zero policy (.Abort error) env s).answer ≠
      (run_program zero policy (.Return []) env s).answer := by
  simp [run_program]

end Materialization

end Blade.Materialization
