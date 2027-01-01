module

public import BladeProofs.Basic

/-!
# BladeStructuralIdentity.v

A small semantic model, not a verification of F# alias analysis. Identifiers resolve to value
keys; storage addresses are absent. Epochs are logical value versions. The Boolean frame models a
rank-two transpose. Equality of keys is sufficient evidence of equal oriented values; it is not a
decision procedure for extensional equality of programs.

Encoding: Rocq's `key_eq_dec : {a = b} + {a <> b}` is the derived `DecidableEq value_key`.
-/

@[expose] public section

namespace Blade.StructuralIdentity

structure value_key where
  Key ::
  origin : ℕ
  epoch : ℕ
  swapped : Bool
deriving DecidableEq, Repr

export value_key (Key)

def transpose_key (k : value_key) : value_key :=
  Key k.origin k.epoch (!k.swapped)

/-- BladeStructuralIdentity.v `transpose_key_involutive`. -/
theorem transpose_key_involutive (k : value_key) : transpose_key (transpose_key k) = k := by
  cases k; simp [transpose_key]

/-- BladeStructuralIdentity.v `transpose_keeps_origin`. -/
theorem transpose_keeps_origin (k : value_key) :
    (transpose_key k).origin = k.origin ∧ (transpose_key k).epoch = k.epoch :=
  ⟨rfl, rfl⟩

/-- BladeStructuralIdentity.v `transpose_changes_oriented_key`. -/
theorem transpose_changes_oriented_key (k : value_key) : transpose_key k ≠ k := by
  rcases k with ⟨r, v, b⟩
  cases b <;> simp [transpose_key]

def read_key {V : Type} (values : ℕ → ℕ → ℕ → ℕ → V) (k : value_key) (i j : ℕ) : V :=
  if k.swapped then values k.origin k.epoch j i else values k.origin k.epoch i j

/-- BladeStructuralIdentity.v `transpose_key_read`. -/
theorem transpose_key_read (V : Type) (values : ℕ → ℕ → ℕ → ℕ → V) (k : value_key) (i j : ℕ) :
    read_key values (transpose_key k) i j = read_key values k j i := by
  rcases k with ⟨r, v, b⟩
  cases b <;> simp [transpose_key, read_key]

/-- BladeStructuralIdentity.v `symmetry_licenses_transpose_erasure`. A licensed symmetric index
type can erase the orientation change. -/
theorem symmetry_licenses_transpose_erasure (V : Type) (values : ℕ → ℕ → ℕ → ℕ → V)
    (k : value_key) (H : ∀ i j, read_key values k i j = read_key values k j i) (i j : ℕ) :
    read_key values (transpose_key k) i j = read_key values k i j := by
  rw [transpose_key_read]; exact H j i

abbrev identifier := ℕ
abbrev environment := identifier → value_key

def bind_alias (env : environment) (destination source : identifier) : environment :=
  fun name => if name = destination then env source else env name

/-- BladeStructuralIdentity.v `alias_preserves_key`. -/
theorem alias_preserves_key (env : environment) (destination source : identifier) :
    bind_alias env destination source destination = env source := by
  simp [bind_alias]

/-- BladeStructuralIdentity.v `alias_preserves_other_bindings`. -/
theorem alias_preserves_other_bindings (env : environment) (destination source name : identifier)
    (h : name ≠ destination) : bind_alias env destination source name = env name := by
  simp [bind_alias, h]

/-- BladeStructuralIdentity.v `alias_preserves_read`. -/
theorem alias_preserves_read (V : Type) (values : ℕ → ℕ → ℕ → ℕ → V) (env : environment)
    (destination source : identifier) (i j : ℕ) :
    read_key values (bind_alias env destination source destination) i j =
      read_key values (env source) i j := by
  rw [alias_preserves_key]

def sharing_partition (a b : value_key) : List ℕ :=
  if a = b then [0, 0] else [0, 1]

/-- BladeStructuralIdentity.v `sharing_partition_same`. -/
theorem sharing_partition_same (a : value_key) : sharing_partition a a = [0, 0] := by
  simp [sharing_partition]

/-- BladeStructuralIdentity.v `sharing_partition_distinct`. -/
theorem sharing_partition_distinct (a b : value_key) (h : a ≠ b) :
    sharing_partition a b = [0, 1] := by
  simp [sharing_partition, h]

/-- BladeStructuralIdentity.v `sharing_partition_ignores_alias_spelling`. -/
theorem sharing_partition_ignores_alias_spelling (env : environment)
    (destination source : identifier) :
    sharing_partition (bind_alias env destination source destination) (env source) = [0, 0] := by
  rw [alias_preserves_key]; exact sharing_partition_same _

inductive pair_layout where
  | SymmetricPair
  | DensePair
deriving DecidableEq, Repr

export pair_layout (SymmetricPair DensePair)

/-- The kernel's exchange law is independently licensed. Distinct keys conservatively retain the
dense layout; they need not denote unequal data. -/
def pair_result_layout (exchange_licensed : Bool) (a b : value_key) : pair_layout :=
  if exchange_licensed then
    if a = b then SymmetricPair else DensePair
  else DensePair

/-- BladeStructuralIdentity.v `same_operand_selects_compact_layout`. -/
theorem same_operand_selects_compact_layout (a : value_key) :
    pair_result_layout true a a = SymmetricPair := by
  simp [pair_result_layout]

/-- BladeStructuralIdentity.v `distinct_operands_select_dense_layout`. -/
theorem distinct_operands_select_dense_layout (a b : value_key) (h : a ≠ b) :
    pair_result_layout true a b = DensePair := by
  simp [pair_result_layout, h]

/-- BladeStructuralIdentity.v `ordinary_types_do_not_determine_result_layout`. -/
theorem ordinary_types_do_not_determine_result_layout :
    pair_result_layout true (Key 0 0 false) (Key 0 0 false) ≠
      pair_result_layout true (Key 0 0 false) (Key 1 0 false) := by
  decide

def add_outer (a b : ℕ → ℤ) (i j : ℕ) : ℤ := a i + b j

/-- BladeStructuralIdentity.v `shared_add_outer_is_symmetric`. -/
theorem shared_add_outer_is_symmetric (a : ℕ → ℤ) (i j : ℕ) :
    add_outer a a i j = add_outer a a j i := by
  unfold add_outer; exact Int.add_comm _ _

/-- BladeStructuralIdentity.v `distinct_add_outer_need_not_be_symmetric`. -/
theorem distinct_add_outer_need_not_be_symmetric :
    let a : ℕ → ℤ := fun i => (i : ℤ)
    let b : ℕ → ℤ := fun i => 2 * (i : ℤ)
    add_outer a b 0 1 ≠ add_outer a b 1 0 := by
  decide

def snapshot_transpose {V : Type} (before : ℕ → ℕ → V) : ℕ → ℕ → V :=
  fun i j => before j i

/-- BladeStructuralIdentity.v `stable_source_allows_delayed_transpose`. -/
theorem stable_source_allows_delayed_transpose (V : Type) (before after : ℕ → ℕ → V)
    (h : ∀ i j, before i j = after i j) (i j : ℕ) :
    snapshot_transpose before i j = snapshot_transpose after i j := by
  unfold snapshot_transpose; exact h j i

/-- BladeStructuralIdentity.v `mutation_distinguishes_snapshot_from_live_view`. -/
theorem mutation_distinguishes_snapshot_from_live_view :
    let before : ℕ → ℕ → ℕ := fun _ _ => 0
    let after : ℕ → ℕ → ℕ := fun i j => if (i == 0 && j == 1) then 7 else 0
    snapshot_transpose before 1 0 ≠ snapshot_transpose after 1 0 := by
  decide

end Blade.StructuralIdentity
