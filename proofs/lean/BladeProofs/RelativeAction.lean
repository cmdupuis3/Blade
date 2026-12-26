module

public import Mathlib
public import BladeProofs.StructuralIdentity
public import BladeProofs.StructuralCalls
public import BladeProofs.Layout

/-!
# BladeRelativeAction.v

Resolve type-checker evidence before comparing structural actions. Keys are valid at one fixed
input type, version and evaluation site. The relative-action tests are proposed rules, separate
from the existing bare-variable call judgment.

Encoding: `=?` is `==`; `<=?` and the `i =? j` tests of `packed` and `strict_triangle` are the
decidable propositions `i ≤ j`, `i = j`; `Z.opp`, `Z.mul`, `Z.add` are written as lambdas over
`ℤ`; section hypotheses are explicit arguments. `negative_sum_zero` is Mathlib's
`add_neg_cancel` and is not restated.
-/

@[expose] public section

namespace Blade.RelativeAction

open Blade.StructuralIdentity Blade.StructuralCalls

/-- `TypeCheckSupport.aliasRootOf` and `loopOperandIdentity`. Names and qualifiers are interned.
The two entries are looked up by binder ID. The construction of the tables is a separate
analysis. -/
structure entry where
  Entry ::
  spelling : ℕ
  binder : ℕ
  qualifier : ℕ
deriving DecidableEq, Repr

export entry (Entry)

structure site where
  Site ::
  current : ℕ → Option ℕ
  module_id : ℕ
  in_body : Bool
  dotted : Bool
  fresh : Option ℕ
  shared : Option identity
  deferred_entry : Option entry
  stored_entry : Option entry

export site (Site)

def resolves (s : site) (x v : ℕ) : Bool :=
  match s.current x with
  | some id => id == v
  | none => false

def admitted (s : site) (v : ℕ) (row : Option entry) : Option entry :=
  match row with
  | none => none
  | some r =>
    if !(r.binder == v) && !s.in_body && (r.qualifier == s.module_id) && !s.dotted &&
        resolves s r.spelling r.binder then some r else none

def chosen (s : site) (v : ℕ) : Option entry :=
  match admitted s v s.deferred_entry with
  | some r => some r
  | none => admitted s v s.stored_entry

def fallback (s : site) (name v : ℕ) : identity :=
  match chosen s v with
  | some r => Alias (Base (VariableRoot r.spelling)) name
  | none => Base (VariableRoot name)

def operand_id (s : site) (name v : ℕ) : identity :=
  match s.fresh with
  | some id => Alias (Base (LiteralRoot id)) name
  | none =>
    match s.shared with
    | some key => if resolves s name v then key else fallback s name v
    | none => fallback s name v

/-- BladeRelativeAction.v `admitted_guard`. -/
theorem admitted_guard (s : site) (v : ℕ) (row : Option entry) (r : entry)
    (H : admitted s v row = some r) :
    row = some r ∧ r.binder ≠ v ∧ s.in_body = false ∧ r.qualifier = s.module_id ∧
      s.dotted = false ∧ s.current r.spelling = some r.binder := by
  cases row with
  | none => simp [admitted] at H
  | some e =>
    simp only [admitted] at H
    split at H
    next G =>
      simp only [Option.some.injEq] at H
      subst H
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq,
        ne_eq] at G
      obtain ⟨⟨⟨⟨A, B⟩, C⟩, D⟩, E⟩ := G
      refine ⟨rfl, A, B, C, D, ?_⟩
      unfold resolves at E
      cases hc : s.current e.spelling with
      | none => simp [hc] at E
      | some x =>
        simp only [hc, beq_iff_eq] at E
        rw [E]
    next => simp at H

/-- BladeRelativeAction.v `chosen_guard`. -/
theorem chosen_guard (s : site) (v : ℕ) (r : entry) (H : chosen s v = some r) :
    (s.deferred_entry = some r ∨ s.stored_entry = some r) ∧ r.binder ≠ v ∧
      s.in_body = false ∧ r.qualifier = s.module_id ∧ s.dotted = false ∧
      s.current r.spelling = some r.binder := by
  unfold chosen at H
  cases E : admitted s v s.deferred_entry with
  | some x =>
    simp only [E, Option.some.injEq] at H
    subst H
    have h := admitted_guard s v _ _ E
    exact ⟨Or.inl h.1, h.2⟩
  | none =>
    simp only [E] at H
    have h := admitted_guard s v _ _ H
    exact ⟨Or.inr h.1, h.2⟩

/-- BladeRelativeAction.v `alias_read_sound`. Source of the semantic premise: each table edge
must have been certified at the same version. A surviving name cannot be shadowed. -/
theorem alias_read_sound (V : Type) (value : ℕ → V) (s : site) (name v : ℕ)
    (H : ∀ r, (s.deferred_entry = some r ∨ s.stored_entry = some r) →
      r.qualifier = s.module_id → value v = value r.binder)
    (B : s.current name = some v) :
    ∃ w, strip (fallback s name v) = VariableRoot w ∧
      ∃ id, s.current w = some id ∧ value v = value id := by
  unfold fallback
  cases C : chosen s v with
  | some r =>
    obtain ⟨A, _, _, Q, _, E⟩ := chosen_guard s v r C
    exact ⟨r.spelling, rfl, r.binder, E, H r A Q⟩
  | none => exact ⟨name, rfl, v, B, rfl⟩

/-- A chain compiled by `tnfNormal` has a permutation and two parity bits. The test permits
different spellings of a chain. Swaps are compared at every axis, never on sampled coordinates. -/
def neutral (rank : ℕ) (ops : List op) : Bool :=
  same_perm rank ops [] && !(odd_count is_neg ops) && !(odd_count is_conj ops)

def identity_extension (rank : ℕ) (a : root) (ops : List op) : Option root :=
  if neutral rank ops then some a else none

section Chains

variable {V : Type} (neg conj : V → V)

/-- BladeRelativeAction.v `constant_action`. If the coordinate part vanishes, a single fixed
action on stored payloads remains. This includes the identity. -/
theorem constant_action (neg2 : ∀ x, neg (neg x) = x) (conj2 : ∀ x, conj (conj x) = x)
    (commute : ∀ x, neg (conj x) = conj (neg x)) (rank : ℕ) (ops : List op)
    (base : List ℕ → Option V) (out : ℕ → ℕ) (H : same_perm rank ops [] = true) :
    structural_read neg conj rank base ops out =
      Option.map (fun x =>
        let y := if odd_count is_neg ops then neg x else x
        if odd_count is_conj ops then conj y else y) (base ((axes rank).map out)) := by
  unfold structural_read
  have P : (axes rank).map (fun k => out (perm ops k)) = (axes rank).map out := by
    apply List.map_congr_left
    intro k K
    unfold same_perm at H
    have h := (List.all_eq_true.mp H) k K
    rw [beq_iff_eq] at h
    simp only [h, perm]
  rw [P]
  congr 1
  funext x
  exact payload_parity neg conj neg2 conj2 commute ops x

/-- BladeRelativeAction.v `neutral_read`. -/
theorem neutral_read (neg2 : ∀ x, neg (neg x) = x) (conj2 : ∀ x, conj (conj x) = x)
    (commute : ∀ x, neg (conj x) = conj (neg x)) (rank : ℕ) (ops : List op)
    (base : List ℕ → Option V) (out : ℕ → ℕ) (H : neutral rank ops = true) :
    structural_read neg conj rank base ops out = structural_read neg conj rank base [] out := by
  unfold neutral at H
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at H
  obtain ⟨⟨P, N⟩, C⟩ := H
  rw [constant_action neg conj neg2 conj2 commute rank ops base out P]
  simp only [N, C]
  rfl

end Chains

/-! The swap generator of S2 can act on result values by an involution. Symmetry is its trivial
action. A diagonal may be omitted only with an additional fixed-value proof. -/
section Exchange

variable {A B : Type} (rho : A → A) (kernel : A → A → B) (mirror : B → B)

def law : Prop := ∀ x y, kernel y (rho x) = mirror (kernel x (rho y))
def result (q : ℕ → A) (i j : ℕ) : B := kernel (q i) (rho (q j))
def packed (q : ℕ → A) (i j : ℕ) : B :=
  if i ≤ j then result rho kernel q i j else mirror (result rho kernel q j i)

/-- BladeRelativeAction.v `exchange_iff`. -/
theorem exchange_iff :
    law rho kernel mirror ↔
      ∀ q i j, result rho kernel q j i = mirror (result rho kernel q i j) := by
  constructor
  · intro H q i j; exact H (q i) (q j)
  · intro H x y
    simpa [result] using H (fun i => if i = 0 then x else y) 0 1

/-- BladeRelativeAction.v `triangle_read`. -/
theorem triangle_read (H : law rho kernel mirror) (q : ℕ → A) (i j : ℕ) :
    packed rho kernel mirror q i j = result rho kernel q i j := by
  unfold packed
  split_ifs
  · rfl
  · exact ((exchange_iff rho kernel mirror).mp H q j i).symm

/-- BladeRelativeAction.v `diagonal_fixed`. -/
theorem diagonal_fixed (H : law rho kernel mirror) (x : A) :
    kernel x (rho x) = mirror (kernel x (rho x)) := H x x

/-- BladeRelativeAction.v `strict_triangle`. -/
theorem strict_triangle (H : law rho kernel mirror) (zero : B)
    (D : ∀ x, kernel x (rho x) = zero) (q : ℕ → A) (i j : ℕ) :
    (if i = j then zero else packed rho kernel mirror q i j) = result rho kernel q i j := by
  split_ifs with E
  · subst E; exact (D (q i)).symm
  · exact triangle_read rho kernel mirror H q i j

/-- BladeRelativeAction.v `derive_exchange`. A sufficient rule assembled from reusable kernel
certificates. `rho` here is involutive. The exchange and simultaneous-action certificates
determine the output mirror by composition. -/
theorem derive_exchange (swap simultaneous : B → B) (I : ∀ x, rho (rho x) = x)
    (S : ∀ x y, kernel y x = swap (kernel x y))
    (E : ∀ x y, kernel (rho x) (rho y) = simultaneous (kernel x y))
    (M : ∀ z, mirror z = swap (simultaneous z)) : law rho kernel mirror := by
  intro x y
  rw [M, ← E, I]
  exact S _ _

end Exchange

/-- BladeRelativeAction.v `mirror_order_two`. -/
theorem mirror_order_two (B : Type) (s t : B → B) (S : ∀ x, s (s x) = x) (T : ∀ x, t (t x) = x)
    (C : ∀ x, s (t x) = t (s x)) (x : B) : s (t (s (t x))) = x := by
  rw [C (s (t x)), S, T]

/-- BladeRelativeAction.v `negative_product`. -/
theorem negative_product : law (fun x : ℤ => -x) (fun x y => x * y) (fun x => x) := by
  intro x y
  show y * -x = x * -y
  ring

/-- BladeRelativeAction.v `negative_sum`. -/
theorem negative_sum : law (fun x : ℤ => -x) (fun x y => x + y) (fun x => -x) := by
  intro x y
  show y + -x = -(x + -y)
  ring

def mixed (x y : ℤ) : ℤ := x + y + x * y

/-- BladeRelativeAction.v `mixed_commutes`. -/
theorem mixed_commutes (x y : ℤ) : mixed x y = mixed y x := by
  unfold mixed; ring

/-- BladeRelativeAction.v `fixed_negation_is_insufficient`. -/
theorem fixed_negation_is_insufficient :
    ¬ law (fun x : ℤ => -x) mixed (fun x => x) ∧ ¬ law (fun x : ℤ => -x) mixed (fun x => -x) := by
  constructor <;> intro H <;> have h := H 2 3 <;> norm_num [mixed] at h

/-- BladeRelativeAction.v `proposed_layout_delta`. -/
theorem proposed_layout_delta :
    let r := VariableRoot 0
    let ops := [Swap 0 1, Swap 0 1]
    call_layout true (some r) none = DensePair ∧
      call_layout true (some r) (identity_extension 2 r ops) = SymmetricPair ∧
      call_layout false (some r) (identity_extension 2 r ops) = DensePair := by
  decide

/-- Two operands can both be transformed. Equal axis maps permit a relative payload action even
when neither axis map is the identity. This is a recognizer over typed chains at one stable
root. -/
structure action where
  Action ::
  sign : Bool
  star : Bool
deriving DecidableEq, Repr

export action (Action)

def difference (l r : List op) : action :=
  Action (odd_count is_neg l ^^ odd_count is_neg r) (odd_count is_conj l ^^ odd_count is_conj r)

def relative (rank : ℕ) (l r : List op) : Option action :=
  if same_perm rank l r then some (difference l r) else none

section Relative

variable {V : Type} (neg conj : V → V)

def acting (a : action) (x : V) : V :=
  let y := if a.sign then neg x else x
  if a.star then conj y else y

/-- BladeRelativeAction.v `action_order_two`. -/
theorem action_order_two (neg2 : ∀ x, neg (neg x) = x) (conj2 : ∀ x, conj (conj x) = x)
    (commute : ∀ x, neg (conj x) = conj (neg x)) (a : action) (x : V) :
    acting neg conj a (acting neg conj a x) = x := by
  obtain ⟨s, t⟩ := a
  cases s <;> cases t <;> simp [acting, neg2, conj2, commute]

/-- BladeRelativeAction.v `relative_payload`. -/
theorem relative_payload (neg2 : ∀ x, neg (neg x) = x) (conj2 : ∀ x, conj (conj x) = x)
    (commute : ∀ x, neg (conj x) = conj (neg x)) (l r : List op) (x : V) :
    payload neg conj r x = acting neg conj (difference l r) (payload neg conj l x) := by
  rw [payload_parity neg conj neg2 conj2 commute r x,
    payload_parity neg conj neg2 conj2 commute l x]
  unfold difference
  generalize odd_count is_neg l = a
  generalize odd_count is_neg r = b
  generalize odd_count is_conj l = c
  generalize odd_count is_conj r = d
  cases a <;> cases b <;> cases c <;> cases d <;> simp [acting, neg2, conj2, commute]

/-- BladeRelativeAction.v `relative_sound`. -/
theorem relative_sound (neg2 : ∀ x, neg (neg x) = x) (conj2 : ∀ x, conj (conj x) = x)
    (commute : ∀ x, neg (conj x) = conj (neg x)) (rank : ℕ) (l r : List op) (a : action)
    (base : List ℕ → Option V) (out : ℕ → ℕ) (H : relative rank l r = some a) :
    structural_read neg conj rank base r out =
      Option.map (acting neg conj a) (structural_read neg conj rank base l out) := by
  unfold relative at H
  split at H
  next E =>
    simp only [Option.some.injEq] at H
    subst H
    unfold same_perm at E
    have P : (axes rank).map (fun k => out (perm l k)) =
        (axes rank).map (fun k => out (perm r k)) := by
      apply List.map_congr_left
      intro k K
      have h := (List.all_eq_true.mp E) k K
      rw [beq_iff_eq] at h
      rw [h]
    unfold structural_read
    rw [P]
    cases base ((axes rank).map (fun k => out (perm r k))) with
    | none => rfl
    | some v => simp [relative_payload neg conj neg2 conj2 commute l r v]
  next => simp at H

/-- BladeRelativeAction.v `relative_triangle`. Here a cell is an optional stored payload. A row
kernel must separately lift the relation to rows or other whole argument types. -/
theorem relative_triangle (neg2 : ∀ x, neg (neg x) = x) (conj2 : ∀ x, conj (conj x) = x)
    (commute : ∀ x, neg (conj x) = conj (neg x)) (B : Type)
    (kernel : Option V → Option V → B) (mirror : B → B) (rank : ℕ) (l r : List op) (a : action)
    (base : List ℕ → Option V) (coord : ℕ → ℕ → ℕ) (H : relative rank l r = some a)
    (L : law (Option.map (acting neg conj a)) kernel mirror) :
    let q := fun i => structural_read neg conj rank base l (coord i)
    ∀ i j, packed (Option.map (acting neg conj a)) kernel mirror q i j =
      kernel (q i) (structural_read neg conj rank base r (coord j)) := by
  intro q i j
  rw [relative_sound neg conj neg2 conj2 commute rank l r a base (coord j) H]
  exact triangle_read _ _ _ L q i j

end Relative

/-- BladeRelativeAction.v `nontrivial_common_frame`. -/
theorem nontrivial_common_frame :
    relative 3 [Swap 0 1, Conj] [Neg, Swap 0 1, Conj] = some (Action true false) ∧
      relative 3 [Swap 0 1] [Swap 1 2] = none := by
  decide

/-! A row-valued example corresponding to the `prodsum` call of index-types/563. Uses the
integer layout semantics of `Blade.Layout`. -/

def row_neg (x : ℕ → ℤ) : ℕ → ℤ := fun k => -(x k)
def dot (n : ℕ) (x y : ℕ → ℤ) : ℤ :=
  Layout.zsum ((List.range n).map (fun k => x k * y k))

/-- BladeRelativeAction.v `row_neg_exchange`. -/
theorem row_neg_exchange (n : ℕ) : law row_neg (dot n) (fun z => z) := by
  intro x y
  unfold dot row_neg
  apply Layout.zsum_ext
  intro k
  ring

/-- BladeRelativeAction.v `antisymmetric_gram`. When `Q` is antisymmetric, `f(Q, Qᵀ)` with the
dot kernel is symmetric, although `Qᵀ` is generally another value. No coordinate reversal or
fold reassociation occurs in the proof. -/
theorem antisymmetric_gram (n : ℕ) (q : ℕ → ℕ → ℤ) (A : ∀ i j, q j i = -(q i j)) (i j : ℕ) :
    packed row_neg (dot n) (fun z => z) q i j = dot n (q i) (Layout.mtr q j) := by
  rw [triangle_read _ _ _ (row_neg_exchange n)]
  unfold result dot row_neg
  apply Layout.zsum_ext
  intro k
  rw [Layout.transpose_negates_when_antisymmetric q A j k]

/-- BladeRelativeAction.v `fixed_point_can_be_nonzero`. Even an exchange law with a valid
order-two mirror does not imply a zero diagonal when the representation has nonzero fixed
points. -/
theorem fixed_point_can_be_nonzero :
    let k := fun (_ _ : Bool) => true
    law (fun x => x) k (fun x => x) ∧ k false false ≠ false :=
  ⟨fun _ _ => rfl, by decide⟩

end Blade.RelativeAction
