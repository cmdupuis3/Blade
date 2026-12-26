module

public import Mathlib
public import BladeProofs.StructuralIdentity

/-!
# BladeStructuralCalls.v

P1. The inputs are already checked array operands, in the order of relevant positions. Nothing
here infers alias eligibility, rank, units, or a kernel law. Concrete identifiers are interned as
natural numbers.

Encoding: Rocq's `root_dec` and the section parameter `eqd : forall a b, {a = b} + {a <> b}` are
`DecidableEq` instances; `nth_error` is `l[i]?`; `seq 0 n` is `List.range n`; `Nat.odd` is
`Nat.bodd`; section hypotheses are explicit arguments of the theorems that use them.
-/

@[expose] public section

namespace Blade.StructuralCalls

open Blade.StructuralIdentity

/-- `Types.sameIdentity`. Strip only the spelling of a certified `AIDAlias`. Different
constructors live in separate namespaces. -/
inductive root where
  | VariableRoot (name : ℕ)
  | ParameterRoot (name slot : ℕ)
  | LiteralRoot (id : ℕ)
deriving DecidableEq, Repr

export root (VariableRoot ParameterRoot LiteralRoot)

inductive identity where
  | Base (r : root)
  | Alias (parent : identity) (spelling : ℕ)
deriving DecidableEq, Repr

export identity (Base Alias)

def strip : identity → root
  | Base r => r
  | Alias p _ => strip p

/-! `TypeCheckSupport.sharingInstanceHead`. `none` reserves one slot and never matches, even
against itself. -/
section Classes

variable {A : Type} [DecidableEq A]

def position (a : A) : List (Option A) → ℕ
  | [] => 0
  | some b :: rest => if a = b then 0 else position a rest + 1
  | none :: rest => position a rest + 1

def number (x : Option A) (rs : List (Option A)) : ℕ :=
  match x with
  | none => rs.length
  | some a => position a rs

def extend (rs : List (Option A)) (x : Option A) : List (Option A) :=
  if number x rs < rs.length then rs else rs ++ [x]

def classify : List (Option A) → List (Option A) → List ℕ
  | _, [] => []
  | rs, x :: tail => number x rs :: classify (extend rs x) tail

/-- BladeStructuralCalls.v `position_spec`. -/
theorem position_spec (a : A) (rs : List (Option A)) :
    (position a rs < rs.length ∧ rs[position a rs]? = some (some a)) ∨
      (position a rs = rs.length ∧ some a ∉ rs) := by
  induction rs with
  | nil => right; simp [position]
  | cons x rs ih =>
    cases x with
    | none =>
      rcases ih with ⟨L, E⟩ | ⟨L, E⟩
      · left; exact ⟨by simpa [position] using L, by simpa [position] using E⟩
      · right; simp [position, L, E]
    | some b =>
      by_cases h : a = b
      · left; subst h; simp [position]
      · rcases ih with ⟨L, E⟩ | ⟨L, E⟩
        · left; exact ⟨by simpa [position, h] using L, by simpa [position, h] using E⟩
        · right; simp [position, h, L, E]

/-- BladeStructuralCalls.v `position_prefix`. -/
theorem position_prefix (a : A) (rs more : List (Option A)) :
    position a rs < rs.length → position a (rs ++ more) = position a rs := by
  induction rs with
  | nil => intro h; simp [position] at h
  | cons x rs ih =>
    intro h
    cases x with
    | none =>
      simp only [position, List.cons_append, List.length_cons] at h ⊢
      rw [ih (by omega)]
    | some b =>
      by_cases e : a = b
      · simp [position, e]
      · simp only [position, e, ↓reduceIte, List.cons_append, List.length_cons] at h ⊢
        rw [ih (by omega)]

/-- BladeStructuralCalls.v `position_append`. -/
theorem position_append (a : A) (rs : List (Option A)) :
    position a rs = rs.length → position a (rs ++ [some a]) = rs.length := by
  induction rs with
  | nil => intro _; simp [position]
  | cons x rs ih =>
    intro h
    cases x with
    | none =>
      simp only [position, List.cons_append, List.length_cons] at h ⊢
      rw [ih (by omega)]
    | some b =>
      by_cases e : a = b
      · simp [position, e] at h
      · simp only [position, e, ↓reduceIte, List.cons_append, List.length_cons] at h ⊢
        rw [ih (by omega)]

/-- From any prefix each emitted label still refers to its representative at the end. -/
def finish : List (Option A) → List (Option A) → List (Option A)
  | rs, [] => rs
  | rs, x :: tail => finish (extend rs x) tail

/-- BladeStructuralCalls.v `finish_prefix`. -/
theorem finish_prefix (xs rs : List (Option A)) : ∃ more, finish rs xs = rs ++ more := by
  induction xs generalizing rs with
  | nil => exact ⟨[], by simp [finish]⟩
  | cons x xs ih =>
    obtain ⟨more, hm⟩ := ih (extend rs x)
    simp only [finish, hm]
    unfold extend
    split_ifs
    · exact ⟨more, rfl⟩
    · exact ⟨[x] ++ more, by simp⟩

/-- BladeStructuralCalls.v `number_stable`. -/
theorem number_stable (x : Option A) (rs more : List (Option A)) :
    (extend rs x ++ more)[number x rs]? = some x ∧
      ∀ a, x = some a → position a (extend rs x ++ more) = number x rs := by
  cases x with
  | none =>
    simp [extend, number]
  | some a =>
    rcases position_spec a rs with ⟨L, E⟩ | ⟨L, E⟩
    · have hx : extend rs (some a) = rs := by simp [extend, number, L]
      rw [hx]
      refine ⟨?_, ?_⟩
      · simp only [number]
        rw [List.getElem?_append_left L]; exact E
      · intro b hb
        cases hb
        simp only [number]
        exact position_prefix a rs more L
    · have hx : extend rs (some a) = rs ++ [some a] := by simp [extend, number, L]
      rw [hx]
      refine ⟨?_, ?_⟩
      · simp [number, L]
      · intro b hb
        cases hb
        simp only [number]
        rw [position_prefix a (rs ++ [some a]) more]
        · rw [position_append a rs L, L]
        · rw [position_append a rs L]; simp

/-- BladeStructuralCalls.v `class_witness`. -/
theorem class_witness (xs rs : List (Option A)) (i : ℕ) (x : Option A)
    (H : xs[i]? = some x) :
    ∃ c, (classify rs xs)[i]? = some c ∧ (finish rs xs)[c]? = some x ∧
      ∀ a, x = some a → position a (finish rs xs) = c := by
  induction xs generalizing rs i with
  | nil => simp at H
  | cons y xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at H
      subst H
      obtain ⟨more, hm⟩ := finish_prefix xs (extend rs y)
      refine ⟨number y rs, by simp [classify], ?_⟩
      simp only [finish, hm]
      exact number_stable y rs more
    | succ i =>
      simp only [List.getElem?_cons_succ] at H
      obtain ⟨c, hc⟩ := ih (extend rs y) i H
      exact ⟨c, by simpa [classify, finish] using hc⟩

/-- BladeStructuralCalls.v `classes_exact`. -/
theorem classes_exact (xs : List (Option A)) (i j : ℕ) (a b : A)
    (Ha : xs[i]? = some (some a)) (Hb : xs[j]? = some (some b)) :
    (classify [] xs)[i]? = (classify [] xs)[j]? ↔ a = b := by
  obtain ⟨c, C, M, P⟩ := class_witness xs [] i _ Ha
  obtain ⟨d, D, N, Q⟩ := class_witness xs [] j _ Hb
  have P' := P a rfl
  have Q' := Q b rfl
  constructor
  · intro h
    rw [C, D] at h
    have hcd : c = d := by simpa using h
    subst hcd
    rw [M] at N
    simpa using N
  · intro h
    subst h
    rw [C, D, ← P', ← Q']

end Classes

/-- A fresh opaque position cannot reuse a previous label. Two known positions coincide exactly on
equality of stripped roots. -/
def partition : List (Option root) → List ℕ := classify (A := root) []

/-- BladeStructuralCalls.v `opaque_fresh`. -/
theorem opaque_fresh (xs rs : List (Option root)) (i c : ℕ)
    (E : xs[i]? = some none) (H : (classify rs xs)[i]? = some c) : rs.length ≤ c := by
  induction xs generalizing rs i with
  | nil => simp at E
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at E
      subst E
      simp only [classify, List.getElem?_cons_zero, Option.some.injEq, number] at H
      omega
    | succ i =>
      simp only [List.getElem?_cons_succ] at E
      simp only [classify, List.getElem?_cons_succ] at H
      have h := ih (extend rs x) i E H
      unfold extend at h
      split_ifs at h
      · exact h
      · simp at h; omega

/-- BladeStructuralCalls.v `opaque_unique`. -/
theorem opaque_unique (xs rs : List (Option root)) (i j : ℕ) (L : i < j)
    (A : xs[i]? = some none) (B : xs[j]? = some none) :
    (classify rs xs)[i]? ≠ (classify rs xs)[j]? := by
  induction xs generalizing rs i j with
  | nil => simp at A
  | cons x xs ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at A
        subst A
        simp only [List.getElem?_cons_succ] at B
        intro H
        simp only [classify, List.getElem?_cons_zero, List.getElem?_cons_succ, number] at H
        have hx : extend rs (none : Option root) = rs ++ [none] := by simp [extend, number]
        rw [hx] at H
        have F := opaque_fresh xs (rs ++ [none]) j rs.length B H.symm
        simp at F
      | succ i =>
        simp only [List.getElem?_cons_succ] at A B
        simp only [classify, List.getElem?_cons_succ]
        exact ih (extend rs x) i j (by omega) A B

/-- `OptimizeTranspose.composeSwaps` updates `p[k]` from the innermost operation out. -/
inductive op where
  | Swap (i j : ℕ)
  | Neg
  | Conj
deriving DecidableEq, Repr

export op (Swap Neg Conj)

def move (o : op) (k : ℕ) : ℕ :=
  match o with
  | Swap a b => if k = a then b else if k = b then a else k
  | _ => k

def perm : List op → ℕ → ℕ
  | [], k => k
  | o :: tail, k => perm tail (move o k)

def is_neg (o : op) : Bool := match o with | Neg => true | _ => false
def is_conj (o : op) : Bool := match o with | Conj => true | _ => false
def odd_count (test : op → Bool) (ops : List op) : Bool := Nat.bodd (ops.filter test).length
def axes (rank : ℕ) : List ℕ := List.range rank
def same_perm (rank : ℕ) (u v : List op) : Bool :=
  (axes rank).all (fun k => perm u k == perm v k)
def is_swap (o : op) : Bool := match o with | Swap _ _ => true | _ => false

def normal (ops candidate : List op) : List op :=
  candidate ++ ((if odd_count is_neg ops then [Neg] else []) ++
    (if odd_count is_conj ops then [Conj] else []))

section Payload

variable {V : Type} (neg conj : V → V)

def act (o : op) (v : V) : V :=
  match o with
  | Neg => neg v
  | Conj => conj v
  | Swap _ _ => v

def payload : List op → V → V
  | [], v => v
  | o :: tail, v => payload tail (act neg conj o v)

/-- BladeStructuralCalls.v `odd_cons`. -/
theorem odd_cons (test : op → Bool) (o : op) (ops : List op) :
    odd_count test (o :: ops) =
      if test o then !(odd_count test ops) else odd_count test ops := by
  unfold odd_count
  cases h : test o <;> simp [h, Nat.bodd_succ]

/-- BladeStructuralCalls.v `payload_parity`. -/
theorem payload_parity (neg_twice : ∀ v, neg (neg v) = v) (conj_twice : ∀ v, conj (conj v) = v)
    (commute : ∀ v, neg (conj v) = conj (neg v)) (ops : List op) (v : V) :
    payload neg conj ops v =
      (let w := if odd_count is_neg ops then neg v else v
       if odd_count is_conj ops then conj w else w) := by
  induction ops generalizing v with
  | nil => simp [payload, odd_count]
  | cons o ops ih =>
    simp only [payload, odd_cons]
    rw [ih]
    generalize odd_count is_neg ops = p
    generalize odd_count is_conj ops = q
    cases o <;> cases p <;> cases q <;>
      simp [act, is_neg, is_conj, neg_twice, conj_twice, commute]

/-- BladeStructuralCalls.v `normal_payload`. -/
theorem normal_payload (neg_twice : ∀ v, neg (neg v) = v) (conj_twice : ∀ v, conj (conj v) = v)
    (commute : ∀ v, neg (conj v) = conj (neg v)) (candidate ops : List op) (v : V)
    (H : candidate.all is_swap = true) :
    payload neg conj (normal ops candidate) v = payload neg conj ops v := by
  induction candidate generalizing v with
  | nil =>
    rw [payload_parity neg conj neg_twice conj_twice commute ops v]
    unfold normal
    generalize odd_count is_neg ops = p
    generalize odd_count is_conj ops = q
    cases p <;> cases q <;> simp [payload, act]
  | cons c cs ih =>
    cases c with
    | Swap i j =>
      simp only [List.all_cons, is_swap, Bool.true_and] at H
      have h := ih v H
      unfold normal at h ⊢
      simpa [payload, act] using h
    | Neg => simp [is_swap] at H
    | Conj => simp [is_swap] at H

/-- A stored read is given the source index tuple, in axis order. `none` is structural zero.
Actions touch only `some` payloads. -/
def structural_read (rank : ℕ) (base : List ℕ → Option V) (ops : List op) (out : ℕ → ℕ) :
    Option V :=
  Option.map (payload neg conj ops) (base ((axes rank).map (fun k => out (perm ops k))))

omit neg conj in
/-- BladeStructuralCalls.v `normal_perm`. -/
theorem normal_perm (candidate ops : List op) (k : ℕ) :
    perm (normal ops candidate) k = perm candidate k := by
  induction candidate generalizing k with
  | nil =>
    unfold normal
    generalize odd_count is_neg ops = p
    generalize odd_count is_conj ops = q
    cases p <;> cases q <;> simp [perm, move]
  | cons o cs ih =>
    have h := ih (move o k)
    unfold normal at h ⊢
    simpa [perm] using h

/-- BladeStructuralCalls.v `checked_normalization`. The third component of `tnfNormal` is a
runtime check. No correctness or minimality assumption about the search producing `candidate`. -/
theorem checked_normalization (neg_twice : ∀ v, neg (neg v) = v)
    (conj_twice : ∀ v, conj (conj v) = v) (commute : ∀ v, neg (conj v) = conj (neg v))
    (rank : ℕ) (ops candidate : List op) (base : List ℕ → Option V) (out : ℕ → ℕ)
    (Hs : candidate.all is_swap = true) (Hp : same_perm rank ops candidate = true) :
    structural_read neg conj rank base (normal ops candidate) out =
      structural_read neg conj rank base ops out := by
  unfold structural_read
  have E : (axes rank).map (fun k => out (perm (normal ops candidate) k)) =
      (axes rank).map (fun k => out (perm ops k)) := by
    apply List.map_congr_left
    intro k hk
    rw [normal_perm]
    unfold same_perm at Hp
    have h := (List.all_eq_true.mp Hp) k hk
    rw [beq_iff_eq] at h
    rw [h]
  have F : payload neg conj (normal ops candidate) = payload neg conj ops :=
    funext fun v => normal_payload neg conj neg_twice conj_twice commute candidate ops v Hs
  rw [E, F]

end Payload

/-- At one fixed input type a structural expression is a base identifier and an innermost-first
chain. Only a bare variable is visible to sharing. -/
structure operand (X : Type) where
  Arg ::
  name_of : X
  chain : List op
deriving DecidableEq, Repr

export operand (Arg)

def subst {X Y : Type} (s : X → operand Y) (x : operand X) : operand Y :=
  Arg (s x.name_of).name_of ((s x.name_of).chain ++ x.chain)

def visible {X : Type} (env : X → identity) (x : operand X) : Option root :=
  match x.chain with
  | [] => some (strip (env x.name_of))
  | _ => none

def call_layout (eligible : Bool) (a b : Option root) : pair_layout :=
  if eligible then
    match partition [a, b] with
    | [0, 0] => SymmetricPair
    | _ => DensePair
  else DensePair

/-- BladeStructuralCalls.v `compact_iff`. -/
theorem compact_iff (eligible : Bool) (a b : Option root) :
    call_layout eligible a b = SymmetricPair ↔
      eligible = true ∧ ∃ r, a = some r ∧ b = some r := by
  have key : partition [a, b] = [0, 0] ↔ ∃ r, a = some r ∧ b = some r := by
    cases a with
    | none => cases b <;> simp [partition, classify, number, position, extend]
    | some x =>
      cases b with
      | none => simp [partition, classify, number, position, extend]
      | some y =>
        by_cases h : y = x
        · subst h; simp [partition, classify, number, position, extend]
        · simp [partition, classify, number, position, extend, h]
  cases eligible
  · simp [call_layout]
  · have h2 : call_layout true a b = SymmetricPair ↔ partition [a, b] = [0, 0] := by
      simp only [call_layout, ↓reduceIte]
      split <;> simp_all
    simp [h2, key]

section Calls

variable {X Y V R : Type} (neg conj : V → V) (rank : ℕ) (cells : root → List ℕ → Option V)

def view {Z : Type} (env : Z → identity) (x : operand Z) : (ℕ → ℕ) → Option V :=
  structural_read neg conj rank (cells (strip (env x.name_of))) x.chain

/-- The kernel sees two complete arrays and the two output indices. -/
abbrev array_read (V : Type) := (ℕ → ℕ) → Option V

variable (kernel : array_read V → array_read V → ℕ → ℕ → R)

def canonical (layout : pair_layout) (u v : array_read V) (i j : ℕ) : R :=
  match layout with
  | DensePair => kernel u v i j
  | SymmetricPair => if i ≤ j then kernel u v i j else kernel u v j i

def call {Z : Type} (env : Z → identity) (eligible : Bool) (a b : operand Z) :
    pair_layout × (ℕ → ℕ → R) :=
  let l := call_layout eligible (visible env a) (visible env b)
  (l, canonical kernel l (view neg conj rank cells env a) (view neg conj rank cells env b))

/-- BladeStructuralCalls.v `alias_substitution`. The return type and all canonical reads survive
a simultaneous substitution of transparent aliases, even under structural chains. -/
theorem alias_substitution (env : X → identity) (env' : Y → identity) (s : X → operand Y)
    (H : ∀ x, (s x).chain = []) (K : ∀ x, strip (env' (s x).name_of) = strip (env x))
    (eligible : Bool) (a b : operand X) :
    call neg conj rank cells kernel env' eligible (subst s a) (subst s b) =
      call neg conj rank cells kernel env eligible a b := by
  rcases a with ⟨a, u⟩
  rcases b with ⟨b, v⟩
  simp [call, view, visible, subst, H, K]

/-- BladeStructuralCalls.v `canonical_agrees_with_dense`. A licence to choose canonical order
alone does not imply this law. -/
theorem canonical_agrees_with_dense (H : ∀ u i j, kernel u u i j = kernel u u j i)
    (env : X → identity) (eligible : Bool) (a b : operand X) (i j : ℕ) :
    (call neg conj rank cells kernel env eligible a b).2 i j =
      kernel (view neg conj rank cells env a) (view neg conj rank cells env b) i j := by
  show canonical kernel (call_layout eligible (visible env a) (visible env b))
    (view neg conj rank cells env a) (view neg conj rank cells env b) i j = _
  cases E : call_layout eligible (visible env a) (visible env b) with
  | DensePair => rfl
  | SymmetricPair =>
    obtain ⟨_, r, A, B⟩ := (compact_iff _ _ _).mp E
    rcases a with ⟨a, u⟩
    rcases b with ⟨b, v⟩
    cases u with
    | cons _ _ => simp [visible] at A
    | nil =>
      cases v with
      | cons _ _ => simp [visible] at B
      | nil =>
        simp only [visible, Option.some.injEq] at A B
        have K : strip (env a) = strip (env b) := by rw [A, B]
        simp only [canonical, view]
        split_ifs
        · rfl
        · rw [K]; exact H _ _ _

/-- BladeStructuralCalls.v `normalize_frozen_call`. A consumer comparing arrays extensionally,
with the type and orientation decision frozen before the optimizer runs. -/
theorem normalize_frozen_call
    (respects_reads : ∀ u v u' v' : array_read V, (∀ x, u x = u' x) → (∀ x, v x = v' x) →
      ∀ i j, kernel u v i j = kernel u' v' i j)
    (neg2 : ∀ x, neg (neg x) = x) (conj2 : ∀ x, conj (conj x) = x)
    (commute_actions : ∀ x, neg (conj x) = conj (neg x))
    (env : X → identity) (eligible : Bool) (a b : operand X) (ms : List op) (i j : ℕ)
    (H : ms.all is_swap = true) (E : same_perm rank b.chain ms = true) :
    let b' := Arg b.name_of (normal b.chain ms)
    canonical kernel (call neg conj rank cells kernel env eligible a b).1
        (view neg conj rank cells env a) (view neg conj rank cells env b') i j =
      (call neg conj rank cells kernel env eligible a b).2 i j := by
  intro b'
  have K : ∀ x, view neg conj rank cells env b' x = view neg conj rank cells env b x := by
    intro x
    exact checked_normalization neg conj neg2 conj2 commute_actions rank b.chain ms _ x H E
  show canonical kernel (call_layout eligible (visible env a) (visible env b)) _ _ i j =
    canonical kernel (call_layout eligible (visible env a) (visible env b)) _ _ i j
  generalize call_layout eligible (visible env a) (visible env b) = l
  cases l with
  | DensePair => exact respects_reads _ _ _ _ (fun _ => rfl) K _ _
  | SymmetricPair =>
    simp only [canonical]
    split_ifs
    · exact respects_reads _ _ _ _ (fun _ => rfl) K _ _
    · exact respects_reads _ _ _ _ (fun _ => rfl) K _ _

end Calls

/-- BladeStructuralCalls.v `double_swap_boundary`. -/
theorem double_swap_boundary :
    let q : operand ℕ := Arg 0 []
    let twice : operand ℕ := Arg 0 [Swap 0 1, Swap 0 1]
    let env : ℕ → identity := fun n => Base (VariableRoot n)
    same_perm 2 twice.chain [] = true ∧
      call_layout true (visible env q) (visible env twice) = DensePair ∧
      call_layout true (visible env q) (visible env q) = SymmetricPair := by
  decide

/-- BladeStructuralCalls.v `perm_append`. -/
theorem perm_append (u v : List op) (k : ℕ) : perm (u ++ v) k = perm v (perm u k) := by
  induction u generalizing k with
  | nil => rfl
  | cons o u ih => simp [perm, ih]

/-- BladeStructuralCalls.v `payload_append`. -/
theorem payload_append (V : Type) (neg conj : V → V) (u v : List op) (x : V) :
    payload neg conj (u ++ v) x = payload neg conj v (payload neg conj u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons o u ih => simp [payload, ih]

section Substitution

variable {X Y V : Type} (neg conj : V → V)

def through (ops : List op) (base : (ℕ → ℕ) → Option V) (out : ℕ → ℕ) : Option V :=
  Option.map (payload neg conj ops) (base (fun k => out (perm ops k)))

def interpret {Z : Type} (env : Z → (ℕ → ℕ) → Option V) (a : operand Z) :
    (ℕ → ℕ) → Option V :=
  through neg conj a.chain (env a.name_of)

/-- BladeStructuralCalls.v `structural_substitution`. Arbitrary structural substitution at one
array sort, independently of whether the substituted operand is still a visible name. -/
theorem structural_substitution (env : Y → (ℕ → ℕ) → Option V)
    (H : ∀ y (u v : ℕ → ℕ), (∀ k, u k = v k) → env y u = env y v)
    (s : X → operand Y) (a : operand X) (out : ℕ → ℕ) :
    interpret neg conj env (subst s a) out =
      interpret neg conj (fun x => interpret neg conj env (s x)) a out := by
  rcases a with ⟨x, u⟩
  cases hs : s x with
  | Arg y v =>
    simp only [interpret, subst, through, hs]
    rw [H y (fun k => out (perm (v ++ u) k)) (fun k => out (perm u (perm v k)))
      (fun k => by rw [perm_append])]
    cases env y (fun k => out (perm u (perm v k))) with
    | none => rfl
    | some w => simp [payload_append]

end Substitution

end Blade.StructuralCalls
