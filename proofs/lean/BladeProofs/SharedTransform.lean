module

public import Mathlib
public import BladeProofs.StructuralCalls
public import BladeProofs.RelativeAction
public import BladeProofs.IndexedAction

/-!
# BladeSharedTransform.v

Mirrors `src/StructuralTransform.fs`. Inputs are checked words of swaps and the two commuting
involutions. Axes here are natural numbers.

Encoding: `list_eq_dec Nat.eq_dec p q` is the decidable proposition `p = q`; `xorb` is `^^`;
`Z.add`, `Z.sub`, `Z.mul` are lambdas over `ℤ`.
-/

@[expose] public section

namespace Blade.SharedTransform

open Blade.StructuralCalls Blade.RelativeAction

def unit_action : action := Action false false
def compose (a b : action) : action := Action (a.sign ^^ b.sign) (a.star ^^ b.star)
def step (o : op) : action := Action (is_neg o) (is_conj o)
def advance (s : List ℕ × action) (o : op) : List ℕ × action :=
  (s.1.map (move o), compose s.2 (step o))
def summarize (rank : ℕ) (ops : List op) : List ℕ × action :=
  ops.foldl advance (axes rank, unit_action)
def parity (ops : List op) : action := Action (odd_count is_neg ops) (odd_count is_conj ops)

/-- BladeSharedTransform.v `advance_all`. -/
theorem advance_all (ops : List op) (p : List ℕ) (a : action) :
    ops.foldl advance (p, a) = (p.map (perm ops), compose a (parity ops)) := by
  induction ops generalizing p a with
  | nil =>
    obtain ⟨n, c⟩ := a
    have h : perm [] = fun k => k := rfl
    simp [h, compose, parity, odd_count]
  | cons o tail ih =>
    obtain ⟨n, c⟩ := a
    simp only [List.foldl_cons, advance, ih, List.map_map]
    refine Prod.ext ?_ ?_
    · exact List.map_congr_left (fun k _ => rfl)
    · show compose (compose (Action n c) (step o)) (parity tail) =
        compose (Action n c) (parity (o :: tail))
      unfold parity
      rw [odd_cons, odd_cons]
      generalize odd_count is_neg tail = x
      generalize odd_count is_conj tail = y
      cases o <;> cases n <;> cases c <;> cases x <;> cases y <;> rfl

/-- BladeSharedTransform.v `summarize_correct`. -/
theorem summarize_correct (rank : ℕ) (ops : List op) :
    summarize rank ops = ((axes rank).map (perm ops), parity ops) := by
  unfold summarize
  rw [advance_all]
  simp [compose, unit_action, parity]

def relative_test (rank : ℕ) (l r : List op) : Option action :=
  let (p, a) := summarize rank l
  let (q, b) := summarize rank r
  if p = q then some (compose a b) else none

/-- BladeSharedTransform.v `perm_test`. -/
theorem perm_test (rank : ℕ) (l r : List op) :
    same_perm rank l r = true ↔ (axes rank).map (perm l) = (axes rank).map (perm r) := by
  unfold same_perm
  rw [List.all_eq_true, List.map_inj_left]
  simp

/-- BladeSharedTransform.v `relative_correspondence`. -/
theorem relative_correspondence (rank : ℕ) (l r : List op) :
    relative_test rank l r = relative rank l r := by
  unfold relative_test relative
  rw [summarize_correct, summarize_correct]
  by_cases E : (axes rank).map (perm l) = (axes rank).map (perm r)
  · simp only [E, ↓reduceIte, (perm_test rank l r).mpr E]
    rfl
  · have E' : ¬ same_perm rank l r = true := fun h => E ((perm_test rank l r).mp h)
    simp [E, E']

/-! The arithmetic dispatch has three outcomes. `Reuse` invokes the ordinary zip/unification
checks, including joint parity for `A ± A`. -/

inductive bin where
  | Plus
  | Minus
  | Times
  | Divide
  | Other
deriving DecidableEq, Repr

inductive route where
  | Reuse
  | Full
  | Gather (odd : Bool)
deriving DecidableEq, Repr

def dispatch (op : bin) (x y : Bool) : route :=
  if x || y then
    match op with
    | .Divide => if !x && y then .Full else .Gather (x ^^ y)
    | .Times => .Gather (x ^^ y)
    | .Plus | .Minus => if x ^^ y then .Full else .Reuse
    | .Other => .Full
  else .Reuse

/-- Blade's typed refinement of the original dispatch table. A strict quotient
would omit the diagonal and assume that division commutes with negation.
The integer and unresolved cases have neither licence. -/
def typedDispatch (op : bin) (x y allowStrictQuotient : Bool) : route :=
  match op, dispatch op x y with
  | .Divide, .Gather true => if allowStrictQuotient then .Gather true else .Full
  | _, r => r

example : typedDispatch .Divide true false false = .Full ∧
    typedDispatch .Divide true false true = .Gather true := by decide

def result_sign (r : route) (x : Bool) : Option Bool :=
  match r with
  | .Reuse => some x
  | .Full => none
  | .Gather b => some b

def exact_op (op : bin) : Option (ℤ → ℤ → ℤ) :=
  match op with
  | .Plus => some (fun a b => a + b)
  | .Minus => some (fun a b => a - b)
  | .Times => some (fun a b => a * b)
  | .Divide | .Other => none

abbrev signed := IndexedAction.signed

/-- BladeSharedTransform.v `dispatch_mirror`. -/
theorem dispatch_mirror (op : bin) (f : ℤ → ℤ → ℤ) (x y b : Bool) (E : exact_op op = some f)
    (H : result_sign (dispatch op x y) x = some b) (a c : ℤ) :
    f (signed x a) (signed y c) = signed b (f a c) := by
  cases op <;> simp only [exact_op, Option.some.injEq, reduceCtorEq] at E <;> subst E <;>
    cases x <;> cases y <;> simp [dispatch, result_sign] at H <;> subst H <;>
    simp [IndexedAction.signed] <;> ring

/-- BladeSharedTransform.v `dispatch_zero`. -/
theorem dispatch_zero (op : bin) (f : ℤ → ℤ → ℤ) (x y : Bool) (E : exact_op op = some f)
    (H : result_sign (dispatch op x y) x = some true) (a c : ℤ) (L : x = true → a = 0)
    (R : y = true → c = 0) : f a c = 0 := by
  cases op <;> simp only [exact_op, Option.some.injEq, reduceCtorEq] at E <;> subst E <;>
    cases x <;> cases y <;> simp [dispatch, result_sign] at H <;> simp_all

/-- BladeSharedTransform.v `division_boundary`. -/
theorem division_boundary :
    dispatch .Divide false true = .Full ∧ dispatch .Divide true true = .Gather false := by
  decide

/-- BladeSharedTransform.v `replay_sound`. The optimizer replays the whole candidate, including
the payload. -/
theorem replay_sound (V : Type) (neg conj : V → V) (N : ∀ x, neg (neg x) = x)
    (C : ∀ x, conj (conj x) = x) (H : ∀ x, neg (conj x) = conj (neg x)) (rank : ℕ)
    (l r : List op) (base : List ℕ → Option V) (out : ℕ → ℕ)
    (E : summarize rank l = summarize rank r) :
    structural_read neg conj rank base l out = structural_read neg conj rank base r out := by
  rw [summarize_correct, summarize_correct] at E
  simp only [Prod.mk.injEq, parity, action.Action.injEq] at E
  obtain ⟨P, A, B⟩ := E
  unfold structural_read
  have hl : (axes rank).map (fun k => out (perm l k)) = ((axes rank).map (perm l)).map out := by
    rw [List.map_map]; rfl
  have hr : (axes rank).map (fun k => out (perm r k)) = ((axes rank).map (perm r)).map out := by
    rw [List.map_map]; rfl
  rw [hl, hr, P]
  congr 1
  funext v
  rw [payload_parity neg conj N C H l v, payload_parity neg conj N C H r v, A, B]

/-- Per-class signatures returned by `IRStorage`. Only the three simple exchange classes have a
whole-pool transform and a flat canonical fold. -/
inductive simple where
  | Sym
  | Anti
  | Herm
deriving DecidableEq, Repr

def mirror (c : simple) : action :=
  match c with
  | .Sym => unit_action
  | .Anti => step Neg
  | .Herm => step Conj

def strict (c : simple) : Bool :=
  match c with
  | .Anti => true
  | _ => false

def gram (complex : Bool) : simple := if complex then .Herm else .Sym

def wreath (levels : List Bool) : action :=
  if levels.all (fun x => x) then unit_action else step Neg

/-- BladeSharedTransform.v `exchange_twice`. -/
theorem exchange_twice (c : simple) : compose (mirror c) (mirror c) = unit_action := by
  cases c <;> rfl

/-- BladeSharedTransform.v `wreath_needs_sign`. -/
theorem wreath_needs_sign (levels : List Bool) :
    (wreath levels).sign = true ↔ false ∈ levels := by
  induction levels with
  | nil => simp [wreath, unit_action]
  | cons b t ih => cases b <;> simp_all [wreath, unit_action, step, is_neg]

end Blade.SharedTransform
