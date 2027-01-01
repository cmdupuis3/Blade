module

/-!
# Structural transforms used during compilation

The replay project uses only Lean's built-in library. The full proof library
imports these same declarations under their original namespaces.
-/

@[expose] public section

namespace Blade.StructuralCalls

/-- `OptimizeTranspose.composeSwaps` updates `p[k]` from the innermost operation out. -/
inductive op where
  | Swap (i j : Nat)
  | Neg
  | Conj
deriving DecidableEq, Repr

export op (Swap Neg Conj)

def move (o : op) (k : Nat) : Nat :=
  match o with
  | Swap a b => if k = a then b else if k = b then a else k
  | _ => k

def perm : List op → Nat → Nat
  | [], k => k
  | o :: tail, k => perm tail (move o k)

def is_neg (o : op) : Bool := match o with | Neg => true | _ => false
def is_conj (o : op) : Bool := match o with | Conj => true | _ => false
def odd_count (test : op → Bool) : List op → Bool
  | [] => false
  | o :: ops => if test o then !(odd_count test ops) else odd_count test ops
def axes (rank : Nat) : List Nat := List.range rank
def same_perm (rank : Nat) (u v : List op) : Bool :=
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
  rfl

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
def structural_read (rank : Nat) (base : List Nat → Option V) (ops : List op) (out : Nat → Nat) :
    Option V :=
  Option.map (payload neg conj ops) (base ((axes rank).map (fun k => out (perm ops k))))

omit neg conj in
/-- BladeStructuralCalls.v `normal_perm`. -/
theorem normal_perm (candidate ops : List op) (k : Nat) :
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
    (rank : Nat) (ops candidate : List op) (base : List Nat → Option V) (out : Nat → Nat)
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

end Blade.StructuralCalls

namespace Blade.RelativeAction

open Blade.StructuralCalls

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

def relative (rank : Nat) (l r : List op) : Option action :=
  if same_perm rank l r then some (difference l r) else none

end Blade.RelativeAction

namespace Blade.SharedTransform

open Blade.StructuralCalls Blade.RelativeAction

def unit_action : action := Action false false
def compose (a b : action) : action := Action (a.sign ^^ b.sign) (a.star ^^ b.star)
def step (o : op) : action := Action (is_neg o) (is_conj o)
def advance (s : List Nat × action) (o : op) : List Nat × action :=
  (s.1.map (move o), compose s.2 (step o))
def summarize (rank : Nat) (ops : List op) : List Nat × action :=
  ops.foldl advance (axes rank, unit_action)
def parity (ops : List op) : action := Action (odd_count is_neg ops) (odd_count is_conj ops)

/-- BladeSharedTransform.v `advance_all`. -/
theorem advance_all (ops : List op) (p : List Nat) (a : action) :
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
theorem summarize_correct (rank : Nat) (ops : List op) :
    summarize rank ops = ((axes rank).map (perm ops), parity ops) := by
  unfold summarize
  rw [advance_all]
  simp [compose, unit_action, parity]

def relative_test (rank : Nat) (l r : List op) : Option action :=
  let (p, a) := summarize rank l
  let (q, b) := summarize rank r
  if p = q then some (compose a b) else none

/-- BladeSharedTransform.v `perm_test`. -/
theorem perm_test (rank : Nat) (l r : List op) :
    same_perm rank l r = true ↔ (axes rank).map (perm l) = (axes rank).map (perm r) := by
  unfold same_perm
  rw [List.all_eq_true, List.map_inj_left]
  simp

/-- BladeSharedTransform.v `relative_correspondence`. -/
theorem relative_correspondence (rank : Nat) (l r : List op) :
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

/-- BladeSharedTransform.v `replay_sound`. The optimizer replays the whole candidate, including
the payload. -/
theorem replay_sound (V : Type) (neg conj : V → V) (N : ∀ x, neg (neg x) = x)
    (C : ∀ x, conj (conj x) = x) (H : ∀ x, neg (conj x) = conj (neg x)) (rank : Nat)
    (l r : List op) (base : List Nat → Option V) (out : Nat → Nat)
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

end Blade.SharedTransform
