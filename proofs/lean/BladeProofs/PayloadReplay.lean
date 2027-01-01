module

public import BladeProofs.TransposeReplay
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

@[expose] public section
namespace Blade.PayloadReplay

open Blade.StructuralCalls Blade.SharedTransform Blade.TransposeReplay Blade.StorageReplay

inductive Encoding where
  | anti64 | hermitian128 | complex128
deriving DecidableEq

/-- A real word and an imaginary word (unused for a real cell).
Structural zeros have no stored words and are represented by none. -/
abbrev Cell := BitVec 64 × BitVec 64
def flip (x : BitVec 64) := x ^^^ 0x8000000000000000
def negate (v : Cell) : Cell := (flip v.1, v.2)
def conjugate (v : Cell) : Cell := (v.1, flip v.2)

theorem flip_twice (x : BitVec 64) : flip (flip x) = x := by
  simp [flip, BitVec.xor_assoc]

theorem neg_twice (v : Cell) : negate (negate v) = v := by simp [negate, flip_twice]
theorem conj_twice (v : Cell) : conjugate (conjugate v) = v := by simp [conjugate, flip_twice]

def allowed : Encoding → op → Bool
  | .anti64, .Neg | .hermitian128, .Conj | .complex128, .Conj => true
  | .complex128, .Swap i j => decide (i < 2 ∧ j < 2)
  | _, _ => false

def layout (enc : Encoding) (u : Side) :=
  decide (u.axes.length = if enc = .complex128 then 2 else 1) &&
  u.steps.all (allowed enc) && u.steps.any (fun a => match a with
    | .Swap _ _ => false
    | _ => true)

def acceptsPayload (enc : Encoding) (u v : Side) (dst : Int) :=
  decide (u.root = v.root ∧ v.root ≠ dst ∧ u.axes = v.axes ∧
    u.resultAxes = u.axes ∧ v.resultAxes = u.axes ∧
    0 < u.steps.length ∧ v.steps = [] ∧
    summarize u.axes.length u.steps = summarize v.axes.length v.steps) &&
    layout enc u && axesMatch u && axesMatch v

def readCell (u : Side) (s : Int → List Nat → Option Cell) :=
  structural_read negate conjugate u.axes.length (s u.root) u.steps

def PayloadCopy (enc : Encoding) (u v : Side) (dst : Int) : Prop :=
  layout enc u = true ∧ v.root ≠ dst ∧ u.root = v.root ∧ v.steps = [] ∧
  AxesCorrect u ∧ AxesCorrect v ∧ (∀ s out, readCell u s out = readCell v s out) ∧
  ∀ root high, high < boundPool root high u.steps ∧ high < boundPool root high v.steps

theorem accepted_payload (enc : Encoding) (u v : Side) (dst : Int)
    (h : acceptsPayload enc u v dst = true) : PayloadCopy enc u v dst := by
  simp only [acceptsPayload, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨root, ne, axesEq, a, b, pos, empty, eq⟩, valid⟩, left⟩, right⟩ := h
  have correct (s : Side) (hs : axesMatch s = true) (n : s.resultAxes = s.axes) :
      AxesCorrect s :=
    ⟨congrArg List.length n, fun k hk =>
      of_decide_eq_true (List.all_eq_true.mp hs k (List.mem_range.mpr hk))⟩
  refine ⟨valid, ne, root, empty, correct u left a, correct v right (b.trans axesEq), ?_, ?_⟩
  · intro s out
    unfold readCell
    rw [← root, ← axesEq]
    rw [← axesEq] at eq
    exact replay_sound Cell negate conjugate neg_twice conj_twice (fun _ => rfl)
      u.axes.length u.steps v.steps (s u.root) out eq
  · intro base high
    rw [empty]
    have nonempty : u.steps.isEmpty = false := by
      cases e : u.steps with
      | nil => simp [e] at pos
      | cons => rfl
    simpa [boundPool, nonempty] using fresh pos base high

def PayloadAlias (enc : Encoding) (u v : Side) (dst : Int) (g : Graph) : Prop :=
  PayloadCopy enc u v dst ∧ AliasSafe g v.root dst ∧
  ∀ (s : Int → List Nat → Option Cell) (out : Nat → Nat)
    (es : List (Int × (List Nat → Option Cell))), Covered g es →
    readCell u s out = readCell v (run s es) out

theorem alias_after_payload (enc : Encoding) (u v : Side) (dst : Int) (g : Graph)
    (copy : PayloadCopy enc u v dst) (alias : AliasSafe g v.root dst) :
    PayloadAlias enc u v dst g := by
  refine ⟨copy, alias, ?_⟩
  intro s out es cov
  rw [copy.2.2.2.2.2.2.1 s out]
  unfold readCell
  rw [alias.2.2.1 _ s es cov]

def namedNeg (p q : Side) (dst : Int) (seeds : List Int) :=
  decide (p.root ≠ q.root ∧ q.root ≠ dst ∧ p.root ∈ seeds ∧ q.root ∈ seeds ∧
    p.axes = p.resultAxes ∧ p.resultAxes = q.axes ∧ q.axes = q.resultAxes ∧
    p.steps = [.Neg] ∧ q.steps = [.Neg])

def PayloadSplice (p q v : Side) (dst : Int) (g : Graph) : Prop :=
  PayloadCopy .anti64 (combined p q) v dst ∧ p.steps = [.Neg] ∧ q.steps = [.Neg] ∧
  ∀ (s : Int → Option Cell) (es : List (Int × Option Cell)), Covered g es →
    s q.root = (s p.root).map negate →
    (run s es q.root).map negate = run s es p.root

theorem accepted_payload_splice (p q v : Side) (dst : Int) (g : Graph) (seeds : List Int)
    (stable : Stable g seeds) (copy : PayloadCopy .anti64 (combined p q) v dst)
    (h : namedNeg p q dst seeds = true) : PayloadSplice p q v dst g := by
  obtain ⟨_, _, a, b, _, _, _, op1, op2⟩ := of_decide_eq_true h
  refine ⟨copy, op1, op2, ?_⟩
  intro s es cov mid
  rw [unchanged stable b _ _ cov, unchanged stable a _ _ cov, mid]
  cases s p.root <;> simp [neg_twice]

end Blade.PayloadReplay

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in [``Blade.PayloadReplay.accepted_payload,
              ``Blade.PayloadReplay.accepted_payload_splice,
              ``Blade.PayloadReplay.alias_after_payload] do
    for a in ← Lean.collectAxioms thm do
      unless allowed.contains a do throwError "unexpected dependency of {thm}: {a}"
