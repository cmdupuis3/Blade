module

public import Mathlib.Tactic.Ring
public import BladeProofs.RelativeAction

/-!
# BladeKernelMirror.v

Proof-side candidate optimizer for a scalar, two-argument fragment of `IRBinOp`. The input trees
are projected from actual lowered kernels by the bridge test. This semantics is ℤ, not IEEE or
an implementation claim about overflow. The detector may decline.

Encoding: `Z.eqb` is `==` on `ℤ`; the `Nat.eqb i j` test of `realize` is the decidable
proposition `i = j`; Rocq's module alias `R` is the namespace `Blade.RelativeAction`.
-/

@[expose] public section

namespace Blade.KernelMirror

inductive expr where
  | X
  | Y
  | Lit (v : ℤ)
  | Add (a b : expr)
  | Sub (a b : expr)
  | Mul (a b : expr)
deriving DecidableEq, Repr

def eval (e : expr) (x y : ℤ) : ℤ :=
  match e with
  | .X => x
  | .Y => y
  | .Lit v => v
  | .Add a b => eval a x y + eval b x y
  | .Sub a b => eval a x y - eval b x y
  | .Mul a b => eval a x y * eval b x y

/-- Coefficients of 1, x, y, x^2, xy, y^2 in that order. -/
structure poly where
  Poly ::
  c : ℤ
  u : ℤ
  v : ℤ
  a : ℤ
  b : ℤ
  d : ℤ
deriving DecidableEq, Repr

export poly (Poly)

def at_point (p : poly) (x y : ℤ) : ℤ :=
  p.c + p.u * x + p.v * y + p.a * x * x + p.b * x * y + p.d * y * y
def plus (p q : poly) : poly :=
  Poly (p.c + q.c) (p.u + q.u) (p.v + q.v) (p.a + q.a) (p.b + q.b) (p.d + q.d)
def opp (p : poly) : poly := Poly (-p.c) (-p.u) (-p.v) (-p.a) (-p.b) (-p.d)
def affine (p : poly) : Bool := (p.a == 0) && (p.b == 0) && (p.d == 0)
def times (p q : poly) : poly :=
  Poly (p.c * q.c) (p.c * q.u + p.u * q.c) (p.c * q.v + p.v * q.c) (p.u * q.u)
    (p.u * q.v + p.v * q.u) (p.v * q.v)

/-- BladeKernelMirror.v `times_correct`. -/
theorem times_correct (p q : poly) (H : (affine p && affine q) = true) (x y : ℤ) :
    at_point (times p q) x y = at_point p x y * at_point q x y := by
  obtain ⟨c0, u0, v0, a0, b0, d0⟩ := p
  obtain ⟨g, h, i, j, k, l⟩ := q
  simp only [affine, Bool.and_eq_true, beq_iff_eq] at H
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, ⟨⟨rfl, rfl⟩, rfl⟩⟩ := H
  simp only [at_point, times]
  ring

def normalize (e : expr) : Option poly :=
  match e with
  | .X => some (Poly 0 1 0 0 0 0)
  | .Y => some (Poly 0 0 1 0 0 0)
  | .Lit z => some (Poly z 0 0 0 0 0)
  | .Add l r =>
    match normalize l, normalize r with
    | some p, some q => some (plus p q)
    | _, _ => none
  | .Sub l r =>
    match normalize l, normalize r with
    | some p, some q => some (plus p (opp q))
    | _, _ => none
  | .Mul l r =>
    match normalize l, normalize r with
    | some p, some q => if affine p && affine q then some (times p q) else none
    | _, _ => none

/-- BladeKernelMirror.v `normalize_correct`. -/
theorem normalize_correct (e : expr) (p : poly) (H : normalize e = some p) (x y : ℤ) :
    eval e x y = at_point p x y := by
  induction e generalizing p with
  | X => simp only [normalize, Option.some.injEq] at H; subst H; simp [eval, at_point]
  | Y => simp only [normalize, Option.some.injEq] at H; subst H; simp [eval, at_point]
  | Lit z => simp only [normalize, Option.some.injEq] at H; subst H; simp [eval, at_point]
  | Add l r ihl ihr =>
    simp only [normalize] at H
    cases L : normalize l with
    | none => simp [L] at H
    | some pl =>
      cases R : normalize r with
      | none => simp [L, R] at H
      | some pr =>
        simp only [L, R, Option.some.injEq] at H; subst H
        simp only [eval, ihl pl L, ihr pr R, at_point, plus]
        ring
  | Sub l r ihl ihr =>
    simp only [normalize] at H
    cases L : normalize l with
    | none => simp [L] at H
    | some pl =>
      cases R : normalize r with
      | none => simp [L, R] at H
      | some pr =>
        simp only [L, R, Option.some.injEq] at H; subst H
        simp only [eval, ihl pl L, ihr pr R, at_point, plus, opp]
        ring
  | Mul l r ihl ihr =>
    simp only [normalize] at H
    cases L : normalize l with
    | none => simp [L] at H
    | some pl =>
      cases R : normalize r with
      | none => simp [L, R] at H
      | some pr =>
        simp only [L, R] at H
        split at H
        next G =>
          simp only [Option.some.injEq] at H; subst H
          simp only [eval, ihl pl L, ihr pr R]
          exact (times_correct pl pr G x y).symm
        next => simp at H

/-! First substitute the relative sign of the second argument. Then check the transposed
polynomial against the two candidate mirrors. Reject a strict triangle unless the diagonal
vanishes identically. -/

def sign_action (negative : Bool) (z : ℤ) : ℤ := if negative then -z else z
def orient (negative : Bool) (p : poly) : poly :=
  if negative then Poly p.c p.u (-p.v) p.a (-p.b) p.d else p
def symmetric (p : poly) : Bool := (p.u == p.v) && (p.a == p.d)
def skew (p : poly) : Bool := (p.c == 0) && (p.u == -p.v) && (p.a == -p.d) && (p.b == 0)

inductive decision where
  | KeepDense
  | Upper
  | StrictUpper
deriving DecidableEq, Repr

export decision (KeepDense Upper StrictUpper)

def detect (negative : Bool) (e : expr) : decision :=
  match normalize e with
  | none => KeepDense
  | some p =>
    let q := orient negative p
    if symmetric q then Upper else if skew q then StrictUpper else KeepDense

/-- BladeKernelMirror.v `orient_correct`. -/
theorem orient_correct (e : expr) (p : poly) (n : Bool) (H : normalize e = some p) (x y : ℤ) :
    eval e x (sign_action n y) = at_point (orient n p) x y := by
  rw [normalize_correct e p H]
  cases n
  · simp [sign_action, orient]
  · simp only [sign_action, orient, at_point, ↓reduceIte]
    ring

/-- BladeKernelMirror.v `symmetric_correct`. -/
theorem symmetric_correct (p : poly) (H : symmetric p = true) (x y : ℤ) :
    at_point p y x = at_point p x y := by
  obtain ⟨k, i, j, l, m, n⟩ := p
  simp only [symmetric, Bool.and_eq_true, beq_iff_eq] at H
  obtain ⟨rfl, rfl⟩ := H
  simp only [at_point]
  ring

/-- BladeKernelMirror.v `skew_correct`. -/
theorem skew_correct (p : poly) (H : skew p = true) :
    (∀ x y, at_point p y x = -at_point p x y) ∧ (∀ x, at_point p x x = 0) := by
  obtain ⟨k, i, j, l, m, n⟩ := p
  simp only [skew, Bool.and_eq_true, beq_iff_eq] at H
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := H
  constructor <;> intros <;> simp only [at_point] <;> ring

def realize (n : Bool) (e : expr) (q : ℕ → ℤ) (i j : ℕ) : ℤ :=
  match detect n e with
  | KeepDense => RelativeAction.result (sign_action n) (eval e) q i j
  | Upper => RelativeAction.packed (sign_action n) (eval e) (fun z => z) q i j
  | StrictUpper =>
    if i = j then 0 else RelativeAction.packed (sign_action n) (eval e) (fun z => -z) q i j

/-- BladeKernelMirror.v `detect_sound`. -/
theorem detect_sound (n : Bool) (e : expr) (q : ℕ → ℤ) (i j : ℕ) :
    realize n e q i j = eval e (q i) (sign_action n (q j)) := by
  unfold realize detect
  cases H : normalize e with
  | none => rfl
  | some p =>
    by_cases S : symmetric (orient n p) = true
    · simp only [S, ↓reduceIte]
      apply RelativeAction.triangle_read
      intro x y
      rw [orient_correct e p n H, orient_correct e p n H]
      exact symmetric_correct _ S x y
    · by_cases A : skew (orient n p) = true
      · simp only [S, A, ↓reduceIte]
        obtain ⟨M, D⟩ := skew_correct _ A
        apply RelativeAction.strict_triangle
        · intro x y
          rw [orient_correct e p n H, orient_correct e p n H]
          exact M x y
        · intro x
          rw [orient_correct e p n H]
          exact D x
      · simp only [S, A]
        rfl

/-- BladeKernelMirror.v `decisions`. -/
theorem decisions :
    detect true (.Mul .X .Y) = Upper ∧
      detect true (.Add .X .Y) = StrictUpper ∧
      detect true (.Sub .X .Y) = Upper ∧
      detect true (.Add (.Add .X .Y) (.Mul .X .Y)) = KeepDense ∧
      detect false (.Mul (.Add .X .Y) (.Sub .X .Y)) = StrictUpper ∧
      detect false (.Mul .X (.Mul .X .Y)) = KeepDense := by
  decide

end Blade.KernelMirror
