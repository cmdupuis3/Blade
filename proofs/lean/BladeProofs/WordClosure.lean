module

public import Mathlib.Tactic.Ring
public import BladeProofs.PointGroup

@[expose] public section

/-!
# BladeWordClosure.v: word closure for the finite equivariance discharge

If a map intertwines the generators of a finite group, it intertwines every element.

Encoding: `Forall P l` is a bounded quantifier over membership; `Z` is `ℤ`; the section
variables are arguments.
-/

namespace Blade.WordClosure

open Blade.PointGroup

/-- BladeWordClosure.v `wact`: the action of a word of generator indices, right to left. -/
def wact {T : Type} (a : ℕ → T → T) : List ℕ → T → T
  | [], x => x
  | i :: w, x => a i (wact a w x)

/-- BladeWordClosure.v `wact_app`. -/
theorem wact_app {T : Type} (a : ℕ → T → T) (w1 w2 : List ℕ) (x : T) :
    wact a (w1 ++ w2) x = wact a w1 (wact a w2 x) := by
  induction w1 with
  | nil => rfl
  | cons i w1 ih => simp only [List.cons_append, wact, ih]

/-- BladeWordClosure.v `word_closure`: a map that intertwines the generators intertwines every
word. -/
theorem word_closure {X Y : Type} (ain : ℕ → X → X) (aout : ℕ → Y → Y) (f : X → Y)
    (Hgen : ∀ i x, f (ain i x) = aout i (f x)) (w : List ℕ) (x : X) :
    f (wact ain w x) = wact aout w (f x) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [wact, Hgen, ih]

/-- BladeWordClosure.v `generators_suffice_on_word_set`: checking the generators licenses
every listed element. -/
theorem generators_suffice_on_word_set {X Y : Type} (ain : ℕ → X → X) (aout : ℕ → Y → Y)
    (f : X → Y) (words : List (List ℕ)) (Hgen : ∀ i x, f (ain i x) = aout i (f x)) :
    ∀ w ∈ words, ∀ x, f (wact ain w x) = wact aout w (f x) :=
  fun w _ x => word_closure ain aout f Hgen w x

/-- BladeWordClosure.v `equivariance_closed_under_product`: over an abstract multiplication
table, equivariance is closed under the product. -/
theorem equivariance_closed_under_product {X Y : Type} (ein : ℕ → X → X) (eout : ℕ → Y → Y)
    (f : X → Y) (tbl : ℕ → ℕ → ℕ) (Hin : ∀ i j x, ein (tbl i j) x = ein i (ein j x))
    (Hout : ∀ i j y, eout (tbl i j) y = eout i (eout j y)) (i j : ℕ)
    (hi : ∀ x, f (ein i x) = eout i (f x)) (hj : ∀ x, f (ein j x) = eout j (f x)) (x : X) :
    f (ein (tbl i j) x) = eout (tbl i j) (f x) := by
  rw [Hin, hi, hj, Hout]

/-- BladeWordClosure.v `point`: a point of the E plane over `ℤ × ℤ`. -/
abbrev point : Type := ℤ × ℤ

/-- BladeWordClosure.v `rot`. -/
def rot (p : point) : point := (-p.2, p.1)

/-- BladeWordClosure.v `mir`. -/
def mir (p : point) : point := (p.1, -p.2)

/-- BladeWordClosure.v `act2`: the linear action of a 2 by 2 integer matrix on a coordinate
pair. -/
def act2 (A : mat) (p : point) : point :=
  (mentry A 0 0 * p.1 + mentry A 0 1 * p.2, mentry A 1 0 * p.1 + mentry A 1 1 * p.2)

/-- BladeWordClosure.v `rot_is_R90`: `rot` is the shipped matrix `R90`. -/
theorem rot_is_R90 (p : point) : rot p = act2 R90 p := by
  obtain ⟨a, b⟩ := p
  simp [rot, act2, R90, mentry]

/-- BladeWordClosure.v `mir_is_Sref`: `mir` is the shipped matrix `Sref`. -/
theorem mir_is_Sref (p : point) : mir p = act2 Sref p := by
  obtain ⟨a, b⟩ := p
  simp [mir, act2, Sref, mentry]

/-- BladeWordClosure.v `c4_gen`: generator index 0 is `r`; other indices act trivially. -/
def c4_gen : ℕ → point → point
  | 0 => rot
  | _ + 1 => fun p => p

/-- BladeWordClosure.v `d4_gen`: generator index 0 is `r`, 1 is `s`. -/
def d4_gen : ℕ → point → point
  | 0 => rot
  | 1 => mir
  | _ + 2 => fun p => p

/-- BladeWordClosure.v `triv`: the trivial action. -/
def triv (T : Type) (_i : ℕ) (y : T) : T := y

/-- BladeWordClosure.v `wact_triv`. -/
theorem wact_triv (T : Type) (w : List ℕ) (y : T) : wact (triv T) w y = y := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [wact, triv, ih]

/-- BladeWordClosure.v `shipped_word_counts`. -/
theorem shipped_word_counts : (c4_words.length, d4_words.length) = (4, 8) := by decide

/-- BladeWordClosure.v `J`: `R90` written out by hand (corpus ml-equiv/058). -/
def J : point → point := rot

/-- BladeWordClosure.v `J_c4_generator`. -/
theorem J_c4_generator (i : ℕ) (p : point) : J (c4_gen i p) = c4_gen i (J p) := by
  cases i <;> rfl

/-- BladeWordClosure.v `J_equivariant_on_c4_words`. -/
theorem J_equivariant_on_c4_words (w : List ℕ) (p : point) :
    J (wact c4_gen w p) = wact c4_gen w (J p) :=
  word_closure c4_gen c4_gen J J_c4_generator w p

/-- BladeWordClosure.v `J_equivariant_at_every_c4_element`. -/
theorem J_equivariant_at_every_c4_element :
    ∀ w ∈ c4_words, ∀ p, J (wact c4_gen w p) = wact c4_gen w (J p) :=
  generators_suffice_on_word_set c4_gen c4_gen J c4_words J_c4_generator

/-- BladeWordClosure.v `J_not_d4_equivariant`: `J` fails the equivariance identity at D4's
mirror generator. -/
theorem J_not_d4_equivariant : J (d4_gen 1 (1, 0)) ≠ d4_gen 1 (J (1, 0)) := by decide

/-- BladeWordClosure.v `nsq`: `x^2 + y^2`. -/
def nsq (p : point) : ℤ := p.1 * p.1 + p.2 * p.2

/-- BladeWordClosure.v `nsq_c4_generator`. -/
theorem nsq_c4_generator (i : ℕ) (p : point) : nsq (c4_gen i p) = triv ℤ i (nsq p) := by
  obtain ⟨a, b⟩ := p
  cases i
  · simp only [nsq, triv, c4_gen, rot]
    ring
  · rfl

/-- BladeWordClosure.v `nsq_d4_generator`. -/
theorem nsq_d4_generator (i : ℕ) (p : point) : nsq (d4_gen i p) = triv ℤ i (nsq p) := by
  obtain ⟨a, b⟩ := p
  match i with
  | 0 =>
    simp only [nsq, triv, d4_gen, rot]
    ring
  | 1 =>
    simp only [nsq, triv, d4_gen, mir]
    ring
  | _ + 2 => rfl

/-- BladeWordClosure.v `nsq_invariant_on_c4_words` (corpus ml-equiv/059). -/
theorem nsq_invariant_on_c4_words (w : List ℕ) (p : point) : nsq (wact c4_gen w p) = nsq p := by
  rw [word_closure c4_gen (triv ℤ) nsq nsq_c4_generator w p, wact_triv]

/-- BladeWordClosure.v `nsq_invariant_on_d4_words`. -/
theorem nsq_invariant_on_d4_words (w : List ℕ) (p : point) : nsq (wact d4_gen w p) = nsq p := by
  rw [word_closure d4_gen (triv ℤ) nsq nsq_d4_generator w p, wact_triv]

/-- BladeWordClosure.v `diffsq`: `x^2 - y^2`. -/
def diffsq (p : point) : ℤ := p.1 * p.1 - p.2 * p.2

/-- BladeWordClosure.v `diffsq_not_c4_invariant` (corpus ml-equiv/060): `x^2 - y^2` is not
invariant, and it fails at the generator `r`. -/
theorem diffsq_not_c4_invariant : diffsq (c4_gen 0 (1, 0)) ≠ diffsq (1, 0) := by decide

/-- BladeWordClosure.v `diffsq_flips_under_r`: the failure is a sign flip. -/
theorem diffsq_flips_under_r (p : point) : diffsq (c4_gen 0 p) = -diffsq p := by
  obtain ⟨a, b⟩ := p
  simp only [diffsq, c4_gen, rot]
  ring

end Blade.WordClosure
