module

public import Mathlib.Tactic.Ring
public import BladeProofs.Basic

/-!
# BladeIndexedAction.v

Structural maps act by pulling an output coordinate back to an input coordinate and transporting
the payload at that coordinate. A reindexing need not be injective or surjective.

Encoding: the section parameters `I`, `V` are explicit type arguments of `transform` and
`generator`; `xorb` is `^^`; `Z` is `ℤ`; `seq 0 n` is `List.range n`; section hypotheses are
explicit arguments of the theorems whose Rocq proofs use them.
-/

@[expose] public section

namespace Blade.IndexedAction

section Maps

variable {I V : Type}

structure transform (I V : Type) where
  MapAt ::
  source : I → I
  transport : I → V → V

export transform (MapAt)

def read (g : transform I V) (q : I → V) (i : I) : V := g.transport i (q (g.source i))

def unit_map : transform I V := MapAt (fun i => i) (fun _ x => x)

/-- Outer action `g` runs after `f`. The inner action is evaluated at the pulled-back index,
which is essential for position-dependent maps. -/
def after (g f : transform I V) : transform I V :=
  MapAt (fun i => f.source (g.source i)) (fun i x => g.transport i (f.transport (g.source i) x))

/-- BladeIndexedAction.v `compose_read`. -/
theorem compose_read (f g : transform I V) (q : I → V) (i : I) :
    read (after g f) q i = read g (read f q) i := rfl

def compile : List (transform I V) → transform I V
  | [] => unit_map
  | f :: fs => after (compile fs) f

/-- BladeIndexedAction.v `compile_word`. -/
theorem compile_word (ops : List (transform I V)) (q : I → V) (i : I) :
    read (compile ops) q i = ops.foldl (fun a f => read f a) q i := by
  induction ops generalizing q with
  | nil => rfl
  | cons f fs ih =>
    show read (compile fs) (read f q) i = _
    simp only [List.foldl_cons]
    exact ih (read f q)

def cancels (f g : transform I V) : Prop := ∀ q i, read f (read g q) i = q i

structure generator (I V : Type) where
  Gen ::
  positive : transform I V
  negative : transform I V
  undo : cancels negative positive
  redo : cancels positive negative

export generator (Gen)

def reflect (g : generator I V) : generator I V := Gen g.negative g.positive g.redo g.undo

/-- BladeIndexedAction.v `read_congr`. -/
theorem read_congr (f : transform I V) (u v : I → V) (E : ∀ i, u i = v i) (i : I) :
    read f u i = read f v i := by
  unfold read; rw [E]

def compose (g h : generator I V) : generator I V :=
  Gen (after g.positive h.positive) (after h.negative g.negative)
    (by
      intro q i
      show read h.negative (read g.negative (read g.positive (read h.positive q))) i = q i
      rw [read_congr h.negative _ (read h.positive q) (fun j => g.undo (read h.positive q) j)]
      exact h.undo q i)
    (by
      intro q i
      show read g.positive (read h.positive (read h.negative (read g.negative q))) i = q i
      rw [read_congr g.positive _ (read g.negative q) (fun j => h.redo (read g.negative q) j)]
      exact g.redo q i)

def word : List (generator I V) → generator I V
  | [] => Gen unit_map unit_map (fun _ _ => rfl) (fun _ _ => rfl)
  | g :: gs => compose (word gs) g

/-- BladeIndexedAction.v `word_semantics`. -/
theorem word_semantics (xs : List (generator I V)) (q : I → V) (i : I) :
    read (word xs).positive q i = read (compile (xs.map generator.positive)) q i := by
  induction xs generalizing q with
  | nil => rfl
  | cons g gs ih =>
    show read (word gs).positive (read g.positive q) i =
      read (compile (gs.map generator.positive)) (read g.positive q) i
    exact ih (read g.positive q)

def relative (l r : List (generator I V)) : generator I V :=
  compose (word r) (reflect (word l))

/-- BladeIndexedAction.v `relative_word`. -/
theorem relative_word (l r : List (generator I V)) (q : I → V) (i : I) :
    read (relative l r).positive (read (word l).positive q) i = read (word r).positive q i := by
  show read (word r).positive (read (word l).negative (read (word l).positive q)) i = _
  exact read_congr _ _ _ (fun j => (word l).undo q j) i

/-- There are also relative maps without a global inverse. For example two slices can be related
by an inclusion of their domains. -/
def factors (l r t : transform I V) : Prop :=
  ∀ i, l.source (t.source i) = r.source i ∧
    ∀ v, t.transport i (l.transport (t.source i) v) = r.transport i v

/-- BladeIndexedAction.v `factor_sound`. -/
theorem factor_sound (l r t : transform I V) (H : factors l r t) (q : I → V) (i : I) :
    read t (read l q) i = read r q i := by
  obtain ⟨E, A⟩ := H i
  unfold read
  rw [E, A]

end Maps

/-! For a permuted right operand, compare in the common frame `(i, p j)`. Returning to logical
coordinates conjugates the ordinary pair swap. -/
section Twisted

variable {I A B : Type} (p inv : I → I)

def exchange (ij : I × I) : I × I := (p ij.2, inv ij.1)

/-- BladeIndexedAction.v `exchange_twice`. -/
theorem exchange_twice (left_inverse : ∀ i, inv (p i) = i) (right_inverse : ∀ i, p (inv i) = i)
    (ij : I × I) : exchange p inv (exchange p inv ij) = ij := by
  obtain ⟨i, j⟩ := ij
  simp [exchange, left_inverse, right_inverse]

/-- BladeIndexedAction.v `exchange_fixed`. -/
theorem exchange_fixed (left_inverse : ∀ i, inv (p i) = i) (i j : I) :
    exchange p inv (i, j) = (i, j) ↔ i = p j := by
  simp only [exchange, Prod.mk.injEq]
  constructor
  · rintro ⟨h, _⟩; exact h.symm
  · intro h; subst h; exact ⟨rfl, left_inverse j⟩

variable (rho : I → A → A) (k : A → A → B) (mirror : I → I → B → B)

def pair (q : I → A) (i j : I) : B := k (q i) (rho (p j) (q (p j)))

/-- BladeIndexedAction.v `twisted_read`. -/
theorem twisted_read (right_inverse : ∀ i, p (inv i) = i)
    (exchange_law : ∀ i j x y, k y (rho i x) = mirror i j (k x (rho j y)))
    (q : I → A) (i j : I) :
    pair p rho k q (p j) (inv i) = mirror i (p j) (pair p rho k q i j) := by
  unfold pair
  rw [right_inverse]
  exact exchange_law _ _ _ _

end Twisted

/-- A phase per row can be deduced from a sign-valued index expression. Over ℤ these signs also
illustrate pointwise character propagation. -/
def signed (b : Bool) (v : ℤ) : ℤ := if b then -v else v

/-- BladeIndexedAction.v `sign_product`. -/
theorem sign_product (b c : Bool) (x y : ℤ) :
    signed b x * signed c y = signed (b ^^ c) (x * y) := by
  cases b <;> cases c <;> simp [signed]

/-- BladeIndexedAction.v `sign_sum`. -/
theorem sign_sum (b : Bool) (x y : ℤ) : signed b x + signed b y = signed b (x + y) := by
  cases b
  · simp [signed]
  · simp [signed]; ring

/-- BladeIndexedAction.v `signed_outer`. -/
theorem signed_outer (phase : ℕ → Bool) (i j : ℕ) (x y : ℤ) :
    y * signed (phase i) x = signed (phase i ^^ phase j) (x * signed (phase j) y) := by
  generalize phase i = a
  generalize phase j = b
  cases a <;> cases b <;> simp [signed] <;> ring

/-- An additive offset is an infinite-order generator in general. Its output action is an
index-dependent translation, not an involution at a fixed ordered pair. -/
def shift (offset : ℕ → ℤ) (i : ℕ) (x : ℤ) : ℤ := x + offset i
def adjust (offset : ℕ → ℤ) (i j : ℕ) (z : ℤ) : ℤ := z + offset i - offset j

/-- BladeIndexedAction.v `shifted_outer`. -/
theorem shifted_outer (offset : ℕ → ℤ) (i j : ℕ) (x y : ℤ) :
    y + shift offset i x = adjust offset i j (x + shift offset j y) := by
  unfold shift adjust; ring

/-- BladeIndexedAction.v `shift_roundtrip`. -/
theorem shift_roundtrip (offset : ℕ → ℤ) (i j : ℕ) (z : ℤ) :
    adjust offset j i (adjust offset i j z) = z := by
  unfold adjust; ring

/-- The difference can be a function of the index even when neither operand is invertible. -/
def translated (offset : ℕ → ℤ) : transform ℕ ℤ := MapAt (fun i => i) (shift offset)

/-- BladeIndexedAction.v `shared_lossy_prefix`. -/
theorem shared_lossy_prefix (base : transform ℕ ℤ) (u v : ℕ → ℤ) (q : ℕ → ℤ) (i : ℕ) :
    read (after (translated v) base) q i =
      read (after (translated u) base) q i + (v i - u i) := by
  simp only [after, translated, read, shift]; ring

/-! An executable sublanguage of the abstract maps above. A single pass synthesizes an affine
payload action with slope +1 or -1. Offset and sign are functions of the index. No operator
samples or compares the data. Reindexings here have certified inverses. -/

structure permutation where
  Perm ::
  pull : ℕ → ℕ
  push : ℕ → ℕ
  pull_push : ∀ i, pull (push i) = i
  push_pull : ∀ i, push (pull i) = i

export permutation (Perm)

def stationary : permutation := Perm (fun i => i) (fun i => i) (fun _ => rfl) (fun _ => rfl)
def inverse (p : permutation) : permutation := Perm p.push p.pull p.push_pull p.pull_push
def chain (p q : permutation) : permutation :=
  Perm (fun i => q.pull (p.pull i)) (fun i => p.push (q.push i))
    (by intro i; simp [p.pull_push, q.pull_push])
    (by intro i; simp [p.push_pull, q.push_pull])

structure frame where
  Frame ::
  axes : permutation
  phase : ℕ → Bool
  bias : ℕ → ℤ

export frame (Frame)

def apply_at (f : frame) (i : ℕ) (v : ℤ) : ℤ := signed (f.phase i) v + f.bias i
def apply_frame (f : frame) (q : ℕ → ℤ) (i : ℕ) : ℤ := apply_at f i (q (f.axes.pull i))
def identity : frame := Frame stationary (fun _ => false) (fun _ => 0)
def combine (g f : frame) : frame :=
  Frame (chain g.axes f.axes) (fun i => g.phase i ^^ f.phase (g.axes.pull i))
    (fun i => apply_at g i (f.bias (g.axes.pull i)))
def invert (f : frame) : frame :=
  Frame (inverse f.axes) (fun i => f.phase (f.axes.push i))
    (fun i => signed (f.phase (f.axes.push i)) (-f.bias (f.axes.push i)))

/-- BladeIndexedAction.v `combine_sound`. -/
theorem combine_sound (g f : frame) (q : ℕ → ℤ) (i : ℕ) :
    apply_frame (combine g f) q i = apply_frame g (apply_frame f q) i := by
  simp only [apply_frame, combine, apply_at, chain]
  generalize g.phase i = a
  generalize f.phase (g.axes.pull i) = b
  cases a <;> cases b <;> simp [signed] <;> ring

/-- BladeIndexedAction.v `invert_sound`. -/
theorem invert_sound (f : frame) (q : ℕ → ℤ) (i : ℕ) :
    apply_frame (invert f) (apply_frame f q) i = q i := by
  simp only [apply_frame, invert, apply_at, inverse, f.axes.pull_push]
  generalize f.phase (f.axes.push i) = a
  cases a <;> simp [signed]

inductive operation where
  | Reindex (p : permutation)
  | Sign (s : ℕ → Bool)
  | Offset (b : ℕ → ℤ)

export operation (Reindex Sign Offset)

def lower (op : operation) : frame :=
  match op with
  | Reindex p => Frame p (fun _ => false) (fun _ => 0)
  | Sign s => Frame stationary s (fun _ => 0)
  | Offset b => Frame stationary (fun _ => false) b

def normalize : List operation → frame
  | [] => identity
  | o :: os => combine (normalize os) (lower o)

def execute (ops : List operation) (q : ℕ → ℤ) : ℕ → ℤ :=
  ops.foldl (fun a op => apply_frame (lower op) a) q

/-- BladeIndexedAction.v `normalize_sound`. -/
theorem normalize_sound (ops : List operation) (q : ℕ → ℤ) (i : ℕ) :
    apply_frame (normalize ops) q i = execute ops q i := by
  induction ops generalizing q with
  | nil => simp [apply_frame, normalize, identity, apply_at, signed, stationary, execute]
  | cons o os ih =>
    simp only [normalize]
    rw [combine_sound]
    exact ih (apply_frame (lower o) q)

def delta (l r : List operation) : frame := combine (normalize r) (invert (normalize l))

/-- BladeIndexedAction.v `delta_sound`. -/
theorem delta_sound (l r : List operation) (q : ℕ → ℤ) (i : ℕ) :
    apply_frame (delta l r) (execute l q) i = execute r q i := by
  have he : execute l q = apply_frame (normalize l) q :=
    funext fun j => (normalize_sound l q j).symm
  have hi : apply_frame (invert (normalize l)) (apply_frame (normalize l) q) = q :=
    funext (invert_sound (normalize l) q)
  rw [he]
  unfold delta
  rw [combine_sound, hi, normalize_sound]

/-- A detector for relative translations. The axis part is carried to the exchange map. The sign
test may be discharged by symbolic simplification or over the finite index domain. -/
def translated_on (n : ℕ) (f : frame) : Bool := (List.range n).all (fun i => !(f.phase i))

private theorem translation_mirror_aux (n : ℕ) (l r : List operation) (q : ℕ → ℤ) (i j : ℕ)
    (H : translated_on n (delta l r) = true) (J : j < n)
    (I : (delta l r).axes.push i < n) :
    execute l q ((delta l r).axes.pull j) + execute r q ((delta l r).axes.push i) =
      execute l q i + execute r q j + (delta l r).bias ((delta l r).axes.push i) -
        (delta l r).bias j := by
  unfold translated_on at H
  rw [List.all_eq_true] at H
  have S : ∀ x, x < n → (delta l r).phase x = false := by
    intro x L
    simpa using H x (List.mem_range.mpr L)
  rw [← delta_sound l r q ((delta l r).axes.push i), ← delta_sound l r q j]
  simp only [apply_frame, apply_at, S _ J, S _ I, signed, (delta l r).axes.pull_push]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

/-- BladeIndexedAction.v `translation_mirror`. -/
theorem translation_mirror (n : ℕ) (l r : List operation) (q : ℕ → ℤ) (i j : ℕ) :
    let f := delta l r
    let p := f.axes
    translated_on n f = true → j < n → p.push i < n →
      execute l q (p.pull j) + execute r q (p.push i) =
        execute l q i + execute r q j + f.bias (p.push i) - f.bias j :=
  translation_mirror_aux n l r q i j

/-- A nontrivial coordinate map on ℕ, closed on the first two indices. Its effect on a signed
translation depends on order. -/
def swap01 (i : ℕ) : ℕ :=
  match i with
  | 0 => 1
  | 1 => 0
  | _ => i

/-- BladeIndexedAction.v `swap01_twice`. -/
theorem swap01_twice (i : ℕ) : swap01 (swap01 i) = i :=
  match i with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

def exchange01 : permutation := Perm swap01 swap01 swap01_twice swap01_twice

/-- BladeIndexedAction.v `operation_order`. -/
theorem operation_order :
    let o := Offset (fun n => (n : ℤ))
    let p := Reindex exchange01
    (normalize [o, p]).bias 0 = 1 ∧ (normalize [p, o]).bias 0 = 0 := by
  decide

end Blade.IndexedAction
