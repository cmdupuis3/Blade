module

public import Mathlib
public import BladeProofs.StructuralCalls
public import BladeProofs.SharedTransform
public import BladeProofs.StructuralAB

/-!
# BladeViewAlias.v

A spine of module bindings in source order. Each link either names a structural word or simply
copies the preceding binding (the empty word). The Boolean is the checker's evidence at this
site: same module, binder still visible, plain unannotated let, stable root and unwritten copy.
The array sort, rank and value version are fixed as in `StructuralAB`. Failure here withholds
structural evidence. It does not reject a program.

Encoding: `forallb certified` is `List.all link.certified`; `flat_map word` is
`List.flatMap link.word`; section hypotheses are explicit arguments.
-/

@[expose] public section

namespace Blade.ViewAlias

open Blade.StructuralCalls (op identity root strip)
open Blade.SharedTransform (summarize advance)
open Blade.StructuralAB

structure link where
  Link ::
  name : ℕ
  certified : Bool
  word : List op
deriving DecidableEq, Repr

export link (Link)

def extend (x : input) (w : List op) : input := Input x.spelling_id x.version (x.ops ++ w)
def bind_view (x : input) (b : link) : input :=
  Input (identity.Alias x.spelling_id b.name) x.version (x.ops ++ b.word)
def resolve (x : input) (bs : List link) : Option input :=
  match bs with
  | [] => some x
  | b :: tail => if b.certified then resolve (bind_view x b) tail else none
def flattened (x : input) (bs : List link) : input := extend x (bs.flatMap link.word)

/-- BladeViewAlias.v `resolve_guard`. -/
theorem resolve_guard (bs : List link) (x : input) :
    (∃ y, resolve x bs = some y) ↔ bs.all link.certified = true := by
  induction bs generalizing x with
  | nil => simp [resolve]
  | cons b bs ih =>
    simp only [resolve, List.all_cons]
    cases h : b.certified
    · simp
    · simpa using ih (bind_view x b)

/-- BladeViewAlias.v `extend_key`. Summaries form a right congruence. A later transpose or
payload action cannot distinguish two equal views, even with noncommuting swaps. -/
theorem extend_key (rank : ℕ) (x y : input) (w : List op) (H : key rank x = key rank y) :
    key rank (extend x w) = key rank (extend y w) := by
  rw [key_eq, key_eq] at H ⊢
  simp only [oriented.Oriented.injEq] at H
  obtain ⟨h1, h2, h3, h4⟩ := H
  have hs : summarize rank x.ops = summarize rank y.ops := Prod.ext h3 h4
  have hx : summarize rank (extend x w).ops = w.foldl advance (summarize rank x.ops) := by
    simp [extend, summarize, List.foldl_append]
  have hy : summarize rank (extend y w).ops = w.foldl advance (summarize rank y.ops) := by
    simp [extend, summarize, List.foldl_append]
  rw [hx, hy, hs]
  simp [extend, h1, h2]

/-- BladeViewAlias.v `resolve_flat`. -/
theorem resolve_flat (bs : List link) (x y : input) (H : resolve x bs = some y) :
    strip y.spelling_id = strip x.spelling_id ∧ y.version = x.version ∧
      y.ops = x.ops ++ bs.flatMap link.word := by
  induction bs generalizing x with
  | nil =>
    simp only [resolve, Option.some.injEq] at H
    subst H
    simp
  | cons b bs ih =>
    simp only [resolve] at H
    split at H
    next hc =>
      obtain ⟨h1, h2, h3⟩ := ih (bind_view x b) H
      refine ⟨by rw [h1]; rfl, by rw [h2]; rfl, ?_⟩
      rw [h3]
      simp [bind_view, List.append_assoc]
    next => simp at H

/-- BladeViewAlias.v `resolve_key`. -/
theorem resolve_key (rank : ℕ) (bs : List link) (x y : input) (suffix : List op)
    (H : resolve x bs = some y) :
    key rank (extend y suffix) = key rank (extend (flattened x bs) suffix) := by
  apply extend_key
  obtain ⟨R, V, W⟩ := resolve_flat bs x y H
  rw [key_eq, key_eq]
  simp only [flattened, extend, R, V, W]

/-- BladeViewAlias.v `alias_partition`. Inserting any certified alias at any point leaves the
entire call's sharing partition unchanged, including positions with no known identity. -/
theorem alias_partition (rank : ℕ) (before after : List (Option input)) (x : input) (n : ℕ)
    (bs : List link) (y z : input) (suffix : List op) (L : resolve x bs = some y)
    (R : resolve x (Link n true [] :: bs) = some z) :
    labels rank (before ++ some (extend z suffix) :: after) =
      labels rank (before ++ some (extend y suffix) :: after) := by
  have hz := resolve_key rank _ _ _ suffix R
  have hy := resolve_key rank _ _ _ suffix L
  have hf : flattened x (Link n true [] :: bs) = flattened x bs := rfl
  rw [hf] at hz
  unfold labels
  simp only [List.map_append, List.map_cons, known, Option.map_some]
  rw [hz, hy]

section Evaluation

variable {V B : Type} (neg conj : V → V) (rank : ℕ) (cells : root → ℕ → List ℕ → Option V)
  (coord : ℕ → ℕ → ℕ) (kernel : Option V → Option V → B)

/-- BladeViewAlias.v `alias_canonical`. -/
theorem alias_canonical (neg2 : ∀ x, neg (neg x) = x) (conj2 : ∀ x, conj (conj x) = x)
    (commute : ∀ x, neg (conj x) = conj (neg x)) (bs : List link) (x y : input)
    (suffix : List op) (other : input) (eligible : Bool) (i j : ℕ)
    (H : resolve x bs = some y) :
    let a := extend y suffix
    let b := extend (flattened x bs) suffix
    layoutA rank eligible a other = layoutA rank eligible b other ∧
      canonicalA neg conj rank cells coord kernel eligible a other i j =
        canonicalA neg conj rank cells coord kernel eligible b other i j :=
  substituteA neg conj rank cells coord kernel neg2 conj2 commute _ _ _ _ eligible i j
    (resolve_key rank _ _ _ suffix H) rfl

end Evaluation

end Blade.ViewAlias
