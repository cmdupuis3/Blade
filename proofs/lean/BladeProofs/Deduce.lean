module

public import Mathlib
public import BladeProofs.Lowering

@[expose] public section

/-!
# BladeDeduce.v: the soundness kernel of the signature deduction (`src/Deduce.fs`)

Every rule of the compiler's parity deduction that answers (invariant or anti-invariant, not
"unknown") appeals to one of the semantic laws proved here.

Encoding: Rocq's `Permutation` is `List.Perm`; `fold_right op z l` is `l.foldr op z`. Section
variables are arguments (types implicit). `fold_right_permutation` is Mathlib's
`List.Perm.foldr_eq`, whose hypothesis `LeftCommutative op` is exactly `exchange_law`.
-/

namespace Blade.Deduce

open Blade.Lowering

/-- BladeDeduce.v `mirror_comm_invariant`: a commutative `op` at a mirror node is invariant
under the swap. -/
theorem mirror_comm_invariant {T W : Type} (op : W → W → W) (g : T → W)
    (Hc : ∀ x y, op x y = op y x) :
    invariant_under (fun v : ℕ → T => op (g (v 0)) (g (v 1))) swap :=
  fun v => Hc (g (v 1)) (g (v 0))

/-- BladeDeduce.v `mirror_antisym_antiinvariant`: an antisymmetric `op` at a mirror node
negates under the swap. -/
theorem mirror_antisym_antiinvariant {T W : Type} (op : W → W → W) (neg : W → W) (g : T → W)
    (Ha : ∀ x y, op x y = neg (op y x)) :
    antiinvariant_under (fun v : ℕ → T => op (g (v 0)) (g (v 1))) neg swap :=
  fun v => Ha (g (v 1)) (g (v 0))

/-- BladeDeduce.v `signprod_neg_neg`: the product of two anti-invariant factors is
invariant. -/
theorem signprod_neg_neg {T W : Type} (mul : W → W → W) (neg : W → W)
    (Hml : ∀ x y, mul (neg x) y = neg (mul x y)) (Hmr : ∀ x y, mul x (neg y) = neg (mul x y))
    (Hnn : ∀ w, neg (neg w) = w) (f h : (ℕ → T) → W)
    (hf : antiinvariant_under f neg swap) (hh : antiinvariant_under h neg swap) :
    invariant_under (fun v => mul (f v) (h v)) swap := by
  intro v
  show mul (f fun p => v (swap p)) (h fun p => v (swap p)) = mul (f v) (h v)
  rw [hf v, hh v, Hml, Hmr, Hnn]

/-- BladeDeduce.v `signprod_mixed`: one flipping factor flips the product. -/
theorem signprod_mixed {T W : Type} (mul : W → W → W) (neg : W → W)
    (Hmr : ∀ x y, mul x (neg y) = neg (mul x y)) (f h : (ℕ → T) → W)
    (hf : invariant_under f swap) (hh : antiinvariant_under h neg swap) :
    antiinvariant_under (fun v => mul (f v) (h v)) neg swap := by
  intro v
  show mul (f fun p => v (swap p)) (h fun p => v (swap p)) = neg (mul (f v) (h v))
  rw [hf v, hh v, Hmr]

/-- BladeDeduce.v `signsum_joint`: a jointly sign-linear `add` of two anti-invariant terms is
anti-invariant. -/
theorem signsum_joint {T W : Type} (add : W → W → W) (neg : W → W)
    (Hj : ∀ x y, add (neg x) (neg y) = neg (add x y)) (f h : (ℕ → T) → W)
    (hf : antiinvariant_under f neg swap) (hh : antiinvariant_under h neg swap) :
    antiinvariant_under (fun v => add (f v) (h v)) neg swap := by
  intro v
  show add (f fun p => v (swap p)) (h fun p => v (swap p)) = neg (add (f v) (h v))
  rw [hf v, hh v, Hj]

/-- BladeDeduce.v `chain_flip_once`: an odd callee position fed by a flipping argument flips
the call. -/
theorem chain_flip_once {T S W : Type} (negS : S → S) (neg : W → W) (h : S → W)
    (Hodd : ∀ s, h (negS s) = neg (h s)) (k : (ℕ → T) → S)
    (hk : ∀ v : ℕ → T, k (fun p => v (swap p)) = negS (k v)) :
    antiinvariant_under (fun v => h (k v)) neg swap := by
  intro v
  show h (k fun p => v (swap p)) = neg (h (k v))
  rw [hk v, Hodd]

/-- BladeDeduce.v `chain_flip_twice`: two flips through two odd positions cancel. -/
theorem chain_flip_twice {T S W : Type} (negS : S → S) (neg : W → W) (h : S → S → W)
    (Hodd1 : ∀ a b, h (negS a) b = neg (h a b)) (Hodd2 : ∀ a b, h a (negS b) = neg (h a b))
    (Hnn : ∀ w, neg (neg w) = w) (k1 k2 : (ℕ → T) → S)
    (hk1 : ∀ v : ℕ → T, k1 (fun p => v (swap p)) = negS (k1 v))
    (hk2 : ∀ v : ℕ → T, k2 (fun p => v (swap p)) = negS (k2 v)) :
    invariant_under (fun v => h (k1 v) (k2 v)) swap := by
  intro v
  show h (k1 fun p => v (swap p)) (k2 fun p => v (swap p)) = h (k1 v) (k2 v)
  rw [hk1 v, hk2 v, Hodd1, Hodd2, Hnn]

/-- BladeDeduce.v `adj_perm_ctx`. -/
theorem adj_perm_ctx {T W : Type} (f : List T → W)
    (Hadj : ∀ (pre : List T) (a b : T) (post : List T),
      f (pre ++ a :: b :: post) = f (pre ++ b :: a :: post))
    (l l' : List T) (hp : l.Perm l') : ∀ pre, f (pre ++ l) = f (pre ++ l') := by
  induction hp with
  | nil => intro pre; rfl
  | cons x _ ih =>
    intro pre
    have := ih (pre ++ [x])
    simpa using this
  | swap x y l => intro pre; exact Hadj pre y x l
  | trans _ _ ih1 ih2 => intro pre; rw [ih1, ih2]

/-- BladeDeduce.v `adjacent_transpositions_generate`: a list function invariant under swapping
any adjacent pair, in any context, is invariant under every permutation. -/
theorem adjacent_transpositions_generate {T W : Type} (f : List T → W)
    (Hadj : ∀ (pre : List T) (a b : T) (post : List T),
      f (pre ++ a :: b :: post) = f (pre ++ b :: a :: post))
    (l l' : List T) (hp : l.Perm l') : f l = f l' :=
  adj_perm_ctx f Hadj l l' hp []

/-- BladeDeduce.v `exchange_law`: commutativity and associativity give
`x op (y op r) = y op (x op r)`. -/
theorem exchange_law {W : Type} (op : W → W → W) (Hc : ∀ x y, op x y = op y x)
    (Ha : ∀ x y z, op (op x y) z = op x (op y z)) (x y r : W) :
    op x (op y r) = op y (op x r) := by
  rw [← Ha, Hc x y, Ha]

/-- BladeDeduce.v `fold_base_swap`: swapping the base of the fold with a new head element. -/
theorem fold_base_swap {W : Type} (op : W → W → W) (Hc : ∀ x y, op x y = op y x)
    (Ha : ∀ x y z, op (op x y) z = op x (op y z)) (a b : W) (l : List W) :
    op a (l.foldr op b) = op b (l.foldr op a) := by
  induction l generalizing a b with
  | nil => exact Hc a b
  | cons w l ih =>
    simp only [List.foldr_cons]
    rw [exchange_law op Hc Ha, ih, exchange_law op Hc Ha]

/-- BladeDeduce.v `packfold`: the shape of the pack fold, `g x1 op (g x2 op ... g xn)`. -/
def packfold {T W : Type} (g : T → W) (op : W → W → W) : T → List T → W
  | x, [] => g x
  | x, y :: ys => op (g x) (packfold g op y ys)

/-- BladeDeduce.v `packfold_fold_right`. -/
theorem packfold_fold_right {T W : Type} (g : T → W) (op : W → W → W)
    (Hc : ∀ x y, op x y = op y x) (Ha : ∀ x y z, op (op x y) z = op x (op y z)) :
    ∀ (xs : List T) (x : T), packfold g op x xs = (xs.map g).foldr op (g x) := by
  intro xs
  induction xs with
  | nil => intro x; rfl
  | cons y ys ih =>
    intro x
    simp only [packfold, List.map_cons, List.foldr_cons]
    rw [ih, fold_base_swap op Hc Ha]

/-- BladeDeduce.v `packfold_head_swap`. -/
theorem packfold_head_swap {T W : Type} (g : T → W) (op : W → W → W)
    (Hc : ∀ x y, op x y = op y x) (Ha : ∀ x y z, op (op x y) z = op x (op y z))
    (x y : T) (l : List T) : packfold g op x (y :: l) = packfold g op y (x :: l) := by
  simp only [packfold]
  rw [packfold_fold_right g op Hc Ha, packfold_fold_right g op Hc Ha,
    fold_base_swap op Hc Ha]

/-- BladeDeduce.v `packfold_interior_swap`. -/
theorem packfold_interior_swap {T W : Type} (g : T → W) (op : W → W → W)
    (Hc : ∀ x y, op x y = op y x) (Ha : ∀ x y z, op (op x y) z = op x (op y z))
    (x : T) (l1 : List T) (a b : T) (l2 : List T) :
    packfold g op x (l1 ++ a :: b :: l2) = packfold g op x (l1 ++ b :: a :: l2) := by
  have : LeftCommutative op := ⟨exchange_law op Hc Ha⟩
  rw [packfold_fold_right g op Hc Ha, packfold_fold_right g op Hc Ha]
  exact List.Perm.foldr_eq (((List.Perm.swap b a l2).append_left l1).map g) _

/-- BladeDeduce.v `packF`: `packfold` on whole argument lists; `w0` pads the empty case and is
never reached from a nonempty pack. -/
def packF {T W : Type} (g : T → W) (op : W → W → W) (w0 : W) : List T → W
  | [] => w0
  | x :: xs => packfold g op x xs

/-- BladeDeduce.v `packF_adj`. -/
theorem packF_adj {T W : Type} (g : T → W) (op : W → W → W) (Hc : ∀ x y, op x y = op y x)
    (Ha : ∀ x y z, op (op x y) z = op x (op y z)) (w0 : W) (pre : List T) (a b : T)
    (post : List T) :
    packF g op w0 (pre ++ a :: b :: post) = packF g op w0 (pre ++ b :: a :: post) := by
  cases pre with
  | nil => exact packfold_head_swap g op Hc Ha a b post
  | cons p pre' => exact packfold_interior_swap g op Hc Ha p pre' a b post

/-- BladeDeduce.v `packfold_permutation`: the fold of `g` over the pack under a commutative,
associative `op` is invariant under every permutation of the pack, at every arity. As in the
Rocq file it is obtained from `adjacent_transpositions_generate`. -/
theorem packfold_permutation {T W : Type} (g : T → W) (op : W → W → W)
    (Hc : ∀ x y, op x y = op y x) (Ha : ∀ x y z, op (op x y) z = op x (op y z))
    (x : T) (xs : List T) (y : T) (ys : List T) (hp : (x :: xs).Perm (y :: ys)) :
    packfold g op x xs = packfold g op y ys :=
  adjacent_transpositions_generate (packF g op (g x)) (packF_adj g op Hc Ha (g x))
    (x :: xs) (y :: ys) hp

/-- BladeDeduce.v `signed_exchange_collapse`: a signed exchange law forces every
`x op (x op r)` to be its own negation. -/
theorem signed_exchange_collapse {W : Type} (op : W → W → W) (neg : W → W)
    (HsEL : ∀ x y r, op x (op y r) = neg (op y (op x r))) (x r : W) :
    op x (op x r) = neg (op x (op x r)) :=
  HsEL x x r

/-- BladeDeduce.v `signed_exchange_impossible`: on a carrier where no value is self-negating
there is no signed exchange law. -/
theorem signed_exchange_impossible {W : Type} (op : W → W → W) (neg : W → W) (x r : W)
    (Hfix : ∀ w, neg w = w → False)
    (HsEL : ∀ a b c, op a (op b c) = neg (op b (op a c))) : False :=
  Hfix (op x (op x r)) (HsEL x x r).symm

/-- BladeDeduce.v `no_signed_exchange_Zsub`: integer subtraction admits no signed exchange
law. -/
theorem no_signed_exchange_Zsub : ¬ ∀ x y r : ℤ, x - (y - r) = -(y - (x - r)) := by
  intro h
  have := h 0 0 1
  omega

end Blade.Deduce
