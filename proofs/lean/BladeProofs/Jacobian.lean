module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import BladeProofs.Core

@[expose] public section

/-!
# BladeJacobian.v: the Jacobian symmetry transfer and the symmetric accumulation rule

Symbolic differentiation on a small expression language (the shape of `Grad.fs`), with no real
analysis anywhere.

Encoding: the Boolean tests `x =? a`, `a <=? b` are decidable propositions; section variables
(`dname`, `P`, `Pi`, `n`, `cot`) are explicit arguments in the Rocq order; the constructors of
`aceq` take their expressions implicitly. `sumf` keeps its Rocq recursion and is tied to
Mathlib's `Finset.sum` by `sumf_eq_sum`; its four lemmas are then Mathlib's.
-/

namespace Blade.Jacobian

open Blade.Core

/-- BladeJacobian.v `expr`: variables, constants, `+`, `*`, and an opaque unary intrinsic. -/
inductive expr : Type
  | EVar : ℕ → expr
  | EConst : ℕ → expr
  | EAdd : expr → expr → expr
  | EMul : expr → expr → expr
  | EPrim : ℕ → expr → expr
deriving DecidableEq, Repr

open expr

/-- BladeJacobian.v `ren`: variable renaming. -/
def ren (s : ℕ → ℕ) : expr → expr
  | EVar j => EVar (s j)
  | EConst c => EConst c
  | EAdd l r => EAdd (ren s l) (ren s r)
  | EMul l r => EMul (ren s l) (ren s r)
  | EPrim m u => EPrim m (ren s u)

/-- BladeJacobian.v `ren_comp`. -/
theorem ren_comp (s2 s1 : ℕ → ℕ) (e : expr) : ren s2 (ren s1 e) = ren (fun x => s2 (s1 x)) e := by
  induction e with
  | EVar j => rfl
  | EConst c => rfl
  | EAdd l r ihl ihr => simp only [ren, ihl, ihr]
  | EMul l r ihl ihr => simp only [ren, ihl, ihr]
  | EPrim m u ih => simp only [ren, ih]

/-- BladeJacobian.v `swapIdx`: the transposition `a ↔ b` on names. -/
def swapIdx (a b x : ℕ) : ℕ := if x = a then b else if x = b then a else x

/-- BladeJacobian.v `swapIdx_l`. -/
theorem swapIdx_l (a b : ℕ) : swapIdx a b a = b := by
  simp [swapIdx]

/-- BladeJacobian.v `swapIdx_r`. -/
theorem swapIdx_r (a b : ℕ) : swapIdx a b b = a := by
  unfold swapIdx
  by_cases h : b = a
  · simp [h]
  · simp [h]

/-- BladeJacobian.v `swapIdx_other`. -/
theorem swapIdx_other (a b x : ℕ) (ha : x ≠ a) (hb : x ≠ b) : swapIdx a b x = x := by
  simp [swapIdx, ha, hb]

/-- BladeJacobian.v `swapIdx_invol`. -/
theorem swapIdx_invol (a b x : ℕ) : swapIdx a b (swapIdx a b x) = x := by
  by_cases ha : x = a
  · subst ha
    rw [swapIdx_l, swapIdx_r]
  · by_cases hb : x = b
    · subst hb
      rw [swapIdx_r, swapIdx_l]
    · rw [swapIdx_other a b x ha hb, swapIdx_other a b x ha hb]

/-- BladeJacobian.v `occurs`: occurrence of a variable name. -/
def occurs (x : ℕ) : expr → Bool
  | EVar y => decide (y = x)
  | EConst _ => false
  | EAdd l r => occurs x l || occurs x r
  | EMul l r => occurs x l || occurs x r
  | EPrim _ u => occurs x u

/-- BladeJacobian.v `ren_agree`: renamings that agree on the occurring variables act
identically. -/
theorem ren_agree : ∀ (e : expr) (s s' : ℕ → ℕ),
    (∀ y, occurs y e = true → s y = s' y) → ren s e = ren s' e := by
  intro e
  induction e with
  | EVar j =>
    intro s s' h
    simp only [ren]
    rw [h j (by simp [occurs])]
  | EConst c => intro s s' _; rfl
  | EAdd l r ihl ihr =>
    intro s s' h
    simp only [ren]
    rw [ihl s s' fun y hy => h y (by simp [occurs, hy]),
      ihr s s' fun y hy => h y (by simp [occurs, hy])]
  | EMul l r ihl ihr =>
    intro s s' h
    simp only [ren]
    rw [ihl s s' fun y hy => h y (by simp [occurs, hy]),
      ihr s s' fun y hy => h y (by simp [occurs, hy])]
  | EPrim m u ih =>
    intro s s' h
    simp only [ren]
    rw [ih s s' fun y hy => h y (by simpa [occurs] using hy)]

/-- BladeJacobian.v `aceq`: structural (ring-law) equivalence, the congruence closure of
commutativity and associativity of `+` and `*` and left distributivity. -/
inductive aceq : expr → expr → Prop
  | ac_refl {e : expr} : aceq e e
  | ac_sym {e1 e2 : expr} : aceq e1 e2 → aceq e2 e1
  | ac_trans {e1 e2 e3 : expr} : aceq e1 e2 → aceq e2 e3 → aceq e1 e3
  | ac_add {l l' r r' : expr} : aceq l l' → aceq r r' → aceq (EAdd l r) (EAdd l' r')
  | ac_mul {l l' r r' : expr} : aceq l l' → aceq r r' → aceq (EMul l r) (EMul l' r')
  | ac_prim {m : ℕ} {u u' : expr} : aceq u u' → aceq (EPrim m u) (EPrim m u')
  | ac_add_comm {l r : expr} : aceq (EAdd l r) (EAdd r l)
  | ac_add_assoc {x y z : expr} : aceq (EAdd x (EAdd y z)) (EAdd (EAdd x y) z)
  | ac_mul_comm {l r : expr} : aceq (EMul l r) (EMul r l)
  | ac_mul_assoc {x y z : expr} : aceq (EMul x (EMul y z)) (EMul (EMul x y) z)
  | ac_distrib {x y z : expr} : aceq (EMul x (EAdd y z)) (EAdd (EMul x y) (EMul x z))

open aceq

/-- BladeJacobian.v `aceq_distrib_r`: right distributivity, derived. -/
theorem aceq_distrib_r (x y z : expr) :
    aceq (EMul (EAdd x y) z) (EAdd (EMul x z) (EMul y z)) :=
  ac_trans ac_mul_comm (ac_trans ac_distrib (ac_add ac_mul_comm ac_mul_comm))

/-- BladeJacobian.v `aceq_add_exchange`: middle exchange in a 4-term sum. -/
theorem aceq_add_exchange (A B C D : expr) :
    aceq (EAdd (EAdd A B) (EAdd C D)) (EAdd (EAdd A C) (EAdd B D)) :=
  ac_trans (ac_sym ac_add_assoc)
    (ac_trans (ac_add ac_refl ac_add_assoc)
      (ac_trans (ac_add ac_refl (ac_add ac_add_comm ac_refl))
        (ac_trans (ac_add ac_refl (ac_sym ac_add_assoc)) ac_add_assoc)))

/-- BladeJacobian.v `aceq_ren`: renaming preserves structural equivalence. -/
theorem aceq_ren (s : ℕ → ℕ) (e1 e2 : expr) (h : aceq e1 e2) : aceq (ren s e1) (ren s e2) := by
  induction h with
  | ac_refl => exact ac_refl
  | ac_sym _ ih => exact ac_sym ih
  | ac_trans _ _ ih1 ih2 => exact ac_trans ih1 ih2
  | ac_add _ _ ih1 ih2 => exact ac_add ih1 ih2
  | ac_mul _ _ ih1 ih2 => exact ac_mul ih1 ih2
  | ac_prim _ ih => exact ac_prim ih
  | ac_add_comm => exact ac_add_comm
  | ac_add_assoc => exact ac_add_assoc
  | ac_mul_comm => exact ac_mul_comm
  | ac_mul_assoc => exact ac_mul_assoc
  | ac_distrib => exact ac_distrib

/-- BladeJacobian.v `symclass_compose`: structural symmetries compose. -/
theorem symclass_compose (s1 s2 : ℕ → ℕ) (e : expr) (h1 : aceq (ren s1 e) e)
    (h2 : aceq (ren s2 e) e) : aceq (ren (fun x => s1 (s2 x)) e) e := by
  rw [← ren_comp]
  exact ac_trans (aceq_ren s1 _ _ h2) h1

/-- BladeJacobian.v `d`: symbolic differentiation; `dname` is the formal derivative table. -/
def d (dname : ℕ → ℕ) (i : ℕ) : expr → expr
  | EVar j => if j = i then EConst 1 else EConst 0
  | EConst _ => EConst 0
  | EAdd l r => EAdd (d dname i l) (d dname i r)
  | EMul l r => EAdd (EMul (d dname i l) r) (EMul l (d dname i r))
  | EPrim m u => EMul (EPrim (dname m) u) (d dname i u)

/-- BladeJacobian.v `occurs_d`: differentiation introduces no new variables. -/
theorem occurs_d (dname : ℕ → ℕ) : ∀ (e : expr) (i x : ℕ),
    occurs x (d dname i e) = true → occurs x e = true := by
  intro e
  induction e with
  | EVar j =>
    intro i x h
    simp only [d] at h
    split at h <;> simp [occurs] at h
  | EConst c => intro i x h; exact h
  | EAdd l r ihl ihr =>
    intro i x h
    simp only [d, occurs, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact Or.inl (ihl i x h)
    · exact Or.inr (ihr i x h)
  | EMul l r ihl ihr =>
    intro i x h
    simp only [d, occurs, Bool.or_eq_true] at h ⊢
    rcases h with (h | h) | (h | h)
    · exact Or.inl (ihl i x h)
    · exact Or.inr h
    · exact Or.inl h
    · exact Or.inr (ihr i x h)
  | EPrim m u ih =>
    intro i x h
    simp only [d, occurs, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact h
    · exact ih i x h

/-- BladeJacobian.v `d_ren_equivariant` (T1): differentiation commutes with renaming. -/
theorem d_ren_equivariant (dname : ℕ → ℕ) (s s' : ℕ → ℕ) (hs's : ∀ x, s' (s x) = x)
    (hss' : ∀ x, s (s' x) = x) :
    ∀ (e : expr) (i : ℕ), d dname i (ren s e) = ren s (d dname (s' i) e) := by
  intro e
  induction e with
  | EVar j =>
    intro i
    simp only [ren, d]
    by_cases h1 : s j = i
    · have h2 : j = s' i := by rw [← h1, hs's]
      simp [h2, hss', ren]
    · have h2 : j ≠ s' i := fun h => h1 (by rw [h, hss'])
      simp [h1, h2, ren]
  | EConst c => intro i; rfl
  | EAdd l r ihl ihr => intro i; simp only [ren, d, ihl, ihr]
  | EMul l r ihl ihr => intro i; simp only [ren, d, ihl, ihr]
  | EPrim m u ih => intro i; simp only [ren, d, ih]

/-- BladeJacobian.v `d_swap_equivariant`. -/
theorem d_swap_equivariant (dname : ℕ → ℕ) (a b : ℕ) (e : expr) (i : ℕ) :
    d dname i (ren (swapIdx a b) e) = ren (swapIdx a b) (d dname (swapIdx a b i) e) :=
  d_ren_equivariant dname _ _ (swapIdx_invol a b) (swapIdx_invol a b) e i

/-- BladeJacobian.v `d_respects_aceq`: differentiation is a congruence for `aceq`. -/
theorem d_respects_aceq (dname : ℕ → ℕ) (e1 e2 : expr) (h : aceq e1 e2) :
    ∀ i, aceq (d dname i e1) (d dname i e2) := by
  induction h with
  | ac_refl => intro i; exact ac_refl
  | ac_sym _ ih => intro i; exact ac_sym (ih i)
  | ac_trans _ _ ih1 ih2 => intro i; exact ac_trans (ih1 i) (ih2 i)
  | ac_add _ _ ih1 ih2 => intro i; exact ac_add (ih1 i) (ih2 i)
  | ac_mul h1 h2 ih1 ih2 => intro i; exact ac_add (ac_mul (ih1 i) h2) (ac_mul h1 (ih2 i))
  | ac_prim h1 ih => intro i; exact ac_mul (ac_prim h1) (ih i)
  | ac_add_comm => intro i; exact ac_add_comm
  | ac_add_assoc => intro i; exact ac_add_assoc
  | ac_mul_comm =>
    intro i
    simp only [d]
    exact ac_trans ac_add_comm (ac_add ac_mul_comm ac_mul_comm)
  | ac_mul_assoc =>
    intro i
    simp only [d]
    exact ac_trans (ac_add ac_refl ac_distrib)
      (ac_trans ac_add_assoc
        (ac_trans (ac_add (ac_add ac_mul_assoc ac_mul_assoc) ac_mul_assoc)
          (ac_add (ac_sym (aceq_distrib_r _ _ _)) ac_refl)))
  | ac_distrib =>
    intro i
    simp only [d]
    exact ac_trans (ac_add ac_distrib ac_distrib) (aceq_add_exchange _ _ _ _)

/-- BladeJacobian.v `jacobian_symmetry_transfer`: if the kernel is structurally symmetric under
the swap `a ↔ b`, its two partials are each other's images under that swap. -/
theorem jacobian_symmetry_transfer (dname : ℕ → ℕ) (a b : ℕ) (e : expr)
    (hsym : aceq (ren (swapIdx a b) e) e) :
    aceq (ren (swapIdx a b) (d dname a e)) (d dname b e) := by
  have heq : ren (swapIdx a b) (d dname a e) = d dname b (ren (swapIdx a b) e) := by
    rw [d_swap_equivariant dname a b e b, swapIdx_r]
  rw [heq]
  exact d_respects_aceq dname _ _ hsym b

/-- BladeJacobian.v `jacobian_symmetry_transfer_rl`. -/
theorem jacobian_symmetry_transfer_rl (dname : ℕ → ℕ) (a b : ℕ) (e : expr)
    (hsym : aceq (ren (swapIdx a b) e) e) :
    aceq (ren (swapIdx a b) (d dname b e)) (d dname a e) := by
  have heq : ren (swapIdx a b) (d dname b e) = d dname a (ren (swapIdx a b) e) := by
    rw [d_swap_equivariant dname a b e a, swapIdx_l]
  rw [heq]
  exact d_respects_aceq dname _ _ hsym a

/-- BladeJacobian.v `tangent`: the forward-mode tangent of `e` with respect to the argument
pair `(a, b)` with tangent seeds `(da, db)`. -/
def tangent (dname : ℕ → ℕ) (a da b db : ℕ) (e : expr) : expr :=
  EAdd (EMul (d dname a e) (EVar da)) (EMul (d dname b e) (EVar db))

/-- BladeJacobian.v `jswap`: the joint pair swap `(a, da) ↔ (b, db)`. -/
def jswap (a da b db x : ℕ) : ℕ := swapIdx da db (swapIdx a b x)

/-- BladeJacobian.v `tangent_joint_swap` (T2): if the primal kernel is structurally symmetric
in `a ↔ b`, the tangent kernel is structurally symmetric under the joint pair swap. -/
theorem tangent_joint_swap (dname : ℕ → ℕ) (a b da db : ℕ) (e : expr)
    (hda1 : da ≠ a) (hda2 : da ≠ b) (hdb1 : db ≠ a) (hdb2 : db ≠ b)
    (hoa : occurs da e = false) (hob : occurs db e = false)
    (hsym : aceq (ren (swapIdx a b) e) e) :
    aceq (ren (jswap a da b db) (tangent dname a da b db e)) (tangent dname a da b db e) := by
  have hagree : ∀ i, ren (jswap a da b db) (d dname i e) = ren (swapIdx a b) (d dname i e) := by
    intro i
    refine ren_agree _ _ _ fun y hy => ?_
    have hy' := occurs_d dname e i y hy
    have hyda : y ≠ da := by
      rintro rfl
      rw [hoa] at hy'
      exact Bool.false_ne_true hy'
    have hydb : y ≠ db := by
      rintro rfl
      rw [hob] at hy'
      exact Bool.false_ne_true hy'
    refine swapIdx_other da db _ ?_ ?_
    · unfold swapIdx
      split
      · exact fun h => hda2 h.symm
      · split
        · exact fun h => hda1 h.symm
        · exact hyda
    · unfold swapIdx
      split
      · exact fun h => hdb2 h.symm
      · split
        · exact fun h => hdb1 h.symm
        · exact hydb
  have h1 : jswap a da b db da = db := by
    unfold jswap
    rw [swapIdx_other a b da hda1 hda2, swapIdx_l]
  have h2 : jswap a da b db db = da := by
    unfold jswap
    rw [swapIdx_other a b db hdb1 hdb2, swapIdx_r]
  simp only [tangent, ren, hagree, h1, h2]
  exact ac_trans
    (ac_add (ac_mul (jacobian_symmetry_transfer dname a b e hsym) ac_refl)
      (ac_mul (jacobian_symmetry_transfer_rl dname a b e hsym) ac_refl))
    ac_add_comm

/-- BladeJacobian.v `eval`: evaluation in the semiring `ℕ`; `P` interprets the intrinsics. -/
def eval (P : ℕ → ℕ → ℕ) (env : ℕ → ℕ) : expr → ℕ
  | EVar j => env j
  | EConst c => c
  | EAdd l r => eval P env l + eval P env r
  | EMul l r => eval P env l * eval P env r
  | EPrim m u => P m (eval P env u)

/-- BladeJacobian.v `eval_ren`: renaming is environment precomposition. -/
theorem eval_ren (P : ℕ → ℕ → ℕ) (s : ℕ → ℕ) (env : ℕ → ℕ) (e : expr) :
    eval P env (ren s e) = eval P (fun x => env (s x)) e := by
  induction e with
  | EVar j => rfl
  | EConst c => rfl
  | EAdd l r ihl ihr => simp only [ren, eval, ihl, ihr]
  | EMul l r ihl ihr => simp only [ren, eval, ihl, ihr]
  | EPrim m u ih => simp only [ren, eval, ih]

/-- BladeJacobian.v `aceq_sound`: structural equivalence is semantically sound. -/
theorem aceq_sound (P : ℕ → ℕ → ℕ) (e1 e2 : expr) (h : aceq e1 e2) :
    ∀ env, eval P env e1 = eval P env e2 := by
  induction h with
  | ac_refl => intro env; rfl
  | ac_sym _ ih => intro env; exact (ih env).symm
  | ac_trans _ _ ih1 ih2 => intro env; exact (ih1 env).trans (ih2 env)
  | ac_add _ _ ih1 ih2 => intro env; simp only [eval, ih1 env, ih2 env]
  | ac_mul _ _ ih1 ih2 => intro env; simp only [eval, ih1 env, ih2 env]
  | ac_prim _ ih => intro env; simp only [eval, ih env]
  | ac_add_comm => intro env; exact Nat.add_comm _ _
  | ac_add_assoc => intro env; exact (Nat.add_assoc _ _ _).symm
  | ac_mul_comm => intro env; exact Nat.mul_comm _ _
  | ac_mul_assoc => intro env; exact (Nat.mul_assoc _ _ _).symm
  | ac_distrib => intro env; exact Nat.mul_add _ _ _

/-- BladeJacobian.v `primal_symmetry_semantic`. -/
theorem primal_symmetry_semantic (P : ℕ → ℕ → ℕ) (a b : ℕ) (e : expr)
    (h : aceq (ren (swapIdx a b) e) e) (env : ℕ → ℕ) :
    eval P (fun x => env (swapIdx a b x)) e = eval P env e :=
  (eval_ren P _ env e).symm.trans (aceq_sound P _ _ h env)

/-- BladeJacobian.v `jacobian_transfer_semantic`: the `a`-partial at the swapped environment is
the `b`-partial. This is equivariance, not symmetry of each partial. -/
theorem jacobian_transfer_semantic (dname : ℕ → ℕ) (P : ℕ → ℕ → ℕ) (a b : ℕ) (e : expr)
    (h : aceq (ren (swapIdx a b) e) e) (env : ℕ → ℕ) :
    eval P (fun x => env (swapIdx a b x)) (d dname a e) = eval P env (d dname b e) :=
  (eval_ren P _ env _).symm.trans
    (aceq_sound P _ _ (jacobian_symmetry_transfer dname a b e h) env)

/-- BladeJacobian.v `jacobian_transfer_semantic_rl`. -/
theorem jacobian_transfer_semantic_rl (dname : ℕ → ℕ) (P : ℕ → ℕ → ℕ) (a b : ℕ) (e : expr)
    (h : aceq (ren (swapIdx a b) e) e) (env : ℕ → ℕ) :
    eval P (fun x => env (swapIdx a b x)) (d dname b e) = eval P env (d dname a e) :=
  (eval_ren P _ env _).symm.trans
    (aceq_sound P _ _ (jacobian_symmetry_transfer_rl dname a b e h) env)

/-- BladeJacobian.v `jpair`: the two partials as one paired field. -/
def jpair (dname : ℕ → ℕ) (P : ℕ → ℕ → ℕ) (a b : ℕ) (e : expr) (env : ℕ → ℕ) : ℕ × ℕ :=
  (eval P env (d dname a e), eval P env (d dname b e))

/-- BladeJacobian.v `jpair_equivariant`: the swapped environment yields the pair with its
channels exchanged. -/
theorem jpair_equivariant (dname : ℕ → ℕ) (P : ℕ → ℕ → ℕ) (a b : ℕ) (e : expr)
    (h : aceq (ren (swapIdx a b) e) e) (env : ℕ → ℕ) :
    jpair dname P a b e (fun x => env (swapIdx a b x)) =
      ((jpair dname P a b e env).2, (jpair dname P a b e env).1) := by
  simp only [jpair, jacobian_transfer_semantic dname P a b e h env,
    jacobian_transfer_semantic_rl dname P a b e h env]

/-- BladeJacobian.v `chan_read`: storage is consulted only at canonical environments
(`env a ≤ env b`); off them, read the swapped environment and exchange the two channels. -/
def chan_read (a b : ℕ) (store : (ℕ → ℕ) → ℕ × ℕ) (env : ℕ → ℕ) : ℕ × ℕ :=
  if env a ≤ env b then store env
  else ((store fun x => env (swapIdx a b x)).2, (store fun x => env (swapIdx a b x)).1)

/-- BladeJacobian.v `channel_aware_round_trip`: any store that holds the pair of partials at
the canonical environments reconstructs it at every environment. -/
theorem channel_aware_round_trip (dname : ℕ → ℕ) (P : ℕ → ℕ → ℕ) (a b : ℕ) (e : expr)
    (store : (ℕ → ℕ) → ℕ × ℕ) (hsym : aceq (ren (swapIdx a b) e) e)
    (hst : ∀ env : ℕ → ℕ, env a ≤ env b → store env = jpair dname P a b e env)
    (env : ℕ → ℕ) : chan_read a b store env = jpair dname P a b e env := by
  unfold chan_read
  by_cases hle : env a ≤ env b
  · rw [ite_eq_left hle]
    exact hst env hle
  · rw [ite_eq_right hle, hst (fun x => env (swapIdx a b x)) (by rw [swapIdx_l, swapIdx_r]; omega),
      jpair_equivariant dname P a b e hsym env]

/-- BladeJacobian.v `tangent_joint_swap_semantic`: the tangent kernel of a structurally
symmetric kernel is symmetric under the joint (value, tangent) pair swap. -/
theorem tangent_joint_swap_semantic (dname : ℕ → ℕ) (P : ℕ → ℕ → ℕ) (a b da db : ℕ) (e : expr)
    (hda1 : da ≠ a) (hda2 : da ≠ b) (hdb1 : db ≠ a) (hdb2 : db ≠ b)
    (hoa : occurs da e = false) (hob : occurs db e = false)
    (hsym : aceq (ren (swapIdx a b) e) e) (env : ℕ → ℕ) :
    eval P (fun x => env (jswap a da b db x)) (tangent dname a da b db e) =
      eval P env (tangent dname a da b db e) :=
  (eval_ren P _ env _).symm.trans
    (aceq_sound P _ _ (tangent_joint_swap dname a b da db e hda1 hda2 hdb1 hdb2 hoa hob hsym) env)

/-- BladeJacobian.v `jac_xy`: `x * y`. -/
def jac_xy : expr := EMul (EVar 0) (EVar 1)

/-- BladeJacobian.v `jac_env`. -/
def jac_env (i : ℕ) : ℕ := if i = 0 then 2 else 3

/-- BladeJacobian.v `jac_P`. -/
def jac_P (_ x : ℕ) : ℕ := x

/-- BladeJacobian.v `jac_dn`. -/
def jac_dn (m : ℕ) : ℕ := m

/-- BladeJacobian.v `single_partial_not_symmetric` (audit F02 regression): one partial of
`x * y` is not a symmetric scalar field. -/
theorem single_partial_not_symmetric :
    eval jac_P jac_env (d jac_dn 0 jac_xy) = 3 ∧
      eval jac_P (fun i => jac_env (swapIdx 0 1 i)) (d jac_dn 0 jac_xy) = 2 := by
  decide

/-- BladeJacobian.v `naive_read`: a scalar canonical read of one partial's buffer. -/
def naive_read (a b : ℕ) (store : (ℕ → ℕ) → ℕ) (env : ℕ → ℕ) : ℕ :=
  if env a ≤ env b then store env else store fun x => env (swapIdx a b x)

/-- BladeJacobian.v `naive_scalar_read_wrong`. -/
theorem naive_scalar_read_wrong :
    naive_read 0 1 (fun env => eval jac_P env (d jac_dn 0 jac_xy))
        (fun i => jac_env (swapIdx 0 1 i)) = 3 ∧
      eval jac_P (fun i => jac_env (swapIdx 0 1 i)) (d jac_dn 0 jac_xy) = 2 := by
  decide

/-- BladeJacobian.v `channel_read_correct`. -/
theorem channel_read_correct :
    chan_read 0 1 (jpair jac_dn jac_P 0 1 jac_xy) (fun i => jac_env (swapIdx 0 1 i)) = (2, 3) ∧
      jpair jac_dn jac_P 0 1 jac_xy (fun i => jac_env (swapIdx 0 1 i)) = (2, 3) := by
  decide

/-- BladeJacobian.v `product_kernel_structurally_symmetric`. -/
theorem product_kernel_structurally_symmetric :
    aceq (ren (swapIdx 0 1) (EMul (EVar 0) (EVar 1))) (EMul (EVar 0) (EVar 1)) := by
  simp only [ren, swapIdx_l, swapIdx_r]
  exact ac_mul_comm

/-- BladeJacobian.v `intrinsic_sum_kernel_structurally_symmetric`. -/
theorem intrinsic_sum_kernel_structurally_symmetric (g : ℕ) :
    aceq (ren (swapIdx 0 1) (EAdd (EPrim g (EVar 0)) (EPrim g (EVar 1))))
      (EAdd (EPrim g (EVar 0)) (EPrim g (EVar 1))) := by
  simp only [ren, swapIdx_l, swapIdx_r]
  exact ac_add_comm

namespace SemanticHypothesisInsufficient

/-- BladeJacobian.v `SemanticHypothesisInsufficient.dn`. -/
def dn (m : ℕ) : ℕ := m + 1

/-- BladeJacobian.v `SemanticHypothesisInsufficient.P0`: intrinsic 0 is constantly 0; every
other intrinsic is the identity. -/
def P0 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, x => x

/-- BladeJacobian.v `SemanticHypothesisInsufficient.e0`. -/
def e0 : expr := EPrim 0 (EVar 0)

/-- BladeJacobian.v `e0_semantically_symmetric`. -/
theorem e0_semantically_symmetric (env : ℕ → ℕ) :
    eval P0 env (ren (swapIdx 0 1) e0) = eval P0 env e0 := rfl

/-- BladeJacobian.v `SemanticHypothesisInsufficient.env0`. -/
def env0 : ℕ → ℕ
  | 0 => 5
  | 1 => 7
  | 2 => 1
  | _ => 0

/-- BladeJacobian.v `semantic_hypothesis_insufficient`: semantic symmetry of the primal alone
does not transfer; the license must come from the structural judgment. -/
theorem semantic_hypothesis_insufficient :
    eval P0 env0 (ren (jswap 0 2 1 3) (tangent dn 0 2 1 3 e0)) ≠
      eval P0 env0 (tangent dn 0 2 1 3 e0) := by
  decide

end SemanticHypothesisInsufficient

/-- BladeJacobian.v `sumf`: a finite sum over `[0, m)`. -/
def sumf : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, f => sumf k f + f k

/-- Not in the Rocq file: `sumf` is Mathlib's sum over `Finset.range`. -/
theorem sumf_eq_sum (m : ℕ) (f : ℕ → ℕ) : sumf m f = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => rfl
  | succ k ih => rw [sumf, ih, Finset.sum_range_succ]

/-- BladeJacobian.v `esum`: a finite sum of expressions. -/
def esum : ℕ → (ℕ → expr) → expr
  | 0, _ => EConst 0
  | k + 1, f => EAdd (esum k f) (f k)

/-- BladeJacobian.v `sumf_ext`. From `Finset.sum_congr`. -/
theorem sumf_ext (m : ℕ) (f g : ℕ → ℕ) (h : ∀ i, i < m → f i = g i) : sumf m f = sumf m g := by
  rw [sumf_eq_sum, sumf_eq_sum]
  exact Finset.sum_congr rfl fun i hi => h i (Finset.mem_range.mp hi)

/-- BladeJacobian.v `sumf_zero`. From `Finset.sum_const_zero`. -/
theorem sumf_zero (m : ℕ) : sumf m (fun _ => 0) = 0 := by
  rw [sumf_eq_sum, Finset.sum_const_zero]

/-- BladeJacobian.v `sumf_add`. From `Finset.sum_add_distrib`. -/
theorem sumf_add (m : ℕ) (f g : ℕ → ℕ) : sumf m (fun i => f i + g i) = sumf m f + sumf m g := by
  rw [sumf_eq_sum, sumf_eq_sum, sumf_eq_sum, Finset.sum_add_distrib]

/-- BladeJacobian.v `sumf_delta`. From `Finset.sum_ite_eq'`. -/
theorem sumf_delta (m p : ℕ) (f : ℕ → ℕ) (hp : p < m) :
    sumf m (fun i => if i = p then f i else 0) = f p := by
  rw [sumf_eq_sum, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hp)]

/-- BladeJacobian.v `eval_esum`. -/
theorem eval_esum (Pi : ℕ → ℕ → ℕ) (env : ℕ → ℕ) (m : ℕ) (f : ℕ → expr) :
    eval Pi env (esum m f) = sumf m fun i => eval Pi env (f i) := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [esum, eval, sumf, ih]

/-- BladeJacobian.v `d_esum`. -/
theorem d_esum (dn : ℕ → ℕ) (x m : ℕ) (f : ℕ → expr) :
    d dn x (esum m f) = esum m fun i => d dn x (f i) := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [esum, d, ih]

/-- BladeJacobian.v `orb_if_split`. -/
theorem orb_if_split (x y : Bool) (c : ℕ) (h : x = true → y = true → False) :
    (if (x || y) = true then c else 0) =
      (if x = true then c else 0) + (if y = true then c else 0) := by
  cases x <;> cases y <;> simp at h ⊢

/-- BladeJacobian.v `enc`: stored cell `(p, q)` is the variable `p * n + q`. -/
def enc (n p q : ℕ) : ℕ := p * n + q

/-- BladeJacobian.v `enc_inj`. -/
theorem enc_inj (n i j p q : ℕ) (hj : j < n) (hq : q < n) (he : enc n i j = enc n p q) :
    i = p ∧ j = q := by
  unfold enc at he
  have hip : i = p := by
    rcases Nat.lt_trichotomy i p with h | h | h
    · have hm : (i + 1) * n ≤ p * n := Nat.mul_le_mul_right n h
      rw [Nat.add_mul, Nat.one_mul] at hm
      omega
    · exact h
    · have hm : (p + 1) * n ≤ i * n := Nat.mul_le_mul_right n h
      rw [Nat.add_mul, Nat.one_mul] at hm
      omega
  subst hip
  exact ⟨rfl, by omega⟩

/-- BladeJacobian.v `cvar`: logical cell `(i, j)` reads the stored canonical cell. -/
def cvar (n i j : ℕ) : expr := EVar (enc n (canon2 i j).1 (canon2 i j).2)

/-- BladeJacobian.v `contraction`: the cotangent contraction over the full logical space. -/
def contraction (n : ℕ) (cot : ℕ → ℕ → ℕ) : expr :=
  esum n fun i => esum n fun j => EMul (EConst (cot i j)) (cvar n i j)

/-- BladeJacobian.v `canon2_snd_lt`. -/
theorem canon2_snd_lt (n i j : ℕ) (hi : i < n) (hj : j < n) : (canon2 i j).2 < n := by
  unfold canon2
  split <;> simpa

/-- BladeJacobian.v `canon2_eq_iff`: the orbit of a canonical cell is exactly its logical
aliases. -/
theorem canon2_eq_iff (p q i j : ℕ) (hpq : p ≤ q) :
    canon2 i j = (p, q) ↔ (i = p ∧ j = q) ∨ (i = q ∧ j = p) := by
  unfold canon2
  by_cases h : i ≤ j
  · simp only [h, ite_true, Prod.mk.injEq]
    omega
  · simp only [h, ite_false, Prod.mk.injEq]
    omega

/-- BladeJacobian.v `eval_d_term`: the derivative of one contraction term is the alias
indicator. -/
theorem eval_d_term (dname : ℕ → ℕ) (Pi : ℕ → ℕ → ℕ) (env : ℕ → ℕ) (c w X : ℕ) :
    eval Pi env (d dname X (EMul (EConst c) (EVar w))) = if w = X then c else 0 := by
  simp only [d, eval]
  split <;> simp [eval]

/-- Double-sum form of `sumf_delta` (a helper of `symmetric_accumulation`). -/
theorem sumf2_delta (n a b : ℕ) (f : ℕ → ℕ → ℕ) (ha : a < n) (hb : b < n) :
    sumf n (fun i => sumf n fun j => if i = a ∧ j = b then f i j else 0) = f a b := by
  rw [sumf_ext n _ (fun i => if i = a then f i b else 0)]
  · exact sumf_delta n a (fun i => f i b) ha
  · intro i _
    by_cases h : i = a
    · subst h
      simp only [true_and, ite_true]
      exact sumf_delta n b (fun j => f i j) hb
    · simp only [h, false_and, ite_false]
      exact sumf_zero n

/-- BladeJacobian.v `symmetric_accumulation` (T3): the derivative of the contraction with
respect to a stored canonical cell `(p, q)` is the sum of the cotangents over the cell's orbit
of logical aliases: both off the diagonal, one on it. -/
theorem symmetric_accumulation (dname : ℕ → ℕ) (Pi : ℕ → ℕ → ℕ) (n : ℕ) (cot : ℕ → ℕ → ℕ)
    (p q : ℕ) (env : ℕ → ℕ) (hpq : p ≤ q) (hqn : q < n) :
    eval Pi env (d dname (enc n p q) (contraction n cot)) =
      if p = q then cot p p else cot p q + cot q p := by
  have hpn : p < n := by omega
  have hterm : ∀ i, i < n → ∀ j, j < n →
      eval Pi env (d dname (enc n p q) (EMul (EConst (cot i j)) (cvar n i j))) =
        (if i = p ∧ j = q then cot i j else 0) +
          (if (i = q ∧ j = p) ∧ p ≠ q then cot i j else 0) := by
    intro i hi j hj
    have hc : enc n (canon2 i j).1 (canon2 i j).2 = enc n p q ↔
        (i = p ∧ j = q) ∨ (i = q ∧ j = p) := by
      constructor
      · intro hb
        obtain ⟨hu, hv⟩ := enc_inj n _ _ _ _ (canon2_snd_lt n i j hi hj) hqn hb
        exact (canon2_eq_iff p q i j hpq).mp (Prod.ext hu hv)
      · intro h
        rw [(canon2_eq_iff p q i j hpq).mpr h]
    rw [cvar, eval_d_term, if_congr hc rfl rfl]
    by_cases h3 : p = q
    · subst h3
      simp
    · by_cases h1 : i = p ∧ j = q
      · obtain ⟨rfl, rfl⟩ := h1
        simp [h3]
      · simp [h1, h3]
  simp only [contraction, d_esum, eval_esum]
  rw [sumf_ext n _ (fun i => sumf n (fun j => if i = p ∧ j = q then cot i j else 0) +
      sumf n (fun j => if (i = q ∧ j = p) ∧ p ≠ q then cot i j else 0))]
  · rw [sumf_add, sumf2_delta n p q cot hpn hqn]
    by_cases h3 : p = q
    · subst h3
      simp [sumf_zero]
    · rw [ite_eq_right h3]
      have h : (fun i => sumf n fun j => if (i = q ∧ j = p) ∧ p ≠ q then cot i j else 0) =
          fun i => sumf n fun j => if i = q ∧ j = p then cot i j else 0 := by
        simp [h3]
      rw [h, sumf2_delta n q p cot hqn hpn]
  · intro i hi
    rw [← sumf_add]
    exact sumf_ext n _ _ fun j hj => hterm i hi j hj

namespace AccumulationExample

/-- BladeJacobian.v `AccumulationExample.dn`. -/
def dn (m : ℕ) : ℕ := m

/-- BladeJacobian.v `AccumulationExample.Pi`. -/
def Pi (_ x : ℕ) : ℕ := x

/-- BladeJacobian.v `AccumulationExample.cot`. -/
def cot (i j : ℕ) : ℕ := 7 * i + j + 1

/-- BladeJacobian.v `AccumulationExample.env0`. -/
def env0 (_ : ℕ) : ℕ := 0

/-- BladeJacobian.v `off_diagonal_x2`: at `n = 3` the off-diagonal stored cell `(0, 1)`
accumulates both logical aliases. -/
theorem off_diagonal_x2 :
    eval Pi env0 (d dn (enc 3 0 1) (contraction 3 cot)) = cot 0 1 + cot 1 0 := by
  decide

/-- BladeJacobian.v `diagonal_x1`: the diagonal cell `(1, 1)` accumulates once. -/
theorem diagonal_x1 : eval Pi env0 (d dn (enc 3 1 1) (contraction 3 cot)) = cot 1 1 := by
  decide

end AccumulationExample

end Blade.Jacobian
