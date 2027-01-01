module

public import BladeProofs.Basic

@[expose] public section

/-!
# BladeRepStatus.v: soundness of the typed representation-status transfer table

`MLEquiv.fs` assigns each subexpression of a certified body a status: "transforms as the
representation `rho`", "invariant", or "unclassified". Every table row that answers has a
theorem here, abstractly: no concrete group, no concrete representation.

Encoding: section variables and hypotheses are arguments. Each theorem takes exactly the
section hypotheses its Rocq proof uses, which is what Rocq keeps when the section closes; in
particular `equivariance_downward` takes no group or subgroup hypothesis, in Rocq as here.
The carrier `V` stays an abstract type with explicit `add`, `zero`, `neg` and their laws, as in
the Rocq file, not a Mathlib `AddCommGroup`.
-/

namespace Blade.RepStatus

/-- BladeRepStatus.v `invariant`: `f` cannot see the action. -/
def invariant {G X A : Type} (act : G → X → X) (f : X → A) : Prop :=
  ∀ (g : G) (x : X), f (act g x) = f x

/-- BladeRepStatus.v `transforms_as`: moving the input by `g` applies `rho g` to the
output. -/
def transforms_as {G X V : Type} (act : G → X → X) (rho : G → V → V) (f : X → V) : Prop :=
  ∀ (g : G) (x : X), f (act g x) = rho g (f x)

/-- BladeRepStatus.v `add_zero_r`. -/
theorem add_zero_r {V : Type} (add : V → V → V) (zero : V) (Hcomm : ∀ a b, add a b = add b a)
    (Hzero_l : ∀ a, add zero a = a) (a : V) : add a zero = a := by
  rw [Hcomm, Hzero_l]

/-- BladeRepStatus.v `neg_l`. -/
theorem neg_l {V : Type} (add : V → V → V) (zero : V) (neg : V → V)
    (Hcomm : ∀ a b, add a b = add b a) (Hneg_r : ∀ a, add a (neg a) = zero) (a : V) :
    add (neg a) a = zero := by
  rw [Hcomm, Hneg_r]

/-- BladeRepStatus.v `group_idempotent_is_zero`. -/
theorem group_idempotent_is_zero {V : Type} (add : V → V → V) (zero : V) (neg : V → V)
    (Hassoc : ∀ a b c, add (add a b) c = add a (add b c)) (Hcomm : ∀ a b, add a b = add b a)
    (Hzero_l : ∀ a, add zero a = a) (Hneg_r : ∀ a, add a (neg a) = zero) (a : V)
    (ha : add a a = a) : a = zero := by
  have hgen : add (neg a) (add a a) = a := by
    rw [← Hassoc, neg_l add zero neg Hcomm Hneg_r, Hzero_l]
  rw [ha, neg_l add zero neg Hcomm Hneg_r] at hgen
  exact hgen.symm

/-- BladeRepStatus.v `add_cancel_l`. -/
theorem add_cancel_l {V : Type} (add : V → V → V) (zero : V) (neg : V → V)
    (Hassoc : ∀ a b c, add (add a b) c = add a (add b c)) (Hcomm : ∀ a b, add a b = add b a)
    (Hzero_l : ∀ a, add zero a = a) (Hneg_r : ∀ a, add a (neg a) = zero) (a b : V)
    (hab : add a b = zero) : b = neg a := by
  have hstep : add (neg a) (add a b) = add (neg a) zero := by rw [hab]
  rw [← Hassoc, neg_l add zero neg Hcomm Hneg_r, Hzero_l,
    add_zero_r add zero Hcomm Hzero_l] at hstep
  exact hstep

/-- BladeRepStatus.v `rho_zero`: an additive `rho g` fixes zero. -/
theorem rho_zero {G V : Type} (rho : G → V → V) (add : V → V → V) (zero : V) (neg : V → V)
    (Hassoc : ∀ a b c, add (add a b) c = add a (add b c)) (Hcomm : ∀ a b, add a b = add b a)
    (Hzero_l : ∀ a, add zero a = a) (Hneg_r : ∀ a, add a (neg a) = zero)
    (Hadd : ∀ g u v, rho g (add u v) = add (rho g u) (rho g v)) (g : G) :
    rho g zero = zero := by
  refine group_idempotent_is_zero add zero neg Hassoc Hcomm Hzero_l Hneg_r _ ?_
  rw [← Hadd, Hzero_l]

/-- BladeRepStatus.v `rho_neg`: an additive `rho g` commutes with negation. -/
theorem rho_neg {G V : Type} (rho : G → V → V) (add : V → V → V) (zero : V) (neg : V → V)
    (Hassoc : ∀ a b c, add (add a b) c = add a (add b c)) (Hcomm : ∀ a b, add a b = add b a)
    (Hzero_l : ∀ a, add zero a = a) (Hneg_r : ∀ a, add a (neg a) = zero)
    (Hadd : ∀ g u v, rho g (add u v) = add (rho g u) (rho g v)) (g : G) (v : V) :
    rho g (neg v) = neg (rho g v) := by
  refine add_cancel_l add zero neg Hassoc Hcomm Hzero_l Hneg_r _ _ ?_
  rw [← Hadd, Hneg_r]
  exact rho_zero rho add zero neg Hassoc Hcomm Hzero_l Hneg_r Hadd g

/-- BladeRepStatus.v `neg_covariant` (MLEquiv.fs unary pass-through): the negation of a
covariant function is covariant. -/
theorem neg_covariant {G X V : Type} (act : G → X → X) (rho : G → V → V) (add : V → V → V)
    (zero : V) (neg : V → V) (Hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (Hcomm : ∀ a b, add a b = add b a) (Hzero_l : ∀ a, add zero a = a)
    (Hneg_r : ∀ a, add a (neg a) = zero)
    (Hadd : ∀ g u v, rho g (add u v) = add (rho g u) (rho g v)) (f : X → V)
    (hf : transforms_as act rho f) : transforms_as act rho (fun x => neg (f x)) := by
  intro g x
  show neg (f (act g x)) = rho g (neg (f x))
  rw [hf g x, rho_neg rho add zero neg Hassoc Hcomm Hzero_l Hneg_r Hadd]

/-- BladeRepStatus.v `sum_covariant` (Rep + Rep, same spec): the sum of two covariant
functions is covariant, because `rho` is additive. -/
theorem sum_covariant {G X V : Type} (act : G → X → X) (rho : G → V → V) (add : V → V → V)
    (Hadd : ∀ g u v, rho g (add u v) = add (rho g u) (rho g v)) (f h : X → V)
    (hf : transforms_as act rho f) (hh : transforms_as act rho h) :
    transforms_as act rho (fun x => add (f x) (h x)) := by
  intro g x
  show add (f (act g x)) (h (act g x)) = rho g (add (f x) (h x))
  rw [hf g x, hh g x, Hadd]

/-- BladeRepStatus.v `diff_covariant` (Rep - Rep): `a - b` is `add a (neg b)`, so this is
`sum_covariant` read through `neg_covariant`. -/
theorem diff_covariant {G X V : Type} (act : G → X → X) (rho : G → V → V) (add : V → V → V)
    (zero : V) (neg : V → V) (Hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (Hcomm : ∀ a b, add a b = add b a) (Hzero_l : ∀ a, add zero a = a)
    (Hneg_r : ∀ a, add a (neg a) = zero)
    (Hadd : ∀ g u v, rho g (add u v) = add (rho g u) (rho g v)) (f h : X → V)
    (hf : transforms_as act rho f) (hh : transforms_as act rho h) :
    transforms_as act rho (fun x => add (f x) (neg (h x))) :=
  sum_covariant act rho add Hadd f (fun x => neg (h x)) hf
    (neg_covariant act rho add zero neg Hassoc Hcomm Hzero_l Hneg_r Hadd h hh)

/-- BladeRepStatus.v `scalar_scale_covariant`: scaling a covariant function by an invariant
scalar function stays covariant. -/
theorem scalar_scale_covariant {G X V S : Type} (act : G → X → X) (rho : G → V → V)
    (smul : S → V → V) (Hsmul : ∀ g c v, rho g (smul c v) = smul c (rho g v)) (s : X → S)
    (f : X → V) (hs : invariant act s) (hf : transforms_as act rho f) :
    transforms_as act rho (fun x => smul (s x) (f x)) := by
  intro g x
  show smul (s (act g x)) (f (act g x)) = rho g (smul (s x) (f x))
  rw [hs g x, hf g x, Hsmul]

/-- BladeRepStatus.v `inv_closure_binop`: pointwise combination of two invariant functions by
any binary operation is invariant. -/
theorem inv_closure_binop {G X A B W : Type} (act : G → X → X) (op : A → B → W) (f : X → A)
    (h : X → B) (hf : invariant act f) (hh : invariant act h) :
    invariant act (fun x => op (f x) (h x)) := by
  intro g x
  show op (f (act g x)) (h (act g x)) = op (f x) (h x)
  rw [hf g x, hh g x]

/-- BladeRepStatus.v `const_invariant`: a constant function cannot see the action. -/
theorem const_invariant {G X A : Type} (act : G → X → X) (c : A) :
    invariant act (fun _ : X => c) :=
  fun _ _ => rfl

/-- BladeRepStatus.v `certified_call_sound`: an equivariant `F` composed with a covariant `f`
is covariant. -/
theorem certified_call_sound {G X V W : Type} (act : G → X → X) (rho : G → V → V)
    (sigma : G → W → W) (F : V → W) (f : X → V) (hF : ∀ g v, F (rho g v) = sigma g (F v))
    (hf : transforms_as act rho f) : transforms_as act sigma (fun x => F (f x)) := by
  intro g x
  show F (f (act g x)) = sigma g (F (f x))
  rw [hf g x, hF]

/-- BladeRepStatus.v `certified_call_inv_arg_sound`: the same with an extra invariant
argument. -/
theorem certified_call_inv_arg_sound {G X V W : Type} (act : G → X → X) (rho : G → V → V)
    (sigma : G → W → W) {S : Type} (F : V → S → W) (f : X → V) (c : X → S)
    (hF : ∀ g v s, F (rho g v) s = sigma g (F v s)) (hf : transforms_as act rho f)
    (hc : invariant act c) : transforms_as act sigma (fun x => F (f x) (c x)) := by
  intro g x
  show F (f (act g x)) (c (act g x)) = sigma g (F (f x) (c x))
  rw [hf g x, hc g x, hF]

/-- BladeRepStatus.v `inv_call_inv`: an arbitrary, uncertified `F` applied to all-invariant
arguments is invariant, at every arity. -/
theorem inv_call_inv {G X A W : Type} (act : G → X → X) (F : List A → W) (fs : List (X → A))
    (hfs : ∀ f ∈ fs, invariant act f) : invariant act (fun x => F (fs.map fun f => f x)) := by
  intro g x
  show F (fs.map fun f => f (act g x)) = F (fs.map fun f => f x)
  congr 1
  exact List.map_congr_left fun f hin => hfs f hin g x

/-- BladeRepStatus.v `branch_agree_sound`: an invariant condition with both arms transforming
as the same `rho` makes the conditional transform as that `rho`. -/
theorem branch_agree_sound {G X V : Type} (act : G → X → X) (rho : G → V → V) (c : X → Bool)
    (f h : X → V) (hc : invariant act c) (hf : transforms_as act rho f)
    (hh : transforms_as act rho h) :
    transforms_as act rho (fun x => if c x then f x else h x) := by
  intro g x
  show (if c (act g x) then f (act g x) else h (act g x)) = rho g (if c x then f x else h x)
  rw [hc g x]
  cases c x
  · exact hh g x
  · exact hf g x

/-- BladeRepStatus.v `equivariance_downward`: a full-group equivariance claim licenses the same
claim read over the elements of `H` only. As in Rocq, the statement carries no group or
subgroup hypothesis: the proof is quantifier weakening and uses none. -/
theorem equivariance_downward {G X V : Type} (act : G → X → X) (rho : G → V → V) (H : G → Prop)
    (f : X → V) (hf : transforms_as act rho f) (g : G) (_hg : H g) (x : X) :
    f (act g x) = rho g (f x) :=
  hf g x

/-- BladeRepStatus.v `subgroup_action_and_representation`: the restrictions of the action and
of the representation to `H` still satisfy the identity and composition laws. -/
theorem subgroup_action_and_representation {G X V : Type} (e : G) (gop : G → G → G)
    (act : G → X → X) (rho : G → V → V) (H : G → Prop) (Hact_id : ∀ x, act e x = x)
    (Hact_comp : ∀ g1 g2 x, act (gop g1 g2) x = act g1 (act g2 x))
    (Hrho_id : ∀ v, rho e v = v)
    (Hrho_comp : ∀ g1 g2 v, rho (gop g1 g2) v = rho g1 (rho g2 v)) :
    (∀ x, act e x = x) ∧
      (∀ g1 g2, H g1 → H g2 → ∀ x, act (gop g1 g2) x = act g1 (act g2 x)) ∧
      (∀ v, rho e v = v) ∧
      (∀ g1 g2, H g1 → H g2 → ∀ v, rho (gop g1 g2) v = rho g1 (rho g2 v)) :=
  ⟨Hact_id, fun g1 g2 _ _ x => Hact_comp g1 g2 x, Hrho_id,
    fun g1 g2 _ _ v => Hrho_comp g1 g2 v⟩

end Blade.RepStatus
