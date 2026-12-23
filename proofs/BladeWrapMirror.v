(* Integer result bits for BladeKernelMirror. The analysis still
   runs in mathematical Z. Each executed arithmetic operation wraps,
   including negation during reconstruction. No division or comparisons. *)
From Stdlib Require Import List Arith Bool ZArith Lia.
From Blade Require Import BladeKernelMirror.
Local Open Scope Z_scope.

Section Machine.
  Variable m : Z.
  Hypothesis nonzero : m <> 0.
  Definition bits (z : Z) := z mod m.
  Fixpoint machine e x y :=
    match e with
    | X => bits x | Y => bits y | Lit z => bits z
    | Add l r => bits (machine l x y + machine r x y)
    | Sub l r => bits (machine l x y - machine r x y)
    | Mul l r => bits (machine l x y * machine r x y)
    end.
  Lemma plus_bits : forall x y, bits (bits x + bits y) = bits (x + y).
  Proof. intros; unfold bits. symmetry; now apply Z.add_mod. Qed.
  Lemma minus_bits : forall x y, bits (bits x - bits y) = bits (x - y).
  Proof. intros; unfold bits. symmetry; now apply Zminus_mod. Qed.
  Lemma mul_bits : forall x y, bits (bits x * bits y) = bits (x * y).
  Proof. intros; unfold bits. symmetry; now apply Z.mul_mod. Qed.
  Lemma neg_bits : forall x, bits (- bits x) = bits (-x).
  Proof.
    intro x. pose proof (minus_bits 0 x) as H.
    assert (E : bits 0 = 0) by (unfold bits; now apply Z.mod_0_l).
    rewrite E in H. now rewrite !Z.sub_0_l in H.
  Qed.

  Theorem machine_exact : forall e x y, machine e x y = bits (eval e x y).
  Proof.
    induction e; intros; cbn [machine eval]; try reflexivity;
      rewrite IHe1,IHe2; [apply plus_bits|apply minus_bits|apply mul_bits].
  Qed.

  Definition direct n e (q : nat -> Z) i j := machine e (q i) (sign_action n (q j)).
  Definition chosen n e q i j :=
    match detect n e with
    | KeepDense => direct n e q i j
    | Upper => if Nat.leb i j then direct n e q i j else direct n e q j i
    | StrictUpper => if Nat.eqb i j then bits 0 else
        if Nat.leb i j then direct n e q i j else bits (-direct n e q j i)
    end.

  Theorem machine_triangle : forall n e q i j, chosen n e q i j = direct n e q i j.
  Proof.
    intros. unfold chosen,direct. rewrite !machine_exact.
    transitivity (bits (realize n e q i j)); [|now rewrite detect_sound].
    unfold realize, R.packed, R.result.
    destruct (detect n e), (Nat.eqb i j), (Nat.leb i j); try reflexivity.
    apply neg_bits.
  Qed.
End Machine.

Corollary wrapping_int32 : forall n e q i j,
  chosen (2^32) n e q i j = direct (2^32) n e q i j.
Proof. intros. apply machine_triangle. discriminate. Qed.
Corollary wrapping_int64 : forall n e q i j,
  chosen (2^64) n e q i j = direct (2^64) n e q i j.
Proof. intros. apply machine_triangle. discriminate. Qed.

Example minimum_is_fixed :
  bits (2^32) (-(2^31)) = bits (2^32) (2^31) /\ bits (2^32) (2^31) <> 0.
Proof. vm_compute; split; congruence. Qed.
