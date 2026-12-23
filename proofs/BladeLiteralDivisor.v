(* Projection before BladeFloatDecision. Slots are binder IDs. The frontend
   supplies the literal token and the nonzero test at the supported width.
   Retain every unary minus: mirror matching compares the signed syntax. *)
From Stdlib Require Import PeanoNat Bool.
From Blade Require BladeFloatDecision.
Module D := BladeFloatDecision.

Inductive rhs :=
| Literal (id : nat) (ok : bool)
| Local (slot : nat)
| Negative (e : rhs)
| Other.
Record token := Tok { bits : nat; signs : nat; nonzero : bool }.
Definition env := nat -> option token.
Definition empty : env := fun _ => None.
Definition negate t := Tok (bits t) (S (signs t)) (nonzero t).
Fixpoint lookup (rho : env) e :=
  match e with
  | Literal k ok => Some (Tok k 0 ok)
  | Local n => rho n
  | Negative u => option_map negate (lookup rho u)
  | Other => None
  end.
Definition bind rho n v : env :=
  fun k => if Nat.eqb k n then lookup rho v else rho k.
Fixpoint subst n v e :=
  match e with
  | Local k => if Nat.eqb k n then v else e
  | Negative u => Negative (subst n v u)
  | _ => e
  end.

Theorem resolve_bind : forall rho n v e,
  lookup (bind rho n v) e = lookup rho (subst n v e).
Proof.
  induction e; cbn; auto.
  - unfold bind. destruct (Nat.eqb slot n); reflexivity.
  - now rewrite IHe.
Qed.

Section Projection.
  Variable intern : nat -> nat -> nat.
  Definition project rho a e :=
    match lookup rho e with
    | Some t => D.Quot a (intern (bits t) (signs t)) (nonzero t)
    | None => D.Outside
    end.

  (* Equality of trees makes the result valid even inside a mirror test
     with a second quotient, where preserving only nonzero would not do. *)
  Theorem inline_divisor : forall rho n v a e,
    project (bind rho n v) a e = project rho a (subst n v e).
  Proof. intros. unfold project. now rewrite resolve_bind. Qed.

  Theorem reject : forall rho a e,
    option_map nonzero (lookup rho e) <> Some true ->
    D.inspect (project rho a e) = None.
  Proof.
    intros. unfold project. destruct (lookup rho e) as [[k s []]|]; auto.
    contradiction.
  Qed.

  Theorem sum_decision : forall rho e,
    D.strict (project rho (D.Plus D.A D.B) e) =
    match lookup rho e with Some t => nonzero t | None => false end.
  Proof. intros. unfold project. destruct (lookup rho e) as [[k s []]|]; cbn; try reflexivity.
    unfold D.strict, D.inspect. cbn. now rewrite Nat.eqb_refl. Qed.

  (* Transfer the existing soundness theorem to the inlined body. *)
  Theorem local_strict_sound : forall (F : Type) (lit cap div : nat -> F) rho n v a e,
    D.strict (project (bind rho n v) a e) = true ->
    let t := D.denote lit cap div (project rho a (subst n v e)) in
    D.M.exch F t t /\ D.M.par F t true /\ D.M.zdiag F t /\ D.M.plain F t.
  Proof. intros. rewrite inline_divisor in H. now apply D.strict_sound. Qed.
End Projection.
