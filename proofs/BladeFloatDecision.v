(* Executable judgment on flattened, floating-point typed scalar trees.
   Integers intern literal spellings and capture IDs in separate spaces.
   Divisors intern the signed literal tree. The frontend supplies the
   nonzero-at-width test. Unsupported syntax projects to Outside.
   Subtraction stays ordered, even though the model interprets it by
   adding a negation. No reassociation or polynomial normalization. *)
From Stdlib Require Import Bool PeanoNat.
From Blade Require BladeFloatMirror.
Module M := BladeFloatMirror.

Inductive tree :=
| A | B | Lit (n : nat) | Capture (n : nat)
| Plus (l r : tree) | Minus (l r : tree) | Times (l r : tree)
| Opp (e : tree) | Magnitude (e : tree)
| Quot (e : tree) (k : nat) (nonzero : bool)
| Outside.

(* With swap off, test identity up to commuted operands. With swap on,
   match the other parameter at each leaf. *)
Fixpoint matches (swap : bool) (l r : tree) : bool :=
  match l, r with
  | A,A | B,B => negb swap
  | A,B | B,A => swap
  | Lit i,Lit j | Capture i,Capture j => Nat.eqb i j
  | Plus a b,Plus c d | Times a b,Times c d =>
      (matches swap a c && matches swap b d) ||
      (matches swap a d && matches swap b c)
  | Minus a b,Minus c d => matches swap a c && matches swap b d
  | Opp a,Opp b | Magnitude a,Magnitude b => matches swap a b
  | Quot a k ok,Quot b h yes =>
      Nat.eqb k h && Bool.eqb ok yes && matches swap a b
  | _,_ => false
  end.

Fixpoint core (negative : bool) (t : tree) : bool * tree :=
  match t with Opp u => core (negb negative) u | _ => (negative,t) end.
Definition doubles sub l r :=
  let '(s,a) := core false l in let '(t,b) := core sub r in
  Bool.eqb s t && matches false a b.

(* Under sums only literals and the two rounded cells are admissible. *)
Fixpoint fragment (under_sum : bool) (e : tree) : bool :=
  match e with
  | A | B | Lit _ => true
  | Capture _ => negb under_sum
  | Plus l r => fragment true l && fragment true r && negb (doubles false l r)
  | Minus l r => fragment true l && fragment true r && negb (doubles true l r)
  | Times l r => negb under_sum && fragment false l && fragment false r
  | Opp a | Magnitude a => fragment under_sum a
  | Quot a _ ok => negb under_sum && ok && fragment false a
  | Outside => false
  end.

Fixpoint parity (e : tree) : option bool :=
  match e with
  | A | B => Some true
  | Lit _ | Capture _ => Some false
  | Plus l r | Minus l r =>
      match parity l, parity r with
      | Some p, Some q => if Bool.eqb p q then Some p else None
      | _,_ => None
      end
  | Times l r =>
      match parity l, parity r with
      | Some p, Some q => Some (xorb p q)
      | _,_ => None
      end
  | Opp a | Quot a _ _ => parity a
  | Magnitude a => option_map (fun _ => false) (parity a)
  | Outside => None
  end.
Definition odd e := match parity e with Some true => true | _ => false end.
Fixpoint diagonal (e : tree) : bool :=
  match e with
  | Plus l r => (matches true l r && odd l) || (diagonal l && diagonal r)
  | Minus l r => diagonal l && diagonal r
  | Times l r => diagonal l || diagonal r
  | Opp a | Magnitude a | Quot a _ _ => diagonal a
  | _ => false
  end.

Definition inspect e :=
  if fragment false e then Some (matches true e e, parity e, diagonal e)
  else None.
Definition strict e :=
  match inspect e with Some (true, Some true, true) => true | _ => false end.

Section Sound.
  Context {F : Type}.
  Variables literal capture divisor : nat -> F.
  Fixpoint denote (e : tree) : M.expr F :=
    match e with
    | A => M.X F | B => M.Y F
    | Lit n => M.Cst F (literal n)
    | Capture n => M.Cst F (capture n)
    | Plus l r => M.Add F (denote l) (denote r)
    | Minus l r => M.Add F (denote l) (M.Neg F (denote r))
    | Times l r => M.Mul F (denote l) (denote r)
    | Opp a => M.Neg F (denote a)
    | Magnitude a => M.Abs F (denote a)
    | Quot a k _ => M.Div F (denote a) (divisor k)
    | Outside => M.X F (* unreachable on acceptance *)
    end.

  Lemma exchange_ok : forall e f, matches true e f = true ->
    M.exch F (denote e) (denote f).
  Proof.
    induction e; destruct f; cbn; intro H; try discriminate;
      repeat rewrite orb_true_iff in H; repeat rewrite andb_true_iff in H;
      repeat match goal with
      | H : _ \/ _ |- _ => destruct H
      | H : _ /\ _ |- _ => destruct H
      | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H; subst
      end; eauto 5 using M.exch.
  Qed.

  Lemma parity_ok : forall e p, parity e = Some p -> M.par F (denote e) p.
  Proof.
    induction e; intros p H; cbn in *;
      repeat match type of H with
      | context [parity ?x] => destruct (parity x) as [[]|] eqn:?
      end; try discriminate; inversion H; subst; eauto 5 using M.par;
      exact (M.par_mul F _ _ _ _ (IHe1 _ eq_refl) (IHe2 _ eq_refl)).
  Qed.

  Lemma diagonal_ok : forall e, diagonal e = true -> M.zdiag F (denote e).
  Proof.
    induction e; cbn; intro H; try discriminate; try (constructor; auto; fail).
    - apply orb_true_iff in H as [P|S].
      + apply andb_true_iff in P as [E O]. apply M.zd_pair.
        * now apply exchange_ok.
        * apply parity_ok. unfold odd in O.
          destruct (parity e1) as [[]|]; congruence.
      + apply andb_true_iff in S. constructor 2; intuition.
    - apply andb_true_iff in H. apply M.zd_add; intuition auto using M.zd_neg.
    - apply orb_true_iff in H. intuition auto using M.zd_mul_l, M.zd_mul_r.
  Qed.

  Lemma sum_ok : forall e, fragment true e = true -> M.pfree F (denote e).
  Proof.
    induction e; cbn; intro H; try discriminate;
      repeat rewrite andb_true_iff in H; intuition auto using M.pfree.
  Qed.

  Lemma fragment_ok : forall e, fragment false e = true -> M.plain F (denote e).
  Proof.
    induction e; cbn; intro H; try discriminate;
      repeat rewrite andb_true_iff in H; intuition auto using M.plain, sum_ok, M.pf_neg.
    all: constructor.
  Qed.

  (* Exactly the premises of plain_antisymmetric_cell and plain_diagonal.
     Quantified over all trees and all interpretations of the scalar tokens. *)
  Theorem strict_sound : forall e, strict e = true ->
    M.exch F (denote e) (denote e) /\ M.par F (denote e) true /\
    M.zdiag F (denote e) /\ M.plain F (denote e).
  Proof.
    intros e H. unfold strict, inspect in H.
    destruct (fragment false e) eqn:P, (matches true e e) eqn:E,
             (parity e) as [[]|] eqn:S, (diagonal e) eqn:D;
      try discriminate. auto using exchange_ok, parity_ok, diagonal_ok, fragment_ok.
  Qed.
End Sound.
