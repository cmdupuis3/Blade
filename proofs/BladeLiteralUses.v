(* A literal-only prefix, followed by an arbitrary number of reads at
   arbitrary positions in the floating decision fragment. Unary signs
   are syntax, not parity. Source substitution is the specification, not
   the implementation: a local is resolved once and its tree is shared. *)
From Stdlib Require Import List Bool.
From Blade Require BladeLiteralDivisor BladeFloatDecision.
Import ListNotations.
Module L := BladeLiteralDivisor.
Module D := BladeFloatDecision.

Inductive expr :=
| Fixed (t : D.tree)
| Read (v : L.rhs)
| Unary (op : D.tree -> D.tree) (a : expr)
| Binary (op : D.tree -> D.tree -> D.tree) (a b : expr)
| Divide (a : expr) (d : L.rhs).

Fixpoint subst n v e :=
  match e with
  | Fixed t => Fixed t
  | Read u => Read (L.subst n v u)
  | Unary op a => Unary op (subst n v a)
  | Binary op a b => Binary op (subst n v a) (subst n v b)
  | Divide a d => Divide (subst n v a) (L.subst n v d)
  end.

Definition material t := Nat.iter (L.signs t) D.Opp (D.Lit (L.bits t)).
Definition read rho u :=
  match L.lookup rho u with Some t => material t | None => D.Outside end.

Theorem sign_retained : forall rho u t, L.lookup rho u = Some t ->
  read rho (L.Negative u) = D.Opp (read rho u).
Proof. intros. unfold read. cbn. now rewrite H. Qed.

Definition binding := (nat * L.rhs)%type.
Definition collect (rho : L.env) (bs : list binding) :=
  fold_left (fun r b => L.bind r (fst b) (snd b)) bs rho.
Definition inline_all (bs : list binding) e :=
  fold_right (fun b a => subst (fst b) (snd b) a) e bs.

Section Projection.
  Variable intern : nat -> nat -> nat.
  Fixpoint project rho e :=
    match e with
    | Fixed t => t
    | Read v => read rho v
    | Unary op a => op (project rho a)
    | Binary op a b => op (project rho a) (project rho b)
    | Divide a d => L.project intern rho (project rho a) d
    end.

  Theorem all_uses : forall rho n v e,
    project (L.bind rho n v) e = project rho (subst n v e).
  Proof.
    induction e; cbn; auto.
    - unfold read. now rewrite L.resolve_bind.
    - now rewrite IHe.
    - now rewrite IHe1,IHe2.
    - now rewrite IHe,L.inline_divisor.
  Qed.

  Theorem prefix_substitution : forall bs rho e,
    project (collect rho bs) e = project rho (inline_all bs e).
  Proof.
    induction bs as [|[n v] bs IH]; intros rho e; [reflexivity|].
    change (project (collect (L.bind rho n v) bs) e = project rho (subst n v (inline_all bs e))).
    now rewrite IH,all_uses.
  Qed.

  Theorem all_decisions : forall bs rho e,
    D.inspect (project (collect rho bs) e) = D.inspect (project rho (inline_all bs e)) /\
    D.strict (project (collect rho bs) e) = D.strict (project rho (inline_all bs e)).
  Proof. intros. rewrite prefix_substitution. auto. Qed.

  Theorem prefix_sound : forall (F : Type) (lit cap div : nat -> F) bs rho e,
    D.strict (project (collect rho bs) e) = true ->
    let t := D.denote lit cap div (project rho (inline_all bs e)) in
    D.M.exch F t t /\ D.M.par F t true /\ D.M.zdiag F t /\ D.M.plain F t.
  Proof. intros. rewrite prefix_substitution in H. now apply D.strict_sound. Qed.
End Projection.
