(* A checker step is classified AFTER checking shape, axes and static counts.
   Pass requires that the very same typed operand is returned. A snapshot,
   retyping or arbitrary simplification cannot supply this evidence. *)
From Stdlib Require Import List Bool.
From Blade Require Import BladeStructuralCalls BladeSharedTransform BladeStructuralAB BladeViewAlias.
Import ListNotations.

Inductive stage := Pass | Keep (o : op) | Boundary.
Definition exchange c :=
  match c with Sym => Pass | Anti => Keep Neg | Herm => Keep Conj end.
Definition replicate n := match n with 1 => Pass | _ => Boundary end.

Fixpoint project (steps : list stage) : option (list op) :=
  match steps with
  | [] => Some []
  | Pass :: rest => project rest
  | Keep o :: rest => option_map (cons o) (project rest)
  | Boundary :: _ => None
  end.

Theorem exchange_action : forall c rank,
  option_map (fun w => snd (summarize rank w)) (project [exchange c]) =
  Some (mirror c).
Proof. destruct c; reflexivity. Qed.

Theorem singleton_only : forall n, project [replicate n] = Some [] <-> n = 1.
Proof. intros [|[|n]]; cbn; split; congruence. Qed.

(* Arbitrary interleavings. In particular an unsupported operation anywhere
   remains a boundary, even when surrounded by pass-through steps. *)
Definition residual s := match s with Pass => false | _ => true end.
Theorem erase : forall steps, project steps = project (filter residual steps).
Proof. induction steps as [|[|o|] rest IH]; cbn; congruence. Qed.

Theorem boundary : forall pre post, project (pre ++ Boundary :: post) = None.
Proof. induction pre as [|[|o|] rest IH]; cbn; intros; auto. now rewrite IH. Qed.

Definition checked_link n stable steps :=
  match project steps with
  | Some w => Link n stable w
  | None => Link n false []
  end.

Theorem copy_guard : forall steps n stable x bs,
  project steps = Some [] ->
  (exists y, resolve x (checked_link n stable steps :: bs) = Some y) <->
  stable = true /\ forallb certified bs = true.
Proof.
  intros. rewrite resolve_guard. unfold checked_link. rewrite H.
  apply andb_true_iff.
Qed.

Theorem erased_partition : forall steps rank before after x n bs y z suffix,
  project steps = Some [] ->
  resolve x bs = Some y ->
  resolve x (checked_link n true steps :: bs) = Some z ->
  labels rank (before ++ Some (extend z suffix) :: after) =
  labels rank (before ++ Some (extend y suffix) :: after).
Proof.
  intros. unfold checked_link in *. rewrite H in H1.
  eapply alias_partition; eassumption.
Qed.

Section Evaluation.
  Context {V B : Type} (neg conj : V -> V).
  Hypothesis neg2 : forall x, neg (neg x) = x.
  Hypothesis conj2 : forall x, conj (conj x) = x.
  Hypothesis commute : forall x, neg (conj x) = conj (neg x).
  Variable rank : nat.
  Variable cells : root -> nat -> list nat -> option V.
  Variable coord : nat -> nat -> nat.
  Variable kernel : option V -> option V -> B.

  Theorem erased_canonical : forall steps n x y suffix other eligible i j,
    project steps = Some [] ->
    resolve x [checked_link n true steps] = Some y ->
    let a := extend y suffix in let b := extend x suffix in
    layoutA rank eligible a other = layoutA rank eligible b other /\
    canonicalA neg conj rank cells coord kernel eligible a other i j =
    canonicalA neg conj rank cells coord kernel eligible b other i j.
  Proof.
    intros steps n x y suffix other eligible i j P R a b.
    apply (substituteA neg conj neg2 conj2 commute); [|reflexivity].
    unfold checked_link in R. rewrite P in R. cbn in R. inversion R; subst.
    unfold a,b,bind_view,extend,key. cbn. now rewrite app_nil_r.
  Qed.
End Evaluation.
