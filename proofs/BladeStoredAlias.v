(* TypeCheck.storedAliasWriteProof on one module with unique names.
   Each row has a unique key, even a statement with no bound name.
   Edges point from a declaration to the top-level declarations it
   references. hazard is the assigns-or-foreign bit. A row here has
   at most one binder. Seeding a call also includes its backward reach. *)
From Stdlib Require Import List Arith Bool Lia.
From Blade Require Import BladeBorrowIR BladeBorrowExecution.
Import ListNotations.

Section Stored.
  Variable rows : list nat.
  Variable dependencies : edges.
  Variable hazard : nat -> bool.
  Variable root : nat.
  Variable via_call : bool.
  Variable seeds : list nat.

  Definition users := reverse_on rows dependencies.
  Definition back := if via_call then close dependencies [root] (length rows) else [].
  Definition members := close users (seeds ++ back) (length rows).
  Definition writers := close users (filter hazard rows) (length rows).
  Definition touches d := existsb (fun r => member r members) (dependencies d).
  Definition offender d := (member d back || touches d) && member d writers.
  Definition accepts_alias imported :=
    negb imported &&
    (if via_call then closed dependencies back else true) &&
    closed users members && closed users writers &&
    negb (existsb offender rows).

  Definition in_reach d := via_call = true /\ reaches dependencies [root] d.
  Definition in_class x := reaches users (seeds ++ back) x.
  Definition may_write d := reaches users (filter hazard rows) d.

  Lemma backward_complete : forall d,
    (if via_call then closed dependencies back else true) = true ->
    (In d back <-> in_reach d).
  Proof.
    unfold back, in_reach. destruct via_call; intros d H.
    - rewrite (worklist_exact _ _ _ H); tauto.
    - simpl. intuition discriminate.
  Qed.

  Theorem alias_criterion : forall imported, accepts_alias imported = true ->
    imported = false /\
    forall d, In d rows -> may_write d ->
      ~ in_reach d /\ forall x, In x (dependencies d) -> ~ in_class x.
  Proof.
    intros imported H. unfold accepts_alias in H.
    repeat rewrite andb_true_iff in H. repeat rewrite negb_true_iff in H.
    destruct H as [[[[I B] M] W] N]. split; [exact I|].
    intros d D R.
    assert (O : offender d = false).
    { destruct (offender d) eqn:E; [|reflexivity].
      assert (A : existsb offender rows = true) by (apply existsb_exists; exists d; auto).
      congruence. }
    assert (U : member d writers = true).
    { apply member_iff. unfold writers in *. now apply (worklist_exact _ _ _ W). }
    unfold offender in O. rewrite U, andb_true_r in O. apply orb_false_iff in O as [L F].
    split.
    - intro P. apply (backward_complete _ B) in P. apply member_iff in P. congruence.
    - intros x X C. assert (T : touches d = true).
      { unfold touches. apply existsb_exists. exists x; split; [assumption|].
        apply member_iff. unfold members in *. now apply (worklist_exact _ _ _ M). }
      congruence.
  Qed.

  (* The residual source obligation is coverage: every write to the
     stored root has to be represented by a writing declaration that
     either occurs in the root's reach or touches a member. *)
  Variable writes : nat -> nat -> Prop.
  Hypothesis coverage : forall d a, writes d a -> in_class a ->
    In d rows /\ may_write d /\
    (in_reach d \/ exists x, In x (dependencies d) /\ in_class x).

  Theorem class_stable : forall imported, accepts_alias imported = true ->
    forall d a, writes d a -> ~ in_class a.
  Proof.
    intros i H d a W C. destruct (coverage _ _ W C) as [D [R E]].
    destruct (proj2 (alias_criterion i H) d D R) as [N F].
    destruct E as [E|[x [X K]]]; [contradiction|exact (F x X K)].
  Qed.

  Definition apply_writes (events : list (nat * nat * nat)) (m : nat -> nat) :=
    fold_left (fun s e => M.write_store s (snd (fst e)) (snd e)) events m.

  Theorem stored_read_preserved : forall imported, accepts_alias imported = true ->
    forall events, Forall (fun e => writes (fst (fst e)) (snd (fst e))) events ->
    forall a, In a seeds -> forall m, apply_writes events m a = m a.
  Proof.
    intros i H events A a B. induction A as [|[[d x] v] events W _ IH]; intros m.
    - reflexivity.
    - unfold apply_writes in *. cbn [fold_left fst snd] in *.
      rewrite IH. unfold M.write_store. destruct (Nat.eq_dec a x) as [->|]; [|reflexivity].
      exfalso. apply (class_stable _ H d x W). apply Seed, in_or_app. now left.
  Qed.
End Stored.
