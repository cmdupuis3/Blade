(* Lowering.borrowWalk for IRForRange. The loop body uses the same
   summarized events every iteration. Branch decisions may vary.
   The shortcut on equal Dirty domains needs a scope condition. *)
From Stdlib Require Import List Bool Arith.
From Blade Require Import BladeBorrowExecution.

Definition below a b :=
  match a with
  | Off => True
  | Clean => b <> Off
  | Dirty => b = Dirty
  end.

Lemma join_below : forall a b c d,
  below a b -> below c d -> below (join_one a c) (join_one b d).
Proof. destruct a,b,c,d; cbn; intuition congruence. Qed.

Section Loop.
  Context {V X : Type} (reads : nat -> footprint).

  (* Ignore any error for the moment. Project the final facts of one
     walk to one borrower. No other borrower's state enters this map. *)
  Fixpoint step (b : nat) (p : @code V X) (s : status) :=
    match p with
    | Bind a => if Nat.eq_dec b a then Clean else s
    | Write u a _ => dirty_if s (affected (reads b) (if u then None else Some a))
    | Seq l r => step b r (step b l s)
    | Branch _ l r => join_one (step b l s) (step b r s)
    | _ => s
    end.

  Lemma projected : forall p d e,
    @check V X reads p d = Some e -> forall b, e b = step b p (d b).
  Proof.
    induction p; intros d e H a; cbn [check step] in *;
      try (inversion H; subst; reflexivity).
    - destruct (usable d b); inversion H; reflexivity.
    - destruct (usable d b); inversion H; reflexivity.
    - destruct (check reads p1 d) as [m|] eqn:E; [|discriminate].
      rewrite (IHp2 m _ H), (IHp1 _ _ E); reflexivity.
    - destruct (check reads p1 d) as [l|] eqn:L; [|discriminate].
      destruct (check reads p2 d) as [r|] eqn:R; [|discriminate].
      inversion H; subst. unfold join. now rewrite (IHp1 _ _ L), (IHp2 _ _ R).
  Qed.

  Lemma monotone : forall b p s t,
    below s t -> below (step b p s) (step b p t).
  Proof.
    intros b p; induction p; intros s t H; cbn [step]; try assumption.
    - destruct (Nat.eq_dec b b0); [discriminate|exact H].
    - destruct s,t,(affected _ _); cbn in *; intuition congruence.
    - now apply IHp2, IHp1.
    - apply join_below; auto.
  Qed.

  Lemma stays_live : forall b p s,
    s <> Off -> step b p s <> Off.
  Proof.
    intros b p; induction p; intros s H; cbn [step]; try assumption.
    - destruct (Nat.eq_dec b b0); congruence.
    - destruct s,(affected _ _); cbn; congruence.
    - now apply IHp2, IHp1.
    - specialize (IHp1 s H). destruct (step b p1 s), (step b p2 s); cbn; congruence.
  Qed.

  (* Active borrowers have just two possible statuses. A monotone
     function on these is idempotent, even if a rebind resets Dirty. *)
  Theorem live_fixed : forall b p s, s <> Off ->
    step b p (step b p s) = step b p s.
  Proof.
    intros b p s H.
    pose proof (monotone b p Clean Dirty (ltac:(discriminate))) as M.
    pose proof (stays_live b p Clean (ltac:(discriminate))) as L.
    destruct s; [contradiction| |];
      destruct (step b p Clean) eqn:C, (step b p Dirty) eqn:D;
      cbn in *; congruence.
  Qed.

  (* The checker uses only Dirty membership for acceptance. A loop
     must not turn an initially absent borrower into an escaping
     clean borrower that can become dirty on the next pass. *)
  Definition scope_ok p (d : facts) :=
    forall b, d b = Off -> step b p Off = Clean -> step b p Clean = Clean.

  Lemma stable_after_one : forall p d e,
    scope_ok p d -> check reads p d = Some e ->
    forall b, step b p (e b) = e b.
  Proof.
    intros p d e S H b. rewrite (projected _ _ _ H b).
    destruct (d b) eqn:D; [|apply live_fixed; discriminate|apply live_fixed; discriminate].
    destruct (step b p Off) eqn:E; [exact E|now apply S|].
    pose proof (monotone b p Off Dirty I) as M. rewrite E in M. exact M.
  Qed.

  Definition same_dirty (d e : facts) := forall b, d b = Dirty <-> e b = Dirty.


  Definition agrees (d e : facts) := forall b, d b = e b.
  Lemma agrees_usable : forall d e, agrees d e -> forall b, usable d b = usable e b.
  Proof. intros d e H b; unfold usable; now rewrite H. Qed.

  Lemma replay : forall p d e f,
    @check V X reads p d = Some e -> agrees d f ->
    exists g, check reads p f = Some g /\ agrees e g.
  Proof.
    induction p; intros d e f H A; cbn [check] in *.
    - inversion H; subst; eauto.
    - inversion H; subst. eexists; split; [reflexivity|].
      intro x; unfold update. rewrite A. reflexivity.
    - inversion H; subst. eexists; split; [reflexivity|].
      intro x; unfold mark. rewrite A. reflexivity.
    - rewrite <- (agrees_usable _ _ A). destruct (usable d b); inversion H; subst; eauto.
    - rewrite <- (agrees_usable _ _ A). destruct (usable d b); inversion H; subst; eauto.
    - inversion H; subst; eauto.
    - destruct (check reads p1 d) as [m|] eqn:L; [|discriminate].
      destruct (IHp1 _ _ _ L A) as [n [E B]]. rewrite E. now apply (IHp2 _ _ _ H B).
    - destruct (check reads p1 d) as [m|] eqn:L; [|discriminate].
      destruct (check reads p2 d) as [n|] eqn:R; [|discriminate]. inversion H; subst.
      destruct (IHp1 _ _ _ L A) as [x [P B]]. destruct (IHp2 _ _ _ R A) as [y [Q C]].
      rewrite P,Q. eexists; split; [reflexivity|]. intro b; unfold join.
      now rewrite B, C.
  Qed.

  (* The skip-second-walk optimization is justified in particular when
     the set of live IDs is stable. In general new lexical binders need
     separate evidence that no earlier write reaches them before bind. *)
  Definition stable_live (d e : facts) := forall b, d b = Off <-> e b = Off.

  Theorem shortcut : forall p d e,
    @check V X reads p d = Some e -> stable_live d e -> same_dirty d e ->
    exists f, check reads p e = Some f /\ agrees e f.
  Proof.
    intros p d e H L D. apply (replay _ _ _ _ H). intro b.
    specialize (L b). specialize (D b). destruct (d b), (e b); intuition congruence.
  Qed.

  Theorem two_walks : forall p d e f,
    scope_ok p d -> check reads p d = Some e -> check reads p e = Some f ->
    agrees e f.
  Proof.
    intros p d e f S H K b. rewrite (projected _ _ _ K), (stable_after_one _ _ _ S H).
    reflexivity.
  Qed.

  (* A fresh path selection for each iteration. Both arms enter check,
     so selecting a different path cannot change its result. *)
  Fixpoint choose (path : nat -> bool) n (p : @code V X) :=
    match p with
    | Seq l r => Seq (choose path (2*n+1) l) (choose path (2*n+2) r)
    | Branch _ l r => Branch (path n) (choose path (2*n+1) l) (choose path (2*n+2) r)
    | _ => p
    end.

  Lemma check_choose : forall p path n d,
    check reads (choose path n p) d = check reads p d.
  Proof.
    induction p; intros path n d; cbn [check choose]; try reflexivity.
    - rewrite IHp1. destruct (check reads p1 d); auto.
    - now rewrite IHp1, IHp2.
  Qed.

  Fixpoint unroll (p : @code V X) (paths : list (nat -> bool)) :=
    match paths with
    | nil => Skip
    | path :: rest => Seq (choose path 0 p) (unroll p rest)
    end.

  Lemma iterate_fixed : forall (p : @code V X) e f,
    check reads p e = Some f -> agrees e f ->
    forall paths d, agrees e d ->
    exists g, check reads (unroll p paths) d = Some g /\ agrees e g.
  Proof.
    intros p e f H A paths; induction paths as [|path paths IH]; intros d D.
    - exists d; auto.
    - cbn [unroll check]. rewrite check_choose.
      destruct (replay _ _ _ _ H D) as [g [G E]]. rewrite G. apply IH.
      intro b; rewrite A, E; reflexivity.
  Qed.

  (* The caller can use the compiler's second walk or shortcut above.
     The joined postcondition covers zero iterations as well. *)
  Theorem loop_simulation : forall (zero : V) (layout : nat -> @M.descriptor X V) cell,
    (forall b (m n : nat -> V), (forall a, m a = n a) -> forall k, cell b m k = cell b n k) ->
    forall (p : @code V X) d e f,
    check reads p d = Some e -> check reads p e = Some f -> agrees e f ->
    forall paths s t left right,
    simulation zero layout reads cell d s t ->
    simulation zero layout reads cell (join d (join e f))
      (run zero layout reads cell left (unroll p paths) s)
      (run zero layout reads cell right (unroll p paths) t).
  Proof.
    intros zero layout cell R p d e f H K A [|path paths] s t left right S.
    - destruct S as [L [B E]]. split; [now apply valid_join_l|].
      split; [now apply valid_join_l|exact E].
    - destruct (iterate_fixed _ _ _ K A paths e (fun b => eq_refl)) as [g [G E]].
      assert (C : check reads (unroll p (path::paths)) d = Some g).
      { cbn [unroll check]. now rewrite check_choose, H. }
      destruct (checked_execution zero layout reads cell R _ _ _ s t left right C S)
        as [L [B O]].
      split.
      + apply valid_join_r, valid_join_l. intro b. rewrite E. apply L.
      + split; [|exact O]. apply valid_join_r, valid_join_l. intro b. rewrite E. apply B.
  Qed.
End Loop.

(* The compiler skips the second walk if no dirty keys changed. For
   arbitrary events this needs a scoping argument. This example uses
   borrower 0 BEFORE it is bound. It is not a Blade source program. *)
Definition unscoped : @code nat unit :=
  Seq (Write false 0 5) (Seq (Use 0 tt) (Bind 0)).

Example dirty_domain_alone_insufficient :
  exists e, check demo_reads unscoped empty = Some e /\
    same_dirty empty e /\ check demo_reads unscoped e = None.
Proof.
  eexists; split; [reflexivity|]. split; [|reflexivity].
  intro b. unfold empty, update, mark. destruct (Nat.eq_dec b 0);
    cbn [dirty_if]; split; discriminate.
Qed.

(* A well-scoped loop over an outer borrower. The cross-iteration
   conflict is invisible in the first pass and caught in the second. *)
Example second_walk_needed :
  let body : @code nat unit := Seq (Use 0 tt) (Write false 0 5) in
  exists e, check demo_reads body (update empty 0 Clean) = Some e /\
            check demo_reads body e = None.
Proof. eexists; split; reflexivity. Qed.
