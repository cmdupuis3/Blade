(* Range-loop correspondence with fresh lexical locals. A loop can
   change Live even when the dirty set is unchanged. Only a borrower
   used before a dominating bind has to be live at entry. *)
From Stdlib Require Import List Arith Bool.
From Blade Require Import BladeBorrowExecution BladeBorrowLoop.
Import ListNotations.

Section Scope.
  Context {V X : Type} (reads : nat -> footprint).

  Fixpoint defines (p : @code V X) b :=
    match p with
    | Bind a => Nat.eqb b a
    | Seq l r => defines l b || defines r b
    | Branch _ l r => defines l b && defines r b
    | _ => false
    end.

  Fixpoint needs (p : @code V X) b :=
    match p with
    | Use a _ | Snapshot a => Nat.eqb b a
    | Seq l r => needs l b || (negb (defines l b) && needs r b)
    | Branch _ l r => needs l b || needs r b
    | _ => false
    end.

  Definition scoped (d : facts) p := forall b, needs p b = true -> d b <> Off.

  Lemma defined_forgets : forall p b s t, defines p b = true ->
    step reads b p s = step reads b p t.
  Proof.
    induction p; intros a s t H; cbn [defines step] in *; try discriminate.
    - apply Nat.eqb_eq in H. destruct (Nat.eq_dec a b); congruence.
    - apply orb_true_iff in H as [L|R].
      + now rewrite (IHp1 _ s t L).
      + now apply IHp2.
    - apply andb_true_iff in H as [L R].
      now rewrite (IHp1 _ s t L), (IHp2 _ s t R).
  Qed.

  Lemma replay_scoped : forall (p : @code V X) d e (f : facts),
    check reads p d = Some e ->
    (forall b, needs p b = true -> below (f b) (d b)) ->
    exists g, check reads p f = Some g.
  Proof.
    induction p; intros d e f H A; cbn [check needs defines] in *; try (eexists; reflexivity).
    - specialize (A b (Nat.eqb_refl _)). unfold usable in *.
      destruct (f b), (d b); cbn in *; try discriminate; eauto.
    - specialize (A b (Nat.eqb_refl _)). unfold usable in *.
      destruct (f b), (d b); cbn in *; try discriminate; eauto.
    - destruct (check reads p1 d) as [m|] eqn:L; [|discriminate].
      destruct (IHp1 d m f L) as [n N].
      { intros b B. apply A. now rewrite B. }
      rewrite N. apply (IHp2 m e n H). intros b B.
      rewrite (projected reads _ _ _ N), (projected reads _ _ _ L).
      destruct (defines p1 b) eqn:D.
      + rewrite (defined_forgets p1 b (f b) (d b) D).
        destruct (step _ _ _ _); cbn; auto; discriminate.
      + apply monotone, A. rewrite D,B. now destruct (needs p1 b).
    - destruct (check reads p1 d) as [m|] eqn:L; [|discriminate].
      destruct (check reads p2 d) as [n|] eqn:R; [|discriminate].
      destruct (IHp1 _ _ f L) as [x P].
      { intros b B. apply A. now rewrite B. }
      destruct (IHp2 _ _ f R) as [y Q].
      { intros b B. apply A. now rewrite B, orb_true_r. }
      rewrite P,Q. eauto.
  Qed.

  Definition outer (d a b : facts) := forall i, d i <> Off -> a i = b i.

  Lemma scoped_pass : forall p d e a,
    scoped d p -> check reads p e <> None -> outer d e a ->
    exists b, check reads p a = Some b.
  Proof.
    intros p d e a S H E. destruct (check reads p e) as [f|] eqn:C; [|contradiction].
    apply (replay_scoped _ _ _ _ C). intros i N. rewrite <- E by now apply S.
    destruct (e i); cbn; auto; discriminate.
  Qed.

  (* The exact predicate of IRForRange. A pass which would hit is
     represented by None. Equal dirty domains skip the second pass. *)
  Definition range_ok (p : @code V X) d e f :=
    check reads p d = Some e /\
    ((same_dirty d e /\ f = e) \/
     (~ same_dirty d e /\ check reads p e = Some f)).

  Theorem next_pass : forall p d e f,
    scoped d p -> range_ok p d e f -> check reads p e <> None.
  Proof.
    intros p d e f S [H [[D _]|[_ K]]]; [|congruence].
    assert (E : outer d d e).
    { intros b L. specialize (D b).
      assert (U : e b <> Off) by (rewrite (projected reads _ _ _ H); now apply stays_live).
      destruct (d b),(e b); intuition congruence. }
    destruct (scoped_pass p d d e S (ltac:(congruence)) E) as [g G]. congruence.
  Qed.

  Lemma unroll_outer : forall p d e,
    scoped d p -> check reads p d = Some e -> check reads p e <> None ->
    forall paths a, outer d e a ->
      exists b, check reads (unroll p paths) a = Some b /\ outer d e b.
  Proof.
    intros p d e S H K paths. induction paths as [|path paths IH]; intros a E.
    - exists a; auto.
    - destruct (scoped_pass p d e a S K E) as [b C].
      cbn [unroll check]. rewrite check_choose, C. apply IH.
      intros i L. rewrite (projected reads _ _ _ C), <- E by assumption.
      rewrite (projected reads _ _ _ H). symmetry. now apply live_fixed.
  Qed.

  Lemma join_covers : forall a b c, below a (join_one a (join_one b c)) /\
                                      below b (join_one a (join_one b c)).
  Proof. destruct a,b,c; cbn; intuition congruence. Qed.

  (* An arbitrary continuation may read any outer borrower and introduce
     its own locals. It may not observe a previous iteration's private
     locals without binding them. No requirement on their final status. *)
  Theorem range_continuation : forall p d e f tail g,
    scoped d p -> scoped d tail -> range_ok p d e f ->
    check reads tail (join d (join e f)) = Some g ->
    forall paths, exists h, check reads (Seq (unroll p paths) tail) d = Some h.
  Proof.
    intros p d e f tail g S T R K paths.
    pose proof (next_pass _ _ _ _ S R) as U. destruct R as [H _].
    destruct paths as [|path paths].
    - cbn [check unroll]. apply (replay_scoped _ _ _ _ K).
      intros b _. apply join_covers.
    - cbn [check unroll]. rewrite check_choose,H.
      destruct (unroll_outer p d e S H U paths e (fun _ _ => eq_refl)) as [a [C E]].
      rewrite C. apply (replay_scoped _ _ _ _ K).
      intros b N. rewrite <- E by now apply T. apply join_covers.
  Qed.

  Theorem scoped_range_elimination : forall (zero : V) (layout : nat -> @M.descriptor X V) cell,
    (forall b (m n : nat -> V), (forall a, m a = n a) -> forall k, cell b m k = cell b n k) ->
    forall (prefix : @code V X) p d e f tail g,
    check reads prefix empty = Some d ->
    scoped d p -> scoped d tail -> range_ok p d e f ->
    check reads tail (join d (join e f)) = Some g ->
    forall paths m left right,
    let prog := Seq prefix (Seq (unroll p paths) tail) in
    visible_state (run zero layout reads cell left prog (initial m)) =
    visible_state (run zero layout reads cell right prog (initial m)).
  Proof.
    intros zero layout cell E prefix p d e f tail g P S T R K paths m left right prog.
    destruct (range_continuation _ _ _ _ _ _ S T R K paths) as [h C].
    apply (borrow_elimination zero layout reads cell E _ _ h).
    unfold prog. cbn [check]. now rewrite P.
  Qed.
End Scope.

(* Executable decision on a finite universe of borrower IDs. Only
   Bind can introduce a previously absent ID. *)
Section Decision.
  Context {V X : Type} (reads : nat -> footprint).
  Fixpoint binders (p : @code V X) :=
    match p with
    | Bind b => [b]
    | Seq l r | Branch _ l r => binders l ++ binders r
    | _ => []
    end.

  Lemma off_unchanged : forall p b, ~ In b (binders p) ->
    step reads b p Off = Off.
  Proof.
    induction p; intros a H; cbn [step binders] in *; try reflexivity.
    - destruct (Nat.eq_dec a b); [exfalso; apply H; left; congruence|reflexivity].
    - rewrite in_app_iff in H. rewrite IHp1 by tauto. apply IHp2. tauto.
    - rewrite in_app_iff in H. rewrite IHp1, IHp2 by tauto. reflexivity.
  Qed.

  Definition dirty_bit s := match s with Dirty => true | _ => false end.
  Definition shortcut_test domain (d e : facts) :=
    forallb (fun b => Bool.eqb (dirty_bit (d b)) (dirty_bit (e b))) domain.
  Definition decide_range domain (p : @code V X) d :=
    match check reads p d with
    | None => None
    | Some e =>
        let last := if shortcut_test domain d e then Some e else check reads p e in
        match last with
        | Some f => Some (join d (join e f))
        | None => None
        end
    end.

  Lemma shortcut_test_spec : forall domain p d e,
    check reads p d = Some e ->
    (forall b, ~ In b domain -> d b = Off /\ ~ In b (binders p)) ->
    (shortcut_test domain d e = true <-> same_dirty d e).
  Proof.
    intros domain p d e H S. unfold shortcut_test, same_dirty. rewrite forallb_forall.
    split.
    - intros L b. destruct (in_dec Nat.eq_dec b domain) as [I|N].
      + specialize (L b I). destruct (d b),(e b); cbn in *; intuition congruence.
      + destruct (S b N) as [D B]. rewrite (projected reads _ _ _ H), D, off_unchanged by auto.
        tauto.
    - intros A b _. specialize (A b). destruct (d b),(e b); cbn; intuition congruence.
  Qed.

  Theorem decision_exact : forall domain p d out,
    (forall b, ~ In b domain -> d b = Off /\ ~ In b (binders p)) ->
    (decide_range domain p d = Some out <->
      exists e f, range_ok reads p d e f /\ out = join d (join e f)).
  Proof.
    intros domain p d out S. unfold decide_range, range_ok.
    destruct (check reads p d) as [e|] eqn:H.
    - pose proof (shortcut_test_spec domain p d e H S) as A.
      destruct (shortcut_test domain d e) eqn:T.
      + split.
        * intro E. inversion E; subst. exists e,e. intuition.
        * intros [x [y [[E K] R]]]. inversion E; subst.
          destruct K as [[_ ->]|[N _]]; [reflexivity|tauto].
      + split.
        * destruct (check reads p e) as [f|] eqn:K; [|discriminate].
          intro E. inversion E; subst. exists e,f. intuition congruence.
        * intros [x [y [[E K] R]]]. inversion E; subst.
          destruct K as [[D _]|[_ K]]; [intuition congruence|now rewrite K].
    - split; [discriminate|intros [x [y [[E _] _]]]; discriminate].
  Qed.
End Decision.
