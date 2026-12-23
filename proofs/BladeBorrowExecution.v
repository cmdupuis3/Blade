(* P2. Simulation at the boundary of Lowering.judgeBorrows. The input
   already names the borrowers and the roots reached via aliases,
   captures and calls. We model Live, the domain of Dirty and the presence
   of a hit, omitting diagnostic provenance. *)
From Stdlib Require Import List Arith Bool Lia.
From Blade Require BladeMaterialization.
Module M := BladeMaterialization.
Import ListNotations.

Inductive status := Off | Clean | Dirty.
Definition facts := nat -> status.
Definition update {T} (f : nat -> T) x v y :=
  if Nat.eq_dec y x then v else f y.

Definition join_one a b :=
  match a, b with
  | Dirty, _ | _, Dirty => Dirty
  | Clean, _ | _, Clean => Clean
  | _, _ => Off
  end.
Definition join (a b : facts) : facts := fun x => join_one (a x) (b x).

(* A known write affects the reverse readers of that root and every
   ReadsAnything borrower. An unknown write affects all live borrowers.
   Several roots may be written by sequencing these events. *)
Inductive footprint := AllRoots | Roots (rs : list nat).
Definition affected reads (target : option nat) :=
  match reads, target with
  | Roots rs, Some r => existsb (Nat.eqb r) rs
  | _, _ => true
  end.

Definition dirty_if (s : status) (hit : bool) :=
  match s with Off => Off | _ => if hit then Dirty else s end.
Definition mark (reads : nat -> footprint) (s : facts) target : facts :=
  fun b => dirty_if (s b) (affected (reads b) target).
Definition usable (s : facts) b := match s b with Dirty => false | _ => true end.

Section Execution.
  Context {V X : Type}.
  Variable zero : V.
  Variable layout : nat -> @M.descriptor X V.
  Variable reads : nat -> footprint.

  (* Make the data dependency explicit. The cell function receives only
     the roots in the footprint. A root may itself encode a whole pool.
     No assumption of temporal stability or an immutable old store. *)
  Definition restrict (r : footprint) (m : nat -> V) : nat -> V :=
    match r with
    | AllRoots => m
    | Roots rs => fun a => if existsb (Nat.eqb a) rs then m a else zero
    end.
  Variable cell : nat -> (nat -> V) -> nat -> V.
  Definition produce b m := cell b (restrict (reads b) m).
  Definition size b := M.slot_count (layout b).
  Definition pack b m := M.buffer (size b) (produce b m).
  Definition unpack b (buf : list V) := M.reconstruct zero (layout b) (fun k => nth k buf zero).
  Definition live b m := M.reconstruct zero (layout b) (produce b m).

  Lemma read_pack : forall b m x, unpack b (pack b m) x = live b m x.
  Proof. intros; apply M.packed_read_equals_virtual. Qed.

  (* Cell functions are extensional in their backing reads. This is a
     local congruence premise, also satisfied by M.eval_scalar trees. *)
  Hypothesis respects : forall b (m n : nat -> V),
    (forall a, m a = n a) -> forall k, cell b m k = cell b n k.

  Lemma unaffected : forall b m address value,
    affected (reads b) (Some address) = false ->
    forall x, live b (M.write_store m address value) x = live b m x.
  Proof.
    intros b m address value H x.
    assert (E : forall a, restrict (reads b) (M.write_store m address value) a =
                          restrict (reads b) m a).
    { intros a. destruct (reads b) as [|rs]; [discriminate|].
      cbn [restrict affected] in *. unfold M.write_store.
      destruct (Nat.eq_dec a address) as [->|N]; [now rewrite H|reflexivity]. }
    unfold live, M.reconstruct, produce.
    destruct (M.locate (layout b) x) as [[k f]|]; [f_equal; now apply respects|reflexivity].
  Qed.

  (* One cache per deferred binder. None recomputes at use time.
     A snapshot is an independent finite list. Slots counts payload
     writes, including rebindings, without estimating an allocator. *)
  Record state := State {
    memory : nat -> V;
    cache : nat -> option (list V);
    frozen : nat -> list V;
    outputs : list V;
    slots : nat
  }.
  Definition current (s : state) b :=
    match cache s b with
    | Some buf => unpack b buf
    | None => live b (memory s)
    end.

  Definition matching s b := forall x, current s b x = live b (memory s) x.
  Definition valid (d : facts) s := forall b,
    match d b with
    | Off => cache s b = None
    | Clean => matching s b
    | Dirty => True
    end.
  Definition visible_state s := (memory s, frozen s, outputs s).
  Definition simulation d s t :=
    valid d s /\ valid d t /\ visible_state s = visible_state t.

  Lemma usable_read : forall d s b, valid d s -> usable d b = true -> matching s b.
  Proof.
    intros d s b H U. specialize (H b). unfold usable in U.
    destruct (d b); [intros x; unfold current; now rewrite H|exact H|discriminate].
  Qed.

  Lemma valid_join_l : forall d e s, valid d s -> valid (join d e) s.
  Proof.
    intros d e s H b. specialize (H b). unfold join.
    destruct (d b), (e b); simpl; auto;
      intros x; unfold current; now rewrite H.
  Qed.

  Lemma valid_join_r : forall d e s, valid e s -> valid (join d e) s.
  Proof.
    intros d e s H b. specialize (H b). unfold join.
    destruct (d b), (e b); simpl; auto;
      intros x; unfold current; now rewrite H.
  Qed.

  Definition bind (keep : bool) b s :=
    State (memory s) (update (cache s) b (if keep then Some (pack b (memory s)) else None))
      (frozen s) (outputs s) (slots s + if keep then size b else 0).

  Lemma valid_bind : forall d s keep b, valid d s ->
    valid (update d b Clean) (bind keep b s).
  Proof.
    intros d s keep b H a. specialize (H a).
    unfold matching, current, bind, update in *; cbn [cache memory].
    destruct (Nat.eq_dec a b) as [->|N]; [|exact H].
    intros x. destruct keep; [apply read_pack|reflexivity].
  Qed.

  Definition write address value s :=
    State (M.write_store (memory s) address value) (cache s) (frozen s) (outputs s) (slots s).

  Lemma valid_write : forall d s (unknown : bool) address value, valid d s ->
    valid (mark reads d (if unknown then None else Some address)) (write address value s).
  Proof.
    intros d s unknown address value H b. specialize (H b).
    unfold mark. destruct (d b); [exact H| |unfold dirty_if; destruct (affected _ _); exact I].
    cbn [dirty_if]. destruct (affected _ _) eqn:E; [exact I|].
    destruct unknown; [destruct (reads b); discriminate|].
    intros x. specialize (H x). unfold current, write in *; cbn [cache memory].
    destruct (cache s b); [rewrite H; symmetry; now apply unaffected|reflexivity].
  Qed.

  (* Snapshot consumes the deferred source, leaving the original
     borrower and its invalidation state intact. *)
  Definition save b s :=
    State (memory s) (cache s) (update (frozen s) b (pack b (memory s)))
      (outputs s) (slots s + size b).
  Definition emit v s :=
    State (memory s) (cache s) (frozen s) (v :: outputs s) (slots s).

  Inductive code :=
  | Skip | Bind (b : nat) | Write (unknown : bool) (address : nat) (v : V)
  | Use (b : nat) (x : X) | Snapshot (b : nat) | Saved (b : nat) (x : X)
  | Seq (first second : code) | Branch (taken : bool) (yes no : code).

  Fixpoint check (p : code) (d : facts) : option facts :=
    match p with
    | Skip | Saved _ _ => Some d
    | Bind b => Some (update d b Clean)
    | Write unknown a _ => Some (mark reads d (if unknown then None else Some a))
    | Use b _ | Snapshot b => if usable d b then Some d else None
    | Seq l r => match check l d with Some e => check r e | None => None end
    | Branch _ l r =>
      match check l d, check r d with
      | Some e, Some f => Some (join e f)
      | _, _ => None
      end
    end.

  Fixpoint run (keep : nat -> bool) (p : code) (s : state) : state :=
    match p with
    | Skip => s
    | Bind b => bind (keep b) b s
    | Write _ a v => write a v s
    | Use b x => emit (current s b x) s
    | Snapshot b => save b s
    | Saved b x => emit (unpack b (frozen s b) x) s
    | Seq l r => run keep r (run keep l s)
    | Branch taken l r => if taken then run keep l s else run keep r s
    end.

  Lemma sim_emit : forall d s t v w,
    simulation d s t -> v = w -> simulation d (emit v s) (emit w t).
  Proof.
    intros d s t v w [A [B H]] ->. split; [exact A|]. split; [exact B|].
    unfold visible_state in *. inversion H. cbn [emit memory frozen outputs].
    now rewrite H1, H2, H3.
  Qed.

  Theorem checked_execution : forall p d e s t left right,
    check p d = Some e -> simulation d s t ->
    simulation e (run left p s) (run right p t).
  Proof.
    induction p as [|b|u a v|b x|b|b x|l IHl r IHr|c l IHl r IHr];
      intros d e s t left right H S; cbn [check run] in *.
    - inversion H; subst; assumption.
    - inversion H; subst. destruct S as [A [B K]].
      split; [now apply valid_bind|]. split; [now apply valid_bind|exact K].
    - inversion H; subst. destruct S as [A [B K]].
      split; [now apply valid_write|]. split; [now apply valid_write|].
      unfold visible_state in *. cbn [write memory frozen outputs]. congruence.
    - destruct (usable d b) eqn:U; [|discriminate]. inversion H; subst.
      apply sim_emit; [exact S|]. destruct S as [A [B K]].
      rewrite (usable_read _ s b A U x), (usable_read _ t b B U x).
      unfold visible_state in K. congruence.
    - destruct (usable d b); [|discriminate]. inversion H; subst.
      destruct S as [A [B K]]. split; [exact A|]. split; [exact B|].
      unfold visible_state in *. cbn [save memory frozen outputs]. congruence.
    - inversion H; subst. apply sim_emit; [exact S|].
      destruct S as [_ [_ K]]. unfold visible_state in K. congruence.
    - destruct (check l d) as [m|] eqn:L; [|discriminate].
      eapply IHr; [exact H|]. eapply IHl; eauto.
    - destruct (check l d) as [m|] eqn:L; [|discriminate].
      destruct (check r d) as [n|] eqn:R; [|discriminate]. inversion H; subst.
      destruct c.
      + destruct (IHl _ _ s t left right L S) as [A [B K]].
        split; [now apply valid_join_l|]. split; [now apply valid_join_l|exact K].
      + destruct (IHr _ _ s t left right R S) as [A [B K]].
        split; [now apply valid_join_r|]. split; [now apply valid_join_r|exact K].
  Qed.

  Definition initial m := State m (fun _ => None) (fun _ => []) [] 0.
  Definition empty : facts := fun _ => Off.

  Corollary borrow_elimination : forall p m e left right,
    check p empty = Some e ->
    visible_state (run left p (initial m)) = visible_state (run right p (initial m)).
  Proof.
    intros p m e left right H.
    assert (S : simulation empty (initial m) (initial m)).
    { split; [intros b; reflexivity|]. split; [intros b; reflexivity|reflexivity]. }
    exact (proj2 (proj2 (checked_execution p _ _ _ _ left right H S))).
  Qed.

  (* Account for the actual finite materializations along the executed
     path. Explicit detached snapshots always pay for their own slots. *)
  Fixpoint traffic (keep : nat -> bool) (p : code) :=
    match p with
    | Bind b => if keep b then size b else 0
    | Snapshot b => size b
    | Seq l r => traffic keep l + traffic keep r
    | Branch c l r => if c then traffic keep l else traffic keep r
    | _ => 0
    end.

  Theorem written_slots : forall keep p s,
    slots (run keep p s) = slots s + traffic keep p.
  Proof.
    intros keep p. induction p; intros s; cbn [run traffic bind emit save write slots];
      try lia.
    - rewrite IHp2, IHp1. lia.
    - destruct taken; auto.
  Qed.

  Theorem elision_saves_slots : forall p keep,
    traffic (fun _ => false) p <= traffic keep p.
  Proof.
    induction p; intros keep; cbn [traffic]; try lia.
    - specialize (IHp1 keep); specialize (IHp2 keep); lia.
    - destruct taken; auto.
  Qed.

  (* A private compute temporary. Its scratch borrower b stands for the
     source recipe at this program point. Reserve b across an arbitrary
     intervening fragment, so no rebind can launder the dirty bit. *)
  Fixpoint reserved b p :=
    match p with
    | Bind a => negb (a =? b)
    | Seq l r | Branch _ l r => reserved b l && reserved b r
    | _ => true
    end.

  Lemma cache_survives : forall p b keep s,
    reserved b p = true -> cache (run keep p s) b = cache s b.
  Proof.
    induction p; intros a keep s E; cbn [run reserved] in *; try reflexivity.
    - unfold bind, update; cbn [cache]. destruct (Nat.eq_dec a b) as [->|N].
      + rewrite Nat.eqb_refl in E; discriminate.
      + reflexivity.
    - apply andb_true_iff in E as [L R]. now rewrite IHp2, IHp1.
    - apply andb_true_iff in E as [L R]. destruct taken; auto.
  Qed.

  (* Unlike a proof about a persistent reader, the early read is from
     a finite list created before p. The late one reads the final store.
     The proof also equates observations *during* p, for mixed policies,
     and charges the private list only to the early realization. *)
  Theorem private_compute_elimination : forall b p d e s left right,
    valid d s -> reserved b p = true ->
    check p (update d b Clean) = Some e -> usable e b = true ->
    let before := pack b (memory s) in
    let early := run left p (bind true b s) in
    let late := run right p (bind false b s) in
    visible_state early = visible_state late /\
    (forall x, unpack b before x = live b (memory late) x) /\
    slots early = slots s + length before + traffic left p /\
    slots late = slots s + traffic right p.
  Proof.
    intros b p d e s left right H R C U before early late.
    assert (S : simulation (update d b Clean) (bind true b s) (bind false b s)).
    { split; [now apply valid_bind|]. split; [now apply valid_bind|reflexivity]. }
    destruct (checked_execution p _ _ _ _ left right C S) as [A [B K]].
    split; [exact K|]. split.
    - intro x. pose proof (usable_read e _ b A U x) as E.
      unfold current in E. rewrite cache_survives in E by exact R.
      cbn [bind cache] in E. unfold update in E.
      destruct (Nat.eq_dec b b); [|contradiction].
      unfold visible_state in K. unfold late, before. congruence.
    - unfold early, late, before, pack. rewrite !written_slots, M.buffer_cardinality.
      cbn [bind slots]. lia.
  Qed.

  Theorem detached_read_after_write : forall b s a v x,
    unpack b (frozen (write a v (save b s)) b) x = live b (memory s) x.
  Proof.
    intros. cbn [write save frozen]. unfold update.
    destruct (Nat.eq_dec b b); [apply read_pack|contradiction].
  Qed.
End Execution.

(* The first cell of deferred-borrow/003 and /004. The mutable root
   changes from 1 to 5. A detached copy keeps 2, a live read returns 10. *)
Definition one_slot : @M.descriptor unit nat.
Proof.
  refine (@M.Descriptor unit nat 1 (fun _ => Some (0, fun x => x)) _).
  intros x k f H; inversion H; lia.
Defined.

Definition demo_reads (_ : nat) := Roots [0].
Definition demo (keep : bool) (p : @code nat unit) :=
  run 0 (fun _ => one_slot) demo_reads (fun _ m _ => 2 * m 0)
      (fun _ => keep) p (initial (fun _ => 1)).

Definition between_reads : @code nat unit :=
  Seq (Bind 0) (Seq (Use 0 tt) (Seq (Write false 0 5) (Use 0 tt))).

Example dirty_use_witness :
  check demo_reads between_reads empty = None /\
  rev (outputs (demo true between_reads)) = [2;2] /\
  rev (outputs (demo false between_reads)) = [2;10].
Proof. repeat split. Qed.

Definition detached : @code nat unit :=
  Seq (Bind 0) (Seq (Snapshot 0) (Seq (Write false 0 5) (Saved 0 tt))).

Example snapshot_witness :
  (exists e, check demo_reads detached empty = Some e) /\
  outputs (demo false detached) = [2] /\
  slots (demo true detached) = 2 /\ slots (demo false detached) = 1 /\
  check demo_reads (Seq detached (Use 0 tt)) empty = None.
Proof. split; [eexists; reflexivity|repeat split]. Qed.

Example rebinding_loses_old_version :
  let p : @code nat unit := Seq (Write false 0 5) (Bind 0) in
  reserved 0 p = false /\
  (exists e, check demo_reads p (update empty 0 Clean) = Some e /\ usable e 0 = true) /\
  outputs (demo true (Seq (Bind 0) (Seq p (Use 0 tt)))) = [10].
Proof. split; [reflexivity|]. split; [eexists; split|]; reflexivity. Qed.
