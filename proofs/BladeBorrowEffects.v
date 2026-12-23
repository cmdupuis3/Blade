(* Extend the projection to multiple read channels and write targets.
   These relations describe how a lowered event can be reached. We
   check finite frontiers rather than trusting a fuel bound. *)
From Stdlib Require Import List Arith Bool Lia.
From Blade Require Import BladeBorrowExecution BladeBorrowIR.
Import ListNotations.

Record graph := Graph {
  direct : edges;    (* direct reads, including captured binders *)
  views : edges;     (* slice, projection, alias or may-share compute *)
  splice : edges;    (* copied node to original producer *)
  extent : edges;    (* expressions embedded in types *)
  callees : edges;   (* resolved calls and callback candidates *)
  stores : edges;    (* local and actualized mut-parameter writes *)
  bound : nat
}.

Definition dependencies g : edges := fun x =>
  direct g x ++ views g x ++ splice g x ++ extent g x ++ callees g x.
Definition read_set g b := close (dependencies g) [b] (bound g).
Definition load_summary g b :=
  if closed (dependencies g) (read_set g b) then Roots (read_set g b) else AllRoots.
Definition read_path g b x := reaches (dependencies g) [b] x.

Lemma read_extend : forall g b x y, read_path g b x ->
  (In y (direct g x) \/ In y (views g x) \/ In y (splice g x) \/
   In y (extent g x) \/ In y (callees g x)) -> read_path g b y.
Proof.
  intros g b x y E H. eapply Follow; [exact E|].
  unfold dependencies. now repeat rewrite in_app_iff.
Qed.

Theorem load_complete : forall g b a, read_path g b a ->
  affected (load_summary g b) (Some a) = true.
Proof.
  intros g b a H. unfold load_summary. destruct (closed _ _) eqn:C; [|reflexivity].
  apply member_iff. apply (worklist_exact _ _ _ C). exact H.
Qed.

(* Storage identity under a view need not be invertible. The maps
   below may gather, repeat or drop indices. An indirect address
   expression is evaluated in the same read tree. *)
Inductive query :=
| Leaf (root slot : nat)
| Gather (root : nat) (index : query)
| Combine (f : nat -> nat -> nat) (l r : query).
Fixpoint sources q :=
  match q with
  | Leaf a _ => [a]
  | Gather a i => a::sources i
  | Combine _ l r => sources l ++ sources r
  end.
Definition pools := nat -> nat -> nat.
Fixpoint evaluate (m : pools) q :=
  match q with
  | Leaf a k => m a k
  | Gather a i => m a (evaluate m i)
  | Combine f l r => f (evaluate m l) (evaluate m r)
  end.
Lemma query_congruent : forall q (m n : pools),
  (forall a, In a (sources q) -> forall k, m a k = n a k) ->
  evaluate m q = evaluate n q.
Proof.
  induction q; intros m n H; cbn [sources evaluate] in *.
  - apply H; now left.
  - rewrite (IHq m n) by (intros; apply H; now right). apply H; now left.
  - rewrite (IHq1 m n), (IHq2 m n); try reflexivity;
      intros; apply H; apply in_or_app; auto.
Qed.

(* A concrete write may travel down calls, then through a view or
   mutable argument. Unknown call targets must use the wildcard. *)
Definition callset g f := close (callees g) [f] (bound g).
Definition targets g f := flat_map (stores g) (callset g f).
Definition writeset g f := close (views g) (targets g f) (bound g).
Definition known g f := closed (callees g) (callset g f) &&
                        closed (views g) (writeset g f).
Definition touches_root g f a :=
  exists x y, reaches (callees g) [f] x /\ In y (stores g x) /\
              reaches (views g) [y] a.

Lemma widen_seed : forall next x xs a,
  In x xs -> reaches next [x] a -> reaches next xs a.
Proof.
  intros next x xs a X H. induction H.
  - destruct H as [->|[]]. now apply Seed.
  - eapply Follow; eauto.
Qed.

Theorem writes_complete : forall g f a, known g f = true ->
  (In a (writeset g f) <-> touches_root g f a).
Proof.
  intros g f a H. apply andb_true_iff in H as [C W].
  unfold writeset. rewrite (worklist_exact _ _ _ W).
  split.
  - intro P. induction P.
    + unfold targets in H. apply in_flat_map in H as [j [J T]].
      exists j,x. split; [apply (worklist_exact _ _ _ C); exact J|].
      split; [assumption|apply Seed; now left].
    + destruct IHP as [j [k [R [T A]]]]. exists j,k. repeat split; auto.
      eapply Follow; eauto.
  - intros [x [y [R [T A]]]]. eapply widen_seed; [|exact A].
    apply in_flat_map. exists x. split; [apply (worklist_exact _ _ _ C)|]; assumption.
Qed.

Definition may_conflict g f b :=
  if known g f then existsb (fun a => affected (load_summary g b) (Some a)) (writeset g f)
  else true.

Theorem conflict_complete : forall g f b a,
  read_path g b a -> touches_root g f a -> may_conflict g f b = true.
Proof.
  intros g f b a R W. unfold may_conflict. destruct (known g f) eqn:K; [|reflexivity].
  apply existsb_exists. exists a. split; [now apply writes_complete|now apply load_complete].
Qed.

(* A call can perform any finite sequence of covered writes. *)
Definition put (m : pools) (e : nat * nat * nat) : pools :=
  fun a k => if (a =? fst (fst e)) && (k =? snd (fst e)) then snd e else m a k.

Theorem call_preserves_read : forall g f b q,
  (forall a, In a (sources q) -> read_path g b a) ->
  may_conflict g f b = false ->
  forall events, Forall (fun e => touches_root g f (fst (fst e))) events ->
  forall m, evaluate (fold_left put events m) q = evaluate m q.
Proof.
  intros g f b q R N events E. induction E as [|[[a k] v] es W _ IH]; intro m.
  - reflexivity.
  - cbn [fold_left]. rewrite IH. apply query_congruent.
    intros r P j. unfold put; cbn [fst snd].
    destruct (r =? a) eqn:A; [|reflexivity]. apply Nat.eqb_eq in A. subst.
    pose proof (conflict_complete _ _ _ _ (R _ P) W). congruence.
Qed.

(* Project a call summary to the existing dirty bit. *)
Definition mark_call g f (d : facts) : facts := fun b => dirty_if (d b) (may_conflict g f b).
Theorem accepted_call_read : forall g f b d q,
  d b <> Off -> usable (mark_call g f d) b = true ->
  (forall a, In a (sources q) -> read_path g b a) ->
  forall events, Forall (fun e => touches_root g f (fst (fst e))) events ->
  forall m, evaluate (fold_left put events m) q = evaluate m q.
Proof.
  intros g f b d q L U R. apply (call_preserves_read g f b q R).
  unfold usable, mark_call in U. destruct (d b), (may_conflict g f b); cbn in *; congruence.
Qed.

Definition singleton_edge i j : edges := fun n => if n =? i then [j] else [].
Definition none : edges := fun _ => [].
Definition chain := Graph (singleton_edge 4 5) (singleton_edge 6 5)
  (singleton_edge 2 3) (singleton_edge 3 4) (singleton_edge 7 8) (singleton_edge 8 6) 5.
Example indirect_conflict :
  may_conflict chain 7 2 = true /\ may_conflict chain 7 9 = false.
Proof. split; reflexivity. Qed.
Example unresolved_frontier_fails_closed :
  let g := Graph none none none none (singleton_edge 1 2) none 0 in
  may_conflict g 1 9 = true.
Proof. reflexivity. Qed.
