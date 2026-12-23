(* A projection of Lowering.judgeBorrowsTables for top-level, pure
   maps with static shapes, aliases, detached copies and scalar reads.
   All IDs inhabit one namespace. An eager stored array owns its root.
   We model the legality judgment here, not scalar evaluation. *)
From Stdlib Require Import List Arith Bool Lia.
From Blade Require Import BladeBorrowExecution.
Import ListNotations.

Definition member x xs := existsb (Nat.eqb x) xs.
Lemma member_iff : forall x xs, member x xs = true <-> In x xs.
Proof.
  intros x xs; unfold member. rewrite existsb_exists.
  split; [intros [y [I E]]; apply Nat.eqb_eq in E; now subst|].
  intros H. exists x. now rewrite Nat.eqb_refl.
Qed.



(* Compute a closure by rounds. The implementation uses worklists.
   A final check that the frontier is empty supplies the bound even
   for cyclic inputs. There is no trusted fuel bound. *)
Definition edges := nat -> list nat.
Inductive reaches (next : edges) (start : list nat) : nat -> Prop :=
| Seed x : In x start -> reaches next start x
| Follow x y : reaches next start x -> In y (next x) -> reaches next start y.

Definition expand (next : edges) seen :=
  nodup Nat.eq_dec (seen ++ flat_map next seen).
Fixpoint close (next : edges) start rounds :=
  match rounds with
  | 0 => start
  | S n => expand next (close next start n)
  end.
Definition closed (next : edges) seen :=
  forallb (fun x => forallb (fun y => member y seen) (next x)) seen.

Lemma close_seed : forall next start n x, In x start -> In x (close next start n).
Proof.
  induction n; intros x H; [exact H|].
  cbn [close]. unfold expand. rewrite nodup_In. apply in_or_app. left. now apply IHn.
Qed.

Lemma close_path : forall next start n x, In x (close next start n) -> reaches next start x.
Proof.
  induction n; intros x H; [now apply Seed|].
  cbn [close] in H. unfold expand in H. rewrite nodup_In, in_app_iff in H.
  destruct H as [A|A]; [now apply IHn|]. apply in_flat_map in A as [y [Y X]].
  eapply Follow; [now apply (IHn y)|exact X].
Qed.

Theorem worklist_exact : forall next start n,
  closed next (close next start n) = true ->
  forall x, In x (close next start n) <-> reaches next start x.
Proof.
  intros next start n C x. split; [apply close_path|].
  intro P. induction P; [now apply close_seed|].
  unfold closed in C. rewrite forallb_forall in C.
  specialize (C x IHP). rewrite forallb_forall in C.
  now apply member_iff, C.
Qed.

(* The F# table builds MENTIONS by a reverse search from each borrower.
   Forward reachability from a reference has the identical relation. *)
Definition reverse_on (ids : list nat) (next : edges) : edges :=
  fun y => filter (fun x => member y (next x)) ids.

Lemma prepend_edge : forall (next : edges) x y z,
  In y (next x) -> reaches next [y] z -> reaches next [x] z.
Proof.
  intros next x y z E H. induction H.
  - destruct H as [->|[]]. eapply Follow; [apply Seed; now left|exact E].
  - eapply Follow; eauto.
Qed.

Theorem reverse_mentions : forall ids (next : edges),
  (forall x y, In y (next x) -> In x ids) ->
  forall a b, reaches next [a] b <-> reaches (reverse_on ids next) [b] a.
Proof.
  intros ids next H a b. split; intro R; induction R.
  - destruct H0 as [->|[]]. apply Seed; now left.
  - eapply prepend_edge; [|exact IHR].
    apply filter_In; split; [eapply H; eauto|now apply member_iff].
  - destruct H0 as [->|[]]. apply Seed; now left.
  - apply filter_In in H0 as [_ E]. eapply prepend_edge; [|exact IHR].
    now apply member_iff.
Qed.

(* Input constructors retain variable references, not transitive
   summaries. A callable contributes reads of its body and captures to
   dependency analysis, but its kernel-private reads do not force prints.
   Map operands here are named arrays. Alias is an array IRVar. *)
Inductive form :=
| Stored
| Callable (refs : list nat)
| ApplyMap (arrays : list nat) (kernel : nat)
| AliasOf (src : nat)
| Compute (src : nat)
| Index (src : nat)
| Assign (root : nat).
Definition program := list (nat * form).
Definition ids (p : program) := map fst p.
Fixpoint lookup (p : program) i :=
  match p with
  | [] => Stored
  | (x,v)::rest => if i =? x then v else lookup rest i
  end.
Definition deferred (p : program) i :=
  match lookup p i with ApplyMap _ _ | AliasOf _ => true | _ => false end.
Definition refs_of v :=
  match v with
  | Callable xs => xs
  | ApplyMap xs k => k :: xs
  | AliasOf a => [a]
  | _ => []
  end.
Definition refs (p : program) : edges := fun i => refs_of (lookup p i).
Definition closure (p : program) (next : edges) start := close next start (length p).
Definition mentions p i := filter (deferred p) (closure p (refs p) [i]).
Definition footprint_of p i := Roots (closure p (refs p) (refs p i)).

Lemma refs_in_domain : forall p i j, In j (refs p i) -> In i (ids p).
Proof.
  induction p as [|[x v] p IH]; intros i j H; [contradiction|].
  unfold refs in H. cbn [lookup] in H. cbn [ids map fst].
  destruct (i =? x) eqn:E; [left; symmetry; now apply Nat.eqb_eq|].
  right. now apply (IH i j).
Qed.

Theorem mentions_correspond : forall p i,
  closed (refs p) (closure p (refs p) [i]) = true ->
  forall b, In b (mentions p i) <->
    deferred p b = true /\ reaches (reverse_on (ids p) (refs p)) [b] i.
Proof.
  intros p i H b. unfold mentions, closure in *.
  rewrite filter_In, (worklist_exact _ _ _ H),
    (reverse_mentions _ _ (refs_in_domain p)). tauto.
Qed.

Theorem reads_cover : forall p b,
  closed (refs p) (closure p (refs p) (refs p b)) = true ->
  forall a, affected (footprint_of p b) (Some a) = true <->
    reaches (refs p) (refs p b) a.
Proof.
  intros p b H a. change (member a (closure p (refs p) (refs p b)) = true <->
    reaches (refs p) (refs p b) a).
  rewrite member_iff. now apply worklist_exact.
Qed.

(* The print worklist starts with forced and materialized names. Only
   forced names and positive-length dependency paths print. Alias class
   expansion follows, once. There are no tuple projections here. *)
Definition children (p : program) : edges :=
  fun i => filter (deferred p) (refs p i).
Definition force_seed v := match v with Index a => [a] | _ => [] end.
Definition materialize_seed v := match v with Compute a => [a] | _ => [] end.
Definition seeds p f := filter (deferred p) (flat_map (fun pair => f (snd pair)) p).
Definition forced p := seeds p force_seed.
Definition materialized p := seeds p materialize_seed.
Definition print_start p := forced p ++ flat_map (children p) (materialized p).
Definition parent (p : program) : edges := fun i =>
  match lookup p i with AliasOf a => [a] | _ => [] end.
Definition same_class p a b :=
  existsb (fun k => member k (closure p (parent p) [b])) (closure p (parent p) [a]).
Definition prints p :=
  filter (fun b => existsb (same_class p b) (closure p (children p) (print_start p))) (ids p).
Definition print_uses p := flat_map (mentions p) (prints p).

Theorem print_correspond : forall p,
  closed (children p) (closure p (children p) (print_start p)) = true ->
  (forall a, closed (parent p) (closure p (parent p) [a]) = true) ->
  forall b, In b (prints p) <->
    In b (ids p) /\ exists a, reaches (children p) (print_start p) a /\
       exists k, reaches (parent p) [b] k /\ reaches (parent p) [a] k.
Proof.
  intros p C A b. unfold prints. rewrite filter_In, existsb_exists.
  apply and_iff_compat_l. split; intros [a [P Q]]; exists a;
    unfold same_class, closure in *; rewrite <- (worklist_exact _ _ _ C) in *;
    split; try assumption.
  - apply existsb_exists in Q as [k [E F]]. exists k.
    rewrite <- (worklist_exact _ _ _ (A b)), <- (worklist_exact _ _ _ (A a)).
    split; [exact E|now apply member_iff].
  - destruct Q as [k [E F]]. apply existsb_exists. exists k.
    rewrite member_iff, (worklist_exact _ _ _ (A b)), (worklist_exact _ _ _ (A a)).
    auto.
Qed.

(* A set of mentions projects to a sequence of uses. Each Use is
   a legality check, with no commitment to evaluating a cell per edge. *)
Fixpoint uses (xs : list nat) : @code nat unit :=
  match xs with
  | [] => Skip
  | b::rest => Seq (Use b tt) (uses rest)
  end.

Lemma check_uses : forall xs r d,
  check r (uses xs) d = if forallb (usable d) xs then Some d else None.
Proof.
  induction xs as [|a xs IH]; intros r d; [reflexivity|].
  cbn [uses check forallb]. destruct (usable d a); [apply IH|reflexivity].
Qed.

Definition walk_binding p (row : nat * form) : @code nat unit :=
  let '(b,v) := row in
  match v with
  | ApplyMap _ _ | AliasOf _ => Bind b
  | Assign a => Write false a 1
  | Compute a | Index a => uses (mentions p a)
  | Stored | Callable _ => Skip
  end.
Definition walk p := fold_right (fun row tail => Seq (walk_binding p row) tail) Skip p.
Definition lowered p := Seq (walk p) (uses (print_uses p)).
Definition accepts p :=
  match check (footprint_of p) (lowered p) empty with Some _ => true | None => false end.

Theorem print_gate : forall p d,
  check (footprint_of p) (walk p) empty = Some d ->
  (accepts p = true <-> forall a b,
     In a (prints p) -> In b (mentions p a) -> d b <> Dirty).
Proof.
  intros p d H. unfold accepts, lowered. cbn [check]. rewrite H, check_uses.
  assert (E : (forallb (usable d) (print_uses p) = true) <->
    (forall a b, In a (prints p) -> In b (mentions p a) -> d b <> Dirty)).
  { rewrite forallb_forall. unfold print_uses, usable.
    split.
    - intros A a b P B. assert (Q : In b (flat_map (mentions p) (prints p))) by
        (apply in_flat_map; exists a; auto). specialize (A b Q).
      destruct (d b); congruence.
    - intros A b B. apply in_flat_map in B as [a [P B]]. specialize (A a b P B).
      destruct (d b); congruence. }
  rewrite <- E. now destruct (forallb _ _).
Qed.

(* The executable certificate checks closed frontiers on all referenced
   names as well as alias chains and the force worklist. *)
Definition complete p :=
  closed (children p) (closure p (children p) (print_start p)) &&
  forallb (fun i =>
      closed (refs p) (closure p (refs p) [i]) &&
      closed (refs p) (closure p (refs p) (refs p i)) &&
      closed (parent p) (closure p (parent p) [i])) (ids p).

Lemma outside : forall p i, ~ In i (ids p) -> lookup p i = Stored.
Proof.
  induction p as [|[x v] p IH]; intros i H; [reflexivity|].
  cbn [lookup]. destruct (i =? x) eqn:E.
  - apply Nat.eqb_eq in E. exfalso. apply H. left; auto.
  - apply IH. intro K. apply H. now right.
Qed.

Lemma parent_complete : forall p, complete p = true ->
  forall b, closed (parent p) (closure p (parent p) [b]) = true.
Proof.
  intros p H b. unfold complete in H. apply andb_true_iff in H as [_ H].
  rewrite forallb_forall in H. destruct (in_dec Nat.eq_dec b (ids p)) as [B|B].
  - specialize (H b B). now apply andb_true_iff in H as [_ H].
  - unfold closed. rewrite forallb_forall. intros x X.
    assert (E : forall n y, In y (close (parent p) [b] n) -> y = b).
    { induction n; intros y Y.
      - destruct Y as [->|[]]. reflexivity.
      - cbn [close] in Y. unfold expand in Y. rewrite nodup_In, in_app_iff in Y.
        destruct Y as [Y|Y]; [now apply IHn|].
        apply in_flat_map in Y as [z [Z A]]. apply IHn in Z. subst.
        unfold parent in A. rewrite outside in A by exact B. contradiction. }
    apply E in X. subst. unfold parent. now rewrite outside by assumption.
Qed.

Theorem certified_summary : forall p, complete p = true ->
  (forall i, In i (ids p) ->
    (forall b, In b (mentions p i) <->
      deferred p b = true /\ reaches (reverse_on (ids p) (refs p)) [b] i) /\
    (forall a, affected (footprint_of p i) (Some a) = true <->
      reaches (refs p) (refs p i) a)) /\
  (forall b, In b (prints p) <->
    In b (ids p) /\ exists a, reaches (children p) (print_start p) a /\
       exists k, reaches (parent p) [b] k /\ reaches (parent p) [a] k).
Proof.
  intros p H. pose proof (parent_complete _ H) as P. unfold complete in H.
  apply andb_true_iff in H as [C H]. split; [|now apply print_correspond].
  intros i I. rewrite forallb_forall in H. specialize (H i I).
  repeat rewrite andb_true_iff in H. destruct H as [[M R] _].
  split; [now apply mentions_correspond|now apply reads_cover].
Qed.

(* Connect the graph to pure execution. Evaluate the direct expression
   for a producer as a finite read tree. A Stored or Compute dependency
   reads its own root, a transparent node evaluates its children. The
   consumer combines the resulting values by an arbitrary total function.
   Fuel specifies expression depth. This theorem does not infer termination
   of recursive IR or attach a meaning to a truncated source expression. *)
Section Cells.
  Context {V : Type} (zero : V) (p : program).
  Variable combine : nat -> nat -> list V -> V.

  Fixpoint eval_node (fuel : nat) (m : nat -> V) i k : V :=
    match lookup p i with
    | Stored | Compute _ => m i
    | _ =>
      match fuel with
      | 0 => zero
      | S n => combine i k (map (fun a => eval_node n m a k) (refs p i))
      end
    end.

  Definition recipe b m k :=
    combine b k (map (fun a => eval_node (length p) m a k) (refs p b)).

  Lemma eval_depends : forall n (m u : nat -> V) i k,
    (forall a, reaches (refs p) [i] a -> m a = u a) ->
    eval_node n m i k = eval_node n u i k.
  Proof.
    induction n; intros m u i k H; cbn [eval_node];
      destruct (lookup p i); try reflexivity;
      try (apply H; apply Seed; now left);
      f_equal; apply map_ext_in; intros y Y; apply IHn; intros a A; apply H;
      eapply prepend_edge; eauto.
  Qed.

  Lemma recipe_depends : forall b (m u : nat -> V) k,
    (forall a, reaches (refs p) (refs p b) a -> m a = u a) ->
    recipe b m k = recipe b u k.
  Proof.
    intros b m u k H. unfold recipe. f_equal. apply map_ext_in.
    intros i I. apply eval_depends. intros a A. apply H.
    induction A; [destruct H0 as [->|[]]; now apply Seed|].
    eapply Follow; eauto.
  Qed.

  Theorem footprint_adequate : complete p = true ->
    forall b, In b (ids p) -> forall m k,
    produce zero (footprint_of p) recipe b m k = recipe b m k.
  Proof.
    intros C b B m k. unfold produce. apply recipe_depends. intros a A.
    pose proof (proj2 (proj2 (proj1 (certified_summary p C) b B) a) A) as E.
    unfold footprint_of in *. cbn [affected restrict] in *. now rewrite E.
  Qed.

End Cells.

(* Here outputs trace the uses in the projection, including implicit
   print checks. This is not an interpretation of Blade's output text. *)
Theorem projected_elimination : forall p, accepts p = true ->
  forall (layout : nat -> @M.descriptor unit nat) m left right
    (combine : nat -> nat -> list nat -> nat),
  let f := recipe 0 p combine in
  visible_state (run 0 layout (footprint_of p) f left (lowered p) (initial m)) =
  visible_state (run 0 layout (footprint_of p) f right (lowered p) (initial m)).
Proof.
  intros p H layout m left right combine f.
  unfold accepts in H. destruct (check _ _ _) as [e|] eqn:E; [|discriminate].
  eapply borrow_elimination; [|exact E].
  intros b a u A k. apply recipe_depends. auto.
Qed.
