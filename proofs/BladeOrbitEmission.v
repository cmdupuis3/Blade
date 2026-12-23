(* A certificate for a finite forward representative stream. A path
   is a word in certified generators. Actions may vary at every step.
   A traversal visits the representatives once in packed slot order. *)
From Stdlib Require Import List Arith Bool Lia ZArith.
From Blade Require Import BladeIndexedAction.
From Blade Require BladeMaterialization BladeSafety BladeDMWF BladeCompute.
Import ListNotations.
Module M := BladeMaterialization.

Section Orbits.
  Context {I V G : Type}.
  Variable move : G -> I -> I.
  Variable act : G -> I -> V -> V.
  Variable cell : I -> V.
  Hypothesis generator_law : forall g i,
    cell (move g i) = act g i (cell i).

  Fixpoint destination i gs :=
    match gs with [] => i | g::tail => destination (move g i) tail end.
  Fixpoint carry i gs v :=
    match gs with [] => v | g::tail => carry (move g i) tail (act g i v) end.

  Theorem path_sound : forall gs i, carry i gs (cell i) = cell (destination i gs).
  Proof.
    induction gs; intro i; [reflexivity|].
    cbn [carry destination]. rewrite <- generator_law. apply IHgs.
  Qed.

  Theorem paths_agree : forall xs ys i j,
    destination i xs = destination j ys ->
    carry i xs (cell i) = carry j ys (cell j).
  Proof. intros; now rewrite !path_sound, H. Qed.

  Corollary stabilizer_fixed : forall gs i,
    destination i gs = i -> carry i gs (cell i) = cell i.
  Proof. intros; now rewrite path_sound,H. Qed.

  Variable reps : list I.
  Variable zero : V.
  (* A checked route names a packed slot, its representative, and a
     generator path. Omission is restricted to certified zero cells. *)
  Inductive route (i : I) : Type :=
  | Omit (z : cell i = zero)
  | Slot (k : nat) (r : I) (gs : list G)
         (at_slot : nth_error reps k = Some r) (arrives : destination r gs = i).
  Variable locate : forall i, route i.

  Definition lookup i :=
    match locate i with
    | Omit _ _ => None
    | Slot _ k r gs _ _ => Some (k,carry r gs)
    end.

  Definition descriptor : @M.descriptor I V.
  Proof.
    refine (@M.Descriptor I V (length reps) lookup _).
    intros i k f H. unfold lookup in H. destruct (locate i); inversion H; subst.
    apply nth_error_Some. congruence.
  Defined.

  (* The executable emission trace includes the destination address. *)
  Fixpoint emit start (rs : list I) : list (nat * V) :=
    match rs with
    | [] => []
    | i::tail => (start,cell i)::emit (S start) tail
    end.
  Theorem forward_contiguous : forall rs start,
    map fst (emit start rs) = seq start (length rs) /\
    map snd (emit start rs) = map cell rs.
  Proof.
    induction rs; intro start; [now split|].
    cbn. destruct (IHrs (S start)) as [A B]. now rewrite A,B.
  Qed.

  Theorem emitted_read : forall i,
    M.reconstruct zero descriptor (fun k => nth k (map snd (emit 0 reps)) zero) i = cell i.
  Proof.
    intro i. rewrite (proj2 (forward_contiguous reps 0)).
    unfold M.reconstruct. cbn [descriptor M.locate]. unfold lookup.
    destruct (locate i) as [Z|k r gs E A]; [symmetry; exact Z|].
    assert (T : nth_error (map cell reps) k = Some (cell r)).
    { rewrite nth_error_map, E. reflexivity. }
    rewrite (nth_error_nth _ _ zero T), path_sound. now rewrite A.
  Qed.

  (* No two slots in an irredundant table lie in the same orbit.
     This is a separate certificate from readback. *)
  Definition separated := forall a b i j,
    nth_error reps a = Some i -> nth_error reps b = Some j ->
    forall u v, destination i u = destination j v -> a = b.
  Theorem unique_slot : separated -> forall i k r gs e p,
    locate i = Slot i k r gs e p ->
    forall n s hs, nth_error reps n = Some s -> destination s hs = i -> k = n.
  Proof. intros H i k r gs e p _ n s hs N A. exact (H k n r s e N gs hs (eq_trans p (eq_sym A))). Qed.

  (* A strict consumer keeps every logical visit, including duplicates,
     fixed points and order. No associativity or commutativity is used. *)
  Theorem strict_fold : forall (B : Type) (f : B -> V -> B) visits init,
    let pool := map snd (emit 0 reps) in
    fold_left (fun a i => f a (M.reconstruct zero descriptor (fun k => nth k pool zero) i))
      visits init = fold_left (fun a i => f a (cell i)) visits init.
  Proof.
    intros B f visits. induction visits; intros init; [reflexivity|].
    cbn [fold_left]. rewrite emitted_read. apply IHvisits.
  Qed.
End Orbits.

(* Concrete shifted outer sum. A diagonal reflection in the common
   frame can become an anti-diagonal reflection in logical coordinates. *)
Definition reversal3 i := (2 - i)%nat.
Definition twist3 (ij : nat * nat) := (reversal3 (snd ij), reversal3 (fst ij)).
Definition row3 (q o : nat -> Z) (ij : nat * nat) :=
  (q (fst ij) + shift o (reversal3 (snd ij)) (q (reversal3 (snd ij))))%Z.
Definition mirror3 (o : nat -> Z) (ij : nat * nat) :=
  adjust o (fst ij) (reversal3 (snd ij)).
Theorem shifted_reversal : forall q o i j, i < 3 ->
  row3 q o (twist3 (i,j)) = mirror3 o (i,j) (row3 q o (i,j)).
Proof.
  intros. unfold row3, twist3, mirror3; cbn [fst snd].
  replace (reversal3 (reversal3 i)) with i by (unfold reversal3; lia).
  apply shifted_outer.
Qed.

Definition axis_indices (n : nat) := seq 0 n.
Definition triangle (n : nat) :=
  flat_map (fun i => map (fun j => (i,j)) (seq i (n-i))) (axis_indices n).

Theorem triangle_covers : forall n i j,
  In (i,j) (triangle n) <-> i <= j /\ j < n.
Proof.
  intros n i j. unfold triangle, axis_indices. rewrite in_flat_map.
  split.
  - intros [x [I J]]. apply in_map_iff in J as [y [E Y]].
    inversion E; subst. rewrite in_seq in *. lia.
  - intros [L H]. exists i. split; [apply in_seq; lia|].
    apply in_map. apply in_seq. lia.
Qed.

Theorem triangle_once : forall n, NoDup (triangle n).
Proof.
  intros n. unfold triangle,axis_indices.
  assert (H : forall is, NoDup is ->
    NoDup (flat_map (fun i => map (fun j => (i,j)) (seq i (n-i))) is)).
  { intros is I. induction I as [|x xs N D IH]; [constructor|].
    cbn [flat_map]. generalize (seq_NoDup (n-x) x).
    generalize (seq x (n-x)). intros js J.
    induction J as [|j js K D' T]; [exact IH|].
    cbn [map app]. constructor; [|exact T]. rewrite in_app_iff.
    intros [A|A].
    - apply in_map_iff in A as [k [E F]]. inversion E; subst; contradiction.
    - apply in_flat_map in A as [y [Y E]]. apply in_map_iff in E as [k [E F]].
      inversion E; subst; contradiction. }
  apply H, seq_NoDup.
Qed.

(* Compile a concrete translated outer sum to one forward packed
   stream. Storage coordinates are in the common frame. No table of
   mirrored values is stored. The consumer can use an arbitrary order. *)
Definition point := (nat * nat)%type.
Definition as_point (xs : list nat) : point := (nth 0 xs 0, nth 1 xs 0).
Lemma enumeration_agrees : forall n,
  triangle n = map as_point (BladeDMWF.enum 2 0 n).
Proof.
  intro n. unfold triangle,axis_indices.
  change (BladeDMWF.enum 2 0 n) with
    (flat_map (fun i => map (cons i) (BladeDMWF.enum 1 i n)) (seq 0 (n-0))).
  rewrite Nat.sub_0_r. generalize (seq 0 n). induction l; [reflexivity|].
  cbn [flat_map]. rewrite map_app, BladeCompute.enum1_singletons, !map_map, IHl.
  reflexivity.
Qed.
Definition rank n (ij : point) :=
  let i := fst ij in i * (2*n-i+1) / 2 + (snd ij-i).
Lemma rank_agrees : forall n i j, i <= j -> j < n ->
  rank n (i,j) = BladeSafety.roff n 0 i + (j-i).
Proof.
  intros n i j L H. unfold rank. cbn [fst snd].
  pose proof (BladeSafety.roff_closed i 0 n ltac:(lia)) as E.
  rewrite Nat.sub_0_r in E. rewrite <- E, Nat.mul_comm, Nat.div_mul by lia.
  reflexivity.
Qed.
Lemma slot_readback : forall (V : Type) (f : point -> V) n i j z,
  i <= j -> j < n -> nth (rank n (i,j)) (map f (triangle n)) z = f (i,j).
Proof.
  intros V f n i j z L H. rewrite enumeration_agrees, map_map, rank_agrees by lia.
  apply nth_error_nth. rewrite nth_error_map, BladeSafety.typed_access_safe by lia.
  reflexivity.
Qed.

Definition upper (f : frame) (u : nat -> Z) (ij : point) :=
  (u (fst ij) + u (snd ij) + bias f (push (axes f) (snd ij)))%Z.
Definition generate n f u := emit (upper f u) 0 (triangle n).
Definition access n f (buffer : list (nat * Z)) i j :=
  let k := pull (axes f) j in
  let fetch ij := nth (rank n ij) (map snd buffer) 0%Z in
  if i <=? k then fetch (i,k)
  else (fetch (k,i) + bias f j - bias f (push (axes f) i))%Z.

Theorem stream_length : forall n, 2 * length (triangle n) = n * (n+1).
Proof.
  assert (E : forall m start n, start + m = n ->
    2 * length (flat_map (fun i => map (fun j => (i,j)) (seq i (n-i))) (seq start m)) =
      m * (m+1)).
  { induction m; intros start n L; [reflexivity|].
    cbn [seq flat_map]. rewrite length_app, length_map, length_seq.
    specialize (IHm (S start) n (ltac:(lia))). nia. }
  intros. apply E; lia.
Qed.

Theorem generated_forward : forall n f u,
  map fst (generate n f u) = seq 0 (n * (n+1) / 2).
Proof.
  intros. unfold generate. rewrite (proj1 (forward_contiguous _ _ _)).
  rewrite <- stream_length, Nat.mul_comm, Nat.div_mul by lia. reflexivity.
Qed.

Theorem generated_exact : forall n l r q i j,
  let f := delta l r in translated_on n f = true ->
  i < n -> j < n -> pull (axes f) j < n ->
  access n f (generate n f (execute l q)) i j =
    (execute l q i + execute r q j)%Z.
Proof.
  intros n l r q i j f T I J P.
  assert (B : phase f j = false).
  { unfold translated_on in T. rewrite forallb_forall in T.
    apply negb_true_iff, T. apply in_seq; lia. }
  unfold access,generate. rewrite (proj2 (forward_contiguous _ _ _)).
  rewrite <- (delta_sound l r q j). fold f. unfold apply_frame,apply_at.
  rewrite B. cbn [signed]. destruct (i <=? pull (axes f) j) eqn:E.
  - apply Nat.leb_le in E. rewrite slot_readback by lia.
    unfold upper. cbn [fst snd]. rewrite push_pull. ring.
  - apply Nat.leb_gt in E. rewrite slot_readback by lia.
    unfold upper. cbn [fst snd]. ring.
Qed.

Example shifted_exchange_stream :
  let u := Z.of_nat in let f := delta [] [Offset Z.of_nat; Reindex exchange01] in
  let cells := generate 3 f u in
    map snd cells = [0;2;4;3;5;6]%Z /\
    access 3 f cells 2 0 = 4%Z /\ access 3 f cells 1 2 = 5%Z.
Proof. vm_compute; auto. Qed.
