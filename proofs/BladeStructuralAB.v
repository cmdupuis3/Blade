(* A changes eligibility before elaboration. B is a private realization
   of an already fixed dense contract. They have different hypotheses. *)
From Stdlib Require Import List Arith Bool Lia.
From Blade Require Import BladeStructuralIdentity BladeStructuralCalls
  BladeRelativeAction BladeSharedTransform.
From Blade Require BladeOrbitEmission BladeMaterialization.
Import ListNotations.
Module O := BladeOrbitEmission.
Module M := BladeMaterialization.

(* At a fixed sort and rank, intern the oriented view, not the spelling.
   An opaque position still receives a fresh label from classify. *)
Record input := Input { spelling_id : identity; version : nat; ops : list op }.
Record oriented := Oriented {
  backing : root; generation : nat; projection : list nat; effect : action
}.
Definition oriented_dec (a b : oriented) : {a = b} + {a <> b}.
Proof. decide equality; [decide equality; apply Bool.bool_dec |
  apply list_eq_dec; apply Nat.eq_dec | apply Nat.eq_dec | apply root_dec]. Defined.
Definition key rank x :=
  let '(p,a) := summarize rank (ops x) in
  Oriented (strip (spelling_id x)) (version x) p a.
Definition known rank (x : option input) := option_map (key rank) x.
Definition labels rank xs := classify oriented_dec [] (map (known rank) xs).
Definition same rank x y :=
  if oriented_dec (key rank x) (key rank y) then true else false.

Theorem sharing_exact : forall rank xs i j x y,
  nth_error xs i = Some (Some x) -> nth_error xs j = Some (Some y) ->
  (nth_error (labels rank xs) i = nth_error (labels rank xs) j <->
   same rank x y = true).
Proof.
  intros rank xs i j x y X Y. unfold labels,same.
  rewrite (classes_exact oriented_dec _ i j (key rank x) (key rank y))
    by (rewrite nth_error_map; now rewrite ?X,?Y).
  destruct (oriented_dec _ _); intuition congruence.
Qed.

Definition layoutA rank eligible x y :=
  if eligible && same rank x y then SymmetricPair else DensePair.

Theorem share_version : forall rank x y, same rank x y = true ->
  strip (spelling_id x) = strip (spelling_id y) /\ version x = version y.
Proof.
  intros rank x y. unfold same. destruct (oriented_dec _ _) as [E|]; [|discriminate].
  unfold key in E. rewrite !summarize_correct in E. inversion E; auto.
Qed.

Theorem neutral_key : forall rank r v os, neutral rank os = true ->
  key rank (Input r v os) = key rank (Input r v []).
Proof.
  intros rank r v os H. unfold neutral in H.
  repeat rewrite andb_true_iff in H. repeat rewrite negb_true_iff in H.
  destruct H as [[P N] C]. apply perm_test in P.
  unfold key. cbn [ops]. rewrite !summarize_correct, P. unfold parity.
  now rewrite N,C.
Qed.

Theorem replace_argument : forall rank x y z eligible,
  key rank x = key rank y ->
  layoutA rank eligible x z = layoutA rank eligible y z.
Proof. intros. unfold layoutA,same. now rewrite H. Qed.

Example a_and_b_differ :
  let q := Base (VariableRoot 0) in let t := [Swap 0 1; Swap 0 1] in
  layoutA 2 true (Input q 0 []) (Input q 0 t) = SymmetricPair /\
  layoutA 2 false (Input q 0 []) (Input q 0 t) = DensePair /\
  layoutA 2 true (Input q 0 []) (Input q 1 t) = DensePair /\
  layoutA 2 true (Input q 0 []) (Input q 0 [Neg]) = DensePair.
Proof. repeat split. Qed.

Section Calls.
  Context {V B : Type} (neg conj : V -> V).
  Hypothesis neg2 : forall x, neg (neg x) = x.
  Hypothesis conj2 : forall x, conj (conj x) = x.
  Hypothesis commute : forall x, neg (conj x) = conj (neg x).
  Variable rank : nat.
  Variable cells : root -> nat -> list nat -> option V.
  Variable coord : nat -> nat -> nat.
  Definition readA x i := structural_read neg conj rank
    (cells (strip (spelling_id x)) (version x)) (ops x) (coord i).

  Lemma key_read : forall x y, key rank x = key rank y ->
    forall i, readA x i = readA y i.
  Proof.
    intros x y E i. unfold key in E. rewrite !summarize_correct in E.
    inversion E as [[R T P N C]]. unfold readA, structural_read.
    rewrite <- (map_map (perm (ops x)) (coord i) (axes rank)),
            <- (map_map (perm (ops y)) (coord i) (axes rank)).
    rewrite R,T,P. destruct (cells _ _ _); [|reflexivity].
    cbn [option_map]. rewrite !(payload_parity neg conj neg2 conj2 commute).
    now rewrite N,C.
  Qed.

  Variable kernel : option V -> option V -> B.
  Definition direct x y i j := kernel (readA x i) (readA y j).
  Definition canonicalA eligible x y i j :=
    match layoutA rank eligible x y with
    | SymmetricPair => if i <=? j then direct x y i j else direct x y j i
    | DensePair => direct x y i j
    end.

  (* No commutativity premise. These are two canonical evaluations. *)
  Theorem substituteA : forall x y x' y' eligible i j,
    key rank x = key rank x' -> key rank y = key rank y' ->
    layoutA rank eligible x y = layoutA rank eligible x' y' /\
    canonicalA eligible x y i j = canonicalA eligible x' y' i j.
  Proof.
    intros x y x' y' e i j L R. unfold canonicalA,layoutA,same,direct.
    rewrite L,R. split; [reflexivity|].
    now rewrite !(key_read x x' L), !(key_read y y' R).
  Qed.

  Theorem exactA : (forall u v, kernel u v = kernel v u) ->
    forall e x y i j, canonicalA e x y i j = direct x y i j.
  Proof.
    intros H e x y i j. unfold canonicalA,layoutA,same.
    destruct e, (oriented_dec _ _) as [E|]; cbn; try reflexivity.
    destruct (i <=? j); [reflexivity|]. unfold direct.
    rewrite !(key_read x y E). apply H.
  Qed.

  (* B needs an exact exchange law. A relative action is insufficient.
     The buffer stores actual representative evaluations in DMWF order. *)
  Variable base : list nat -> option V.
  Variable l r : list op.
  Variable a : action.
  Variable mirror : B -> B.
  Hypothesis related : relative_test rank l r = Some a.
  Hypothesis exchange : law (option_map (acting neg conj a)) kernel mirror.
  Definition dense (ij : nat * nat) :=
    kernel (structural_read neg conj rank base l (coord (fst ij)))
           (structural_read neg conj rank base r (coord (snd ij))).
  Definition stream n := O.emit dense 0 (O.triangle n).
  Variable default : B.
  Definition private_read n (ij : nat * nat) :=
    let '(i,j) := ij in
    let fetch p := nth (O.rank n p) (map snd (stream n)) default in
    if (i <? n) && (j <? n) then
      if i <=? j then fetch (i,j) else mirror (fetch (j,i))
    else dense ij.

  Theorem b_forward : forall n, map fst (stream n) = seq 0 (n*(n+1)/2).
  Proof.
    intros. unfold stream. rewrite (proj1 (O.forward_contiguous _ _ _)).
    rewrite <- O.stream_length, Nat.mul_comm, Nat.div_mul by lia. reflexivity.
  Qed.

  Lemma b_exchange : forall i j, dense (j,i) = mirror (dense (i,j)).
  Proof.
    intros. unfold dense. cbn [fst snd]. pose proof related as H.
    rewrite relative_correspondence in H.
    rewrite !(relative_sound neg conj neg2 conj2 commute rank l r a base _ H).
    apply exchange.
  Qed.

  Theorem b_exact : forall n ij, private_read n ij = dense ij.
  Proof.
    intros n [i j]. unfold private_read,stream.
    destruct ((i <? n) && (j <? n)) eqn:E; [|reflexivity].
    apply andb_true_iff in E as [I J]. apply Nat.ltb_lt in I,J.
    rewrite (proj2 (O.forward_contiguous _ _ _)).
    destruct (i <=? j) eqn:L.
    - apply Nat.leb_le in L. apply O.slot_readback; lia.
    - apply Nat.leb_gt in L. rewrite O.slot_readback by lia. symmetry. apply b_exchange.
  Qed.

  (* Preserve the dense key for any consumer in the materialization
     calculus, including snapshots, failures, ordered writes and prints. *)
  Theorem b_context : forall n program before after env name store,
    M.run_program default before program (M.bind env name dense) store =
    M.run_program default after program (M.bind env name (private_read n)) store.
  Proof.
    intros. apply M.program_policy_equivalence. apply M.bind_congruent.
    - apply M.env_equiv_refl.
    - intro ij. symmetry. apply b_exact.
  Qed.
End Calls.
