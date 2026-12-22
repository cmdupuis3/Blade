(* Structural evidence belongs to the typed occurrence. Reading a variable
   starts a new spine. Retyping its storage is a boundary, and an erased
   wrapper cannot recreate evidence on the other side of a boundary. *)
From Stdlib Require Import List Arith Bool Lia.
From Blade Require Import BladeStructuralCalls BladeSharedTransform BladeStructuralAB.
From Blade Require BladeErasedViews BladeViewAlias.
Import ListNotations.
Module E := BladeErasedViews.
Module V := BladeViewAlias.

Definition advance_use (p : option input) s :=
  match s with
  | E.Pass => p
  | E.Keep o => option_map (fun x => V.extend x [o]) p
  | E.Boundary => None
  end.
Definition checked p steps := fold_left advance_use steps p.

Theorem blocked : forall steps, checked None steps = None.
Proof. induction steps as [|[|o|] rest IH]; cbn; assumption || reflexivity. Qed.

(* Relate incremental checking to the source projection, including the
   prefix of a previously named view. *)
Theorem check_project : forall steps x,
  checked (Some x) steps = option_map (V.extend x) (E.project steps).
Proof.
  induction steps as [|[|o|] rest IH]; intros x.
  - destruct x. unfold checked,V.extend. cbn. now rewrite app_nil_r.
  - apply IH.
  - change (checked (Some (V.extend x [o])) rest = option_map (V.extend x) (E.project (E.Keep o :: rest))).
    rewrite IH. cbn. destruct (E.project rest); cbn; auto.
    unfold V.extend. cbn. now rewrite <- app_assoc.
  - apply blocked.
Qed.

(* A pack can have arbitrary grouping. The compiler checks each leaf once,
   then flattens the argument slots for the consumer. *)
Inductive pack :=
| Leaf (p : option input) (steps : list E.stage)
| Join (l r : pack).
Fixpoint direct t :=
  match t with
  | Leaf p steps => [match p with
                     | Some x => option_map (V.extend x) (E.project steps)
                     | None => None end]
  | Join a b => direct a ++ direct b
  end.
Fixpoint splice t (acc : list (option input)) :=
  match t with
  | Leaf p steps => checked p steps :: acc
  | Join a b => splice a (splice b acc)
  end.

Theorem splice_direct : forall t acc, splice t acc = direct t ++ acc.
Proof.
  induction t as [[x|] steps|a IH b J]; intros acc; cbn.
  - now rewrite check_project.
  - now rewrite blocked.
  - now rewrite IH, J, app_assoc.
Qed.

Theorem same_partition : forall rank t pre post,
  labels rank (pre ++ splice t post) = labels rank (pre ++ direct t ++ post).
Proof. intros. now rewrite splice_direct. Qed.

(* Loop formers compare keys. Calls number classes. These decisions agree
   at any two distinct positions, even when BOTH have lost their origin. *)
Definition shares rank (l r : option input) :=
  match l,r with Some x,Some y => same rank x y | _,_ => false end.

Lemma unknown_later : forall xs rs i c,
  nth_error xs i = Some None ->
  nth_error (classify oriented_dec rs xs) i = Some c -> length rs <= c.
Proof.
  induction xs as [|x xs IH]; intros rs [|i] c E H; simpl in *; try discriminate.
  - inversion E; subst. inversion H; subst. simpl; lia.
  - specialize (IH _ _ _ E H). unfold extend in IH.
    destruct (number oriented_dec x rs <? length rs); [assumption|].
    rewrite length_app in IH; simpl in IH; lia.
Qed.

Lemma distinct_unknowns : forall xs rs i j,
  i < j -> nth_error xs i = Some None -> nth_error xs j = Some None ->
  nth_error (classify oriented_dec rs xs) i <> nth_error (classify oriented_dec rs xs) j.
Proof.
  induction xs as [|x xs IH]; intros rs [|i] [|j] L A B; simpl in *;
    try lia; try discriminate.
  - inversion A; subst. unfold extend at 1. simpl. rewrite Nat.ltb_irrefl.
    intro H. symmetry in H. pose proof (unknown_later _ _ _ _ B H) as F.
    rewrite length_app in F; simpl in F; lia.
  - eapply IH; eauto; lia.
Qed.

Theorem call_loop_agreement : forall rank xs i j l r,
  i < j -> nth_error xs i = Some l -> nth_error xs j = Some r ->
  (nth_error (labels rank xs) i = nth_error (labels rank xs) j <->
   shares rank l r = true).
Proof.
  intros rank xs i j l r L A B.
  destruct l as [x|], r as [y|].
  { now apply sharing_exact. }
  all: unfold labels; cbn [shares]; split; [intro H|discriminate].
  all: assert (P := class_witness oriented_dec (map (known rank) xs) [] i);
       assert (Q := class_witness oriented_dec (map (known rank) xs) [] j).
  1-2: rewrite nth_error_map, A in P; rewrite nth_error_map, B in Q;
       destruct (P _ eq_refl) as [c [C [M _]]]; destruct (Q _ eq_refl) as [d [D [N _]]];
       rewrite H, D in C; inversion C; subst; unfold known in *; cbn in M,N; congruence.
  exfalso. eapply (distinct_unknowns _ [] i j); [exact L|rewrite nth_error_map,A|rewrite nth_error_map,B|exact H]; reflexivity.
Qed.
