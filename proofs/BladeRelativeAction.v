(* Resolve type-checker evidence before comparing structural actions.
   Keys are valid at one fixed input type, version and evaluation site.
   The relative-action tests below are proposed rules, separate from
   the existing bare-variable call judgment. *)
From Stdlib Require Import List Arith Bool ZArith Lia.
From Blade Require Import BladeStructuralIdentity BladeStructuralCalls.
Import ListNotations.

(* TypeCheckSupport.aliasRootOf and loopOperandIdentity. Names and
   qualifiers are interned. The two entries are looked up by binder ID.
   The construction of the tables is a separate analysis. *)
Record entry := Entry { spelling : nat; binder : nat; qualifier : nat }.
Record site := Site {
  current : nat -> option nat;
  module_id : nat;
  in_body : bool;
  dotted : bool;
  fresh : option nat;
  shared : option identity;
  deferred_entry : option entry;
  stored_entry : option entry
}.
Definition resolves s x v :=
  match current s x with Some id => id =? v | None => false end.
Definition admitted s v row :=
  match row with
  | None => None
  | Some r =>
      if negb (binder r =? v) && negb (in_body s) &&
         (qualifier r =? module_id s) && negb (dotted s) &&
         resolves s (spelling r) (binder r) then Some r else None
  end.
Definition chosen s v :=
  match admitted s v (deferred_entry s) with
  | Some r => Some r
  | None => admitted s v (stored_entry s)
  end.
Definition fallback s name v :=
  match chosen s v with
  | Some r => Alias (Base (VariableRoot (spelling r))) name
  | None => Base (VariableRoot name)
  end.
Definition operand_id s name v :=
  match fresh s with
  | Some id => Alias (Base (LiteralRoot id)) name
  | None => match shared s with
            | Some key => if resolves s name v then key else fallback s name v
            | None => fallback s name v
            end
  end.

Lemma admitted_guard : forall s v row r, admitted s v row = Some r ->
  row = Some r /\ binder r <> v /\ in_body s = false /\
  qualifier r = module_id s /\ dotted s = false /\
  current s (spelling r) = Some (binder r).
Proof.
  intros s v [e|] r H; [|discriminate]. unfold admitted in H.
  destruct (_ && _) eqn:G; inversion H; subst.
  repeat rewrite andb_true_iff in G.
  repeat rewrite negb_true_iff in G.
  destruct G as [[[[A B] C] D] E]. apply Nat.eqb_neq in A. apply Nat.eqb_eq in C.
  unfold resolves in E. destruct (current s (spelling r)) as [x|]; [|discriminate].
  apply Nat.eqb_eq in E. subst. auto 8.
Qed.

Theorem chosen_guard : forall s v r, chosen s v = Some r ->
  (deferred_entry s = Some r \/ stored_entry s = Some r) /\
  binder r <> v /\ in_body s = false /\ qualifier r = module_id s /\
  dotted s = false /\ current s (spelling r) = Some (binder r).
Proof.
  intros s v r H. unfold chosen in H.
  destruct (admitted s v (deferred_entry s)) eqn:E.
  - inversion H; subst. apply admitted_guard in E. tauto.
  - apply admitted_guard in H. tauto.
Qed.

(* Source of the semantic premise: each table edge must have been
   certified at the same version. A surviving name cannot be shadowed. *)
Theorem alias_read_sound : forall (V : Type) (value : nat -> V) s name v,
  (forall r, (deferred_entry s = Some r \/ stored_entry s = Some r) ->
    qualifier r = module_id s -> value v = value (binder r)) ->
  current s name = Some v ->
  exists w, strip (fallback s name v) = VariableRoot w /\
    exists id, current s w = Some id /\ value v = value id.
Proof.
  intros V value s name v H B. unfold fallback.
  destruct (chosen s v) as [r|] eqn:C.
  - apply chosen_guard in C as [A [_ [_ [Q [_ E]]]]].
    exists (spelling r). split; [reflexivity|]. exists (binder r); auto.
  - exists name. split; [reflexivity|]. exists v; auto.
Qed.

(* A chain compiled by tnfNormal has a permutation and two parity
   bits. The following test permits different spellings of a chain.
   Swaps are compared at every axis, never on sampled coordinates. *)
Definition neutral rank ops :=
  same_perm rank ops [] && negb (odd_count is_neg ops) && negb (odd_count is_conj ops).
Definition identity_extension rank (a : root) ops :=
  if neutral rank ops then Some a else None.

Section Chains.
  Context {V : Type} (neg conj : V -> V).
  Hypothesis neg2 : forall x, neg (neg x) = x.
  Hypothesis conj2 : forall x, conj (conj x) = x.
  Hypothesis commute : forall x, neg (conj x) = conj (neg x).

  (* If the coordinate part vanishes, a single fixed action on
     stored payloads remains. This includes the identity. *)
  Theorem constant_action : forall rank ops base out,
    same_perm rank ops [] = true ->
    structural_read neg conj rank base ops out =
    option_map (fun x =>
      let y := if odd_count is_neg ops then neg x else x in
      if odd_count is_conj ops then conj y else y)
      (base (map out (axes rank))).
  Proof.
    intros rank ops base out H. unfold structural_read.
    assert (P : map (fun k => out (perm ops k)) (axes rank) = map out (axes rank)).
    { unfold same_perm in H. rewrite forallb_forall in H.
      apply map_ext_in. intros k K. specialize (H k K).
      apply Nat.eqb_eq in H. now rewrite H. }
    rewrite P. destruct (base _) as [x|]; [|reflexivity].
    cbn [option_map]. f_equal. now apply payload_parity.
  Qed.

  Theorem neutral_read : forall rank ops base out,
    neutral rank ops = true ->
    structural_read neg conj rank base ops out = structural_read neg conj rank base [] out.
  Proof.
    intros rank ops base out H. unfold neutral in H.
    repeat rewrite andb_true_iff in H. repeat rewrite negb_true_iff in H.
    destruct H as [[P N] C]. rewrite constant_action by exact P.
    now rewrite N,C.
  Qed.
End Chains.

(* The swap generator of S2 can act on result values by an
   involution. Symmetry is its trivial action. A diagonal may be
   omitted only with an additional fixed-value proof. *)
Section Exchange.
  Context {A B : Type} (rho : A -> A) (kernel : A -> A -> B)
          (mirror : B -> B).
  Definition law := forall x y, kernel y (rho x) = mirror (kernel x (rho y)).
  Definition result (q : nat -> A) i j := kernel (q i) (rho (q j)).
  Definition packed (q : nat -> A) i j :=
    if i <=? j then result q i j else mirror (result q j i).

  Theorem exchange_iff :
    law <-> forall q i j, result q j i = mirror (result q i j).
  Proof.
    split; [intros H q i j; apply H|].
    intros H x y. exact (H (fun i => if i =? 0 then x else y) 0 1).
  Qed.

  Theorem triangle_read : law -> forall q i j, packed q i j = result q i j.
  Proof.
    intros H q i j. unfold packed. destruct (i <=? j); [reflexivity|].
    symmetry. exact (proj1 exchange_iff H q j i).
  Qed.

  Theorem diagonal_fixed : law -> forall x, kernel x (rho x) = mirror (kernel x (rho x)).
  Proof. intros H x; apply H. Qed.

  Theorem strict_triangle : law -> forall zero,
    (forall x, kernel x (rho x) = zero) ->
    forall q i j, (if i =? j then zero else packed q i j) = result q i j.
  Proof.
    intros H z D q i j. destruct (i =? j) eqn:E.
    - apply Nat.eqb_eq in E; subst. symmetry; apply D.
    - now apply triangle_read.
  Qed.

  (* A sufficient rule assembled from reusable kernel certificates.
     rho here is involutive. The exchange and simultaneous-action
     certificates determine the output mirror by composition. *)
  Theorem derive_exchange : forall (swap simultaneous : B -> B),
    (forall x, rho (rho x) = x) ->
    (forall x y, kernel y x = swap (kernel x y)) ->
    (forall x y, kernel (rho x) (rho y) = simultaneous (kernel x y)) ->
    (forall z, mirror z = swap (simultaneous z)) -> law.
  Proof.
    intros swap simultaneous I S E M x y.
    rewrite M, <- E, I. apply S.
  Qed.
End Exchange.

Theorem mirror_order_two : forall (B : Type) (s t : B -> B),
  (forall x, s (s x) = x) -> (forall x, t (t x) = x) ->
  (forall x, s (t x) = t (s x)) -> forall x, s (t (s (t x))) = x.
Proof. intros B s t S T C x. rewrite (C (s (t x))), S, T. reflexivity. Qed.

Example negative_product : law Z.opp Z.mul (fun x => x).
Proof. intros x y. ring. Qed.
Example negative_sum : law Z.opp Z.add Z.opp.
Proof. intros x y. ring. Qed.
Example negative_sum_zero : forall x, (x + - x = 0)%Z.
Proof. intros x. ring. Qed.

Definition mixed (x y : Z) := (x + y + x * y)%Z.
Example mixed_commutes : forall x y, mixed x y = mixed y x.
Proof. intros x y. unfold mixed. ring. Qed.
Example fixed_negation_is_insufficient :
  ~ law Z.opp mixed (fun x => x) /\ ~ law Z.opp mixed Z.opp.
Proof. split; intro H; specialize (H 2%Z 3%Z); vm_compute in H; discriminate. Qed.

Example proposed_layout_delta :
  let r := VariableRoot 0 in let ops := [Swap 0 1; Swap 0 1] in
  call_layout true (Some r) None = DensePair /\
  call_layout true (Some r) (identity_extension 2 r ops) = SymmetricPair /\
  call_layout false (Some r) (identity_extension 2 r ops) = DensePair.
Proof. repeat split. Qed.

(* Two operands can both be transformed. Equal axis maps permit a
   relative payload action even when neither axis map is the identity.
   This is a recognizer over typed chains at one stable root. *)
Record action := Action { sign : bool; star : bool }.
Definition difference l r :=
  Action (xorb (odd_count is_neg l) (odd_count is_neg r))
         (xorb (odd_count is_conj l) (odd_count is_conj r)).
Definition relative rank l r :=
  if same_perm rank l r then Some (difference l r) else None.

Section Relative.
  Context {V : Type} (neg conj : V -> V).
  Hypothesis neg2 : forall x, neg (neg x) = x.
  Hypothesis conj2 : forall x, conj (conj x) = x.
  Hypothesis commute : forall x, neg (conj x) = conj (neg x).

  Definition acting a x :=
    let y := if sign a then neg x else x in if star a then conj y else y.

  Lemma action_order_two : forall a x, acting a (acting a x) = x.
  Proof.
    intros [[] []] x; cbn [acting sign star]; rewrite ?commute, ?neg2, ?conj2; auto.
  Qed.

  Lemma relative_payload : forall l r x,
    payload neg conj r x = acting (difference l r) (payload neg conj l x).
  Proof.
    intros l r x.
    rewrite !(payload_parity neg conj neg2 conj2 commute).
    unfold difference, acting. cbn [sign star].
    destruct (odd_count is_neg l), (odd_count is_neg r),
      (odd_count is_conj l), (odd_count is_conj r);
      cbn; rewrite ?commute, ?neg2, ?conj2; reflexivity.
  Qed.

  Theorem relative_sound : forall rank l r a base out,
    relative rank l r = Some a ->
    structural_read neg conj rank base r out =
    option_map (acting a) (structural_read neg conj rank base l out).
  Proof.
    intros rank l r a base out H. unfold relative in H.
    destruct (same_perm rank l r) eqn:E; inversion H; subst.
    unfold same_perm in E. rewrite forallb_forall in E.
    assert (P : map (fun k => out (perm l k)) (axes rank) =
                map (fun k => out (perm r k)) (axes rank)).
    { apply map_ext_in; intros k K. specialize (E k K).
      apply Nat.eqb_eq in E. now rewrite E. }
    unfold structural_read. rewrite P. destruct (base _); [|reflexivity].
    cbn [option_map]. f_equal. apply relative_payload.
  Qed.

  (* Here a cell is an optional stored payload. A row kernel must
     separately lift the relation to rows or other whole argument types. *)
  Theorem relative_triangle : forall (B : Type) (kernel : option V -> option V -> B)
     mirror rank l r a base (coord : nat -> nat -> nat),
    relative rank l r = Some a ->
    law (option_map (acting a)) kernel mirror ->
    let q := fun i => structural_read neg conj rank base l (coord i) in
    forall i j, packed (option_map (acting a)) kernel mirror q i j =
      kernel (q i) (structural_read neg conj rank base r (coord j)).
  Proof.
    intros B kernel mirror rank l r a base coord H L q i j.
    rewrite (relative_sound rank l r a base (coord j) H).
    apply triangle_read. exact L.
  Qed.
End Relative.

Example nontrivial_common_frame :
  relative 3 [Swap 0 1; Conj] [Neg; Swap 0 1; Conj] = Some (Action true false) /\
  relative 3 [Swap 0 1] [Swap 1 2] = None.
Proof. split; reflexivity. Qed.

(* A row-valued example corresponding to the prodsum call of
   index-types/563. Use the existing integer layout semantics. *)
From Blade Require BladeLayout.
Module L := BladeLayout.

Definition row_neg (x : nat -> Z) := fun k => Z.opp (x k).
Definition dot n (x y : nat -> Z) :=
  L.zsum (map (fun k => Z.mul (x k) (y k)) (seq 0 n)).

Theorem row_neg_exchange : forall n, law row_neg (dot n) (fun z => z).
Proof.
  intros n x y. unfold dot, row_neg. apply L.zsum_ext. intro k; ring.
Qed.

(* When Q is antisymmetric, f(Q,Q^T) with the dot kernel is symmetric,
   although Q^T is generally another value. No coordinate reversal or
   fold reassociation occurs in the proof. *)
Theorem antisymmetric_gram : forall n (q : nat -> nat -> Z),
  (forall i j, q j i = Z.opp (q i j)) ->
  forall i j, packed row_neg (dot n) (fun z => z) q i j =
              dot n (q i) (L.mtr q j).
Proof.
  intros n q A i j. rewrite triangle_read by apply row_neg_exchange.
  unfold result, dot, row_neg. apply L.zsum_ext. intro k.
  now rewrite (L.transpose_negates_when_antisymmetric q A j k).
Qed.

(* Even an exchange law with a valid order-two mirror does not imply
   a zero diagonal when the representation has nonzero fixed points.
   For example, additive inversion in a two-element additive group
   is the identity. *)
Example fixed_point_can_be_nonzero :
  let k := fun (_ _ : bool) => true in
  law (fun x => x) k (fun x => x) /\ k false false <> false.
Proof. split; [intros x y; reflexivity|discriminate]. Qed.
