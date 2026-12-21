(* P1. The inputs here are already checked array operands, in the order
   of relevant positions. We do not infer alias eligibility, rank, units,
   or a kernel law. Concrete identifiers are interned as natural numbers. *)
From Stdlib Require Import List Arith Bool Lia.
From Blade Require Import BladeStructuralIdentity.
Import ListNotations.

(* Types.sameIdentity. Strip only the spelling of a certified AIDAlias.
   Different constructors live in separate namespaces. *)
Inductive root :=
| VariableRoot (name : nat)
| ParameterRoot (name slot : nat)
| LiteralRoot (id : nat).

Inductive identity :=
| Base (r : root)
| Alias (parent : identity) (spelling : nat).

Fixpoint strip (i : identity) :=
  match i with Base r => r | Alias p _ => strip p end.

Definition root_dec (a b : root) : {a = b} + {a <> b}.
Proof. decide equality; apply Nat.eq_dec. Defined.

(* TypeCheckSupport.sharingInstanceHead. None reserves one slot and
   never matches, even against itself. This avoids reliance on negative
   literal sentinels being fresh. *)
Section Classes.
  Context {A : Type} (eqd : forall a b : A, {a = b} + {a <> b}).

  Fixpoint position (a : A) (rs : list (option A)) : nat :=
    match rs with
    | [] => 0
    | Some b :: rest => if eqd a b then 0 else S (position a rest)
    | None :: rest => S (position a rest)
    end.

  Definition number (x : option A) (rs : list (option A)) :=
    match x with None => length rs | Some a => position a rs end.

  Definition extend rs x :=
    if number x rs <? length rs then rs else rs ++ [x].

  Fixpoint classify rs xs : list nat :=
    match xs with
    | [] => []
    | x :: tail => number x rs :: classify (extend rs x) tail
    end.

  Lemma position_spec : forall a rs,
    (position a rs < length rs /\ nth_error rs (position a rs) = Some (Some a))
    \/ (position a rs = length rs /\ ~ In (Some a) rs).
  Proof.
    intros a rs; induction rs as [|[b|] rs IH]; simpl.
    - auto.
    - destruct (eqd a b) as [->|H].
      + left; split; [lia | reflexivity].
      + destruct IH as [[L E]|[L E]].
        * left; simpl; split; [lia|assumption].
        * right; split; [lia|intros [K|K]; congruence].
    - destruct IH as [[L E]|[L E]].
      + left; simpl; auto with arith.
      + right; split; [lia|intros [K|K]; congruence].
  Qed.

  Lemma position_prefix : forall a rs more,
    position a rs < length rs -> position a (rs ++ more) = position a rs.
  Proof.
    intros a rs more; induction rs as [|[b|] rs IH]; simpl; intro H.
    - lia.
    - destruct (eqd a b); [auto|f_equal; apply IH; lia].
    - f_equal; apply IH; lia.
  Qed.

  Lemma position_append : forall a rs,
    position a rs = length rs -> position a (rs ++ [Some a]) = length rs.
  Proof.
    intros a rs; induction rs as [|[b|] rs IH]; simpl; intro H.
    - destruct (eqd a a); congruence.
    - destruct (eqd a b); [lia|f_equal; apply IH; lia].
    - f_equal; apply IH; lia.
  Qed.

  (* From any prefix each emitted label still refers to its representative
     at the end. Earlier classes never move, including across opaque slots. *)
  Fixpoint finish rs xs :=
    match xs with [] => rs | x :: tail => finish (extend rs x) tail end.

  Lemma finish_prefix : forall xs rs, exists more, finish rs xs = rs ++ more.
  Proof.
    induction xs as [|x xs IH]; intros rs; simpl.
    - exists []; now rewrite app_nil_r.
    - destruct (IH (extend rs x)) as [more ->].
      unfold extend; destruct (number x rs <? length rs).
      + now exists more.
      + exists ([x] ++ more); now rewrite app_assoc.
  Qed.

  Lemma number_stable : forall x rs more,
    nth_error (extend rs x ++ more) (number x rs) = Some x /\
    forall a, x = Some a -> position a (extend rs x ++ more) = number x rs.
  Proof.
    intros [a|] rs more; unfold extend, number.
    - destruct (position_spec a rs) as [[L E]|[L E]].
      + rewrite (proj2 (Nat.ltb_lt _ _) L), nth_error_app1 by assumption.
        split; auto. intros b H; inversion H; subst. now apply position_prefix.
      + rewrite L, Nat.ltb_irrefl, <- app_assoc, nth_error_app2 by lia.
        rewrite Nat.sub_diag; split; [reflexivity|].
        intros b H; inversion H; subst.
        rewrite app_assoc, position_prefix.
        * now apply position_append.
        * rewrite position_append by assumption. rewrite length_app; simpl; lia.
    - rewrite Nat.ltb_irrefl, <- app_assoc, nth_error_app2 by lia.
      rewrite Nat.sub_diag; split; [reflexivity|discriminate].
  Qed.

  Theorem class_witness : forall xs rs i x,
    nth_error xs i = Some x ->
    exists c, nth_error (classify rs xs) i = Some c /\
      nth_error (finish rs xs) c = Some x /\
      forall a, x = Some a -> position a (finish rs xs) = c.
  Proof.
    induction xs as [|y xs IH]; intros rs [|i] x H; simpl in *; try discriminate.
    - inversion H; subst. destruct (finish_prefix xs (extend rs x)) as [more ->].
      exists (number x rs); split; [reflexivity|apply number_stable].
    - now apply IH.
  Qed.

  Theorem classes_exact : forall xs i j a b,
    nth_error xs i = Some (Some a) -> nth_error xs j = Some (Some b) ->
    (nth_error (classify [] xs) i = nth_error (classify [] xs) j <-> a = b).
  Proof.
    intros xs i j a b Ha Hb.
    destruct (class_witness xs [] i _ Ha) as [c [C [M P]]].
    destruct (class_witness xs [] j _ Hb) as [d [D [N Q]]].
    specialize (P a eq_refl); specialize (Q b eq_refl).
    split; intro H; congruence.
  Qed.

End Classes.

(* A fresh opaque position cannot reuse a previous label. Conversely,
   two known positions coincide exactly on equality of stripped roots. *)
Definition partition := classify root_dec [].

Lemma opaque_fresh : forall xs rs i c,
  nth_error xs i = Some None ->
  nth_error (classify root_dec rs xs) i = Some c -> length rs <= c.
Proof.
  induction xs as [|x xs IH]; intros rs [|i] c E H; simpl in *; try discriminate.
  - inversion E; subst. inversion H; subst. simpl; lia.
  - specialize (IH _ _ _ E H). unfold extend in IH.
    destruct (number root_dec x rs <? length rs); [assumption|].
    rewrite length_app in IH; simpl in IH; lia.
Qed.

Theorem opaque_unique : forall xs rs i j,
  i < j -> nth_error xs i = Some None -> nth_error xs j = Some None ->
  nth_error (classify root_dec rs xs) i <> nth_error (classify root_dec rs xs) j.
Proof.
  induction xs as [|x xs IH]; intros rs [|i] [|j] L A B; simpl in *;
    try lia; try discriminate.
  - inversion A; subst. unfold extend at 1. simpl. rewrite Nat.ltb_irrefl.
    intro H. symmetry in H. pose proof (opaque_fresh _ _ _ _ B H) as F.
    rewrite length_app in F; simpl in F; lia.
  - eapply IH; eauto; lia.
Qed.

(* OptimizeTranspose.composeSwaps updates p[k] from the innermost
   operation out. Slots here are stored payloads, never implicit zeros. *)
Inductive op := Swap (i j : nat) | Neg | Conj.

Definition move (o : op) (k : nat) :=
  match o with
  | Swap a b => if k =? a then b else if k =? b then a else k
  | _ => k
  end.

Fixpoint perm (ops : list op) k :=
  match ops with [] => k | o :: tail => perm tail (move o k) end.

Definition is_neg o := match o with Neg => true | _ => false end.
Definition is_conj o := match o with Conj => true | _ => false end.
Definition odd_count (test : op -> bool) ops := Nat.odd (length (filter test ops)).
Definition axes rank := seq 0 rank.
Definition same_perm rank u v :=
  forallb (fun k => perm u k =? perm v k) (axes rank).
Definition is_swap o := match o with Swap _ _ => true | _ => false end.

Definition normal (ops candidate : list op) :=
  candidate ++ (if odd_count is_neg ops then [Neg] else []) ++
               (if odd_count is_conj ops then [Conj] else []).

Section Payload.
  Context {V : Type} (neg conj : V -> V).
  Hypothesis neg_twice : forall v, neg (neg v) = v.
  Hypothesis conj_twice : forall v, conj (conj v) = v.
  Hypothesis commute : forall v, neg (conj v) = conj (neg v).

  Definition act o v :=
    match o with Neg => neg v | Conj => conj v | Swap _ _ => v end.
  Fixpoint payload ops v :=
    match ops with [] => v | o :: tail => payload tail (act o v) end.

  Lemma odd_cons : forall test o ops,
    odd_count test (o :: ops) =
      if test o then negb (odd_count test ops) else odd_count test ops.
  Proof.
    unfold odd_count; intros; simpl. destruct (test o); [|reflexivity].
    cbn [length]. rewrite Nat.odd_succ, Nat.negb_odd. reflexivity.
  Qed.

  Lemma payload_parity : forall ops v,
    payload ops v =
    let w := if odd_count is_neg ops then neg v else v in
    if odd_count is_conj ops then conj w else w.
  Proof.
    induction ops as [|o ops IH]; intros v; [reflexivity|].
    rewrite !odd_cons. cbn [payload].
    rewrite IH. destruct o, (odd_count is_neg ops), (odd_count is_conj ops);
      cbn; rewrite ?neg_twice, ?commute, ?conj_twice; reflexivity.
  Qed.

  Lemma normal_payload : forall candidate ops v,
    forallb is_swap candidate = true ->
    payload (normal ops candidate) v = payload ops v.
  Proof.
    induction candidate as [|[i j| |] cs IH]; intros ops v H; try discriminate.
    - rewrite (payload_parity ops v). unfold normal.
      destruct (odd_count is_neg ops), (odd_count is_conj ops); reflexivity.
    - apply IH; exact H.
  Qed.

  (* A stored read is given the source index tuple, in axis order.
     None is structural zero. Actions touch only Some payloads. *)
  Definition structural_read rank (base : list nat -> option V) ops (out : nat -> nat) :=
    option_map (payload ops)
      (base (map (fun k => out (perm ops k)) (axes rank))).

  Lemma normal_perm : forall candidate ops k,
    perm (normal ops candidate) k = perm candidate k.
  Proof.
    induction candidate as [|o cs IH]; intros ops k.
    - unfold normal. destruct (odd_count is_neg ops), (odd_count is_conj ops);
        reflexivity.
    - apply IH.
  Qed.

  (* The third component of tnfNormal is a runtime check. No correctness
     or minimality assumption about the search producing candidate. *)
  Theorem checked_normalization : forall rank ops candidate base out,
    forallb is_swap candidate = true ->
    same_perm rank ops candidate = true ->
    structural_read rank base (normal ops candidate) out =
    structural_read rank base ops out.
  Proof.
    intros rank ops candidate base out Hs Hp.
    unfold structural_read. unfold same_perm in Hp.
    rewrite forallb_forall in Hp.
    assert (E : map (fun k => out (perm (normal ops candidate) k)) (axes rank)
              = map (fun k => out (perm ops k)) (axes rank)).
    { apply map_ext_in. intros k Hk. rewrite normal_perm.
      specialize (Hp k Hk). apply Nat.eqb_eq in Hp. now rewrite Hp. }
    rewrite E. destruct (base _) as [v|]; [cbn; f_equal; now apply normal_payload|reflexivity].
  Qed.
End Payload.

(* At one fixed input type a structural expression is a base identifier
   and an innermost-first chain. A certified symmetric identity was already
   erased by inference. Only a bare variable is visible to sharing. *)
Record operand (X : Type) := Arg { name_of : X; chain : list op }.
Arguments Arg {X} _ _.
Arguments name_of {X} _.
Arguments chain {X} _.

Definition subst {X Y} (s : X -> operand Y) (x : operand X) :=
  Arg (name_of (s (name_of x))) (chain (s (name_of x)) ++ chain x).

Definition visible {X} (env : X -> identity) (x : operand X) :=
  match chain x with [] => Some (strip (env (name_of x))) | _ => None end.

Definition call_layout (eligible : bool) (a b : option root) :=
  if eligible then
    match partition [a;b] with [0;0] => SymmetricPair | _ => DensePair end
  else DensePair.

Theorem compact_iff : forall eligible a b,
  call_layout eligible a b = SymmetricPair <->
  eligible = true /\ exists r, a = Some r /\ b = Some r.
Proof.
  intros [|] [x|] [y|]; cbn [call_layout partition classify extend number position
      length app Nat.ltb Nat.leb]; try (split; [discriminate | intros [E [r [A B]]]; congruence]).
  destruct (root_dec y x) as [->|N].
  - split; [intros; split; [reflexivity|exists x; auto]|intros; reflexivity].
  - split; [discriminate|intros [_ [r [A B]]]; congruence].
Qed.

Section Calls.
  Context {X Y V R : Type} (neg conj : V -> V) (rank : nat)
    (cells : root -> list nat -> option V).
  Definition view {Z} (env : Z -> identity) (x : operand Z) :=
    structural_read neg conj rank (cells (strip (env (name_of x)))) (chain x).

  (* kernel sees two complete arrays and the two output indices. For a
     Gram call it can take the dot product of the selected rows. *)
  Definition array_read := (nat -> nat) -> option V.
  Variable kernel : array_read -> array_read -> nat -> nat -> R.

  Definition canonical layout u v i j :=
    match layout with
    | DensePair => kernel u v i j
    | SymmetricPair => if i <=? j then kernel u v i j else kernel u v j i
    end.

  Definition call {Z} (env : Z -> identity) eligible (a b : operand Z) :=
    let l := call_layout eligible (visible env a) (visible env b) in
    (l, canonical l (view env a) (view env b)).

  (* The return type and all canonical reads survive a simultaneous
     substitution of transparent aliases, even under structural chains.
     No exchange assumption is needed to preserve the chosen evaluation. *)
  Theorem alias_substitution : forall (env : X -> identity) (env' : Y -> identity)
      (s : X -> operand Y),
    (forall x, chain (s x) = []) ->
    (forall x, strip (env' (name_of (s x))) = strip (env x)) ->
    forall eligible a b,
      call env' eligible (subst s a) (subst s b) = call env eligible a b.
  Proof.
    intros env env' s H K eligible [a u] [b v].
    unfold call, view, visible, subst; cbn [name_of chain].
    now rewrite !H, !K.
  Qed.

  (* Stronger, optional law to compare against a dense evaluation. A
     licence to choose canonical order alone does not imply this law. *)
  Theorem canonical_agrees_with_dense :
    (forall u i j, kernel u u i j = kernel u u j i) ->
    forall (env : X -> identity) eligible a b i j,
      snd (call env eligible a b) i j = kernel (view env a) (view env b) i j.
  Proof.
    intros H env eligible [a u] [b v] i j. unfold call; cbn [snd].
    destruct (call_layout _ _ _) eqn:E; [|reflexivity].
    apply compact_iff in E as [_ [r [A B]]].
    destruct u, v; try discriminate.
    unfold visible in A,B; cbn [name_of chain] in A,B.
    unfold view, canonical; cbn [name_of chain].
    destruct (i <=? j); [reflexivity|].
    assert (K : strip (env a) = strip (env b)) by congruence.
    rewrite K. apply H.
  Qed.

  (* A consumer comparing arrays extensionally, with the type and
     orientation decision frozen before the optimizer runs. *)
  Hypothesis respects_reads : forall (u v u' v' : array_read),
    (forall x, u x = u' x) -> (forall x, v x = v' x) ->
    forall i j, kernel u v i j = kernel u' v' i j.
  Hypothesis neg2 : forall x, neg (neg x) = x.
  Hypothesis conj2 : forall x, conj (conj x) = x.
  Hypothesis commute_actions : forall x, neg (conj x) = conj (neg x).

  Theorem normalize_frozen_call : forall (env : X -> identity) eligible a b ms i j,
    forallb is_swap ms = true -> same_perm rank (chain b) ms = true ->
    let b' := Arg (name_of b) (normal (chain b) ms) in
    canonical (fst (call env eligible a b)) (view env a) (view env b') i j =
    snd (call env eligible a b) i j.
  Proof.
    intros env eligible a b ms i j H E b'.
    assert (K : forall x, view env b' x = view env b x).
    { intros x. unfold b', view; cbn [chain name_of].
      now apply checked_normalization. }
    unfold call; cbn [fst snd]. destruct (call_layout _ _ _); unfold canonical.
    - destruct (i <=? j); apply respects_reads; auto.
    - apply respects_reads; auto.
  Qed.
End Calls.

Example double_swap_boundary :
  let q := Arg 0 [] in let twice := Arg 0 [Swap 0 1; Swap 0 1] in
  let env := fun n => Base (VariableRoot n) in
  same_perm 2 (chain twice) [] = true /\
  call_layout true (visible env q) (visible env twice) = DensePair /\
  call_layout true (visible env q) (visible env q) = SymmetricPair.
Proof. repeat split. Qed.

(* Arbitrary structural substitution at one array sort, independently
   of whether the substituted operand is still a visible name. *)
Lemma perm_append : forall u v k,
  perm (u ++ v) k = perm v (perm u k).
Proof. induction u; intros; simpl; auto. Qed.

Lemma payload_append : forall (V : Type) (neg conj : V -> V) u v x,
  payload neg conj (u ++ v) x = payload neg conj v (payload neg conj u x).
Proof. intros V neg conj u; induction u; intros; simpl; auto. Qed.

Section Substitution.
  Context {X Y V : Type} (neg conj : V -> V).

  Definition through (ops : list op) (base : (nat -> nat) -> option V) (out : nat -> nat) :=
    option_map (payload neg conj ops) (base (fun k => out (perm ops k))).

  Definition interpret {Z} (env : Z -> (nat -> nat) -> option V) (a : operand Z) :=
    through (chain a) (env (name_of a)).

  Theorem structural_substitution : forall (env : Y -> (nat -> nat) -> option V),
    (forall y (u v : nat -> nat), (forall k, u k = v k) -> env y u = env y v) ->
    forall (s : X -> operand Y) a out,
    interpret env (subst s a) out = interpret (fun x => interpret env (s x)) a out.
  Proof.
    intros env H s [x u] out. unfold interpret, subst, through; cbn [name_of chain].
    destruct (s x) as [y v]; cbn [name_of chain].
    rewrite (H y (fun k => out (perm (v ++ u) k)) (fun k => out (perm u (perm v k))))
      by (intro k; now rewrite perm_append).
    destruct (env y _); cbn; [now rewrite payload_append|reflexivity].
  Qed.
End Substitution.
