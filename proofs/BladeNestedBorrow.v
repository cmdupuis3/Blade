(* Compositional validator for nested range bodies. The existing
   two-walk analysis can propose an invariant. This additional check
   verifies the back edge, including every nested range, independently.
   It may conservatively reject a program accepted by the F# shortcut. *)
From Stdlib Require Import List Bool Arith.
From Blade Require Import BladeBorrowExecution BladeBorrowLoop.
Import ListNotations.

Section Nested.
  Context {V X : Type} (reads : nat -> footprint).
  Definition weaker (d e : facts) := forall b, below (d b) (e b).
  Lemma join_weaker_l : forall d e, weaker d (join d e).
  Proof. intros d e b; unfold join; destruct (d b),(e b); cbn; auto; discriminate. Qed.
  Lemma join_weaker_r : forall d e, weaker e (join d e).
  Proof. intros d e b; unfold join; destruct (d b),(e b); cbn; auto; discriminate. Qed.

  Inductive block :=
  | Atom (p : @code V X)
  | Then (l r : block)
  | Either (l r : block)
  | Range (invariant : facts) (body : block).

  (* One certificate covers every trip count. No assumed loop bound. *)
  Inductive verified : facts -> block -> facts -> Prop :=
  | atom_ok d p e : check reads p d = Some e -> verified d (Atom p) e
  | then_ok d l m r e : verified d l m -> verified m r e -> verified d (Then l r) e
  | either_ok d l m r e : verified d l m -> verified d r e ->
      verified d (Either l r) (join m e)
  | range_ok d i body e : weaker d i -> verified i body e -> weaker e i ->
      verified d (Range i body) i.

  (* An execution witness chooses branches and unrolls only the
     iterations actually taken. Each nested invocation is independent. *)
  Inductive executes : block -> @code V X -> Prop :=
  | atom_run p : executes (Atom p) p
  | then_run l r a b : executes l a -> executes r b -> executes (Then l r) (Seq a b)
  | left_run l r a : executes l a -> executes (Either l r) a
  | right_run l r a : executes r a -> executes (Either l r) a
  | done_run i body : executes (Range i body) Skip
  | more_run i body a rest : executes body a -> executes (Range i body) rest ->
      executes (Range i body) (Seq a rest).

  Variable zero : V.
  Variable layout : nat -> @M.descriptor X V.
  Variable cell : nat -> (nat -> V) -> nat -> V.
  Hypothesis ext : forall b (m n : nat -> V), (forall a, m a = n a) ->
    forall k, cell b m k = cell b n k.
  Local Notation sim := (simulation zero layout reads cell).
  Local Notation exec := (run zero layout reads cell).

  Lemma valid_weaken : forall d e s, weaker d e ->
    valid zero layout reads cell d s -> valid zero layout reads cell e s.
  Proof.
    intros d e s W H b. specialize (W b); specialize (H b).
    destruct (d b),(e b); cbn in W; try contradiction; try discriminate;
      auto; intro x; unfold current; now rewrite H.
  Qed.

  Lemma weaken : forall d e s t, weaker d e -> sim d s t -> sim e s t.
  Proof.
    intros d e s t W [A [B K]]. split; [eapply valid_weaken; eauto|].
    split; [eapply valid_weaken; eauto|exact K].
  Qed.

  Theorem nested_simulation : forall program path, executes program path ->
    forall d e, verified d program e ->
    forall left right s t, sim d s t ->
    sim e (exec left path s) (exec right path t).
  Proof.
    intros program path E. induction E; intros d post H left right s t S;
      inversion H; subst; cbn [run].
    - eapply checked_execution; eauto.
    - eapply IHE2; [eassumption|]. eapply IHE1; eauto.
    - eapply weaken; [apply join_weaker_l|]. eapply IHE; eauto.
    - eapply weaken; [apply join_weaker_r|]. eapply IHE; eauto.
    - eapply weaken; [|exact S]. assumption.
    - assert (W : weaker post post).
      { intros b. destruct (post b); cbn; auto; discriminate. }
      eapply IHE2 with (d:=post).
      + eapply range_ok; [exact W|eassumption|eassumption].
      + eapply weaken with (d:=e); [assumption|]. eapply IHE1; [eassumption|].
        eapply weaken; [|exact S]. assumption.
  Qed.

  Corollary nested_elimination : forall program e path,
    verified empty program e -> executes program path ->
    forall m left right, visible_state (exec left path (initial m)) =
                         visible_state (exec right path (initial m)).
  Proof.
    intros program e path H E m left right.
    assert (S : sim empty (initial m) (initial m)).
    { split; [intro b; reflexivity|]. split; [intro b; reflexivity|reflexivity]. }
    exact (proj2 (proj2 (nested_simulation _ _ E _ _ H left right _ _ S))).
  Qed.
End Nested.
