(* A spine of module bindings in source order. Each link either names a
   structural word or simply copies the preceding binding (the empty word).
   The Boolean is the checker's evidence at this site: same module, binder
   still visible, plain unannotated let, stable root and unwritten copy.
   As in BladeStructuralAB we fix the array sort, rank and value version.
   Failure here withholds structural evidence. It does not reject a program. *)
From Stdlib Require Import List Bool.
From Blade Require Import BladeStructuralCalls BladeSharedTransform BladeStructuralAB.
Import ListNotations.

Record link := Link { name : nat; certified : bool; word : list op }.
Definition extend x w := Input (spelling_id x) (version x) (ops x ++ w).
Definition bind_view x b :=
  Input (Alias (spelling_id x) (name b)) (version x) (ops x ++ word b).
Fixpoint resolve (x : input) (bs : list link) : option input :=
  match bs with
  | [] => Some x
  | b :: tail => if certified b then resolve (bind_view x b) tail else None
  end.
Definition flattened x bs := extend x (flat_map word bs).

Theorem resolve_guard : forall bs x,
  (exists y, resolve x bs = Some y) <-> forallb certified bs = true.
Proof.
  induction bs as [|b bs IH]; intros x; cbn.
  - split; auto. eexists; reflexivity.
  - destruct (certified b); cbn. apply IH.
    split; [intros [? H]|intro H]; discriminate.
Qed.

(* Summaries form a right congruence. A later transpose or payload action
   cannot distinguish two equal views, even with noncommuting swaps. *)
Theorem extend_key : forall rank x y w, key rank x = key rank y ->
  key rank (extend x w) = key rank (extend y w).
Proof.
  intros rank x y w H. unfold extend. unfold key in *. cbn [ops spelling_id version].
  unfold summarize in *. rewrite !fold_left_app.
  destruct (fold_left advance (ops x) _) as [p a].
  destruct (fold_left advance (ops y) _) as [q b].
  inversion H. now subst.
Qed.

Theorem resolve_flat : forall bs x y, resolve x bs = Some y ->
  strip (spelling_id y) = strip (spelling_id x) /\
  version y = version x /\ ops y = ops x ++ flat_map word bs.
Proof.
  induction bs as [|b bs IH]; intros x y H; cbn in H.
  - inversion H; subst. rewrite app_nil_r. auto.
  - destruct (certified b); [|discriminate].
    specialize (IH _ _ H). cbn in *. now rewrite app_assoc.
Qed.

Theorem resolve_key : forall rank bs x y suffix, resolve x bs = Some y ->
  key rank (extend y suffix) = key rank (extend (flattened x bs) suffix).
Proof.
  intros rank bs x y suffix H. apply extend_key.
  destruct (resolve_flat _ _ _ H) as [R [V W]].
  unfold key, flattened, extend. cbn [ops spelling_id version]. now rewrite R,V,W.
Qed.

(* Inserting any certified alias at any point leaves the entire call's
   sharing partition unchanged, including positions with no known identity. *)
Theorem alias_partition : forall rank before after x n bs y z suffix,
  resolve x bs = Some y ->
  resolve x (Link n true [] :: bs) = Some z ->
  labels rank (before ++ Some (extend z suffix) :: after) =
  labels rank (before ++ Some (extend y suffix) :: after).
Proof.
  intros rank before after x n bs y z suffix L R.
  unfold labels. rewrite !map_app. cbn [map known option_map].
  rewrite (resolve_key rank _ _ _ suffix R), (resolve_key rank _ _ _ suffix L).
  reflexivity.
Qed.

Section Evaluation.
  Context {V B : Type} (neg conj : V -> V).
  Hypothesis neg2 : forall x, neg (neg x) = x.
  Hypothesis conj2 : forall x, conj (conj x) = x.
  Hypothesis commute : forall x, neg (conj x) = conj (neg x).
  Variable rank : nat.
  Variable cells : root -> nat -> list nat -> option V.
  Variable coord : nat -> nat -> nat.
  Variable kernel : option V -> option V -> B.

  Theorem alias_canonical : forall bs x y suffix other eligible i j,
    resolve x bs = Some y ->
    let a := extend y suffix in let b := extend (flattened x bs) suffix in
    layoutA rank eligible a other = layoutA rank eligible b other /\
    canonicalA neg conj rank cells coord kernel eligible a other i j =
    canonicalA neg conj rank cells coord kernel eligible b other i j.
  Proof.
    intros bs x y suffix other eligible i j H a b.
    apply (substituteA neg conj neg2 conj2 commute).
    - exact (resolve_key rank _ _ _ suffix H).
    - reflexivity.
  Qed.
End Evaluation.
