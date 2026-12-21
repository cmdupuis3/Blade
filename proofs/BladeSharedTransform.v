(* Mirrors src/StructuralTransform.fs. Inputs are checked words of swaps
   and the two commuting involutions. Axes here are natural numbers. *)
From Stdlib Require Import List Arith Bool ZArith Lia.
From Blade Require Import BladeStructuralCalls BladeRelativeAction.
From Blade Require BladeIndexedAction.
Import ListNotations.

Definition unit_action := Action false false.
Definition compose a b := Action (xorb (sign a) (sign b)) (xorb (star a) (star b)).
Definition step o := Action (is_neg o) (is_conj o).
Definition advance (s : list nat * action) o :=
  (map (move o) (fst s), compose (snd s) (step o)).
Definition summarize rank ops := fold_left advance ops (axes rank, unit_action).
Definition parity ops := Action (odd_count is_neg ops) (odd_count is_conj ops).

Lemma advance_all : forall ops p a,
  fold_left advance ops (p,a) =
    (map (perm ops) p, compose a (parity ops)).
Proof.
  induction ops as [|o tail IH]; intros p [n c].
  - cbn [fold_left]. change (map (perm []) p) with (map (fun x => x) p).
    rewrite map_id. destruct n,c; reflexivity.
  - cbn [fold_left]. unfold advance at 2. cbn [fst snd]. rewrite IH, map_map.
    change (map (fun x => perm tail (move o x)) p) with (map (perm (o::tail)) p).
    unfold parity. rewrite !odd_cons.
    destruct o,n,c,(odd_count is_neg tail),(odd_count is_conj tail); reflexivity.
Qed.

Theorem summarize_correct : forall rank ops,
  summarize rank ops = (map (perm ops) (axes rank), parity ops).
Proof.
  intros. unfold summarize. rewrite advance_all. unfold parity.
  destruct (odd_count is_neg ops),(odd_count is_conj ops); reflexivity.
Qed.

Definition relative_test rank l r :=
  let '(p,a) := summarize rank l in let '(q,b) := summarize rank r in
  if list_eq_dec Nat.eq_dec p q then Some (compose a b) else None.

Lemma perm_test : forall rank l r, same_perm rank l r = true <->
  map (perm l) (axes rank) = map (perm r) (axes rank).
Proof.
  intros. unfold same_perm. rewrite forallb_forall. split.
  - intros H. apply map_ext_in. intros k K. apply Nat.eqb_eq, H, K.
  - intros H k K. apply Nat.eqb_eq. generalize dependent (axes rank).
    intros xs. induction xs as [|x xs IH]; intros E I; [contradiction|].
    cbn in E. inversion E. destruct I as [->|I]; [assumption|auto].
Qed.

Theorem relative_correspondence : forall rank l r,
  relative_test rank l r = relative rank l r.
Proof.
  intros. unfold relative_test,relative. rewrite !summarize_correct.
  destruct (list_eq_dec _ _ _) as [E|N].
  - apply perm_test in E. rewrite E. reflexivity.
  - destruct (same_perm rank l r) eqn:E; [apply perm_test in E; contradiction|reflexivity].
Qed.

(* The arithmetic dispatch has THREE outcomes. Reuse invokes the
   ordinary zip/unification checks, including joint parity for A +/- A. *)
Inductive bin := Plus | Minus | Times | Divide | Other.
Inductive route := Reuse | Full | Gather (odd : bool).
Definition dispatch op x y :=
  if orb x y then
    match op with
    | Divide => if negb x && y then Full else Gather (xorb x y)
    | Times => Gather (xorb x y)
    | Plus | Minus => if xorb x y then Full else Reuse
    | Other => Full
    end
  else Reuse.

Definition result_sign r x :=
  match r with Reuse => Some x | Full => None | Gather b => Some b end.
Definition exact_op op : option (Z -> Z -> Z) :=
  match op with
  | Plus => Some Z.add | Minus => Some Z.sub | Times => Some Z.mul
  | Divide | Other => None
  end.
Definition signed := BladeIndexedAction.signed.

Theorem dispatch_mirror : forall op f x y b,
  exact_op op = Some f -> result_sign (dispatch op x y) x = Some b ->
  forall a c, f (signed x a) (signed y c) = signed b (f a c).
Proof.
  intros [] f [] [] b E H a c; inversion E; inversion H; subst;
    cbn [signed BladeIndexedAction.signed]; ring.
Qed.

Theorem dispatch_zero : forall op f x y,
  exact_op op = Some f -> result_sign (dispatch op x y) x = Some true ->
  forall a c, (x = true -> a = 0%Z) -> (y = true -> c = 0%Z) -> f a c = 0%Z.
Proof.
  intros [] f [] [] E H a c L R; inversion E; try discriminate; subst;
    try specialize (L eq_refl); try specialize (R eq_refl); subst; ring.
Qed.

Example division_boundary :
  dispatch Divide false true = Full /\ dispatch Divide true true = Gather false.
Proof. split; reflexivity. Qed.

(* The optimizer replays the whole candidate, including the payload. *)
Theorem replay_sound : forall (V : Type) (neg conj : V -> V),
  (forall x, neg (neg x) = x) -> (forall x, conj (conj x) = x) ->
  (forall x, neg (conj x) = conj (neg x)) ->
  forall rank l r base out, summarize rank l = summarize rank r ->
  structural_read neg conj rank base l out = structural_read neg conj rank base r out.
Proof.
  intros V neg conj N C H rank l r base out E.
  rewrite !summarize_correct in E. inversion E as [[P A B]].
  unfold structural_read. rewrite <- (map_map (perm l) out (axes rank)),
    <- (map_map (perm r) out (axes rank)), P.
  destruct (base _); [|reflexivity]. cbn [option_map].
  rewrite !(payload_parity neg conj N C H). now rewrite A,B.
Qed.

(* Per-class signatures returned by IRStorage. Only the three simple
   exchange classes have a whole-pool transform and a flat canonical fold. *)
Inductive simple := Sym | Anti | Herm.
Definition mirror c := match c with
  | Sym => unit_action | Anti => step Neg | Herm => step Conj end.
Definition strict c := match c with Anti => true | _ => false end.
Definition gram (complex : bool) := if complex then Herm else Sym.
Definition wreath levels := if forallb (fun x => x) levels then unit_action else step Neg.

Theorem exchange_twice : forall c, compose (mirror c) (mirror c) = unit_action.
Proof. destruct c; reflexivity. Qed.

Theorem wreath_needs_sign : forall levels,
  sign (wreath levels) = true <-> In false levels.
Proof.
  induction levels as [|[] levels IH]; unfold wreath in *; cbn in *;
    intuition congruence.
Qed.
