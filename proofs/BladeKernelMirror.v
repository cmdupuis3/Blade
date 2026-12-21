(* Proof-side candidate optimizer for a scalar, two-argument fragment
   of IRBinOp. The input trees are projected from actual lowered kernels
   by check-structural-borrows.fsx. This semantics is Z, not IEEE or an
   implementation claim about overflow. The detector may decline. *)
From Stdlib Require Import ZArith Bool.
From Blade Require BladeRelativeAction.
Module R := BladeRelativeAction.
Local Open Scope Z_scope.

Inductive expr :=
| X | Y | Lit (v : Z)
| Add (a b : expr) | Sub (a b : expr) | Mul (a b : expr).

Fixpoint eval e x y :=
  match e with
  | X => x | Y => y | Lit v => v
  | Add a b => eval a x y + eval b x y
  | Sub a b => eval a x y - eval b x y
  | Mul a b => eval a x y * eval b x y
  end.

(* Coefficients of 1, x, y, x^2, xy, y^2 in that order. *)
Record poly := Poly { c : Z; u : Z; v : Z; a : Z; b : Z; d : Z }.
Definition at_point p x y :=
  c p + u p*x + v p*y + a p*x*x + b p*x*y + d p*y*y.
Definition plus p q :=
  Poly (c p + c q) (u p + u q) (v p + v q)
       (a p + a q) (b p + b q) (d p + d q).
Definition opp p := Poly (-c p) (-u p) (-v p) (-a p) (-b p) (-d p).
Definition affine p := (a p =? 0) && (b p =? 0) && (d p =? 0).
Definition times p q :=
  Poly (c p*c q) (c p*u q + u p*c q) (c p*v q + v p*c q)
       (u p*u q) (u p*v q + v p*u q) (v p*v q).

Lemma times_correct : forall p q, affine p && affine q = true ->
  forall x y, at_point (times p q) x y = at_point p x y * at_point q x y.
Proof.
  intros [c0 u0 v0 a0 b0 d0] [g h i j k l] H x y.
  unfold affine in H; cbn in H.
  repeat rewrite andb_true_iff in H. repeat rewrite Z.eqb_eq in H.
  decompose [and] H. subst. unfold at_point, times; cbn [c u v a b d]; ring.
Qed.

Fixpoint normalize e :=
  match e with
  | X => Some (Poly 0 1 0 0 0 0)
  | Y => Some (Poly 0 0 1 0 0 0)
  | Lit z => Some (Poly z 0 0 0 0 0)
  | Add l r =>
      match normalize l,normalize r with
      | Some p,Some q => Some (plus p q) | _,_ => None end
  | Sub l r =>
      match normalize l,normalize r with
      | Some p,Some q => Some (plus p (opp q)) | _,_ => None end
  | Mul l r =>
      match normalize l,normalize r with
      | Some p,Some q => if affine p && affine q then Some (times p q) else None
      | _,_ => None end
  end.

Theorem normalize_correct : forall e p, normalize e = Some p ->
  forall x y, eval e x y = at_point p x y.
Proof.
  induction e; intros p H x y; cbn [normalize eval] in *.
  1-3: inversion H; subst; unfold at_point; cbn [c u v a b d]; ring.
  all: destruct (normalize e1) as [l|] eqn:L; [|discriminate].
  all: destruct (normalize e2) as [r|] eqn:E; [|discriminate].
  all: rewrite (IHe1 l eq_refl), (IHe2 r eq_refl).
  - inversion H; subst. unfold at_point, plus; cbn [c u v a b d]; ring.
  - inversion H; subst. unfold at_point, plus, opp; cbn [c u v a b d]; ring.
  - destruct (affine l && affine r) eqn:G; inversion H; subst.
    symmetry. now apply times_correct.
Qed.

(* First substitute the relative sign of the second argument. Then
   check the transposed polynomial against the two candidate mirrors.
   Reject a strict triangle unless the diagonal vanishes identically. *)
Definition sign_action (negative : bool) (z : Z) := if negative then -z else z.
Definition orient (negative : bool) p :=
  if negative then Poly (c p) (u p) (-v p) (a p) (-b p) (d p) else p.
Definition symmetric p := (u p =? v p) && (a p =? d p).
Definition skew p := (c p =? 0) && (u p =? -v p) && (a p =? -d p) && (b p =? 0).
Inductive decision := KeepDense | Upper | StrictUpper.
Definition detect negative e :=
  match normalize e with
  | None => KeepDense
  | Some p =>
      let q := orient negative p in
      if symmetric q then Upper else if skew q then StrictUpper else KeepDense
  end.

Lemma orient_correct : forall e p n, normalize e = Some p ->
  forall x y, eval e x (sign_action n y) = at_point (orient n p) x y.
Proof.
  intros e p [] H x y; rewrite (normalize_correct e p H);
    unfold sign_action, orient, at_point; cbn [c u v a b d]; ring.
Qed.

Lemma symmetric_correct : forall p, symmetric p = true ->
  forall x y, at_point p y x = at_point p x y.
Proof.
  intros [k i j l m n] H x y. unfold symmetric in H. cbn in H.
  rewrite andb_true_iff, !Z.eqb_eq in H. destruct H. subst.
  unfold at_point; cbn [c u v a b d]; ring.
Qed.

Lemma skew_correct : forall p, skew p = true ->
  (forall x y, at_point p y x = - at_point p x y) /\
  (forall x, at_point p x x = 0).
Proof.
  intros [k i j l m n] H. unfold skew in H. cbn in H.
  repeat rewrite andb_true_iff in H. repeat rewrite Z.eqb_eq in H.
  decompose [and] H; subst. split; intros; unfold at_point; cbn [c u v a b d]; ring.
Qed.

Definition realize n e q i j :=
  match detect n e with
  | KeepDense => R.result (sign_action n) (eval e) q i j
  | Upper => R.packed (sign_action n) (eval e) (fun z => z) q i j
  | StrictUpper =>
      if Nat.eqb i j then 0 else R.packed (sign_action n) (eval e) Z.opp q i j
  end.

Theorem detect_sound : forall n e q i j,
  realize n e q i j = eval e (q i) (sign_action n (q j)).
Proof.
  intros n e q i j. unfold realize, detect.
  destruct (normalize e) as [p|] eqn:H; [|reflexivity].
  destruct (symmetric (orient n p)) eqn:S.
  - apply R.triangle_read. intros x y.
    rewrite !(orient_correct e p n H). now apply symmetric_correct.
  - destruct (skew (orient n p)) eqn:A; [|reflexivity].
    destruct (skew_correct _ A) as [M D]. apply R.strict_triangle.
    + intros x y. rewrite !(orient_correct e p n H). apply M.
    + intro x. rewrite (orient_correct e p n H). apply D.
Qed.

Example decisions :
  detect true (Mul X Y) = Upper /\
  detect true (Add X Y) = StrictUpper /\
  detect true (Sub X Y) = Upper /\
  detect true (Add (Add X Y) (Mul X Y)) = KeepDense /\
  detect false (Mul (Add X Y) (Sub X Y)) = StrictUpper /\
  detect false (Mul X (Mul X Y)) = KeepDense.
Proof. repeat split. Qed.
