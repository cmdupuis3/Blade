(* Structural maps act by pulling an output coordinate back to an
   input coordinate and transporting the payload at that coordinate.
   A reindexing need not be injective or surjective. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
Import ListNotations.

Section Maps.
  Context {I V : Type}.
  Record transform := MapAt {
    source : I -> I;
    transport : I -> V -> V
  }.
  Definition read (g : transform) (q : I -> V) i :=
    transport g i (q (source g i)).
  Definition unit_map := MapAt (fun i => i) (fun _ x => x).
  (* Outer action g runs after f. The inner action is evaluated at
     the pulled-back index, which is essential for position-dependent maps. *)
  Definition after g f :=
    MapAt (fun i => source f (source g i))
          (fun i x => transport g i (transport f (source g i) x)).
  Lemma compose_read : forall f g q i, read (after g f) q i = read g (read f q) i.
  Proof. reflexivity. Qed.

  Fixpoint compile (ops : list transform) :=
    match ops with [] => unit_map | f::fs => after (compile fs) f end.
  Theorem compile_word : forall ops q i,
    read (compile ops) q i = fold_left (fun a f => read f a) ops q i.
  Proof.
    induction ops; intros q i; [reflexivity|].
    cbn [compile fold_left]. rewrite compose_read; apply IHops.
  Qed.

  Definition cancels f g := forall q i, read f (read g q) i = q i.
  Record generator := Gen {
    positive : transform; negative : transform;
    undo : cancels negative positive;
    redo : cancels positive negative
  }.
  Definition reflect (g : generator) :=
    Gen (negative g) (positive g) (redo g) (undo g).
  Lemma read_congr : forall f (u v : I -> V), (forall i, u i = v i) ->
    forall i, read f u i = read f v i.
  Proof. intros f u v E i; unfold read; now rewrite E. Qed.
  Definition compose (g h : generator) : generator.
  Proof.
    refine (Gen (after (positive g) (positive h))
                (after (negative h) (negative g)) _ _).
    - intros q i. rewrite !compose_read. transitivity (read (negative h) (read (positive h) q) i).
      + apply read_congr. intro j. exact (undo g (read (positive h) q) j).
      + apply undo.
    - intros q i. rewrite !compose_read. transitivity (read (positive g) (read (negative g) q) i).
      + apply read_congr. intro j. exact (redo h (read (negative g) q) j).
      + apply redo.
  Defined.

  Fixpoint word (xs : list generator) : generator :=
    match xs with
    | [] => Gen unit_map unit_map (fun _ _ => eq_refl) (fun _ _ => eq_refl)
    | g::gs => compose (word gs) g
    end.

  Theorem word_semantics : forall xs q i,
    read (positive (word xs)) q i = read (compile (map positive xs)) q i.
  Proof.
    induction xs; intros q i; [reflexivity|].
    cbn [word compose positive map compile]. rewrite !compose_read. apply IHxs.
  Qed.

  Definition relative (l r : list generator) := compose (word r) (reflect (word l)).
  Theorem relative_word : forall l r q i,
    read (positive (relative l r)) (read (positive (word l)) q) i =
    read (positive (word r)) q i.
  Proof.
    intros. unfold relative. cbn [compose reflect positive]. rewrite compose_read.
    apply read_congr. exact (undo (word l) q).
  Qed.

  (* There are also relative maps without a global inverse. For
     example two slices can be related by an inclusion of their domains. *)
  Definition factors l r t :=
    forall i, source l (source t i) = source r i /\
      forall v, transport t i (transport l (source t i) v) = transport r i v.
  Theorem factor_sound : forall l r t, factors l r t ->
    forall q i, read t (read l q) i = read r q i.
  Proof.
    intros l r t H q i. destruct (H i) as [E A]. unfold read. now rewrite E,A.
  Qed.
End Maps.

(* For a permuted right operand, compare in the common frame (i,p j).
   Returning to logical coordinates conjugates the ordinary pair swap. *)
Section Twisted.
  Context {I A B : Type} (p inv : I -> I)
      (left_inverse : forall i, inv (p i) = i)
      (right_inverse : forall i, p (inv i) = i).
  Definition exchange (ij : I * I) := (p (snd ij), inv (fst ij)).
  Theorem exchange_twice : forall ij, exchange (exchange ij) = ij.
  Proof. intros [i j]. unfold exchange; cbn. now rewrite left_inverse,right_inverse. Qed.
  Theorem exchange_fixed : forall i j, exchange (i,j) = (i,j) <-> i = p j.
  Proof.
    intros i j. unfold exchange; cbn. split; [congruence|].
    intros ->. now rewrite left_inverse.
  Qed.

  Variable rho : I -> A -> A.
  Variable k : A -> A -> B.
  Variable mirror : I -> I -> B -> B.
  Definition pair (q : I -> A) i j := k (q i) (rho (p j) (q (p j))).
  Hypothesis exchange_law : forall i j x y,
    k y (rho i x) = mirror i j (k x (rho j y)).

  Theorem twisted_read : forall q i j,
    pair q (p j) (inv i) = mirror i (p j) (pair q i j).
  Proof. intros. unfold pair. rewrite right_inverse. apply exchange_law. Qed.
End Twisted.

(* A phase per row can be deduced from a sign-valued index expression.
   Over Z these signs also illustrate pointwise character propagation. *)
Definition signed (b : bool) (v : Z) := if b then Z.opp v else v.
Theorem sign_product : forall b c x y,
  (signed b x * signed c y)%Z = signed (xorb b c) (x*y).
Proof. intros [] [] x y; cbn [signed xorb]; ring. Qed.
Theorem sign_sum : forall b x y,
  (signed b x + signed b y)%Z = signed b (x+y).
Proof. intros [] x y; cbn [signed]; ring. Qed.
Theorem signed_outer : forall (phase : nat -> bool) i j x y,
  (y * signed (phase i) x)%Z =
  signed (xorb (phase i) (phase j)) (x * signed (phase j) y).
Proof. intros. destruct (phase i),(phase j); cbn [signed xorb]; ring. Qed.

(* An additive offset is an infinite-order generator in general.
   Its output action is an index-dependent translation, not an involution
   at a fixed ordered pair. Swapping the indices inverts that translation. *)
Definition shift (offset : nat -> Z) i x := (x + offset i)%Z.
Definition adjust (offset : nat -> Z) i j z := (z + offset i - offset j)%Z.
Theorem shifted_outer : forall offset i j x y,
  (y + shift offset i x)%Z = adjust offset i j (x + shift offset j y).
Proof. intros; unfold shift,adjust; ring. Qed.
Theorem shift_roundtrip : forall offset i j z,
  adjust offset j i (adjust offset i j z) = z.
Proof. intros; unfold adjust; ring. Qed.

(* The difference can be a function of the index even when neither
   operand is invertible. Put an arbitrary common read on the inside. *)
Definition translated (offset : nat -> Z) :=
  MapAt (fun i => i) (shift offset).
Theorem shared_lossy_prefix : forall (base : @transform nat Z) u v q i,
  read (after (translated v) base) q i =
    (read (after (translated u) base) q i + (v i - u i))%Z.
Proof.
  intros. unfold after, translated, read; cbn [transport source]. unfold shift; ring.
Qed.

(* An executable sublanguage of the abstract maps above. A single
   pass synthesizes an affine payload action with slope +1 or -1.
   Offset and sign are functions of the index. No operator samples or
   compares the data. Reindexings here have certified inverses. *)
Record permutation := Perm {
  pull : nat -> nat; push : nat -> nat;
  pull_push : forall i, pull (push i) = i;
  push_pull : forall i, push (pull i) = i
}.
Definition stationary := Perm (fun i => i) (fun i => i)
                              (fun _ => eq_refl) (fun _ => eq_refl).
Definition inverse p := Perm (push p) (pull p) (push_pull p) (pull_push p).
Definition chain (p q : permutation) : permutation.
Proof.
  refine (Perm (fun i => pull q (pull p i)) (fun i => push p (push q i)) _ _).
  - intros. now rewrite pull_push, pull_push.
  - intros. now rewrite push_pull, push_pull.
Defined.

Record frame := Frame { axes : permutation; phase : nat -> bool; bias : nat -> Z }.
Definition apply_at f i v := (signed (phase f i) v + bias f i)%Z.
Definition apply_frame f (q : nat -> Z) i := apply_at f i (q (pull (axes f) i)).
Definition identity := Frame stationary (fun _ => false) (fun _ => 0%Z).
Definition combine g f :=
  Frame (chain (axes g) (axes f))
    (fun i => xorb (phase g i) (phase f (pull (axes g) i)))
    (fun i => apply_at g i (bias f (pull (axes g) i))).
Definition invert f :=
  Frame (inverse (axes f)) (fun i => phase f (push (axes f) i))
    (fun i => signed (phase f (push (axes f) i)) (-bias f (push (axes f) i))).

Lemma combine_sound : forall g f q i,
  apply_frame (combine g f) q i = apply_frame g (apply_frame f q) i.
Proof.
  intros. unfold apply_frame, combine, apply_at; cbn [chain axes pull phase bias].
  destruct (phase g i),(phase f (pull (axes g) i)); cbn [xorb signed]; ring.
Qed.
Lemma invert_sound : forall f q i, apply_frame (invert f) (apply_frame f q) i = q i.
Proof.
  intros. unfold apply_frame, invert, apply_at; cbn [axes inverse pull phase bias].
  rewrite pull_push. destruct (phase f (push (axes f) i)); cbn [signed]; ring.
Qed.

Inductive operation :=
| Reindex (p : permutation)
| Sign (s : nat -> bool)
| Offset (b : nat -> Z).
Definition lower op :=
  match op with
  | Reindex p => Frame p (fun _ => false) (fun _ => 0%Z)
  | Sign s => Frame stationary s (fun _ => 0%Z)
  | Offset b => Frame stationary (fun _ => false) b
  end.
Fixpoint normalize ops :=
  match ops with [] => identity | o::os => combine (normalize os) (lower o) end.
Definition execute ops q := fold_left (fun a op => apply_frame (lower op) a) ops q.
Theorem normalize_sound : forall ops q i, apply_frame (normalize ops) q i = execute ops q i.
Proof.
  induction ops; intros q i.
  - change ((q i + 0)%Z = q i). ring.
  - cbn [normalize]. rewrite combine_sound. apply IHops.
Qed.
Definition delta l r := combine (normalize r) (invert (normalize l)).
Theorem delta_sound : forall l r q i, apply_frame (delta l r) (execute l q) i = execute r q i.
Proof.
  intros. unfold delta. rewrite combine_sound, <- normalize_sound.
  change (apply_at (normalize r) i
     (apply_frame (invert (normalize l)) (execute l q) (pull (axes (normalize r)) i)) =
     apply_at (normalize r) i (q (pull (axes (normalize r)) i))).
  f_equal. unfold apply_frame at 1. rewrite <- normalize_sound.
  exact (invert_sound (normalize l) q _).
Qed.

(* A detector for relative translations. The axis part is carried to
   the exchange map. The sign test may be discharged by symbolic
   simplification or over the finite index domain. *)
Definition translated_on n f := forallb (fun i => negb (phase f i)) (seq 0 n).
Theorem translation_mirror : forall n l r q i j,
  let f := delta l r in
  let p := axes f in
  translated_on n f = true -> j < n -> push p i < n ->
  (execute l q (pull p j) + execute r q (push p i))%Z =
  (execute l q i + execute r q j + bias f (push p i) - bias f j)%Z.
Proof.
  intros n l r q i j f p H J I.
  unfold translated_on in H. rewrite forallb_forall in H.
  assert (S : forall x, x < n -> phase f x = false).
  { intros x L. apply negb_true_iff. apply H. apply in_seq. lia. }
  rewrite <- (delta_sound l r q (push p i)), <- (delta_sound l r q j).
  fold f. unfold apply_frame, apply_at. fold p.
  rewrite pull_push, (S _ J), (S _ I). cbn [signed]. ring.
Qed.

(* A nontrivial coordinate map on nat, closed on the first two indices. Its effect on a signed translation depends on order. *)
Definition swap01 i := match i with 0 => 1 | 1 => 0 | _ => i end.
Lemma swap01_twice : forall i, swap01 (swap01 i) = i.
Proof. intros [|[|i]]; reflexivity. Qed.
Definition exchange01 := Perm swap01 swap01 swap01_twice swap01_twice.
Example operation_order :
  let o := Offset Z.of_nat in let p := Reindex exchange01 in
  bias (normalize [o;p]) 0 = 1%Z /\ bias (normalize [p;o]) 0 = 0%Z.
Proof. split; reflexivity. Qed.
