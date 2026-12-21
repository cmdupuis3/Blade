(* ===================================================================== *)
(* BladeFloatMirror.v -- A DEDUCED PAIR LAW OVER FLOATS, WITHOUT ERROR   *)
(* ANALYSIS.                                                             *)
(*                                                                       *)
(* A packed pair space evaluates one cell of each mirrored pair and      *)
(* reads the other from it. Over integers the two cells are one value    *)
(* (BladeKernelMirror, BladeWrapMirror). Over floats they are not: a     *)
(* compiled build may contract a product and a sum to one fused          *)
(* multiply-add, and which product it rounds differs between the two     *)
(* orders. No bound on that difference is useful where the kernel        *)
(* cancels: next to the diagonal of an antisymmetric pair space the      *)
(* difference of the two evaluations can exceed either of them.          *)
(*                                                                       *)
(* So nothing here bounds an error. The statement is about LEGAL VALUES. *)
(* `ev x y e v` says v is a value the floating-point contract allows the *)
(* kernel e to have at (x, y): every sum beside a product is evaluated   *)
(* either as an addition or as one fused operation, each site on its     *)
(* own. For a kernel whose tree is its own exchange up to the order of   *)
(* the operands of `+` and `*` (exch), and jointly even or odd (par):    *)
(*                                                                       *)
(*   symmetric_cell      the value stored for (i, j) is, up to the sign  *)
(*   antisymmetric_cell  of a zero, a LEGAL value of the dense cell      *)
(*                       (j, i) -- its negation, for an odd kernel;      *)
(*   diagonal            a legal value of an odd kernel's diagonal cell  *)
(*                       is a zero (or not a number), which is what a    *)
(*                       strict triangle reads there.                    *)
(*                                                                       *)
(* Off the diagonal the packed array is therefore one of the arrays the  *)
(* dense program is allowed to compute, cell for cell, up to the sign of *)
(* a zero. That holds at every input: no magnitude, no dynamic range, no *)
(* assumption that rounding errors are small or cancel. What makes it    *)
(* true is what the fragment leaves out: no association is moved and     *)
(* nothing is cancelled (so `(1 + 1e16) - 1e16` is never traded for      *)
(* `1 + (1e16 - 1e16)`), and a divisor is a literal, never a value whose *)
(* zero sign could become the sign of an infinity.                       *)
(*                                                                       *)
(* ON THE DIAGONAL the statement is weaker, and says so: `zeroish` is a  *)
(* zero OR not a number. Where an intermediate overflows the dense cell  *)
(* is 0 * inf or inf - inf, and the strict triangle reads 0. A           *)
(* not-a-number is not a Blade value; nothing here says 0 is a legal     *)
(* value of such a cell.                                                 *)
(*                                                                       *)
(* WHAT THE COMPILER USES: THE PLAIN CASE. The theorems above are about  *)
(* the contractions `ev` lists (a product, or a product under one        *)
(* negation, fused into the sum it feeds). A compiler that simplifies    *)
(* first and fuses the result is outside that list, and three review     *)
(* passes kept finding such spellings (a negated negation, a quotient by *)
(* a power of two, a multiplication by 1, a subtracted negated product,  *)
(* `abs` of a square). So Deduce.floatPairLaw admits only PLAIN kernels: *)
(* no product or quotient anywhere below a sum. A fused multiply-add     *)
(* needs a product feeding a sum, so a plain kernel has ONE legal value  *)
(* (plain_single) in this model, and no list of a compiler's             *)
(* contractions is involved:                                             *)
(*                                                                       *)
(*   plain_antisymmetric_cell  value(q_j, -q_i) is -value(q_i, -q_j), up *)
(*   plain_symmetric_cell      to the sign of a zero (resp. equal);      *)
(*   plain_diagonal            value(x, -x) is a zero, or not a number.  *)
(*                                                                       *)
(* PROVED: these statements, about a kernel evaluated AS WRITTEN on its   *)
(* two cell values. NOT PROVED: that a compiled build evaluates it so.   *)
(* A product from outside can enter the kernel's sum (a capture bound to *)
(* a product, or a product forwarded through a stored cell), the         *)
(* kernel's top product can be fused into a consumer's addition, and gcc *)
(* may rewrite a doubling as 2 * x and fuse that (a difference only      *)
(* where the doubling overflows). The compiler declines captures below a *)
(* sum, deferred operands and the doublings it recognizes; what remains  *)
(* besides an unrecognized doubling at overflow is                       *)
(* a rounding difference at ONE contraction site at the kernel's edge.   *)
(* It is not a bound on the result: arithmetic after that site, in the   *)
(* kernel or its consumer, can magnify it, exactly as it can between two *)
(* builds of the dense program (docs/proofs.md).                         *)
(*                                                                       *)
(* THE MODEL. F is the set of float values with every not-a-number       *)
(* identified. The hypotheses of the section are facts of IEEE 754       *)
(* round-to-nearest arithmetic (rounding is symmetric under negation,    *)
(* and the fused operation rounds the exact a * b + c once); they are    *)
(* ASSUMED here, not derived from a formalization of binary64.           *)
(* `same a b`: one number -- equal, or two zeros. `zeroish a`: a zero,   *)
(* or not a number. The compiler's judgment is Deduce.floatPairLaw       *)
(* (exchanged, parity, zeroOnDiagonal); no theorem translates the F#.    *)
(* ===================================================================== *)
From Stdlib Require Import Bool.

Section FloatModel.
  Variable F : Type.
  Variables (add mul : F -> F -> F) (fma : F -> F -> F -> F) (neg absf : F -> F).
  (* scale k a = a / k, k a non-zero literal *)
  Variable scale : F -> F -> F.
  Variable same : F -> F -> Prop.
  Variable zeroish : F -> Prop.

  Hypothesis same_refl : forall a, same a a.
  Hypothesis same_sym : forall a b, same a b -> same b a.
  Hypothesis same_trans : forall a b c, same a b -> same b c -> same a c.
  (* No operation tells two zeros apart, except in the sign of a zero. *)
  Hypothesis add_same : forall a a' b b', same a a' -> same b b' -> same (add a b) (add a' b').
  Hypothesis mul_same : forall a a' b b', same a a' -> same b b' -> same (mul a b) (mul a' b').
  Hypothesis fma_same : forall a a' b b' c c',
      same a a' -> same b b' -> same c c' -> same (fma a b c) (fma a' b' c').
  Hypothesis neg_same : forall a a', same a a' -> same (neg a) (neg a').
  Hypothesis abs_same : forall a a', same a a' -> same (absf a) (absf a').
  Hypothesis scale_same : forall k a a', same a a' -> same (scale k a) (scale k a').

  (* One operation, its two operands in either order: the same bits. *)
  Hypothesis add_comm : forall a b, add a b = add b a.
  Hypothesis mul_comm : forall a b, mul a b = mul b a.
  Hypothesis fma_comm : forall a b c, fma a b c = fma b a c.

  (* Rounding is symmetric under negation. A cancelled sum is +0 under
     either sign: `same`, not `=`. *)
  Hypothesis neg_neg : forall a, neg (neg a) = a.
  Hypothesis neg_add : forall a b, same (add (neg a) (neg b)) (neg (add a b)).
  Hypothesis neg_mul : forall a b, mul (neg a) b = neg (mul a b).
  Hypothesis neg_fma : forall a b c, same (fma (neg a) b (neg c)) (neg (fma a b c)).
  Hypothesis fma_neg_side : forall a b c, fma (neg a) b c = fma a (neg b) c.
  Hypothesis abs_neg : forall a, absf (neg a) = absf a.
  Hypothesis neg_scale : forall k a, scale k (neg a) = neg (scale k a).

  Hypothesis cancel : forall a, zeroish (add a (neg a)).
  Hypothesis zeroish_same : forall a b, same a b -> zeroish a -> zeroish b.
  Hypothesis zeroish_add : forall a b, zeroish a -> zeroish b -> zeroish (add a b).
  Hypothesis zeroish_mul : forall a b, zeroish a -> zeroish (mul a b).
  Hypothesis zeroish_neg : forall a, zeroish a -> zeroish (neg a).
  Hypothesis zeroish_abs : forall a, zeroish a -> zeroish (absf a).
  Hypothesis zeroish_scale : forall k a, zeroish a -> zeroish (scale k a).

  (* A kernel of two cells. `Cst` is a literal or a scalar capture; a
     subtraction is `Add l (Neg r)`; `Div e k` divides by a literal. *)
  Inductive expr :=
  | X | Y | Cst (c : F)
  | Add (l r : expr) | Mul (l r : expr)
  | Neg (e : expr) | Abs (e : expr) | Div (e : expr) (k : F).

  (* THE LEGAL VALUES of a kernel at (x, y): a sum with a product (or a
     negated product) for an operand may be one fused operation. *)
  Inductive ev (x y : F) : expr -> F -> Prop :=
  | ev_x : ev x y X x
  | ev_y : ev x y Y y
  | ev_c c : ev x y (Cst c) c
  | ev_add l r a b : ev x y l a -> ev x y r b -> ev x y (Add l r) (add a b)
  | ev_fma_l l1 l2 r a b c :
      ev x y l1 a -> ev x y l2 b -> ev x y r c -> ev x y (Add (Mul l1 l2) r) (fma a b c)
  | ev_fma_r l r1 r2 a b c :
      ev x y l c -> ev x y r1 a -> ev x y r2 b -> ev x y (Add l (Mul r1 r2)) (fma a b c)
  | ev_fnma_l l1 l2 r a b c :
      ev x y l1 a -> ev x y l2 b -> ev x y r c -> ev x y (Add (Neg (Mul l1 l2)) r) (fma (neg a) b c)
  | ev_fnma_r l r1 r2 a b c :
      ev x y l c -> ev x y r1 a -> ev x y r2 b -> ev x y (Add l (Neg (Mul r1 r2))) (fma (neg a) b c)
  | ev_mul l r a b : ev x y l a -> ev x y r b -> ev x y (Mul l r) (mul a b)
  | ev_neg e a : ev x y e a -> ev x y (Neg e) (neg a)
  | ev_abs e a : ev x y e a -> ev x y (Abs e) (absf a)
  | ev_div e k a : ev x y e a -> ev x y (Div e k) (scale k a).

  (* r is l with the two parameters exchanged, up to the order of the two
     operands of a `+` or a `*`. No association moves. *)
  Inductive exch : expr -> expr -> Prop :=
  | ex_xy : exch X Y
  | ex_yx : exch Y X
  | ex_c c : exch (Cst c) (Cst c)
  | ex_add l1 r1 l2 r2 : exch l1 l2 -> exch r1 r2 -> exch (Add l1 r1) (Add l2 r2)
  | ex_add_sw l1 r1 l2 r2 : exch l1 r2 -> exch r1 l2 -> exch (Add l1 r1) (Add l2 r2)
  | ex_mul l1 r1 l2 r2 : exch l1 l2 -> exch r1 r2 -> exch (Mul l1 r1) (Mul l2 r2)
  | ex_mul_sw l1 r1 l2 r2 : exch l1 r2 -> exch r1 l2 -> exch (Mul l1 r1) (Mul l2 r2)
  | ex_neg e1 e2 : exch e1 e2 -> exch (Neg e1) (Neg e2)
  | ex_abs e1 e2 : exch e1 e2 -> exch (Abs e1) (Abs e2)
  | ex_div e1 e2 k : exch e1 e2 -> exch (Div e1 k) (Div e2 k).

  (* Joint parity: true = odd. *)
  Inductive par : expr -> bool -> Prop :=
  | par_x : par X true
  | par_y : par Y true
  | par_c c : par (Cst c) false
  | par_add l r p : par l p -> par r p -> par (Add l r) p
  | par_mul l r p q : par l p -> par r q -> par (Mul l r) (xorb p q)
  | par_neg e p : par e p -> par (Neg e) p
  | par_abs e p : par e p -> par (Abs e) false
  | par_div e k p : par e p -> par (Div e k) p.

  (* The diagonal k(x, -x) has a legal value that is a zero. *)
  Inductive zdiag : expr -> Prop :=
  | zd_pair l r : exch l r -> par l true -> zdiag (Add l r)
  | zd_add l r : zdiag l -> zdiag r -> zdiag (Add l r)
  | zd_mul_l l r : zdiag l -> zdiag (Mul l r)
  | zd_mul_r l r : zdiag r -> zdiag (Mul l r)
  | zd_neg e : zdiag e -> zdiag (Neg e)
  | zd_abs e : zdiag e -> zdiag (Abs e)
  | zd_div e k : zdiag e -> zdiag (Div e k).

  Ltac inv H := inversion H; subst; clear H.

  Lemma fnma_comm : forall a b c, fma (neg a) b c = fma (neg b) a c.
  Proof. intros. rewrite fma_neg_side. apply fma_comm. Qed.

  (* Every kernel has a legal value: the one with nothing fused. *)
  Lemma ev_total : forall x y e, exists v, ev x y e v.
  Proof.
    induction e as [ | | c | l [vl Hl] r [vr Hr] | l [vl Hl] r [vr Hr] | e [v H] | e [v H] | e [v H] k ].
    - eexists; apply ev_x.
    - eexists; apply ev_y.
    - eexists; apply ev_c.
    - eexists; apply ev_add; eassumption.
    - eexists; apply ev_mul; eassumption.
    - eexists; apply ev_neg; eassumption.
    - eexists; apply ev_abs; eassumption.
    - eexists; apply ev_div; eassumption.
  Qed.

  (* EXCHANGE: every legal value of l at (x, y) is a legal value of its
     exchange at (y, x) -- the same bits, the mirrored contraction. *)
  Theorem exchange : forall x y l v, ev x y l v -> forall r, exch l r -> ev y x r v.
  Proof.
    induction 1; intros r' E; inv E;
      repeat match goal with
             | H : exch (Mul _ _) _ |- _ => inv H
             | H : exch (Neg _) _ |- _ => inv H
             end;
      first
        [ solve [ eauto using ev ]
        | rewrite add_comm; solve [ eauto using ev ]
        | rewrite mul_comm; solve [ eauto using ev ]
        | rewrite fma_comm; solve [ eauto using ev ]
        | rewrite fnma_comm; solve [ eauto using ev ] ].
  Qed.

  Definition flip (p : bool) (v : F) : F := if p then neg v else v.

  Lemma flip_add : forall p a b a' b',
      same a' (flip p a) -> same b' (flip p b) -> same (add a' b') (flip p (add a b)).
  Proof.
    intros [] a b a' b' Ha Hb; cbn in *.
    - eapply same_trans; [ apply add_same; eassumption | apply neg_add ].
    - apply add_same; assumption.
  Qed.

  Lemma neg_mul_r : forall a b, mul a (neg b) = neg (mul a b).
  Proof. intros. rewrite mul_comm, neg_mul, mul_comm. reflexivity. Qed.

  Lemma flip_mul : forall p q a b a' b',
      same a' (flip p a) -> same b' (flip q b) -> same (mul a' b') (flip (xorb p q) (mul a b)).
  Proof.
    intros [] [] a b a' b' Ha Hb; cbn in *;
      (eapply same_trans; [ apply mul_same; eassumption | ]).
    - rewrite neg_mul, neg_mul_r, neg_neg. apply same_refl.
    - rewrite neg_mul. apply same_refl.
    - rewrite neg_mul_r. apply same_refl.
    - apply same_refl.
  Qed.

  Lemma flip_fma : forall p q a b c a' b' c',
      same a' (flip p a) -> same b' (flip q b) -> same c' (flip (xorb p q) c) ->
      same (fma a' b' c') (flip (xorb p q) (fma a b c)).
  Proof.
    intros [] [] a b c a' b' c' Ha Hb Hc; cbn in *;
      (eapply same_trans; [ apply fma_same; eassumption | ]).
    - rewrite fma_neg_side, neg_neg. apply same_refl.
    - apply neg_fma.
    - rewrite <- fma_neg_side. apply neg_fma.
    - apply same_refl.
  Qed.

  Lemma flip_neg : forall p a a', same a' (flip p a) -> same (neg a') (flip p (neg a)).
  Proof. intros [] a a' H; cbn in *; apply neg_same; assumption. Qed.

  (* JOINT SIGN: negating both parameters keeps an even kernel's legal
     values and negates an odd kernel's, up to the sign of a zero. *)
  Ltac inv_par :=
    repeat match goal with
           | H : par X _ |- _ => inv H
           | H : par Y _ |- _ => inv H
           | H : par (Cst _) _ |- _ => inv H
           | H : par (Add _ _) _ |- _ => inv H
           | H : par (Mul _ _) _ |- _ => inv H
           | H : par (Neg _) _ |- _ => inv H
           | H : par (Abs _) _ |- _ => inv H
           | H : par (Div _ _) _ |- _ => inv H
           end.

  Ltac use_ih :=
    repeat match goal with
           | IH : (forall p, par ?e p -> _), P : par ?e _ |- _ =>
               let a := fresh "a" in
               let E := fresh "E" in
               let S := fresh "S" in
               destruct (IH _ P) as [a [E S]]; clear IH
           end.

  Theorem joint_sign : forall x y e v, ev x y e v -> forall p, par e p ->
      exists v', ev (neg x) (neg y) e v' /\ same v' (flip p v).
  Proof.
    induction 1; intros p P; inv_par; use_ih.
    - eexists; split; [ apply ev_x | apply same_refl ].
    - eexists; split; [ apply ev_y | apply same_refl ].
    - eexists; split; [ apply ev_c | apply same_refl ].
    - eexists; split; [ apply ev_add; eassumption | apply flip_add; assumption ].
    - eexists; split; [ apply ev_fma_l; eassumption | apply flip_fma; assumption ].
    - eexists; split; [ apply ev_fma_r; eassumption | apply flip_fma; assumption ].
    - eexists; split; [ apply ev_fnma_l; eassumption | ].
      apply flip_fma; try assumption. apply flip_neg; assumption.
    - eexists; split; [ apply ev_fnma_r; eassumption | ].
      apply flip_fma; try assumption. apply flip_neg; assumption.
    - eexists; split; [ apply ev_mul; eassumption | apply flip_mul; assumption ].
    - eexists; split; [ apply ev_neg; eassumption | apply flip_neg; assumption ].
    - eexists; split; [ apply ev_abs; eassumption | ].
      cbn. eapply same_trans; [ apply abs_same; eassumption | ].
      match goal with |- same (absf (flip ?q _)) _ => destruct q end;
        cbn; [ rewrite abs_neg | ]; apply same_refl.
    - eexists; split; [ apply ev_div; eassumption | ].
      eapply same_trans; [ apply scale_same; eassumption | ].
      match goal with |- same (scale _ (flip ?q _)) _ => destruct q end;
        cbn; [ rewrite neg_scale | ]; apply same_refl.
  Qed.

  (* THE MIRRORED CELL. For a kernel that is its own exchange and has a
     joint parity, the value stored for (i, j) -- evaluated at
     (q_i, -q_j) -- is, negated when the kernel is odd, the same number as
     a legal value of the dense cell (j, i), evaluated at (q_j, -q_i). *)
  Theorem mirrored_cell : forall e p, exch e e -> par e p -> forall qi qj v,
      ev qi (neg qj) e v -> exists w, ev qj (neg qi) e w /\ same w (flip p v).
  Proof.
    intros e p E P qi qj v H.
    destruct (joint_sign _ _ _ _ H _ P) as [w [Hw Sw]].
    rewrite neg_neg in Hw.
    exists w; split; [ exact (exchange _ _ _ _ Hw _ E) | exact Sw ].
  Qed.

  Corollary symmetric_cell : forall e, exch e e -> par e false -> forall qi qj v,
      ev qi (neg qj) e v -> exists w, ev qj (neg qi) e w /\ same w v.
  Proof. intros e E P qi qj v H. exact (mirrored_cell e false E P qi qj v H). Qed.

  Corollary antisymmetric_cell : forall e, exch e e -> par e true -> forall qi qj v,
      ev qi (neg qj) e v -> exists w, ev qj (neg qi) e w /\ same w (neg v).
  Proof. intros e E P qi qj v H. exact (mirrored_cell e true E P qi qj v H). Qed.

  (* THE DIAGONAL. A legal value of k(x, -x) is a zero, or not a number:
     the cell a strict triangle does not store, and reads as 0. *)
  Theorem diagonal : forall e, zdiag e -> forall x, exists v, ev x (neg x) e v /\ zeroish v.
  Proof.
    induction 1; intro x.
    - destruct (ev_total x (neg x) l) as [vl Hl].
      destruct (joint_sign _ _ _ _ Hl _ H0) as [w [Hw Sw]]. cbn in Sw.
      rewrite neg_neg in Hw.
      pose proof (exchange _ _ _ _ Hw _ H) as Hr.
      exists (add vl w); split; [ apply ev_add; assumption | ].
      apply zeroish_same with (a := add vl (neg vl)); [ | apply cancel ].
      apply add_same; [ apply same_refl | apply same_sym; exact Sw ].
    - destruct (IHzdiag1 x) as [a [Ha Za]]. destruct (IHzdiag2 x) as [b [Hb Zb]].
      exists (add a b); split; [ apply ev_add; assumption | apply zeroish_add; assumption ].
    - destruct (IHzdiag x) as [a [Ha Za]]. destruct (ev_total x (neg x) r) as [b Hb].
      exists (mul a b); split; [ apply ev_mul; assumption | apply zeroish_mul; assumption ].
    - destruct (IHzdiag x) as [b [Hb Zb]]. destruct (ev_total x (neg x) l) as [a Ha].
      exists (mul a b); split; [ apply ev_mul; assumption | ].
      rewrite mul_comm. apply zeroish_mul; assumption.
    - destruct (IHzdiag x) as [a [Ha Za]].
      exists (neg a); split; [ apply ev_neg; assumption | apply zeroish_neg; assumption ].
    - destruct (IHzdiag x) as [a [Ha Za]].
      exists (absf a); split; [ apply ev_abs; assumption | apply zeroish_abs; assumption ].
    - destruct (IHzdiag x) as [a [Ha Za]].
      exists (scale k a); split; [ apply ev_div; assumption | apply zeroish_scale; assumption ].
  Qed.

  (* ------------------------------------------------------------------ *)
  (* THE PLAIN CASE: nothing to contract.                               *)
  (* ------------------------------------------------------------------ *)

  (* The value with nothing fused. *)
  Fixpoint value (x y : F) (e : expr) : F :=
    match e with
    | X => x
    | Y => y
    | Cst c => c
    | Add l r => add (value x y l) (value x y r)
    | Mul l r => mul (value x y l) (value x y r)
    | Neg e' => neg (value x y e')
    | Abs e' => absf (value x y e')
    | Div e' k => scale k (value x y e')
    end.

  Lemma ev_value : forall x y e, ev x y e (value x y e).
  Proof. induction e; cbn; eauto using ev. Qed.

  (* No product or quotient anywhere inside. *)
  Inductive pfree : expr -> Prop :=
  | pf_x : pfree X
  | pf_y : pfree Y
  | pf_c c : pfree (Cst c)
  | pf_add l r : pfree l -> pfree r -> pfree (Add l r)
  | pf_neg e : pfree e -> pfree (Neg e)
  | pf_abs e : pfree e -> pfree (Abs e).

  (* PLAIN: every operand of a sum is product-free. Products, negations,
     `abs` and divisions by a literal may stand above sums. *)
  Inductive plain : expr -> Prop :=
  | pl_x : plain X
  | pl_y : plain Y
  | pl_c c : plain (Cst c)
  | pl_add l r : pfree l -> pfree r -> plain (Add l r)
  | pl_mul l r : plain l -> plain r -> plain (Mul l r)
  | pl_neg e : plain e -> plain (Neg e)
  | pl_abs e : plain e -> plain (Abs e)
  | pl_div e k : plain e -> plain (Div e k).

  Lemma pfree_plain : forall e, pfree e -> plain e.
  Proof. induction 1; constructor; assumption. Qed.

  (* A plain kernel has one legal value: no contraction applies to it. *)
  Theorem plain_single : forall x y e v, ev x y e v -> plain e -> v = value x y e.
  Proof.
    induction 1; intro P; inv P; cbn;
      repeat match goal with
             | H : pfree (Mul _ _) |- _ => inv H
             | H : pfree (Neg (Mul _ _)) |- _ => inv H
             end;
      try reflexivity; f_equal; auto using pfree_plain.
  Qed.

  Theorem plain_mirrored_cell : forall e p, exch e e -> par e p -> plain e -> forall qi qj,
      same (value qj (neg qi) e) (flip p (value qi (neg qj) e)).
  Proof.
    intros e p E P L qi qj.
    destruct (mirrored_cell e p E P qi qj _ (ev_value qi (neg qj) e)) as [w [Hw Sw]].
    rewrite <- (plain_single _ _ _ _ Hw L). exact Sw.
  Qed.

  Corollary plain_symmetric_cell : forall e, exch e e -> par e false -> plain e -> forall qi qj,
      same (value qj (neg qi) e) (value qi (neg qj) e).
  Proof. intros e E P L qi qj. exact (plain_mirrored_cell e false E P L qi qj). Qed.

  Corollary plain_antisymmetric_cell : forall e, exch e e -> par e true -> plain e -> forall qi qj,
      same (value qj (neg qi) e) (neg (value qi (neg qj) e)).
  Proof. intros e E P L qi qj. exact (plain_mirrored_cell e true E P L qi qj). Qed.

  Theorem plain_diagonal : forall e, zdiag e -> plain e -> forall x, zeroish (value x (neg x) e).
  Proof.
    intros e Z L x. destruct (diagonal e Z x) as [v [Hv Zv]].
    rewrite <- (plain_single _ _ _ _ Hv L). exact Zv.
  Qed.
End FloatModel.
