(* ===================================================================== *)
(* floats/BladeFloatMirrorWitness.v -- WHY A FLOAT PAIR LAW IS READ OFF  *)
(* THE KERNEL'S TREE AND NOT PROVED BY ALGEBRA, on real binary64.        *)
(*                                                                       *)
(*       THIS FILE IS NOT PART OF THE AXIOM-FREE TOWER.                  *)
(*                                                                       *)
(* Rocq's primitive floats: the values are computed by the kernel's      *)
(* binary64 evaluation and trusted to that extent. The statement that    *)
(* needs no such trust is BladeFloatMirror.v (an abstract model).        *)
(*                                                                       *)
(* An identity of real polynomials says nothing about two float          *)
(* evaluations once an association moves or a term cancels:              *)
(*                                                                       *)
(*   binary64_absorption      (1 + 1e16) - 1e16 is 0; 1 + (1e16 - 1e16)  *)
(*                            is 1. No dynamic-range assumption short of *)
(*                            a declared bound on the values recovers    *)
(*                            the identity.                              *)
(*   binary64_diagonal_overflows   k(a, b) = ((a + 1e308) + b) - 1e308   *)
(*                            is a + b over the reals: commutative, odd, *)
(*                            zero at b = -a. In binary64 its diagonal   *)
(*                            at a = 1e308 is infinity; a strict         *)
(*                            triangle would read 0 there.               *)
(*   binary64_divisor_cancels the divisor ((a + 1) - a) + 1 is 2 over    *)
(*                            the reals; in binary64 it is 1 at a = 1e16 *)
(*                            and 2 at a = -2: the two cells of one      *)
(*                            mirrored pair would differ by a factor of  *)
(*                            two.                                       *)
(*   binary64_tree_law_holds  the same pair under k(a, b) = a + b, the   *)
(*                            kernel whose law IS read off its tree: the *)
(*                            mirrored cell is the exact negation and    *)
(*                            the diagonal is 0.                         *)
(*                                                                       *)
(* The first two kernels were admitted by a first version of             *)
(* Deduce.floatPairLaw that compared real polynomials (found by a Codex  *)
(* review, 2026-12-21); both are declined now (corpus                    *)
(* structural-identity/039).                                             *)
(* ===================================================================== *)
From Stdlib Require Import Floats.

Open Scope float_scope.

Definition e16 : float := 10000000000000000.
Definition e308 : float := 0x1.1ccf385ebc8ap+1023.

Theorem binary64_absorption :
  ((1 + e16) - e16 =? 0) = true /\ (1 + (e16 - e16) =? 1) = true.
Proof. split; reflexivity. Qed.

Definition shifted (a b : float) : float := ((a + e308) + b) - e308.

Theorem binary64_diagonal_overflows :
  (shifted e308 (- e308) =? infinity) = true /\ (e308 + (- e308) =? 0) = true.
Proof. split; reflexivity. Qed.

Definition divisor (a : float) : float := ((a + 1) - a) + 1.

Theorem binary64_divisor_cancels :
  (divisor e16 =? 1) = true /\ (divisor (-2) =? 2) = true.
Proof. split; reflexivity. Qed.

Definition pairsum (a b : float) : float := a + b.

Theorem binary64_tree_law_holds :
  (pairsum 2 (- e16) =? - (pairsum e16 (- 2))) = true /\ (pairsum e16 (- e16) =? 0) = true.
Proof. split; reflexivity. Qed.
