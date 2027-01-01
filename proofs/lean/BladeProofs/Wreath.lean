module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Range
public import BladeProofs.FiniteChecks

@[expose] public section

/-!
# BladeWreath.v: product symmetry over declared-symmetric inputs

For `T[I, J] = f (A[I], B[J])` with `A`, `B` symmetric rank-`r` tensors: block-wise
`S_r × S_r` is always licensed, for any kernel; commutativity of `f` does not add the block swap
for distinct `A`, `B`; with the argument repeated and `f` commutative the licensed group is the
wreath product `S_r wr S_2`, strictly smaller than `S_{2r}`. At `r = 2` (extents 2 and 6) and
`r = 3` (extent 3) the licensed group is computed exactly by enumeration.

Encoding: `Permutation` is `List.Perm`; `fold_right Nat.add 0` is `List.sum`; `nth k c 0` is
`c.getD k 0`; `forallb`/`existsb` are `List.all`/`List.any`; `nodup` is `List.dedup`; the
Boolean equalities `lst_eqb`, `grp_eqb` built in Rocq from `list_eq_dec` are structural Boolean
recursions; destructuring lets are written with projections or a `match`. The enumerations are
kernel computations (`decide +kernel`).
-/

namespace Blade.Wreath

open Blade.FiniteChecks

/-- BladeWreath.v `permutes`: `s` permutes `[0, r)`, with a two-sided inverse on the range. -/
def permutes (r : ℕ) (s : ℕ → ℕ) : Prop :=
  (∀ p, p < r → s p < r) ∧
    ∃ s' : ℕ → ℕ, (∀ p, p < r → s' p < r) ∧ (∀ p, p < r → s' (s p) = p) ∧
      (∀ p, p < r → s (s' p) = p)

/-- BladeWreath.v `permutes_id`. -/
theorem permutes_id (r : ℕ) : permutes r (fun p => p) :=
  ⟨fun _ hp => hp, fun p => p, fun _ hp => hp, fun _ _ => rfl, fun _ _ => rfl⟩

/-- BladeWreath.v `permutes_compose`. -/
theorem permutes_compose (r : ℕ) (s t : ℕ → ℕ) (hs : permutes r s) (ht : permutes r t) :
    permutes r (fun p => s (t p)) := by
  obtain ⟨hs0, s', hs', hs1, hs2⟩ := hs
  obtain ⟨ht0, t', ht', ht1, ht2⟩ := ht
  refine ⟨fun p hp => hs0 _ (ht0 p hp), fun p => t' (s' p), fun p hp => ht' _ (hs' p hp), ?_, ?_⟩
  · intro p hp
    show t' (s' (s (t p))) = p
    rw [hs1 (t p) (ht0 p hp), ht1 p hp]
  · intro p hp
    show s (t (t' (s' p))) = p
    rw [ht2 (s' p) (hs' p hp), hs2 p hp]

/-- BladeWreath.v `perm_map_seq`. -/
theorem perm_map_seq (r : ℕ) (s : ℕ → ℕ) (hp : permutes r s) :
    ((List.range' 0 r).map s).Perm (List.range' 0 r) := by
  obtain ⟨hs, s', hs', hi1, hi2⟩ := hp
  have hnd : ((List.range' 0 r).map s).Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range'
    intro x hx y hy e
    have hx' := List.mem_range'_1.mp hx
    have hy' := List.mem_range'_1.mp hy
    rw [← hi1 x (by omega), e, hi1 y (by omega)]
  refine (List.perm_ext_iff_of_nodup hnd List.nodup_range').mpr fun x => ?_
  simp only [List.mem_map, List.mem_range'_1]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have := hs p (by omega)
    omega
  · intro hx
    have := hs' x (by omega)
    exact ⟨s' x, by omega, hi2 x (by omega)⟩

/-- BladeWreath.v `symsum`: a symmetric tensor at every rank, the sum of the index tuple. -/
def symsum (r : ℕ) (I : ℕ → ℕ) : ℕ := ((List.range' 0 r).map I).sum

/-- BladeWreath.v `symsum_symmetric`. -/
theorem symsum_symmetric (r : ℕ) (s : ℕ → ℕ) (I : ℕ → ℕ) (hp : permutes r s) :
    symsum r (fun p => I (s p)) = symsum r I := by
  unfold symsum
  have h : (List.range' 0 r).map (fun p => I (s p)) = ((List.range' 0 r).map s).map I := by
    rw [List.map_map]
    rfl
  rw [h]
  exact ((perm_map_seq r s hp).map I).sum_eq

/-- BladeWreath.v `Tout`: the output `f (A I) (B J)`. -/
def Tout {T U : Type} (f : T → T → U) (A B : (ℕ → ℕ) → T) (I J : ℕ → ℕ) : U := f (A I) (B J)

/-- BladeWreath.v `block_product_symmetry_soundness`: block-wise `S_r × S_r` is licensed for
any kernel, by the declared input symmetry alone. -/
theorem block_product_symmetry_soundness (r : ℕ) {T U : Type} (f : T → T → U)
    (A B : (ℕ → ℕ) → T) (A_sym : ∀ s I, permutes r s → A (fun p => I (s p)) = A I)
    (B_sym : ∀ s I, permutes r s → B (fun p => I (s p)) = B I) (s t : ℕ → ℕ) (I J : ℕ → ℕ)
    (hs : permutes r s) (ht : permutes r t) :
    Tout f A B (fun p => I (s p)) (fun p => J (t p)) = Tout f A B I J := by
  unfold Tout
  rw [A_sym s I hs, B_sym t J ht]

/-- BladeWreath.v `left_block_symmetry`. -/
theorem left_block_symmetry (r : ℕ) {T U : Type} (f : T → T → U) (A B : (ℕ → ℕ) → T)
    (A_sym : ∀ s I, permutes r s → A (fun p => I (s p)) = A I)
    (B_sym : ∀ s I, permutes r s → B (fun p => I (s p)) = B I) (s : ℕ → ℕ) (I J : ℕ → ℕ)
    (hs : permutes r s) : Tout f A B (fun p => I (s p)) J = Tout f A B I J :=
  block_product_symmetry_soundness r f A B A_sym B_sym s (fun p => p) I J hs (permutes_id r)

/-- BladeWreath.v `right_block_symmetry`. -/
theorem right_block_symmetry (r : ℕ) {T U : Type} (f : T → T → U) (A B : (ℕ → ℕ) → T)
    (A_sym : ∀ s I, permutes r s → A (fun p => I (s p)) = A I)
    (B_sym : ∀ s I, permutes r s → B (fun p => I (s p)) = B I) (t : ℕ → ℕ) (I J : ℕ → ℕ)
    (ht : permutes r t) : Tout f A B I (fun p => J (t p)) = Tout f A B I J :=
  block_product_symmetry_soundness r f A B A_sym B_sym (fun p => p) t I J (permutes_id r) ht

/-- BladeWreath.v `block_canonical_access_general`: the general-rank canonical-access
license. -/
theorem block_canonical_access_general (r : ℕ) {T U : Type} (f : T → T → U)
    (A B : (ℕ → ℕ) → T) (A_sym : ∀ s I, permutes r s → A (fun p => I (s p)) = A I)
    (B_sym : ∀ s I, permutes r s → B (fun p => I (s p)) = B I) (can : (ℕ → ℕ) → (ℕ → ℕ))
    (hcan : ∀ I, ∃ s, permutes r s ∧ can I = fun p => I (s p)) (I J : ℕ → ℕ) :
    Tout f A B (can I) (can J) = Tout f A B I J := by
  obtain ⟨s, hs, eI⟩ := hcan I
  obtain ⟨t, ht, eJ⟩ := hcan J
  rw [eI, eJ]
  exact block_product_symmetry_soundness r f A B A_sym B_sym s t I J hs ht

/-- BladeWreath.v `block_product_symmetry_nonvacuous`. -/
theorem block_product_symmetry_nonvacuous (r : ℕ) (f : ℕ → ℕ → ℕ) (s t : ℕ → ℕ)
    (I J : ℕ → ℕ) (hs : permutes r s) (ht : permutes r t) :
    f (symsum r fun p => I (s p)) (symsum r fun p => J (t p)) = f (symsum r I) (symsum r J) :=
  block_product_symmetry_soundness r f (symsum r) (symsum r)
    (fun s0 I0 h => symsum_symmetric r s0 I0 h) (fun t0 J0 h => symsum_symmetric r t0 J0 h)
    s t I J hs ht

/-- BladeWreath.v `Trep`: the output with the argument repeated. -/
def Trep {T U : Type} (f : T → T → U) (A : (ℕ → ℕ) → T) (I J : ℕ → ℕ) : U := f (A I) (A J)

/-- BladeWreath.v `wreath_block_swap`. -/
theorem wreath_block_swap {T U : Type} (f : T → T → U) (f_comm : ∀ x y, f x y = f y x)
    (A : (ℕ → ℕ) → T) (I J : ℕ → ℕ) : Trep f A J I = Trep f A I J :=
  f_comm _ _

/-- BladeWreath.v `wreath_block_product`. -/
theorem wreath_block_product (r : ℕ) {T U : Type} (f : T → T → U) (A : (ℕ → ℕ) → T)
    (A_sym : ∀ s I, permutes r s → A (fun p => I (s p)) = A I) (s t : ℕ → ℕ) (I J : ℕ → ℕ)
    (hs : permutes r s) (ht : permutes r t) :
    Trep f A (fun p => I (s p)) (fun p => J (t p)) = Trep f A I J := by
  unfold Trep
  rw [A_sym s I hs, A_sym t J ht]

/-- BladeWreath.v `wreath_full_invariance`: with the argument repeated and `f` commutative the
licensed group is the wreath product `S_r wr S_2`; `b` is the swap flag. -/
theorem wreath_full_invariance (r : ℕ) {T U : Type} (f : T → T → U)
    (f_comm : ∀ x y, f x y = f y x) (A : (ℕ → ℕ) → T)
    (A_sym : ∀ s I, permutes r s → A (fun p => I (s p)) = A I) (b : Bool) (s t : ℕ → ℕ)
    (I J : ℕ → ℕ) (hs : permutes r s) (ht : permutes r t) :
    (if b then Trep f A (fun p => J (t p)) (fun p => I (s p))
      else Trep f A (fun p => I (s p)) (fun p => J (t p))) = Trep f A I J := by
  cases b
  · exact wreath_block_product r f A A_sym s t I J hs ht
  · show Trep f A (fun p => J (t p)) (fun p => I (s p)) = Trep f A I J
    rw [wreath_block_swap f f_comm A (fun p => I (s p)) (fun p => J (t p))]
    exact wreath_block_product r f A A_sym s t I J hs ht

/-- BladeWreath.v `tab`: a symmetric 2 by 2 table. -/
def tab (a00 a01 a11 : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => a00
  | 0, _ + 1 => a01
  | _ + 1, 0 => a01
  | _ + 1, _ + 1 => a11

/-- BladeWreath.v `tab_sym`. -/
theorem tab_sym (a00 a01 a11 i j : ℕ) : tab a00 a01 a11 i j = tab a00 a01 a11 j i := by
  cases i <;> cases j <;> rfl

/-- BladeWreath.v `Adist`. -/
def Adist : ℕ → ℕ → ℕ := tab 1 2 3
/-- BladeWreath.v `Bdist`. -/
def Bdist : ℕ → ℕ → ℕ := tab 3 5 7
/-- BladeWreath.v `Arep`. -/
def Arep : ℕ → ℕ → ℕ := tab 1 2 5
/-- BladeWreath.v `Aidm`. -/
def Aidm : ℕ → ℕ → ℕ := tab 1 0 1
/-- BladeWreath.v `Adeg`: a rank-one table. -/
def Adeg : ℕ → ℕ → ℕ := tab 1 2 4

/-- BladeWreath.v `apply_perm`: a slot permutation, as an image list, applied to a tuple. -/
def apply_perm (p c : List ℕ) : List ℕ := p.map fun k => c.getD k 0

/-- BladeWreath.v `evalT`: the rank-4 output at an index tuple, kernel multiplication. -/
def evalT (Atab Btab : ℕ → ℕ → ℕ) (c : List ℕ) : ℕ :=
  match c with
  | [i1, i2, j1, j2] => Atab i1 i2 * Btab j1 j2
  | _ => 0

/-- BladeWreath.v `evalT_is_kernel`. -/
theorem evalT_is_kernel (Atab Btab : ℕ → ℕ → ℕ) (i1 i2 j1 j2 : ℕ) :
    evalT Atab Btab [i1, i2, j1, j2] = Atab i1 i2 * Btab j1 j2 := rfl

/-- BladeWreath.v `bits`. -/
def bits : List ℕ := [0, 1]

/-- BladeWreath.v `cells4`: the 16 index tuples over extent 2. -/
def cells4 : List (List ℕ) :=
  bits.flatMap fun a => bits.flatMap fun b => bits.flatMap fun c => bits.map fun d => [a, b, c, d]

/-- BladeWreath.v `perms4`: the 24 permutations of 4 slots. -/
def perms4 : List (List ℕ) :=
  [[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1],
   [1, 0, 2, 3], [1, 0, 3, 2], [1, 2, 0, 3], [1, 2, 3, 0], [1, 3, 0, 2], [1, 3, 2, 0],
   [2, 0, 1, 3], [2, 0, 3, 1], [2, 1, 0, 3], [2, 1, 3, 0], [2, 3, 0, 1], [2, 3, 1, 0],
   [3, 0, 1, 2], [3, 0, 2, 1], [3, 1, 0, 2], [3, 1, 2, 0], [3, 2, 0, 1], [3, 2, 1, 0]]

/-- BladeWreath.v `stab4`: does the slot permutation fix the output at every tuple? -/
def stab4 (Atab Btab : ℕ → ℕ → ℕ) (p : List ℕ) : Bool :=
  cells4.all fun c => Nat.beq (evalT Atab Btab (apply_perm p c)) (evalT Atab Btab c)

/-- BladeWreath.v `stabilizer`. -/
def stabilizer (Atab Btab : ℕ → ℕ → ℕ) : List (List ℕ) := perms4.filter (stab4 Atab Btab)

/-- BladeWreath.v `lst_eqb`: Boolean equality of lists of naturals. -/
def lst_eqb : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: a, y :: b => Nat.beq x y && lst_eqb a b
  | _, _ => false

/-- BladeWreath.v `grp_eqb`: Boolean equality of lists of lists. -/
def grp_eqb : List (List ℕ) → List (List ℕ) → Bool
  | [], [] => true
  | x :: a, y :: b => lst_eqb x y && grp_eqb a b
  | _, _ => false

/-- BladeWreath.v `closed_under_pcomp`. -/
def closed_under_pcomp (g : List (List ℕ)) : Bool :=
  g.all fun p => g.all fun q => g.any (lst_eqb (apply_perm p q))

/-- BladeWreath.v `is_perm4`. -/
def is_perm4 (p : List ℕ) : Bool :=
  Nat.beq p.length 4 && [0, 1, 2, 3].all fun k => p.any (Nat.beq k)

/-- BladeWreath.v `blockS2xS2`: the block group. -/
def blockS2xS2 : List (List ℕ) := [[0, 1, 2, 3], [0, 1, 3, 2], [1, 0, 2, 3], [1, 0, 3, 2]]

/-- BladeWreath.v `wreathS2wrS2`: the wreath group. -/
def wreathS2wrS2 : List (List ℕ) :=
  blockS2xS2 ++ [[2, 3, 0, 1], [2, 3, 1, 0], [3, 2, 0, 1], [3, 2, 1, 0]]

/-- BladeWreath.v `perms4_card`. -/
theorem perms4_card : perms4.length = 24 := by decide

/-- BladeWreath.v `cells4_card`. -/
theorem cells4_card : cells4.length = 16 := by decide

/-- BladeWreath.v `perms4_are_bijections`. -/
theorem perms4_are_bijections : perms4.all is_perm4 = true := by decide +kernel

/-- BladeWreath.v `perms4_distinct`. -/
theorem perms4_distinct : perms4.dedup.length = 24 := by decide +kernel

/-- BladeWreath.v `block_group_is_group`. -/
theorem block_group_is_group : closed_under_pcomp blockS2xS2 = true ∧ blockS2xS2.length = 4 := by
  decide +kernel

/-- BladeWreath.v `wreath_group_is_group`. -/
theorem wreath_group_is_group :
    closed_under_pcomp wreathS2wrS2 = true ∧ wreathS2wrS2.length = 8 := by
  decide +kernel

/-- BladeWreath.v `block_subgroup_of_wreath`. -/
theorem block_subgroup_of_wreath : blockS2xS2 ⊆ wreathS2wrS2 :=
  List.subset_append_left _ _

/-- BladeWreath.v `groups_are_permutations`. -/
theorem groups_are_permutations : wreathS2wrS2.all is_perm4 = true := by decide +kernel

/-- BladeWreath.v `Tdist`. -/
def Tdist (i1 i2 j1 j2 : ℕ) : ℕ := Adist i1 i2 * Bdist j1 j2

/-- BladeWreath.v `Adist_sym`. -/
theorem Adist_sym (i j : ℕ) : Adist i j = Adist j i := tab_sym _ _ _ i j

/-- BladeWreath.v `Bdist_sym`. -/
theorem Bdist_sym (i j : ℕ) : Bdist i j = Bdist j i := tab_sym _ _ _ i j

/-- BladeWreath.v `dist_block_product_holds`. -/
theorem dist_block_product_holds (i1 i2 j1 j2 : ℕ) : Tdist i2 i1 j2 j1 = Tdist i1 i2 j1 j2 := by
  unfold Tdist
  rw [Adist_sym i2 i1, Bdist_sym j2 j1]

/-- BladeWreath.v `block_swap_not_licensed`: commutativity of the kernel does not add the
block swap for distinct tensors. -/
theorem block_swap_not_licensed : Tdist 0 1 0 0 ≠ Tdist 0 0 0 1 := by decide

/-- BladeWreath.v `block_swap_absent_distinct`. -/
theorem block_swap_absent_distinct : stab4 Adist Bdist [2, 3, 0, 1] = false := by decide +kernel

/-- BladeWreath.v `Tidm`. -/
def Tidm (i1 i2 j1 j2 : ℕ) : ℕ := Aidm i1 i2 * Aidm j1 j2

/-- BladeWreath.v `Aidm_sym`. -/
theorem Aidm_sym (i j : ℕ) : Aidm i j = Aidm j i := tab_sym _ _ _ i j

/-- BladeWreath.v `s4_orbit_not_licensed`: the wreath group is not all of `S_4`. -/
theorem s4_orbit_not_licensed : Tidm 0 0 1 1 ≠ Tidm 0 1 0 1 := by decide

/-- BladeWreath.v `same_s4_orbit`. -/
theorem same_s4_orbit : [0, 0, 1, 1].Perm [0, 1, 0, 1] := by decide

/-- BladeWreath.v `s4_orbit_witness`. -/
theorem s4_orbit_witness : apply_perm [0, 2, 1, 3] [0, 0, 1, 1] = [0, 1, 0, 1] := by decide

/-- BladeWreath.v `cross_block_swap_absent_repeated`. -/
theorem cross_block_swap_absent_repeated : stab4 Aidm Aidm [0, 2, 1, 3] = false := by
  decide +kernel

/-- BladeWreath.v `distinct_stabilizer_count`. -/
theorem distinct_stabilizer_count : (stabilizer Adist Bdist).length = 4 := by decide +kernel

/-- BladeWreath.v `distinct_stabilizer_is_block_group`. -/
theorem distinct_stabilizer_is_block_group : stabilizer Adist Bdist = blockS2xS2 := by
  decide +kernel

/-- BladeWreath.v `repeated_stabilizer_count`. -/
theorem repeated_stabilizer_count : (stabilizer Arep Arep).length = 8 := by decide +kernel

/-- BladeWreath.v `repeated_stabilizer_is_wreath`. -/
theorem repeated_stabilizer_is_wreath : stabilizer Arep Arep = wreathS2wrS2 := by
  decide +kernel

/-- BladeWreath.v `idm_stabilizer_is_wreath`. -/
theorem idm_stabilizer_is_wreath : stabilizer Aidm Aidm = wreathS2wrS2 := by decide +kernel

/-- BladeWreath.v `block_lt_wreath_lt_s4`. -/
theorem block_lt_wreath_lt_s4 :
    (stabilizer Adist Bdist).length < (stabilizer Arep Arep).length ∧
      (stabilizer Arep Arep).length < perms4.length := by
  decide +kernel

/-- BladeWreath.v `upto`. -/
def upto (m : ℕ) : List ℕ := List.range' 0 m

/-- BladeWreath.v `triples`. -/
def triples (m : ℕ) : List (ℕ × ℕ × ℕ) :=
  (upto m).flatMap fun a => (upto m).flatMap fun b => (upto m).map fun c => (a, b, c)

/-- BladeWreath.v `biff`: Boolean equivalence. -/
def biff (x y : Bool) : Bool := if x then y else !y

/-- BladeWreath.v `degeneracy_check`: the stabilizer of the repeated form is all of `S_4`
exactly when the table is rank one, and the wreath group otherwise. -/
def degeneracy_check : ℕ × ℕ × ℕ → Bool
  | (a, b, c) =>
    biff (Nat.beq (a * c) (b * b))
        (Nat.beq (stabilizer (tab a b c) (tab a b c)).length 24) &&
      (if Nat.beq (a * c) (b * b) then true
       else grp_eqb (stabilizer (tab a b c) (tab a b c)) wreathS2wrS2)

/-- BladeWreath.v `degeneracy_criterion`: over every symmetric 2 by 2 table with entries
below 5. -/
theorem degeneracy_criterion : (triples 5).all degeneracy_check = true := by decide +kernel

/-- BladeWreath.v `degenerate_witness_is_full_s4`. -/
theorem degenerate_witness_is_full_s4 : (stabilizer Adeg Adeg).length = 24 := by decide +kernel

/-- BladeWreath.v `pairs_of_triples`. -/
def pairs_of_triples (m : ℕ) : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
  (triples m).flatMap fun x => (triples m).map fun y => (x, y)

/-- BladeWreath.v `block_licensed_check`. -/
def block_licensed_check (m : ℕ) : Bool :=
  (pairs_of_triples m).all fun xy =>
    match xy with
    | ((a, b, c), (d, e, g)) => blockS2xS2.all (stab4 (tab a b c) (tab d e g))

/-- BladeWreath.v `block_group_always_licensed`. -/
theorem block_group_always_licensed : block_licensed_check 3 = true := by decide +kernel

/-- BladeWreath.v `Tp`: the rank-4 output over two symmetric matrices. -/
def Tp {T U : Type} (f : T → T → U) (A B : ℕ → ℕ → T) (i1 i2 j1 j2 : ℕ) : U :=
  f (A i1 i2) (B j1 j2)

/-- BladeWreath.v `first_block_swap`. -/
theorem first_block_swap {T U : Type} (f : T → T → U) (A B : ℕ → ℕ → T)
    (A_sym : ∀ i j, A i j = A j i) (i1 i2 j1 j2 : ℕ) :
    Tp f A B i2 i1 j1 j2 = Tp f A B i1 i2 j1 j2 := by
  unfold Tp
  rw [A_sym i2 i1]

/-- BladeWreath.v `second_block_swap`. -/
theorem second_block_swap {T U : Type} (f : T → T → U) (A B : ℕ → ℕ → T)
    (B_sym : ∀ i j, B i j = B j i) (i1 i2 j1 j2 : ℕ) :
    Tp f A B i1 i2 j2 j1 = Tp f A B i1 i2 j1 j2 := by
  unfold Tp
  rw [B_sym j2 j1]

/-- BladeWreath.v `both_blocks_swap`. -/
theorem both_blocks_swap {T U : Type} (f : T → T → U) (A B : ℕ → ℕ → T)
    (A_sym : ∀ i j, A i j = A j i) (B_sym : ∀ i j, B i j = B j i) (i1 i2 j1 j2 : ℕ) :
    Tp f A B i2 i1 j2 j1 = Tp f A B i1 i2 j1 j2 := by
  rw [first_block_swap f A B A_sym, second_block_swap f A B B_sym]

/-- BladeWreath.v `blockCanon2`: sort a pair. -/
def blockCanon2 (a b : ℕ) : ℕ × ℕ := if a ≤ b then (a, b) else (b, a)

/-- BladeWreath.v `canon2_sorted`. -/
theorem canon2_sorted (a b : ℕ) : (blockCanon2 a b).1 ≤ (blockCanon2 a b).2 := by
  unfold blockCanon2
  split
  · simpa
  · simp only
    omega

/-- BladeWreath.v `block_canonical_access`: lossless per-block canonical access, the
`SymIdx ⊗ SymIdx` storage license at `r = 2`. -/
theorem block_canonical_access {T U : Type} (f : T → T → U) (A B : ℕ → ℕ → T)
    (A_sym : ∀ i j, A i j = A j i) (B_sym : ∀ i j, B i j = B j i) (i1 i2 j1 j2 : ℕ) :
    Tp f A B (blockCanon2 i1 i2).1 (blockCanon2 i1 i2).2 (blockCanon2 j1 j2).1
        (blockCanon2 j1 j2).2 = Tp f A B i1 i2 j1 j2 := by
  unfold blockCanon2
  by_cases hi : i1 ≤ i2 <;> by_cases hj : j1 ≤ j2 <;> simp only [hi, hj, ite_true, ite_false]
  · exact second_block_swap f A B B_sym _ _ _ _
  · exact first_block_swap f A B A_sym _ _ _ _
  · exact both_blocks_swap f A B A_sym B_sym _ _ _ _

/-- BladeWreath.v `symtab`: a symmetric table read from its rows. -/
def symtab (rows : List (List ℕ)) (i j : ℕ) : ℕ := (rows.getD (min i j) []).getD (max i j) 0

/-- BladeWreath.v `symtab_sym`. -/
theorem symtab_sym (rows : List (List ℕ)) (i j : ℕ) : symtab rows i j = symtab rows j i := by
  unfold symtab
  rw [Nat.min_comm, Nat.max_comm]

/-- BladeWreath.v `A6`. -/
def A6 : ℕ → ℕ → ℕ := symtab
  [[2, 2, 8, 5, 6, 6], [2, 1, 5, 2, 4, 9], [8, 5, 5, 2, 7, 9],
   [5, 2, 2, 4, 2, 5], [6, 4, 7, 2, 8, 2], [6, 9, 9, 5, 2, 5]]

/-- BladeWreath.v `B6`. -/
def B6 : ℕ → ℕ → ℕ := symtab
  [[9, 8, 8, 5, 9, 9], [8, 2, 3, 5, 8, 5], [8, 3, 9, 6, 7, 3],
   [5, 5, 6, 8, 9, 2], [9, 8, 7, 9, 1, 1], [9, 5, 3, 2, 1, 2]]

/-- BladeWreath.v `R6`. -/
def R6 : ℕ → ℕ → ℕ := symtab
  [[8, 7, 1, 2, 6, 9], [7, 2, 6, 1, 2, 2], [1, 6, 7, 5, 4, 9],
   [2, 1, 5, 4, 9, 1], [6, 2, 4, 9, 1, 5], [9, 2, 9, 1, 5, 1]]

/-- BladeWreath.v `u6`. -/
def u6 (i : ℕ) : ℕ := i + 1

/-- BladeWreath.v `U6`: the rank-one table `u uᵀ`. -/
def U6 (i j : ℕ) : ℕ := u6 i * u6 j

/-- BladeWreath.v `V6`: the additive analogue. -/
def V6 (i j : ℕ) : ℕ := u6 i + u6 j

/-- BladeWreath.v `U6_sym`. -/
theorem U6_sym (i j : ℕ) : U6 i j = U6 j i := Nat.mul_comm _ _

/-- BladeWreath.v `V6_sym`. -/
theorem V6_sym (i j : ℕ) : V6 i j = V6 j i := Nat.add_comm _ _

/-- BladeWreath.v `cells6`: the 1296 index tuples over extent 6. -/
def cells6 : List (List ℕ) :=
  (upto 6).flatMap fun a => (upto 6).flatMap fun b => (upto 6).flatMap fun c =>
    (upto 6).map fun d => [a, b, c, d]

/-- BladeWreath.v `evalTf`: the rank-4 output with the kernel a parameter. -/
def evalTf (f : ℕ → ℕ → ℕ) (Atab Btab : ℕ → ℕ → ℕ) (c : List ℕ) : ℕ :=
  match c with
  | [i1, i2, j1, j2] => f (Atab i1 i2) (Btab j1 j2)
  | _ => 0

/-- BladeWreath.v `evalTf_is_kernel`. -/
theorem evalTf_is_kernel (f : ℕ → ℕ → ℕ) (Atab Btab : ℕ → ℕ → ℕ) (i1 i2 j1 j2 : ℕ) :
    evalTf f Atab Btab [i1, i2, j1, j2] = f (Atab i1 i2) (Btab j1 j2) := rfl

/-- BladeWreath.v `stab6`. -/
def stab6 (f : ℕ → ℕ → ℕ) (Atab Btab : ℕ → ℕ → ℕ) (p : List ℕ) : Bool :=
  cells6.all fun c => Nat.beq (evalTf f Atab Btab (apply_perm p c)) (evalTf f Atab Btab c)

/-- BladeWreath.v `stabilizer6`. -/
def stabilizer6 (f : ℕ → ℕ → ℕ) (Atab Btab : ℕ → ℕ → ℕ) : List (List ℕ) :=
  perms4.filter (stab6 f Atab Btab)

/-- BladeWreath.v `cells6_card`. -/
theorem cells6_card : cells6.length = 1296 := by decide +kernel

/-- BladeWreath.v `distinct6_stabilizer_is_block_group`. -/
theorem distinct6_stabilizer_is_block_group : stabilizer6 Nat.mul A6 B6 = blockS2xS2 := by
  decide +kernel

/-- BladeWreath.v `distinct6_stabilizer_count`. -/
theorem distinct6_stabilizer_count : (stabilizer6 Nat.mul A6 B6).length = 4 := by
  rw [distinct6_stabilizer_is_block_group]
  rfl

/-- BladeWreath.v `repeated6_stabilizer_is_wreath`. -/
theorem repeated6_stabilizer_is_wreath : stabilizer6 Nat.mul R6 R6 = wreathS2wrS2 := by
  decide +kernel

/-- BladeWreath.v `repeated6_add_stabilizer_is_wreath`. -/
theorem repeated6_add_stabilizer_is_wreath : stabilizer6 Nat.add R6 R6 = wreathS2wrS2 := by
  decide +kernel

/-- BladeWreath.v `rank1_6_degenerates_to_s4`. -/
theorem rank1_6_degenerates_to_s4 : (stabilizer6 Nat.mul U6 U6).length = 24 := by
  suffices h : stabilizer6 Nat.mul U6 U6 = perms4 by rw [h]; rfl
  unfold stabilizer6
  apply List.filter_eq_self.mpr
  apply List.all_eq_true.mp
  iterate 3
    apply all_parts 6
    · decide +kernel
  decide +kernel

/-- BladeWreath.v `additive_rank1_6_degenerates_to_s4`. -/
theorem additive_rank1_6_degenerates_to_s4 : (stabilizer6 Nat.add V6 V6).length = 24 := by
  suffices h : stabilizer6 Nat.add V6 V6 = perms4 by rw [h]; rfl
  unfold stabilizer6
  apply List.filter_eq_self.mpr
  apply List.all_eq_true.mp
  iterate 3
    apply all_parts 6
    · decide +kernel
  decide +kernel

/-- BladeWreath.v `additive_locus_is_kernel_relative`. -/
theorem additive_locus_is_kernel_relative : stabilizer6 Nat.mul V6 V6 = wreathS2wrS2 := by
  decide +kernel

/-- BladeWreath.v `insert_everywhere`. -/
def insert_everywhere (x : ℕ) : List ℕ → List (List ℕ)
  | [] => [[x]]
  | y :: t => (x :: y :: t) :: (insert_everywhere x t).map fun u => y :: u

/-- BladeWreath.v `list_perms`: all permutations of a list. -/
def list_perms : List ℕ → List (List ℕ)
  | [] => [[]]
  | x :: t => (list_perms t).flatMap (insert_everywhere x)

/-- BladeWreath.v `perms720`: the 720 permutations of 6 slots. -/
def perms720 : List (List ℕ) := list_perms (upto 6)

/-- BladeWreath.v `is_perm6`. -/
def is_perm6 (p : List ℕ) : Bool := Nat.beq p.length 6 && (upto 6).all fun k => p.any (Nat.beq k)

/-- BladeWreath.v `perms720_card`. -/
theorem perms720_card : perms720.length = 720 := by decide +kernel

/-- BladeWreath.v `perms720_are_bijections`. -/
theorem perms720_are_bijections : perms720.all is_perm6 = true := by decide +kernel

-- The twelve parts share the enclosing theorem's heartbeat budget. Give each
-- part the default budget on average, here and in the four rank-three checks.
set_option maxHeartbeats 2400000 in
/-- BladeWreath.v `perms720_distinct`. -/
theorem perms720_distinct : perms720.dedup.length = 720 := by
  suffices h : perms720.Nodup by rw [List.dedup_eq_self.mpr h, perms720_card]
  iterate 11
    apply nodup_parts 60
    · decide +kernel
  decide +kernel

/-- BladeWreath.v `first_block_stays`. -/
def first_block_stays (p : List ℕ) : Bool := (p.take 3).all fun x => Nat.blt x 3

/-- BladeWreath.v `first_block_moves`. -/
def first_block_moves (p : List ℕ) : Bool := (p.take 3).all fun x => Nat.ble 3 x

/-- BladeWreath.v `preserves_blocks`. -/
def preserves_blocks (p : List ℕ) : Bool := first_block_stays p || first_block_moves p

/-- BladeWreath.v `block36`: the block group `S_3 × S_3`. -/
def block36 : List (List ℕ) := perms720.filter first_block_stays

/-- BladeWreath.v `wreath72`: the wreath group `S_3 wr S_2`. -/
def wreath72 : List (List ℕ) := perms720.filter preserves_blocks

/-- BladeWreath.v `block36_card`. -/
theorem block36_card : block36.length = 36 := by decide +kernel

/-- BladeWreath.v `wreath72_card`. -/
theorem wreath72_card : wreath72.length = 72 := by decide +kernel

/-- BladeWreath.v `block36_is_group`. -/
theorem block36_is_group : closed_under_pcomp block36 = true := by decide +kernel

/-- BladeWreath.v `wreath72_is_group`. -/
theorem wreath72_is_group : closed_under_pcomp wreath72 = true := by
  unfold closed_under_pcomp
  iterate 5
    apply all_parts 12
    · decide +kernel
  decide +kernel

/-- BladeWreath.v `block36_subgroup_of_wreath72`. -/
theorem block36_subgroup_of_wreath72 : block36 ⊆ wreath72 := by
  intro p hp
  obtain ⟨hin, hstays⟩ := List.mem_filter.mp hp
  exact List.mem_filter.mpr ⟨hin, by simp [preserves_blocks, hstays]⟩

/-- BladeWreath.v `med3`: the median of three. -/
def med3 (i j k : ℕ) : ℕ := i + j + k - min i (min j k) - max i (max j k)

/-- BladeWreath.v `symtab3`: a symmetric rank-3 table read from its rows. -/
def symtab3 (rows : List (List (List ℕ))) (i j k : ℕ) : ℕ :=
  (((rows.getD (min i (min j k)) []).getD (med3 i j k) []).getD (max i (max j k)) 0)

/-- BladeWreath.v `symtab3_perm`. -/
theorem symtab3_perm (rows : List (List (List ℕ))) (i j k a b c : ℕ)
    (hmin : min i (min j k) = min a (min b c)) (hmax : max i (max j k) = max a (max b c))
    (hsum : i + j + k = a + b + c) : symtab3 rows i j k = symtab3 rows a b c := by
  unfold symtab3 med3
  rw [hmin, hmax, hsum]

/-- BladeWreath.v `symtab3_S3`. -/
theorem symtab3_S3 (rows : List (List (List ℕ))) (i j k : ℕ) :
    symtab3 rows i j k = symtab3 rows j i k ∧ symtab3 rows i j k = symtab3 rows i k j ∧
      symtab3 rows i j k = symtab3 rows j k i ∧ symtab3 rows i j k = symtab3 rows k i j ∧
      symtab3 rows i j k = symtab3 rows k j i := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply symtab3_perm <;> omega

/-- BladeWreath.v `A3rows`. -/
def A3rows : List (List (List ℕ)) :=
  [[[4, 2, 1], [2, 4, 4], [1, 4, 3]],
   [[2, 4, 4], [4, 3, 2], [4, 2, 4]],
   [[1, 4, 3], [4, 2, 4], [3, 4, 1]]]

/-- BladeWreath.v `B3rows`. -/
def B3rows : List (List (List ℕ)) :=
  [[[4, 4, 2], [4, 2, 2], [2, 2, 2]],
   [[4, 2, 2], [2, 2, 1], [2, 1, 3]],
   [[2, 2, 2], [2, 1, 3], [2, 3, 4]]]

/-- BladeWreath.v `U3rows`: a rank-one table. -/
def U3rows : List (List (List ℕ)) :=
  [[[1, 2, 2], [2, 4, 4], [2, 4, 4]],
   [[2, 4, 4], [4, 8, 8], [4, 8, 8]],
   [[2, 4, 4], [4, 8, 8], [4, 8, 8]]]

/-- BladeWreath.v `A3`. -/
def A3 : ℕ → ℕ → ℕ → ℕ := symtab3 A3rows
/-- BladeWreath.v `B3`. -/
def B3 : ℕ → ℕ → ℕ → ℕ := symtab3 B3rows
/-- BladeWreath.v `U3`. -/
def U3 : ℕ → ℕ → ℕ → ℕ := symtab3 U3rows

/-- BladeWreath.v `cells_r3`: the 729 index tuples over extent 3. -/
def cells_r3 : List (List ℕ) :=
  (upto 3).flatMap fun a => (upto 3).flatMap fun b => (upto 3).flatMap fun c =>
    (upto 3).flatMap fun d => (upto 3).flatMap fun e => (upto 3).map fun f => [a, b, c, d, e, f]

/-- BladeWreath.v `cells_r3_card`. -/
theorem cells_r3_card : cells_r3.length = 729 := by decide +kernel

/-- BladeWreath.v `evalT3`: the rank-6 output with the kernel a parameter. -/
def evalT3 (f : ℕ → ℕ → ℕ) (Atab Btab : ℕ → ℕ → ℕ → ℕ) (c : List ℕ) : ℕ :=
  match c with
  | [i1, i2, i3, j1, j2, j3] => f (Atab i1 i2 i3) (Btab j1 j2 j3)
  | _ => 0

/-- BladeWreath.v `evalT3_is_kernel`. -/
theorem evalT3_is_kernel (f : ℕ → ℕ → ℕ) (Atab Btab : ℕ → ℕ → ℕ → ℕ) (i1 i2 i3 j1 j2 j3 : ℕ) :
    evalT3 f Atab Btab [i1, i2, i3, j1, j2, j3] = f (Atab i1 i2 i3) (Btab j1 j2 j3) := rfl

/-- BladeWreath.v `stab_r3`. -/
def stab_r3 (f : ℕ → ℕ → ℕ) (Atab Btab : ℕ → ℕ → ℕ → ℕ) (p : List ℕ) : Bool :=
  cells_r3.all fun c => Nat.beq (evalT3 f Atab Btab (apply_perm p c)) (evalT3 f Atab Btab c)

/-- BladeWreath.v `stabilizer_r3`. -/
def stabilizer_r3 (f : ℕ → ℕ → ℕ) (Atab Btab : ℕ → ℕ → ℕ → ℕ) : List (List ℕ) :=
  perms720.filter (stab_r3 f Atab Btab)

set_option maxHeartbeats 2400000 in
/-- BladeWreath.v `repeated_r3_stabilizer_is_wreath`: at `r = 3`, with the argument repeated
and a commutative kernel, the stabilizer among all 720 slot permutations is exactly the wreath
group of order 72. -/
theorem repeated_r3_stabilizer_is_wreath : stabilizer_r3 Nat.mul A3 A3 = wreath72 := by
  unfold stabilizer_r3 wreath72
  iterate 11
    apply filter_parts 60
    · decide +kernel
  decide +kernel

/-- BladeWreath.v `repeated_r3_stabilizer_count`. -/
theorem repeated_r3_stabilizer_count : (stabilizer_r3 Nat.mul A3 A3).length = 72 := by
  rw [repeated_r3_stabilizer_is_wreath]
  exact wreath72_card

set_option maxHeartbeats 2400000 in
/-- BladeWreath.v `repeated_r3_add_stabilizer_is_wreath`. -/
theorem repeated_r3_add_stabilizer_is_wreath : stabilizer_r3 Nat.add A3 A3 = wreath72 := by
  unfold stabilizer_r3 wreath72
  iterate 11
    apply filter_parts 60
    · decide +kernel
  decide +kernel

set_option maxHeartbeats 2400000 in
/-- BladeWreath.v `distinct_r3_stabilizer_is_block_group`. -/
theorem distinct_r3_stabilizer_is_block_group : stabilizer_r3 Nat.mul A3 B3 = block36 := by
  unfold stabilizer_r3 block36
  iterate 11
    apply filter_parts 60
    · decide +kernel
  decide +kernel

/-- BladeWreath.v `distinct_r3_stabilizer_count`. -/
theorem distinct_r3_stabilizer_count : (stabilizer_r3 Nat.mul A3 B3).length = 36 := by
  rw [distinct_r3_stabilizer_is_block_group]
  exact block36_card

set_option maxHeartbeats 2400000 in
/-- BladeWreath.v `noncomm_r3_loses_the_swap`: only the kernel changes; a noncommutative kernel
loses exactly the block swap. -/
theorem noncomm_r3_loses_the_swap : stabilizer_r3 (fun x y => x * x * y) A3 A3 = block36 := by
  unfold stabilizer_r3 block36
  iterate 11
    apply filter_parts 60
    · decide +kernel
  decide +kernel

/-- BladeWreath.v `block36_lt_wreath72_lt_s6`. -/
theorem block36_lt_wreath72_lt_s6 :
    (stabilizer_r3 Nat.mul A3 B3).length < (stabilizer_r3 Nat.mul A3 A3).length ∧
      (stabilizer_r3 Nat.mul A3 A3).length < perms720.length := by
  rw [distinct_r3_stabilizer_is_block_group, repeated_r3_stabilizer_is_wreath, block36_card,
    wreath72_card, perms720_card]
  omega

/-- BladeWreath.v `r3_cross_one`. -/
def r3_cross_one : List ℕ := [3, 1, 2, 0, 4, 5]
/-- BladeWreath.v `r3_interleave`. -/
def r3_interleave : List ℕ := [0, 3, 1, 4, 2, 5]
/-- BladeWreath.v `r3_sixcycle`. -/
def r3_sixcycle : List ℕ := [1, 2, 3, 4, 5, 0]
/-- BladeWreath.v `r3_probe`. -/
def r3_probe : List ℕ := [0, 0, 0, 1, 0, 1]

/-- BladeWreath.v `r3_pinned_are_not_wreath`. -/
theorem r3_pinned_are_not_wreath :
    wreath72.any (lst_eqb r3_cross_one) = false ∧ wreath72.any (lst_eqb r3_interleave) = false ∧
      wreath72.any (lst_eqb r3_sixcycle) = false := by
  decide +kernel

/-- BladeWreath.v `r3_cross_one_violates`. -/
theorem r3_cross_one_violates :
    evalT3 Nat.mul A3 A3 (apply_perm r3_cross_one r3_probe) ≠ evalT3 Nat.mul A3 A3 r3_probe := by
  decide +kernel

/-- BladeWreath.v `r3_interleave_violates`. -/
theorem r3_interleave_violates :
    evalT3 Nat.mul A3 A3 (apply_perm r3_interleave r3_probe) ≠ evalT3 Nat.mul A3 A3 r3_probe := by
  decide +kernel

/-- BladeWreath.v `r3_sixcycle_violates`. -/
theorem r3_sixcycle_violates :
    evalT3 Nat.mul A3 A3 (apply_perm r3_sixcycle r3_probe) ≠ evalT3 Nat.mul A3 A3 r3_probe := by
  decide +kernel

/-- BladeWreath.v `rank1_r3_admits_the_pinned_refutations`. -/
theorem rank1_r3_admits_the_pinned_refutations :
    stab_r3 Nat.mul U3 U3 r3_cross_one = true ∧ stab_r3 Nat.mul U3 U3 r3_interleave = true ∧
      stab_r3 Nat.mul U3 U3 r3_sixcycle = true := by
  decide +kernel

end Blade.Wreath
