module

public import Mathlib
public import BladeProofs.DMWF
public import BladeProofs.SymPower

@[expose] public section

/-!
# BladePointGroup.v: the point-group tables, checked by computation

Every load-time assert of `MLPointSpec.fs` over the witness roster `{C4, D4}` has a theorem
here, over the same integer matrices: table closure, the rep property, Frobenius-Schur
indicators, the `J` identities, R-Burnside, and the `e`-weighted block count.

Encoding: matrices stay lists of lists of integers, as the compiler ships them; the pins are
kernel computations (`decide +kernel`). The Rocq file writes its own Boolean equality
(`zrow_eqb`, `mat_eqb`); here they are `decide (u = v)` on Lean's decidable equality of lists.
`nth i l d` is `l.getD i d`, `forallb`/`existsb` are `List.all`/`List.any`, `find` is
`List.find?`, `fold_left` is `List.foldl`, `zsum` is `List.sum`, and Rocq's floor division
`Z.div` is `Int.fdiv`. The triple `(L, m, n)` is Lean's right-nested `PgLabel × ℕ × ℕ`.
-/

namespace Blade.PointGroup

open Blade.DMWF Blade.SymPower

/-- BladePointGroup.v `mat`: an integer matrix as a list of rows. -/
abbrev mat : Type := List (List ℤ)

/-- BladePointGroup.v `zsum`: the sum of a list of integers. It is `List.sum`. -/
abbrev zsum (l : List ℤ) : ℤ := l.sum

/-- BladePointGroup.v `mentry`. -/
def mentry (A : mat) (i j : ℕ) : ℤ := (A.getD i []).getD j 0

/-- BladePointGroup.v `mmul`: matrix product. -/
def mmul (A B : mat) : mat :=
  A.map fun row =>
    (List.range' 0 B.length).map fun j =>
      zsum ((List.range' 0 B.length).map fun k => row.getD k 0 * mentry B k j)

/-- BladePointGroup.v `mid`: the identity matrix. -/
def mid (n : ℕ) : mat :=
  (List.range' 0 n).map fun i => (List.range' 0 n).map fun j => if i == j then (1 : ℤ) else 0

/-- BladePointGroup.v `mneg`. -/
def mneg (A : mat) : mat := A.map (List.map fun z => -z)

/-- BladePointGroup.v `mtranspose`. -/
def mtranspose (A : mat) : mat :=
  (List.range' 0 A.length).map fun j => A.map fun row => row.getD j 0

/-- BladePointGroup.v `mtrace`. -/
def mtrace (A : mat) : ℤ := zsum ((List.range' 0 A.length).map fun i => mentry A i i)

/-- BladePointGroup.v `msq`. -/
def msq (A : mat) : mat := mmul A A

/-- BladePointGroup.v `m1`: a 1 by 1 matrix. -/
def m1 (z : ℤ) : mat := [[z]]

/-- BladePointGroup.v `zrow_eqb`: Boolean equality of rows. -/
def zrow_eqb (u v : List ℤ) : Bool := decide (u = v)

/-- BladePointGroup.v `zrow_eqb_eq`. -/
theorem zrow_eqb_eq (u v : List ℤ) : zrow_eqb u v = true ↔ u = v := by
  simp [zrow_eqb]

/-- BladePointGroup.v `mat_eqb`: Boolean equality of matrices. -/
def mat_eqb (A B : mat) : Bool := decide (A = B)

/-- BladePointGroup.v `mat_eqb_eq`. -/
theorem mat_eqb_eq (A B : mat) : mat_eqb A B = true ↔ A = B := by
  simp [mat_eqb]

/-- BladePointGroup.v `mat_eqb_refl`. -/
theorem mat_eqb_refl (A : mat) : mat_eqb A A = true := (mat_eqb_eq A A).mpr rfl

/-- BladePointGroup.v `existsb_mat_In`. -/
theorem existsb_mat_In (A : mat) (l : List mat) (h : l.any (mat_eqb A) = true) : A ∈ l := by
  obtain ⟨B, hB, hE⟩ := List.any_eq_true.mp h
  rw [(mat_eqb_eq A B).mp hE]
  exact hB

/-- BladePointGroup.v `mat_closed_sound`. -/
theorem mat_closed_sound (l : List mat)
    (h : (l.all fun A => l.all fun B => l.any (mat_eqb (mmul A B))) = true) (A B : mat)
    (hA : A ∈ l) (hB : B ∈ l) : mmul A B ∈ l :=
  existsb_mat_In _ _ (List.all_eq_true.mp (List.all_eq_true.mp h A hA) B hB)

/-- BladePointGroup.v `mat_nodup_b`. -/
def mat_nodup_b : List mat → Bool
  | [] => true
  | A :: l => !(l.any (mat_eqb A)) && mat_nodup_b l

/-- BladePointGroup.v `mat_nodup_b_sound`. -/
theorem mat_nodup_b_sound : ∀ l : List mat, mat_nodup_b l = true → l.Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons A l ih =>
    intro h
    simp only [mat_nodup_b, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hin => ?_, ih h.2⟩
    have hex : l.any (mat_eqb A) = true := List.any_eq_true.mpr ⟨A, hin, mat_eqb_refl A⟩
    rw [h.1] at hex
    exact Bool.false_ne_true hex

/-- BladePointGroup.v `forallb_seq`. -/
theorem forallb_seq (f : ℕ → Bool) (n : ℕ) (h : (List.range' 0 n).all f = true) (i : ℕ)
    (hi : i < n) : f i = true :=
  List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩)

/-- BladePointGroup.v `forallb_seq2`. -/
theorem forallb_seq2 (f : ℕ → ℕ → Bool) (n : ℕ)
    (h : ((List.range' 0 n).all fun i => (List.range' 0 n).all (f i)) = true) (i j : ℕ)
    (hi : i < n) (hj : j < n) : f i j = true :=
  forallb_seq (f i) n (forallb_seq _ n h i hi) j hj

/-- BladePointGroup.v `PgLabel`: the frozen table rows of `MLPointSpec`. -/
inductive PgLabel : Type
  | C4_A | C4_B | C4_E
  | D4_A1 | D4_A2 | D4_B1 | D4_B2 | D4_E
deriving DecidableEq, Repr

open PgLabel

/-- BladePointGroup.v `lab_code`. -/
def lab_code : PgLabel → ℕ
  | C4_A => 0 | C4_B => 1 | C4_E => 2
  | D4_A1 => 3 | D4_A2 => 4 | D4_B1 => 5 | D4_B2 => 6 | D4_E => 7

/-- BladePointGroup.v `lab_eqb`. -/
def lab_eqb (a b : PgLabel) : Bool := lab_code a == lab_code b

/-- BladePointGroup.v `lab_eqb_refl`. -/
theorem lab_eqb_refl (L : PgLabel) : lab_eqb L L = true := by
  simp [lab_eqb]

/-- BladePointGroup.v `lab_eqb_eq`. -/
theorem lab_eqb_eq (a b : PgLabel) : lab_eqb a b = true ↔ a = b := by
  constructor
  · intro h
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  · rintro rfl
    exact lab_eqb_refl a

/-- BladePointGroup.v `Irrep`: a label, a dimension, and the generator images in generator
order. -/
structure Irrep : Type where
  /-- the label -/
  ir_label : PgLabel
  /-- the dimension -/
  ir_dim : ℕ
  /-- the generator images, in generator order -/
  ir_gens : List mat
deriving DecidableEq

set_option linter.dupNamespace false in
/-- BladePointGroup.v `PointGroup`: an order, a word list, a Cayley table on word indices, and
the irreps. The record keeps its Rocq name, which is also the name of this module. -/
structure PointGroup : Type where
  /-- the order -/
  pg_order : ℕ
  /-- the word list -/
  pg_words : List (List ℕ)
  /-- the Cayley table on word indices -/
  pg_table : List (List ℕ)
  /-- the irreps -/
  pg_irreps : List Irrep

/-- BladePointGroup.v `R90`: rotation by a quarter turn. -/
def R90 : mat := [[0, -1], [1, 0]]

/-- BladePointGroup.v `Sref`: the reflection. -/
def Sref : mat := [[1, 0], [0, -1]]

/-- BladePointGroup.v `Jc4`: the baked complex structure of C4's E. -/
def Jc4 : mat := R90

/-- BladePointGroup.v `c4_A`. -/
def c4_A : Irrep := ⟨C4_A, 1, [m1 1]⟩
/-- BladePointGroup.v `c4_B`. -/
def c4_B : Irrep := ⟨C4_B, 1, [m1 (-1)]⟩
/-- BladePointGroup.v `c4_E`. -/
def c4_E : Irrep := ⟨C4_E, 2, [R90]⟩
/-- BladePointGroup.v `d4_A1`. -/
def d4_A1 : Irrep := ⟨D4_A1, 1, [m1 1, m1 1]⟩
/-- BladePointGroup.v `d4_A2`. -/
def d4_A2 : Irrep := ⟨D4_A2, 1, [m1 1, m1 (-1)]⟩
/-- BladePointGroup.v `d4_B1`. -/
def d4_B1 : Irrep := ⟨D4_B1, 1, [m1 (-1), m1 1]⟩
/-- BladePointGroup.v `d4_B2`. -/
def d4_B2 : Irrep := ⟨D4_B2, 1, [m1 (-1), m1 (-1)]⟩
/-- BladePointGroup.v `d4_E`. -/
def d4_E : Irrep := ⟨D4_E, 2, [R90, Sref]⟩

/-- BladePointGroup.v `c4_words`: `[e, r, r^2, r^3]` as generator-index words. -/
def c4_words : List (List ℕ) := [[], [0], [0, 0], [0, 0, 0]]

/-- BladePointGroup.v `d4_words`: `[e, r, r^2, r^3, s, rs, r^2 s, r^3 s]`. -/
def d4_words : List (List ℕ) :=
  [[], [0], [0, 0], [0, 0, 0], [1], [0, 1], [0, 0, 1], [0, 0, 0, 1]]

/-- BladePointGroup.v `c4_table`. -/
def c4_table : List (List ℕ) :=
  [[0, 1, 2, 3],
   [1, 2, 3, 0],
   [2, 3, 0, 1],
   [3, 0, 1, 2]]

/-- BladePointGroup.v `d4_table`. -/
def d4_table : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7],
   [1, 2, 3, 0, 5, 6, 7, 4],
   [2, 3, 0, 1, 6, 7, 4, 5],
   [3, 0, 1, 2, 7, 4, 5, 6],
   [4, 7, 6, 5, 0, 3, 2, 1],
   [5, 4, 7, 6, 1, 0, 3, 2],
   [6, 5, 4, 7, 2, 1, 0, 3],
   [7, 6, 5, 4, 3, 2, 1, 0]]

/-- BladePointGroup.v `c4`. -/
def c4 : PointGroup := ⟨4, c4_words, c4_table, [c4_A, c4_B, c4_E]⟩

/-- BladePointGroup.v `d4`. -/
def d4 : PointGroup := ⟨8, d4_words, d4_table, [d4_A1, d4_A2, d4_B1, d4_B2, d4_E]⟩

/-- BladePointGroup.v `tmul`: the Cayley table read at `(i, j)`. -/
def tmul (G : PointGroup) (i j : ℕ) : ℕ := (G.pg_table.getD i []).getD j 0

/-- BladePointGroup.v `word_mat`: the matrix of a word, the generator images folded left to
right. -/
def word_mat (R : Irrep) (w : List ℕ) : mat :=
  w.foldl (fun A i => mmul A (R.ir_gens.getD i (mid R.ir_dim))) (mid R.ir_dim)

/-- BladePointGroup.v `elts`. -/
def elts (G : PointGroup) (R : Irrep) : List mat := G.pg_words.map (word_mat R)

/-- The irreps of C4, by cases (a helper for the per-irrep theorems). -/
theorem c4_irreps_cases (R : Irrep) (h : R ∈ c4.pg_irreps) : R = c4_A ∨ R = c4_B ∨ R = c4_E := by
  simpa [c4] using h

/-- The irreps of D4, by cases (a helper for the per-irrep theorems). -/
theorem d4_irreps_cases (R : Irrep) (h : R ∈ d4.pg_irreps) :
    R = d4_A1 ∨ R = d4_A2 ∨ R = d4_B1 ∨ R = d4_B2 ∨ R = d4_E := by
  simpa [d4] using h

/-- BladePointGroup.v `table_range_b`. -/
def table_range_b (G : PointGroup) : Bool :=
  (List.range' 0 G.pg_order).all fun i =>
    (List.range' 0 G.pg_order).all fun j => decide (tmul G i j < G.pg_order)

/-- BladePointGroup.v `table_assoc_b`. -/
def table_assoc_b (G : PointGroup) : Bool :=
  (List.range' 0 G.pg_order).all fun i =>
    (List.range' 0 G.pg_order).all fun j =>
      (List.range' 0 G.pg_order).all fun k =>
        tmul G (tmul G i j) k == tmul G i (tmul G j k)

/-- BladePointGroup.v `table_unit_b`. -/
def table_unit_b (G : PointGroup) : Bool :=
  (List.range' 0 G.pg_order).all fun i => tmul G 0 i == i && tmul G i 0 == i

/-- BladePointGroup.v `table_inv_b`. -/
def table_inv_b (G : PointGroup) : Bool :=
  (List.range' 0 G.pg_order).all fun i =>
    (List.range' 0 G.pg_order).any fun j => tmul G i j == 0 && tmul G j i == 0

/-- BladePointGroup.v `c4_table_is_group`. -/
theorem c4_table_is_group :
    (table_range_b c4, table_assoc_b c4, table_unit_b c4, table_inv_b c4) =
      (true, true, true, true) := by
  decide +kernel

/-- BladePointGroup.v `d4_table_is_group`. -/
theorem d4_table_is_group :
    (table_range_b d4, table_assoc_b d4, table_unit_b d4, table_inv_b d4) =
      (true, true, true, true) := by
  decide +kernel

/-- BladePointGroup.v `pg_orders`. -/
theorem pg_orders :
    (c4.pg_words.length, c4.pg_order, d4.pg_words.length, d4.pg_order) = (4, 4, 8, 8) := by
  decide

/-- BladePointGroup.v `c4_word_set_closed`: per irrep, every product of two enumerated
matrices lands back in the enumeration. -/
theorem c4_word_set_closed (R : Irrep) (hR : R ∈ c4.pg_irreps) (A B : mat)
    (hA : A ∈ elts c4 R) (hB : B ∈ elts c4 R) : mmul A B ∈ elts c4 R := by
  rcases c4_irreps_cases R hR with rfl | rfl | rfl <;>
    exact mat_closed_sound _ (by decide +kernel) A B hA hB

/-- BladePointGroup.v `d4_word_set_closed`. -/
theorem d4_word_set_closed (R : Irrep) (hR : R ∈ d4.pg_irreps) (A B : mat)
    (hA : A ∈ elts d4 R) (hB : B ∈ elts d4 R) : mmul A B ∈ elts d4 R := by
  rcases d4_irreps_cases R hR with rfl | rfl | rfl | rfl | rfl <;>
    exact mat_closed_sound _ (by decide +kernel) A B hA hB

/-- BladePointGroup.v `c4_element_count`: the matrices of the faithful irrep `E` are pairwise
distinct, so the word set really has 4 elements. -/
theorem c4_element_count : (elts c4 c4_E).Nodup ∧ (elts c4 c4_E).length = 4 :=
  ⟨mat_nodup_b_sound _ (by decide +kernel), by decide +kernel⟩

/-- BladePointGroup.v `d4_element_count`. -/
theorem d4_element_count : (elts d4 d4_E).Nodup ∧ (elts d4 d4_E).length = 8 :=
  ⟨mat_nodup_b_sound _ (by decide +kernel), by decide +kernel⟩

/-- BladePointGroup.v `rel_ok_c4`: `r^4 = e`. -/
def rel_ok_c4 (R : Irrep) : Bool := mat_eqb (word_mat R [0, 0, 0, 0]) (mid R.ir_dim)

/-- BladePointGroup.v `rel_ok_d4`: `r^4 = e`, `s^2 = e`, `s r s = r^3`. -/
def rel_ok_d4 (R : Irrep) : Bool :=
  mat_eqb (word_mat R [0, 0, 0, 0]) (mid R.ir_dim) &&
    (mat_eqb (word_mat R [1, 1]) (mid R.ir_dim) &&
      mat_eqb (word_mat R [1, 0, 1]) (word_mat R [0, 0, 0]))

/-- BladePointGroup.v `c4_generator_relations`. -/
theorem c4_generator_relations : c4.pg_irreps.all rel_ok_c4 = true := by decide +kernel

/-- BladePointGroup.v `d4_generator_relations`. -/
theorem d4_generator_relations : d4.pg_irreps.all rel_ok_d4 = true := by decide +kernel

/-- BladePointGroup.v `respects_cell`. -/
def respects_cell (G : PointGroup) (R : Irrep) (i j : ℕ) : Bool :=
  mat_eqb (mmul (word_mat R (G.pg_words.getD i [])) (word_mat R (G.pg_words.getD j [])))
    (word_mat R (G.pg_words.getD (tmul G i j) []))

/-- BladePointGroup.v `respects_b`. -/
def respects_b (G : PointGroup) (R : Irrep) : Bool :=
  (List.range' 0 G.pg_order).all fun i => (List.range' 0 G.pg_order).all (respects_cell G R i)

/-- BladePointGroup.v `c4_rep_property`: the assignment on words respects the group law. -/
theorem c4_rep_property (R : Irrep) (hR : R ∈ c4.pg_irreps) (i j : ℕ) (hi : i < c4.pg_order)
    (hj : j < c4.pg_order) :
    mmul (word_mat R (c4.pg_words.getD i [])) (word_mat R (c4.pg_words.getD j [])) =
      word_mat R (c4.pg_words.getD (tmul c4 i j) []) := by
  have hb : respects_b c4 R = true := by
    rcases c4_irreps_cases R hR with rfl | rfl | rfl <;> decide +kernel
  exact (mat_eqb_eq _ _).mp (forallb_seq2 (respects_cell c4 R) c4.pg_order hb i j hi hj)

/-- BladePointGroup.v `d4_rep_property`. -/
theorem d4_rep_property (R : Irrep) (hR : R ∈ d4.pg_irreps) (i j : ℕ) (hi : i < d4.pg_order)
    (hj : j < d4.pg_order) :
    mmul (word_mat R (d4.pg_words.getD i [])) (word_mat R (d4.pg_words.getD j [])) =
      word_mat R (d4.pg_words.getD (tmul d4 i j) []) := by
  have hb : respects_b d4 R = true := by
    rcases d4_irreps_cases R hR with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  exact (mat_eqb_eq _ _).mp (forallb_seq2 (respects_cell d4 R) d4.pg_order hb i j hi hj)

/-- BladePointGroup.v `chi`: the character of a word. -/
def chi (R : Irrep) (w : List ℕ) : ℤ := mtrace (word_mat R w)

/-- BladePointGroup.v `fs_sum`: `∑_g χ(g^2)`. -/
def fs_sum (G : PointGroup) (R : Irrep) : ℤ :=
  zsum (G.pg_words.map fun w => mtrace (msq (word_mat R w)))

/-- BladePointGroup.v `fs_indicator`: the Frobenius-Schur indicator, computed from the
matrices. -/
def fs_indicator (G : PointGroup) (R : Irrep) : ℤ := Int.fdiv (fs_sum G R) (G.pg_order : ℤ)

/-- BladePointGroup.v `fs_declared`: `MLPointSpec`'s frozen FsType column. -/
def fs_declared : PgLabel → ℤ
  | C4_E => 0
  | _ => 1

/-- BladePointGroup.v `c4_fs_sums`. -/
theorem c4_fs_sums : c4.pg_irreps.map (fs_sum c4) = [4, 4, 0] := by decide +kernel

/-- BladePointGroup.v `d4_fs_sums`. -/
theorem d4_fs_sums : d4.pg_irreps.map (fs_sum d4) = [8, 8, 8, 8, 8] := by decide +kernel

/-- BladePointGroup.v `c4_fs_indicators`. -/
theorem c4_fs_indicators : c4.pg_irreps.map (fs_indicator c4) = [1, 1, 0] := by decide +kernel

/-- BladePointGroup.v `d4_fs_indicators`. -/
theorem d4_fs_indicators : d4.pg_irreps.map (fs_indicator d4) = [1, 1, 1, 1, 1] := by
  decide +kernel

/-- BladePointGroup.v `c4_fs_exact`: the division by `|G|` is exact. -/
theorem c4_fs_exact (R : Irrep) (hR : R ∈ c4.pg_irreps) :
    fs_sum c4 R = (c4.pg_order : ℤ) * fs_indicator c4 R := by
  rcases c4_irreps_cases R hR with rfl | rfl | rfl <;> decide +kernel

/-- BladePointGroup.v `d4_fs_exact`. -/
theorem d4_fs_exact (R : Irrep) (hR : R ∈ d4.pg_irreps) :
    fs_sum d4 R = (d4.pg_order : ℤ) * fs_indicator d4 R := by
  rcases d4_irreps_cases R hR with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- BladePointGroup.v `c4_fs_computed_eq_declared`. -/
theorem c4_fs_computed_eq_declared (R : Irrep) (hR : R ∈ c4.pg_irreps) :
    fs_indicator c4 R = fs_declared R.ir_label := by
  rcases c4_irreps_cases R hR with rfl | rfl | rfl <;> decide +kernel

/-- BladePointGroup.v `d4_fs_computed_eq_declared`. -/
theorem d4_fs_computed_eq_declared (R : Irrep) (hR : R ∈ d4.pg_irreps) :
    fs_indicator d4 R = fs_declared R.ir_label := by
  rcases d4_irreps_cases R hR with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- BladePointGroup.v `e_of_fs`: `e = dim_R End_G(U)`, 1 (real), 2 (complex), 4
(quaternionic, reserved). -/
def e_of_fs (z : ℤ) : ℕ := if z = 1 then 1 else if z = 0 then 2 else if z = -1 then 4 else 0

/-- BladePointGroup.v `irrep_e`. -/
def irrep_e (G : PointGroup) (R : Irrep) : ℕ := e_of_fs (fs_indicator G R)

/-- BladePointGroup.v `c4_e_from_fs`. -/
theorem c4_e_from_fs : c4.pg_irreps.map (irrep_e c4) = [1, 1, 2] := by decide +kernel

/-- BladePointGroup.v `d4_e_from_fs`. -/
theorem d4_e_from_fs : d4.pg_irreps.map (irrep_e d4) = [1, 1, 1, 1, 1] := by decide +kernel

/-- BladePointGroup.v `pg_ev`: the registry lookup the counting core uses. -/
def pg_ev (G : PointGroup) (L : PgLabel) : ℕ :=
  match G.pg_irreps.find? fun R => lab_eqb R.ir_label L with
  | some R => irrep_e G R
  | none => 0

/-- BladePointGroup.v `pg_ev_is_fs_derived`: every `e` the lookup returns is `e_of_fs` of a
computed indicator. -/
theorem pg_ev_is_fs_derived (G : PointGroup) (L : PgLabel) (R : Irrep)
    (h : (G.pg_irreps.find? fun R' => lab_eqb R'.ir_label L) = some R) :
    pg_ev G L = e_of_fs (fs_indicator G R) := by
  unfold pg_ev
  rw [h]
  rfl

/-- BladePointGroup.v `pg_ev_values`. -/
theorem pg_ev_values :
    (pg_ev c4 C4_A, pg_ev c4 C4_B, pg_ev c4 C4_E, pg_ev d4 D4_A1, pg_ev d4 D4_E) =
      (1, 1, 2, 1, 1) := by
  decide +kernel

/-- BladePointGroup.v `J_square_is_neg_id`. -/
theorem J_square_is_neg_id : mmul Jc4 Jc4 = mneg (mid 2) := by decide +kernel

/-- BladePointGroup.v `J_commutes_with_generator`. -/
theorem J_commutes_with_generator :
    mmul Jc4 (word_mat c4_E [0]) = mmul (word_mat c4_E [0]) Jc4 := by decide +kernel

/-- BladePointGroup.v `J_commutes_with_C4_E`. -/
theorem J_commutes_with_C4_E (w : List ℕ) (hw : w ∈ c4.pg_words) :
    mmul Jc4 (word_mat c4_E w) = mmul (word_mat c4_E w) Jc4 := by
  have hw' : w = [] ∨ w = [0] ∨ w = [0, 0] ∨ w = [0, 0, 0] := by
    simpa [c4, c4_words] using hw
  rcases hw' with rfl | rfl | rfl | rfl <;> decide +kernel

/-- BladePointGroup.v `frob`: the Frobenius inner product `tr(Aᵀ B)`. -/
def frob (A B : mat) : ℤ := mtrace (mmul (mtranspose A) B)

/-- BladePointGroup.v `gram`. -/
def gram (l : List mat) : mat := l.map fun A => l.map (frob A)

/-- BladePointGroup.v `c4E_end_gram_is_d_id`: the Gram matrix of `[Id, J]` is `2 * I`, so the
two-element End basis is independent over `ℤ` with no rank decision. -/
theorem c4E_end_gram_is_d_id : gram [mid 2, Jc4] = [[2, 0], [0, 2]] := by decide +kernel

/-- BladePointGroup.v `c4E_end_gram_diagonal`. -/
theorem c4E_end_gram_diagonal :
    gram [mid 2, Jc4] = (mid 2).map (List.map fun z => (c4_E.ir_dim : ℤ) * z) := by
  decide +kernel

/-- BladePointGroup.v `c4E_diag_not_equivariant`: a spurious `diag(1, -1)` End column does not
commute with C4's generator. -/
theorem c4E_diag_not_equivariant :
    mmul Sref (word_mat c4_E [0]) ≠ mmul (word_mat c4_E [0]) Sref := by decide +kernel

/-- BladePointGroup.v `d4E_J_not_equivariant`: `J` is not available at an R-type label. -/
theorem d4E_J_not_equivariant :
    mmul Jc4 (word_mat d4_E [1]) ≠ mmul (word_mat d4_E [1]) Jc4 := by decide +kernel

/-- BladePointGroup.v `rburnside_term`: `d^2 / e`. -/
def rburnside_term (G : PointGroup) (R : Irrep) : ℕ := (R.ir_dim * R.ir_dim) / irrep_e G R

/-- BladePointGroup.v `c4_rburnside_exact`. -/
theorem c4_rburnside_exact (R : Irrep) (hR : R ∈ c4.pg_irreps) :
    irrep_e c4 R * rburnside_term c4 R = R.ir_dim * R.ir_dim := by
  rcases c4_irreps_cases R hR with rfl | rfl | rfl <;> decide +kernel

/-- BladePointGroup.v `d4_rburnside_exact`. -/
theorem d4_rburnside_exact (R : Irrep) (hR : R ∈ d4.pg_irreps) :
    irrep_e d4 R * rburnside_term d4 R = R.ir_dim * R.ir_dim := by
  rcases d4_irreps_cases R hR with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- BladePointGroup.v `c4_rburnside`: `∑ d_i^2 / e_i = |G|`. -/
theorem c4_rburnside : lsum (c4.pg_irreps.map (rburnside_term c4)) = c4.pg_order := by
  decide +kernel

/-- BladePointGroup.v `d4_rburnside`. -/
theorem d4_rburnside : lsum (d4.pg_irreps.map (rburnside_term d4)) = d4.pg_order := by
  decide +kernel

/-- BladePointGroup.v `rburnside_pins`. -/
theorem rburnside_pins :
    (lsum (c4.pg_irreps.map (rburnside_term c4)), lsum (d4.pg_irreps.map (rburnside_term d4))) =
      (4, 8) := by
  decide +kernel

/-- BladePointGroup.v `PgSpec`: a spec, labels with multiplicities. -/
abbrev PgSpec : Type := List (PgLabel × ℕ)

/-- BladePointGroup.v `hom_blocks`: the block pairs `pgHomBlocks` emits. -/
def hom_blocks (sin sout : PgSpec) : List (PgLabel × ℕ × ℕ) :=
  sin.flatMap fun p => (sout.filter fun q => lab_eqb p.1 q.1).map fun q => (p.1, p.2, q.2)

/-- BladePointGroup.v `block_dim`. -/
def block_dim (ev : PgLabel → ℕ) : PgLabel × ℕ × ℕ → ℕ
  | (L, m, n) => m * n * ev L

/-- BladePointGroup.v `pg_hom_dim`: the `e`-weighted count over the enumerated block pairs. -/
def pg_hom_dim (ev : PgLabel → ℕ) (sin sout : PgSpec) : ℕ :=
  lsum ((hom_blocks sin sout).map (block_dim ev))

/-- BladePointGroup.v `hom_blocks_spec`: the emitted block list is the set of matching label
pairs. -/
theorem hom_blocks_spec (sin sout : PgSpec) (L : PgLabel) (m n : ℕ) :
    (L, m, n) ∈ hom_blocks sin sout ↔ (L, m) ∈ sin ∧ (L, n) ∈ sout := by
  unfold hom_blocks
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨⟨Lp, mp⟩, hp, hin⟩
    obtain ⟨⟨Lq, nq⟩, hq, e⟩ := List.mem_map.mp hin
    obtain ⟨hq1, hlab⟩ := List.mem_filter.mp hq
    have hl : Lp = Lq := (lab_eqb_eq _ _).mp hlab
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    subst hl
    exact ⟨hp, hq1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(L, m), h1,
      List.mem_map.mpr ⟨(L, n), List.mem_filter.mpr ⟨h2, lab_eqb_refl L⟩, rfl⟩⟩

/-- BladePointGroup.v `lsum_filter_guard`. -/
theorem lsum_filter_guard {A : Type} (h : A → Bool) (f : A → ℕ) (l : List A) :
    lsum ((l.filter h).map f) = lsum (l.map fun x => if h x then f x else 0) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [lsum] at ih ⊢
    rw [List.filter_cons]
    split <;> simp [*]

/-- BladePointGroup.v `pg_hom_dim_spec_sum`: the count as the pairwise sum it is meant to be,
over (in-entry, out-entry) pairs of `m * n * e` at matching labels. -/
theorem pg_hom_dim_spec_sum (ev : PgLabel → ℕ) (sin sout : PgSpec) :
    pg_hom_dim ev sin sout =
      lsum (sin.map fun p =>
        lsum (sout.map fun q => if lab_eqb p.1 q.1 then p.2 * q.2 * ev p.1 else 0)) := by
  unfold pg_hom_dim hom_blocks
  rw [lsum_flat_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  rw [List.map_map, lsum_filter_guard]
  rfl

/-- BladePointGroup.v `pg_hom_dim_add_l`. -/
theorem pg_hom_dim_add_l (ev : PgLabel → ℕ) (s1 s2 sout : PgSpec) :
    pg_hom_dim ev (s1 ++ s2) sout = pg_hom_dim ev s1 sout + pg_hom_dim ev s2 sout := by
  simp only [pg_hom_dim, hom_blocks, lsum, List.flatMap_append, List.map_append,
    List.sum_append]

/-- BladePointGroup.v `pg_hom_dim_add_r`. -/
theorem pg_hom_dim_add_r (ev : PgLabel → ℕ) (sin s1 s2 : PgSpec) :
    pg_hom_dim ev sin (s1 ++ s2) = pg_hom_dim ev sin s1 + pg_hom_dim ev sin s2 := by
  unfold pg_hom_dim hom_blocks lsum
  induction sin with
  | nil => rfl
  | cons p sin ih =>
    simp only [List.flatMap_cons, List.filter_append, List.map_append, List.sum_append] at ih ⊢
    omega

/-- BladePointGroup.v `pg_hom_dim_single`. -/
theorem pg_hom_dim_single (ev : PgLabel → ℕ) (L : PgLabel) (m n : ℕ) :
    pg_hom_dim ev [(L, m)] [(L, n)] = m * n * ev L := by
  simp [pg_hom_dim, hom_blocks, lab_eqb_refl, block_dim, lsum]

/-- BladePointGroup.v `spec_c4_AE`. -/
def spec_c4_AE : PgSpec := [(C4_A, 1), (C4_E, 2)]

/-- BladePointGroup.v `spec_d4_AE`. -/
def spec_d4_AE : PgSpec := [(D4_A1, 1), (D4_E, 2)]

/-- BladePointGroup.v `c4_hom_blocks_AE`. -/
theorem c4_hom_blocks_AE : hom_blocks spec_c4_AE spec_c4_AE = [(C4_A, 1, 1), (C4_E, 2, 2)] := by
  decide +kernel

/-- BladePointGroup.v `pg_hom_dim_c4_contrast`: the spec shape `[A x 1, E x 2]` sizes 9 at
C4. -/
theorem pg_hom_dim_c4_contrast : pg_hom_dim (pg_ev c4) spec_c4_AE spec_c4_AE = 9 := by
  decide +kernel

/-- BladePointGroup.v `pg_hom_dim_d4_contrast`: and 5 at D4. -/
theorem pg_hom_dim_d4_contrast : pg_hom_dim (pg_ev d4) spec_d4_AE spec_d4_AE = 5 := by
  decide +kernel

/-- BladePointGroup.v `pg_hom_dim_c4_naive_control`: with `e = 1` everywhere the C4 count is
5. -/
theorem pg_hom_dim_c4_naive_control :
    pg_hom_dim (fun _ => 1) spec_c4_AE spec_c4_AE = 5 := by
  decide +kernel

/-- BladePointGroup.v `contrast_is_fs_only`: the Frobenius-Schur indicator is the whole
difference between 9 and 5. -/
theorem contrast_is_fs_only :
    pg_hom_dim (pg_ev c4) spec_c4_AE spec_c4_AE = 9 ∧
      pg_hom_dim (pg_ev d4) spec_d4_AE spec_d4_AE = 5 ∧
      pg_hom_dim (fun _ => 1) spec_c4_AE spec_c4_AE =
        pg_hom_dim (pg_ev d4) spec_d4_AE spec_d4_AE :=
  ⟨pg_hom_dim_c4_contrast, pg_hom_dim_d4_contrast, by decide +kernel⟩

/-- BladePointGroup.v `trivial_label_counts`. -/
theorem trivial_label_counts :
    (pg_hom_dim (pg_ev c4) [(C4_A, 3)] [(C4_A, 2)],
        pg_hom_dim (pg_ev d4) [(D4_A1, 3)] [(D4_A1, 2)]) = (6, 6) := by
  decide +kernel

/-- BladePointGroup.v `cross_label_blocks_empty`. -/
theorem cross_label_blocks_empty : hom_blocks [(C4_A, 3)] [(C4_E, 2)] = [] := by decide +kernel

end Blade.PointGroup
