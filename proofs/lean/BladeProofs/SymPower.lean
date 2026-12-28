module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Tactic.Ring
public import BladeProofs.DMWF
public import BladeProofs.Binomial

@[expose] public section

/-!
# BladeSymPower.v: symmetric-power counting for the transforms-as-types elaborator

T1: the S2 partition of a self-tensor-product weight space. T2: copy splitting for `Sym^k`
(the multiset twin of Vandermonde). T3: Vandermonde's identity over a copy list.

Mathlib: `C` is `Nat.choose`, so `C_pascal` and `C_zero_pos` are Mathlib theorems, and
`vandermonde` is Mathlib's `Nat.add_choose_eq` read through the bridge `conv_eq_antidiagonal`
(the Rocq convolution is the sum over the antidiagonal). `MC` is Mathlib's
`Nat.multichoose` (`MC_eq_multichoose`); Mathlib has no Vandermonde identity for it, so
`multiset_vandermonde` is proved here as in the Rocq file. The `lsum` helpers are `List.sum`
lemmas.
-/

namespace Blade.SymPower

open Blade.DMWF Blade.Binomial

/-- BladeSymPower.v `lsum_flat_map`. -/
theorem lsum_flat_map {A B : Type} (h : B → ℕ) (F : A → List B) (l : List A) :
    lsum ((l.flatMap F).map h) = lsum (l.map fun x => lsum ((F x).map h)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [lsum] at ih ⊢
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

/-- BladeSymPower.v `lsum_seq_shift`. -/
theorem lsum_seq_shift (h : ℕ → ℕ) (len start : ℕ) :
    lsum ((List.range' (start + 1) len).map h) =
      lsum ((List.range' start len).map fun a => h (a + 1)) := by
  rw [List.range'_succ_left, List.map_map]
  rfl

/-- BladeSymPower.v `S2Sign`: the transpose factor a component gives a path. -/
inductive S2Sign : Type
  | SPlus
  | SMinus
deriving DecidableEq, Repr

open S2Sign

/-- BladeSymPower.v `sflip`. -/
def sflip : S2Sign → S2Sign
  | SPlus => SMinus
  | SMinus => SPlus

/-- BladeSymPower.v `sflip_involutive`. -/
theorem sflip_involutive (t : S2Sign) : sflip (sflip t) = t := by
  cases t <;> rfl

/-- BladeSymPower.v `tri_le`: `#{(a, b) : a ≤ b < m}`. -/
def tri_le : ℕ → ℕ
  | 0 => 0
  | m + 1 => (m + 1) + tri_le m

/-- BladeSymPower.v `tri_lt`: `#{(a, b) : a < b < m}`. -/
def tri_lt : ℕ → ℕ
  | 0 => 0
  | m + 1 => m + tri_lt m

/-- BladeSymPower.v `tri_sign`. -/
def tri_sign : S2Sign → ℕ → ℕ
  | SPlus, m => tri_le m
  | SMinus, m => tri_lt m

/-- BladeSymPower.v `tri_le_closed`. -/
theorem tri_le_closed (m : ℕ) : 2 * tri_le m = m * (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [tri_le, Nat.mul_add, ih]
    ring

/-- BladeSymPower.v `tri_lt_closed`. -/
theorem tri_lt_closed (m : ℕ) : 2 * tri_lt (m + 1) = (m + 1) * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [tri_lt, Nat.mul_add, ih]
    ring

/-- BladeSymPower.v `tri_lt_closed_sub`. -/
theorem tri_lt_closed_sub (m : ℕ) : 2 * tri_lt m = m * (m - 1) := by
  cases m with
  | zero => rfl
  | succ m => rw [Nat.add_sub_cancel, tri_lt_closed]

/-- BladeSymPower.v `tri_partition`. -/
theorem tri_partition (m : ℕ) : tri_le m + tri_lt m = m * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [tri_le, tri_lt]
    have h : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
    omega

/-- BladeSymPower.v `tri_sign_partition`. -/
theorem tri_sign_partition (t : S2Sign) (m : ℕ) :
    tri_sign t m + tri_sign (sflip t) m = m * m := by
  cases t
  · exact tri_partition m
  · rw [Nat.add_comm]
    exact tri_partition m

/-- BladeSymPower.v `s2_halves_partition` (T1, local form):
`m(m+1) + m(m-1) = 2m^2`, with the two halves exhibited as integers. -/
theorem s2_halves_partition (m : ℕ) : m * (m + 1) + m * (m - 1) = 2 * (m * m) := by
  rw [← tri_le_closed m, ← tri_lt_closed_sub m, ← tri_partition m]
  omega

/-- BladeSymPower.v `s2_halves_well_defined`. -/
theorem s2_halves_well_defined (m : ℕ) :
    (∃ h, m * (m + 1) = 2 * h) ∧ (∃ h, m * (m - 1) = 2 * h) :=
  ⟨⟨tri_le m, (tri_le_closed m).symm⟩, ⟨tri_lt m, (tri_lt_closed_sub m).symm⟩⟩

/-- BladeSymPower.v `s2_cells_aux`: the free cells of one diagonal path's block, as
`MLSpec.s2TpSkeleton` enumerates them, with `rem = m - u1` as the recursion variable. -/
def s2_cells_aux (t : S2Sign) : ℕ → ℕ → List (ℕ × ℕ)
  | _, 0 => []
  | u1, rem + 1 =>
    (match t with
      | SPlus => List.range' u1 (rem + 1)
      | SMinus => List.range' (u1 + 1) rem).map (fun u2 => (u1, u2)) ++
      s2_cells_aux t (u1 + 1) rem

/-- BladeSymPower.v `s2_cells`. -/
def s2_cells (t : S2Sign) (m : ℕ) : List (ℕ × ℕ) := s2_cells_aux t 0 m

/-- BladeSymPower.v `s2_cells_aux_spec`. -/
theorem s2_cells_aux_spec (t : S2Sign) : ∀ (rem u1 a b : ℕ),
    (a, b) ∈ s2_cells_aux t u1 rem ↔
      u1 ≤ a ∧ a < u1 + rem ∧ b < u1 + rem ∧
        (match t with
          | SPlus => a ≤ b
          | SMinus => a < b) := by
  intro rem
  induction rem with
  | zero =>
    intro u1 a b
    simp only [s2_cells_aux, List.not_mem_nil, false_iff]
    omega
  | succ rem ih =>
    intro u1 a b
    cases t
    · simp only [s2_cells_aux, List.mem_append, List.mem_map, List.mem_range'_1, Prod.mk.injEq,
        ih]
      constructor
      · rintro (⟨u2, hu2, rfl, rfl⟩ | h) <;> omega
      · intro h
        by_cases ha : a = u1
        · exact Or.inl ⟨b, by omega, ha.symm, rfl⟩
        · exact Or.inr (by omega)
    · simp only [s2_cells_aux, List.mem_append, List.mem_map, List.mem_range'_1, Prod.mk.injEq,
        ih]
      constructor
      · rintro (⟨u2, hu2, rfl, rfl⟩ | h) <;> omega
      · intro h
        by_cases ha : a = u1
        · exact Or.inl ⟨b, by omega, ha.symm, rfl⟩
        · exact Or.inr (by omega)

/-- BladeSymPower.v `s2_cells_spec`: the compaction's free cells are the triangle of the
sign, soundness and completeness together. -/
theorem s2_cells_spec (t : S2Sign) (m a b : ℕ) :
    (a, b) ∈ s2_cells t m ↔
      a < m ∧ b < m ∧
        (match t with
          | SPlus => a ≤ b
          | SMinus => a < b) := by
  rw [s2_cells, s2_cells_aux_spec]
  simp

/-- BladeSymPower.v `s2_cells_aux_length`. -/
theorem s2_cells_aux_length (t : S2Sign) : ∀ (rem u1 : ℕ),
    (s2_cells_aux t u1 rem).length = tri_sign t rem := by
  intro rem
  induction rem with
  | zero => intro u1; cases t <;> rfl
  | succ rem ih =>
    intro u1
    cases t <;>
      simp only [s2_cells_aux, List.length_append, List.length_map, List.length_range', ih,
        tri_sign, tri_le, tri_lt]

/-- BladeSymPower.v `s2_cells_length`. -/
theorem s2_cells_length (t : S2Sign) (m : ℕ) : (s2_cells t m).length = tri_sign t m :=
  s2_cells_aux_length t m 0

/-- BladeSymPower.v `s2_cells_partition` (T1, cell form): the two components' free cells
exactly account for the dense `m × m` block. -/
theorem s2_cells_partition (t : S2Sign) (m : ℕ) :
    (s2_cells t m).length + (s2_cells (sflip t) m).length = m * m := by
  rw [s2_cells_length, s2_cells_length, tri_sign_partition]

/-- BladeSymPower.v `S2Path`: a kept path of the compaction, carrying only the numbers the
rule reads. -/
inductive S2Path : Type
  | MirrorPair (q : ℕ)
  | DiagPath (c m : ℕ) (t : S2Sign)
deriving DecidableEq, Repr

open S2Path

/-- BladeSymPower.v `sym_dim`. -/
def sym_dim : S2Path → ℕ
  | MirrorPair q => q
  | DiagPath c m t => c * tri_sign t m

/-- BladeSymPower.v `alt_dim`. -/
def alt_dim : S2Path → ℕ
  | MirrorPair q => q
  | DiagPath c m t => c * tri_sign (sflip t) m

/-- BladeSymPower.v `dense_dim`. -/
def dense_dim : S2Path → ℕ
  | MirrorPair q => 2 * q
  | DiagPath c m _ => c * (m * m)

/-- BladeSymPower.v `sym_total`. -/
def sym_total (ps : List S2Path) : ℕ := lsum (ps.map sym_dim)

/-- BladeSymPower.v `alt_total`. -/
def alt_total (ps : List S2Path) : ℕ := lsum (ps.map alt_dim)

/-- BladeSymPower.v `dense_total`. -/
def dense_total (ps : List S2Path) : ℕ := lsum (ps.map dense_dim)

/-- BladeSymPower.v `s2_path_partition`. -/
theorem s2_path_partition (p : S2Path) : sym_dim p + alt_dim p = dense_dim p := by
  cases p with
  | MirrorPair q => simp only [sym_dim, alt_dim, dense_dim]; omega
  | DiagPath c m t => rw [sym_dim, alt_dim, dense_dim, ← Nat.mul_add, tri_sign_partition]

/-- BladeSymPower.v `s2_split_is_partition` (T1, global form), over any list of kept paths. -/
theorem s2_split_is_partition (ps : List S2Path) :
    sym_total ps + alt_total ps = dense_total ps := by
  unfold sym_total alt_total dense_total lsum
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have h := s2_path_partition p
    simp only [List.map_cons, List.sum_cons]
    omega

/-- BladeSymPower.v `s2_worked_count_1`. -/
theorem s2_worked_count_1 :
    let ps := [DiagPath 2 1 SPlus, MirrorPair 2, DiagPath 2 1 SPlus, DiagPath 1 1 SMinus,
      DiagPath 1 1 SPlus]
    (sym_total ps, alt_total ps, dense_total ps) = (7, 3, 10) := by
  decide

/-- BladeSymPower.v `s2_worked_count_2`. -/
theorem s2_worked_count_2 :
    let ps := [DiagPath 4 2 SPlus, DiagPath 4 2 SMinus, DiagPath 4 2 SPlus]
    (sym_total ps, alt_total ps, dense_total ps) = (28, 20, 48) := by
  decide

/-- BladeSymPower.v `conv`: the sum over `a + b = k` of `f a * g b`, indexed by the first
component. -/
def conv (f g : ℕ → ℕ) (k : ℕ) : ℕ :=
  lsum ((List.range' 0 (k + 1)).map fun a => f a * g (k - a))

/-- Not in the Rocq file: `conv` is the sum over Mathlib's antidiagonal `Finset.HasAntidiagonal.antidiagonal`. -/
theorem conv_eq_antidiagonal (f g : ℕ → ℕ) (k : ℕ) :
    conv f g k = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, f ij.1 * g ij.2 := by
  have hl : ∀ (n : ℕ) (h : ℕ → ℕ),
      ((List.range' 0 n).map h).sum = ∑ i ∈ Finset.range n, h i := by
    intro n h
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range'_1_concat, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      simp
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact hl (k + 1) _

/-- BladeSymPower.v `conv_deg0`. -/
theorem conv_deg0 (f g : ℕ → ℕ) : conv f g 0 = f 0 * g 0 := by
  simp [conv, lsum]

/-- BladeSymPower.v `conv_cons`: peeling the `a = 0` term. -/
theorem conv_cons (f g : ℕ → ℕ) (k : ℕ) :
    conv f g (k + 1) = f 0 * g (k + 1) + conv (fun a => f (a + 1)) g k := by
  simp only [conv, lsum]
  rw [List.range'_succ, List.map_cons, List.sum_cons, List.range'_succ_left, List.map_map]
  simp [Function.comp_def]

/-- BladeSymPower.v `conv_ext_l`. -/
theorem conv_ext_l (f1 f2 g : ℕ → ℕ) (k : ℕ) (h : ∀ a, f1 a = f2 a) :
    conv f1 g k = conv f2 g k := by
  rw [funext h]

/-- BladeSymPower.v `conv_ext_r`. -/
theorem conv_ext_r (f g1 g2 : ℕ → ℕ) (k : ℕ) (h : ∀ a, g1 a = g2 a) :
    conv f g1 k = conv f g2 k := by
  rw [funext h]

/-- BladeSymPower.v `conv_add_l`. -/
theorem conv_add_l (f1 f2 g : ℕ → ℕ) (k : ℕ) :
    conv (fun a => f1 a + f2 a) g k = conv f1 g k + conv f2 g k := by
  simp only [conv, lsum, Nat.add_mul, List.sum_map_add]

/-- BladeSymPower.v `conv_zero_l`. -/
theorem conv_zero_l (g : ℕ → ℕ) (k : ℕ) : conv (fun _ => 0) g k = 0 := by
  simp [conv, lsum]

/-- BladeSymPower.v `conv_delta`: a delta sequence is the convolution unit. -/
theorem conv_delta (f g : ℕ → ℕ) (k : ℕ) (h0 : f 0 = 1) (hS : ∀ a, f (a + 1) = 0) :
    conv f g k = g k := by
  cases k with
  | zero => rw [conv_deg0, h0, Nat.one_mul]
  | succ k =>
    rw [conv_cons, h0, conv_ext_l (fun a => f (a + 1)) (fun _ => 0) g k hS, conv_zero_l]
    omega

/-- BladeSymPower.v `vandermonde` (T3, the two-copy core): Vandermonde's identity. It is
Mathlib's `Nat.add_choose_eq`, read through `conv_eq_antidiagonal`. -/
theorem vandermonde (p q k : ℕ) : conv (C p) (C q) k = C (p + q) k := by
  rw [conv_eq_antidiagonal]
  exact (Nat.add_choose_eq p q k).symm

/-- BladeSymPower.v `MC`: the multiset coefficient, the dimension of `Sym^k` of an
`n`-dimensional space. -/
def MC (n k : ℕ) : ℕ := C (n + k - 1) k

/-- Not in the Rocq file: `MC` is Mathlib's `Nat.multichoose`. -/
theorem MC_eq_multichoose (n k : ℕ) : MC n k = Nat.multichoose n k :=
  (Nat.multichoose_eq n k).symm

/-- BladeSymPower.v `MC_deg0`. -/
theorem MC_deg0 (n : ℕ) : MC n 0 = 1 := Nat.choose_zero_right _

/-- BladeSymPower.v `MC_0`. -/
theorem MC_0 (k : ℕ) : MC 0 k = C 0 k := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [MC, C]
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_zero_succ]

/-- BladeSymPower.v `MC_pascal`. -/
theorem MC_pascal (n k : ℕ) : MC (n + 1) (k + 1) = MC (n + 1) k + MC n (k + 1) := by
  simp only [MC, C]
  have e1 : n + 1 + (k + 1) - 1 = (n + k) + 1 := by omega
  have e2 : n + 1 + k - 1 = n + k := by omega
  have e3 : n + (k + 1) - 1 = n + k := by omega
  rw [e1, e2, e3, Nat.choose_succ_succ']

/-- BladeSymPower.v `multiset_vandermonde` (T2, the two-copy core). -/
theorem multiset_vandermonde : ∀ (n m k : ℕ), conv (MC n) (MC m) k = MC (n + m) k := by
  intro n
  induction n with
  | zero =>
    intro m k
    rw [Nat.zero_add]
    exact conv_delta _ _ k (MC_deg0 0) fun a => by rw [MC_0]; exact Nat.choose_zero_succ a
  | succ n ihn =>
    intro m k
    induction k with
    | zero => rw [conv_deg0, MC_deg0, MC_deg0, MC_deg0]
    | succ k ihk =>
      have hfold := conv_cons (MC n) (MC m) k
      rw [ihn m (k + 1), MC_deg0] at hfold
      rw [conv_cons, conv_ext_l (fun a => MC (n + 1) (a + 1))
        (fun a => MC (n + 1) a + MC n (a + 1)) (MC m) k (fun a => MC_pascal n a), conv_add_l,
        ihk, MC_deg0]
      have e : n + 1 + m = (n + m) + 1 := by omega
      rw [e, MC_pascal (n + m) k]
      omega

/-- BladeSymPower.v `sector_sum`: split degree `k` across the copies, weight each sector by
the per-copy dimension, and add. -/
def sector_sum (f : ℕ → ℕ → ℕ) : List ℕ → ℕ → ℕ
  | [] => fun k =>
    match k with
    | 0 => 1
    | _ + 1 => 0
  | n :: ns => fun k => conv (f n) (sector_sum f ns) k

/-- BladeSymPower.v `sector_sum_ext`. -/
theorem sector_sum_ext (f1 f2 : ℕ → ℕ → ℕ) (ns : List ℕ) (k : ℕ)
    (h : ∀ n j, f1 n j = f2 n j) : sector_sum f1 ns k = sector_sum f2 ns k := by
  have : f1 = f2 := funext fun n => funext fun j => h n j
  rw [this]

/-- BladeSymPower.v `sym_sector_count` (T2, closed form). -/
theorem sym_sector_count : ∀ (ns : List ℕ) (k : ℕ), sector_sum MC ns k = MC (lsum ns) k := by
  intro ns
  induction ns with
  | nil =>
    intro k
    cases k with
    | zero => rfl
    | succ k =>
      simp only [sector_sum, lsum, List.sum_nil]
      rw [MC_0]
      exact (Nat.choose_zero_succ k).symm
  | cons n ns ih =>
    intro k
    simp only [sector_sum, lsum, List.sum_cons]
    rw [conv_ext_r (MC n) (sector_sum MC ns) (MC (lsum ns)) k ih]
    exact multiset_vandermonde n _ k

/-- BladeSymPower.v `alt_sector_count` (T3, closed form). -/
theorem alt_sector_count : ∀ (ns : List ℕ) (k : ℕ), sector_sum C ns k = C (lsum ns) k := by
  intro ns
  induction ns with
  | nil =>
    intro k
    cases k with
    | zero => rfl
    | succ k => exact (Nat.choose_zero_succ k).symm
  | cons n ns ih =>
    intro k
    simp only [sector_sum, lsum, List.sum_cons]
    rw [conv_ext_r (C n) (sector_sum C ns) (C (lsum ns)) k ih]
    exact vandermonde n _ k

/-- BladeSymPower.v `sector_list`: the degree vectors `(k_1, ..., k_c)` with sum `k`,
ascending in `k_1`. -/
def sector_list : List ℕ → ℕ → List (List ℕ)
  | [] => fun k =>
    match k with
    | 0 => [[]]
    | _ + 1 => []
  | _ :: ns => fun k =>
    (List.range' 0 (k + 1)).flatMap fun a => (sector_list ns (k - a)).map (List.cons a)

/-- BladeSymPower.v `sector_weight`: the product of the per-copy dimensions along one
sector. -/
def sector_weight (f : ℕ → ℕ → ℕ) : List ℕ → List ℕ → ℕ
  | n :: ns, a :: ks => f n a * sector_weight f ns ks
  | _, _ => 1

/-- BladeSymPower.v `sector_sum_expand`. -/
theorem sector_sum_expand (f : ℕ → ℕ → ℕ) : ∀ (ns : List ℕ) (k : ℕ),
    lsum ((sector_list ns k).map (sector_weight f ns)) = sector_sum f ns k := by
  intro ns
  induction ns with
  | nil =>
    intro k
    cases k <;> rfl
  | cons n ns ih =>
    intro k
    simp only [sector_list, sector_sum, conv]
    rw [lsum_flat_map]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    rw [List.map_map]
    have h : (sector_weight f (n :: ns) ∘ List.cons a) =
        fun ks => f n a * sector_weight f ns ks := rfl
    rw [h]
    simp only [lsum] at ih ⊢
    rw [List.sum_map_mul_left, ih]

/-- BladeSymPower.v `sym_copy_splitting` (T2, the deliverable): the sum over degree
compositions of the per-copy multiset counts is the multiset count of the whole. -/
theorem sym_copy_splitting (ns : List ℕ) (k : ℕ) :
    lsum ((sector_list ns k).map (sector_weight MC ns)) = C (lsum ns + k - 1) k := by
  rw [sector_sum_expand, sym_sector_count]
  rfl

/-- BladeSymPower.v `alt_copy_splitting` (T3, the deliverable): the exterior twin. -/
theorem alt_copy_splitting (ns : List ℕ) (k : ℕ) :
    lsum ((sector_list ns k).map (sector_weight C ns)) = C (lsum ns) k := by
  rw [sector_sum_expand, alt_sector_count]

/-- BladeSymPower.v `sym_sector_enum`: per-copy symmetric storage, summed over sectors, is the
joint symmetric storage. -/
theorem sym_sector_enum (ns : List ℕ) (k : ℕ) :
    sector_sum (fun n j => (enum j 0 n).length) ns k = (enum k 0 (lsum ns)).length := by
  rw [sector_sum_ext (fun n j => (enum j 0 n).length) MC ns k
    (fun n j => storage_cardinality j n), sym_sector_count, storage_cardinality]
  rfl

/-- BladeSymPower.v `sector_list_2_3`. -/
theorem sector_list_2_3 : sector_list [2, 3] 2 = [[0, 2], [1, 1], [2, 0]] := by decide

/-- BladeSymPower.v `sym_sector_2_3`. -/
theorem sym_sector_2_3 :
    lsum ((sector_list [2, 3] 2).map (sector_weight MC [2, 3])) = 15 := by decide

/-- BladeSymPower.v `alt_sector_2_3`. -/
theorem alt_sector_2_3 :
    lsum ((sector_list [2, 3] 2).map (sector_weight C [2, 3])) = 10 := by decide

end Blade.SymPower
