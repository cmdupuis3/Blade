module

public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto
public import BladeProofs.DMWF
public import BladeProofs.Arrow
public import BladeProofs.Lex

@[expose] public section

/-!
# BladePartition.v: set partitions as restricted growth strings

P1: the enumeration of the partitions of `[0, m)` is an arrow; its block-count fibres are
Stirling numbers of the second kind and its length is a Bell number. P2: the lexicographic
order of restricted growth strings extends refinement. P3: the witness matrix of the coarsening
indicators is unitriangular under the emission order.

Mathlib: `stirling2` is `Nat.stirlingSecond` (the same recursion), so `stirling2_zero_hi` is a
Mathlib theorem. `bell` stays the Blade definition, the row sum of `stirling2`: at this Mathlib
version `Nat.bell` is defined by another recurrence and no theorem ties it to Stirling sums.
The pigeonhole step is `List.Nodup.length_le_of_subset`; `idx_of` is `List.idxOf`.

Encoding: `nth i g 0` is `g.getD i 0`; `StronglySorted` is `List.Pairwise`; the Boolean tests
`Nat.eqb a b`, `Nat.leb a b` are `a == b` and `decide (a ≤ b)`; `forallb` is `List.all`.
-/

namespace Blade.Partition

open Blade.DMWF Blade.Arrow Blade.Lex

/-- BladePartition.v `rgs_ok`: restricted growth, with `b` labels used so far. -/
def rgs_ok : ℕ → List ℕ → Prop
  | _, [] => True
  | b, x :: g => x ≤ b ∧ rgs_ok (max b (x + 1)) g

/-- BladePartition.v `is_rgs`. -/
def is_rgs (g : List ℕ) : Prop := rgs_ok 0 g

/-- BladePartition.v `rgs_blocks_from`. -/
def rgs_blocks_from : ℕ → List ℕ → ℕ
  | b, [] => b
  | b, x :: g => rgs_blocks_from (max b (x + 1)) g

/-- BladePartition.v `rgs_blocks`: the number of blocks. -/
def rgs_blocks (g : List ℕ) : ℕ := rgs_blocks_from 0 g

/-- BladePartition.v `rgs_heads`: the legal entries at the current state. -/
def rgs_heads (b : ℕ) : List ℕ := List.range' 0 (b + 1)

/-- BladePartition.v `rgs_step`: the feedback, open a block or not. -/
def rgs_step (b x : ℕ) : ℕ := max b (x + 1)

/-- BladePartition.v `rgs_enum`: the partitions of `[0, m)`, as an arrow. -/
def rgs_enum (m : ℕ) : List (List ℕ) := enumA rgs_heads rgs_step m 0

/-- BladePartition.v `in_rgs_heads`. -/
theorem in_rgs_heads (x b : ℕ) : x ∈ rgs_heads b ↔ x ≤ b := by
  simp only [rgs_heads, List.mem_range'_1]
  omega

/-- BladePartition.v `canonA_rgs`: the arrow's canonicity predicate is restricted growth. -/
theorem canonA_rgs : ∀ (m b : ℕ) (g : List ℕ),
    canonA rgs_heads rgs_step m b g ↔ (g.length = m ∧ rgs_ok b g) := by
  intro m
  induction m with
  | zero =>
    intro b g
    cases g with
    | nil => simp [canonA, rgs_ok]
    | cons x g' => simp [canonA]
  | succ m ih =>
    intro b g
    cases g with
    | nil => simp [canonA]
    | cons x g' =>
      simp only [canonA, ih, in_rgs_heads, rgs_ok, rgs_step, List.length_cons,
        Nat.add_right_cancel_iff]
      tauto

/-- BladePartition.v `rgs_enum_sound`. -/
theorem rgs_enum_sound (m : ℕ) (g : List ℕ) (h : g ∈ rgs_enum m) : g.length = m ∧ is_rgs g :=
  (canonA_rgs m 0 g).mp (enumA_sound _ _ m 0 g h)

/-- BladePartition.v `rgs_enum_complete`. -/
theorem rgs_enum_complete (m : ℕ) (g : List ℕ) (hl : g.length = m) (hok : is_rgs g) :
    g ∈ rgs_enum m :=
  enumA_complete _ _ m 0 g ((canonA_rgs m 0 g).mpr ⟨hl, hok⟩)

/-- BladePartition.v `rgs_enum_spec`. -/
theorem rgs_enum_spec (m : ℕ) (g : List ℕ) : g ∈ rgs_enum m ↔ (g.length = m ∧ is_rgs g) :=
  ⟨rgs_enum_sound m g, fun h => rgs_enum_complete m g h.1 h.2⟩

/-- BladePartition.v `rgs_enum_NoDup`. -/
theorem rgs_enum_NoDup (m : ℕ) : (rgs_enum m).Nodup :=
  enumA_NoDup _ _ (fun _ => List.nodup_range') m 0

/-- BladePartition.v `rgs_enum_lex_sorted`: the enumeration is strictly increasing in
lexicographic order (coarsest first). -/
theorem rgs_enum_lex_sorted (m : ℕ) : (rgs_enum m).Pairwise lexlt :=
  enumA_lex_sorted _ _ (fun _ => List.pairwise_lt_range') m 0

/-- BladePartition.v `rgs_enum_3`. -/
theorem rgs_enum_3 : rgs_enum 3 = [[0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1], [0, 1, 2]] := by
  decide

/-- BladePartition.v `stirling2`: the Stirling numbers of the second kind. It is Mathlib's
`Nat.stirlingSecond`, which has the same recursion. -/
abbrev stirling2 (m j : ℕ) : ℕ := Nat.stirlingSecond m j

/-- BladePartition.v `bell`: the Bell numbers, as the row sums of `stirling2`. -/
def bell (m : ℕ) : ℕ := lsum ((List.range' 0 (m + 1)).map (stirling2 m))

/-- BladePartition.v `bell_pins`. -/
theorem bell_pins :
    (bell 0, bell 1, bell 2, bell 3, bell 4, bell 5, bell 6) = (1, 1, 2, 5, 15, 52, 203) := by
  decide

/-- BladePartition.v `stir_open`: the enumeration's own count in the arrow's state variable;
`b` labels are open, `m` positions remain, `j` is the final block count. -/
def stir_open : ℕ → ℕ → ℕ → ℕ
  | b, 0, j => if b = j then 1 else 0
  | b, m + 1, j => b * stir_open b m j + stir_open (b + 1) m j

/-- BladePartition.v `stir_open_S`. -/
theorem stir_open_S (b m j : ℕ) :
    stir_open b (m + 1) j = b * stir_open b m j + stir_open (b + 1) m j := rfl

/-- BladePartition.v `stir_open_zero`. -/
theorem stir_open_zero : ∀ (m b : ℕ), stir_open b (m + 1) 0 = 0 := by
  intro m
  induction m with
  | zero =>
    intro b
    cases b <;> simp [stir_open]
  | succ m ih =>
    intro b
    rw [stir_open_S, ih b, ih (b + 1), Nat.mul_zero]

/-- BladePartition.v `stir_open_peel_last`: `stir_open` peels the first position, Stirling's
recurrence peels the last; they agree. -/
theorem stir_open_peel_last : ∀ (m b j : ℕ),
    stir_open b (m + 1) (j + 1) = (j + 1) * stir_open b m (j + 1) + stir_open b m j := by
  intro m
  induction m with
  | zero =>
    intro b j
    simp only [stir_open]
    by_cases h1 : b = j + 1
    · subst h1
      simp
    · by_cases h2 : b = j
      · subst h2
        simp
      · simp [h1, h2]
  | succ m ih =>
    intro b j
    have e3 : stir_open b (m + 1) (j + 1) =
        b * stir_open b m (j + 1) + stir_open (b + 1) m (j + 1) := rfl
    have hX := ih b j
    rw [stir_open_S b (m + 1) (j + 1), ih (b + 1) j, stir_open_S b m j]
    conv_lhs => rw [hX]
    conv_rhs => rw [e3]
    ring

/-- BladePartition.v `stir_open_stirling`. -/
theorem stir_open_stirling : ∀ (m j : ℕ), stir_open 0 m j = stirling2 m j := by
  intro m
  induction m with
  | zero =>
    intro j
    cases j <;> rfl
  | succ m ih =>
    intro j
    cases j with
    | zero => rw [stir_open_zero]; rfl
    | succ j => rw [stir_open_peel_last, ih (j + 1), ih j]; rfl

/-- BladePartition.v `rgs_fibre_count`: the partitions the arrow emits with exactly `j`
blocks, counted in the arrow's state variable. -/
theorem rgs_fibre_count : ∀ (m b j : ℕ),
    ((enumA rgs_heads rgs_step m b).filter fun g => rgs_blocks_from b g == j).length =
      stir_open b m j := by
  intro m
  induction m with
  | zero =>
    intro b j
    simp only [enumA, stir_open, List.filter_cons, List.filter_nil, rgs_blocks_from, beq_iff_eq]
    split <;> rfl
  | succ m ih =>
    intro b j
    have hx : ∀ x, (((enumA rgs_heads rgs_step m (rgs_step b x)).map (List.cons x)).filter
        fun g => rgs_blocks_from b g == j).length = stir_open (rgs_step b x) m j := by
      intro x
      rw [List.filter_map, List.length_map]
      exact ih (rgs_step b x) j
    rw [enumA, List.filter_flatMap, List.length_flatMap]
    simp only [hx]
    have hconst : (List.range' 0 b).map (fun x => stir_open (rgs_step b x) m j) =
        (List.range' 0 b).map fun _ => stir_open b m j := by
      refine List.map_congr_left fun x hx' => ?_
      have := List.mem_range'_1.mp hx'
      have e : rgs_step b x = b := by
        unfold rgs_step
        omega
      rw [e]
    have elast : rgs_step b (0 + b) = b + 1 := by
      unfold rgs_step
      omega
    rw [rgs_heads, List.range'_1_concat, List.map_append, List.sum_append, hconst,
      List.map_const', List.sum_replicate_nat, List.length_range', List.map_singleton,
      List.sum_singleton, elast, stir_open_S]

/-- BladePartition.v `rgs_enum_block_fibres`: the fibre of the block-count map over the
compiler's list is a Stirling number of the second kind. -/
theorem rgs_enum_block_fibres (m j : ℕ) :
    ((rgs_enum m).filter fun g => rgs_blocks g == j).length = stirling2 m j := by
  rw [← stir_open_stirling]
  exact rgs_fibre_count m 0 j

/-- BladePartition.v `lsum_delta_out`. -/
theorem lsum_delta_out (v N : ℕ) (h : N ≤ v) :
    lsum ((List.range' 0 N).map fun j => if v == j then 1 else 0) = 0 := by
  simp only [lsum, List.sum_eq_zero_iff, List.mem_map, List.mem_range'_1]
  rintro _ ⟨j, hj, rfl⟩
  have : v ≠ j := by omega
  simp [this]

/-- BladePartition.v `lsum_delta`. -/
theorem lsum_delta (v N : ℕ) (h : v < N) :
    lsum ((List.range' 0 N).map fun j => if v == j then 1 else 0) = 1 := by
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [lsum] at ih ⊢
    rw [List.range'_1_concat, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, Nat.zero_add]
    by_cases e : v = N
    · subst e
      have := lsum_delta_out v v (Nat.le_refl v)
      simp only [lsum] at this
      rw [this]
      simp
    · rw [ih (by omega)]
      simp [e]

/-- BladePartition.v `fibre_sum`: summing the fibres of a bounded map gives the length. -/
theorem fibre_sum {A : Type} (f : A → ℕ) (N : ℕ) (l : List A) (hb : ∀ x, x ∈ l → f x < N) :
    lsum ((List.range' 0 N).map fun j => (l.filter fun x => f x == j).length) = l.length := by
  induction l with
  | nil => simp [lsum]
  | cons a l ih =>
    have hfun : (fun j => ((a :: l).filter fun x => f x == j).length) =
        fun j => (if f a == j then 1 else 0) + (l.filter fun x => f x == j).length := by
      funext j
      rw [List.filter_cons]
      split <;> simp [Nat.add_comm]
    have h1 := lsum_delta (f a) N (hb a (by simp))
    have h2 := ih fun x hx => hb x (by simp [hx])
    simp only [lsum] at h1 h2 ⊢
    rw [hfun, List.sum_map_add, h1, h2, List.length_cons, Nat.add_comm]

/-- BladePartition.v `filter_le_fibres`. -/
theorem filter_le_fibres {A : Type} (f : A → ℕ) (N : ℕ) (l : List A) :
    (l.filter fun x => decide (f x ≤ N)).length =
      lsum ((List.range' 0 (N + 1)).map fun j => (l.filter fun x => f x == j).length) := by
  induction l with
  | nil => simp [lsum]
  | cons a l ih =>
    have hfun : (fun j => ((a :: l).filter fun x => f x == j).length) =
        fun j => (if f a == j then 1 else 0) + (l.filter fun x => f x == j).length := by
      funext j
      rw [List.filter_cons]
      split <;> simp [Nat.add_comm]
    simp only [lsum] at ih ⊢
    rw [hfun, List.sum_map_add, ← ih, List.filter_cons]
    by_cases hle : f a ≤ N
    · have h1 := lsum_delta (f a) (N + 1) (by omega)
      simp only [lsum] at h1
      rw [h1]
      simp [hle, Nat.add_comm]
    · have h1 := lsum_delta_out (f a) (N + 1) (by omega)
      simp only [lsum] at h1
      rw [h1]
      simp [hle]

/-- BladePartition.v `rgs_blocks_from_bound`: each position opens at most one block. -/
theorem rgs_blocks_from_bound : ∀ (g : List ℕ) (b : ℕ),
    rgs_ok b g → rgs_blocks_from b g ≤ b + g.length := by
  intro g
  induction g with
  | nil => intro b _; simp [rgs_blocks_from]
  | cons x g ih =>
    intro b hok
    have := ih (max b (x + 1)) hok.2
    have hx := hok.1
    simp only [rgs_blocks_from, List.length_cons]
    omega

/-- BladePartition.v `rgs_enum_length`: the whole enumeration is a Bell number. -/
theorem rgs_enum_length (m : ℕ) : (rgs_enum m).length = bell m := by
  unfold bell
  rw [← fibre_sum rgs_blocks (m + 1) (rgs_enum m)]
  · congr 1
    exact List.map_congr_left fun j _ => rgs_enum_block_fibres m j
  · intro g hg
    obtain ⟨hl, hok⟩ := rgs_enum_sound m g hg
    have := rgs_blocks_from_bound g 0 hok
    unfold rgs_blocks
    omega

/-- BladePartition.v `rgs_enum_lengths`. -/
theorem rgs_enum_lengths :
    ((rgs_enum 0).length, (rgs_enum 2).length, (rgs_enum 4).length, (rgs_enum 6).length) =
      (1, 2, 15, 203) := by
  decide +kernel

/-- BladePartition.v `rgs_enum_le`: only partitions with at most `N` blocks are realizable
over `Idx<N>`. -/
def rgs_enum_le (N m : ℕ) : List (List ℕ) :=
  (rgs_enum m).filter fun g => decide (rgs_blocks g ≤ N)

/-- BladePartition.v `rgs_enum_le_count`. -/
theorem rgs_enum_le_count (N m : ℕ) :
    (rgs_enum_le N m).length = lsum ((List.range' 0 (N + 1)).map (stirling2 m)) := by
  unfold rgs_enum_le
  rw [filter_le_fibres]
  congr 1
  exact List.map_congr_left fun j _ => rgs_enum_block_fibres m j

/-- BladePartition.v `lsum_seq_trunc`. -/
theorem lsum_seq_trunc (h : ℕ → ℕ) (a c : ℕ) (hz : ∀ j, a ≤ j → h j = 0) :
    lsum ((List.range' 0 (a + c)).map h) = lsum ((List.range' 0 a).map h) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    simp only [lsum] at ih ⊢
    rw [← Nat.add_assoc, List.range'_1_concat, List.map_append, List.sum_append, ih,
      List.map_singleton, List.sum_singleton, hz _ (by omega), Nat.add_zero]

/-- BladePartition.v `rgs_enum_le_count_min`: the count of partitions with at most `N` blocks
is the truncated Stirling sum. -/
theorem rgs_enum_le_count_min (N m : ℕ) :
    (rgs_enum_le N m).length = lsum ((List.range' 0 (min N m + 1)).map (stirling2 m)) := by
  rw [rgs_enum_le_count]
  rcases Nat.le_total N m with hle | hge
  · rw [Nat.min_eq_left hle]
  · rw [Nat.min_eq_right hge]
    have e : N + 1 = (m + 1) + (N - m) := by omega
    rw [e]
    exact lsum_seq_trunc _ _ _ fun j hj => Nat.stirlingSecond_eq_zero_of_lt (by omega)

/-- BladePartition.v `perm_weight_dim`. -/
def perm_weight_dim (K L N : ℕ) : ℕ := (rgs_enum_le N (K + L)).length

/-- BladePartition.v `perm_bias_dim`. -/
def perm_bias_dim (L N : ℕ) : ℕ := (rgs_enum_le N L).length

/-- BladePartition.v `perm_weight_dim_is_bell`. -/
theorem perm_weight_dim_is_bell (K L N : ℕ) (h : K + L ≤ N) :
    perm_weight_dim K L N = bell (K + L) := by
  unfold perm_weight_dim bell
  rw [rgs_enum_le_count_min, Nat.min_eq_right h]

/-- BladePartition.v `perm_bias_dim_is_bell`. -/
theorem perm_bias_dim_is_bell (L N : ℕ) (h : L ≤ N) : perm_bias_dim L N = bell L := by
  unfold perm_bias_dim bell
  rw [rgs_enum_le_count_min, Nat.min_eq_right h]

/-- BladePartition.v `perm_weight_dim_deepsets`. -/
theorem perm_weight_dim_deepsets : perm_weight_dim 1 1 2 = 2 := by decide

/-- BladePartition.v `perm_weight_dim_maron`. -/
theorem perm_weight_dim_maron : perm_weight_dim 2 2 4 = 15 := by decide +kernel

/-- BladePartition.v `perm_bias_dim_maron`. -/
theorem perm_bias_dim_maron : perm_bias_dim 2 2 = 2 := by decide

/-- BladePartition.v `rgs_enum_le_truncates`. -/
theorem rgs_enum_le_truncates : ((rgs_enum_le 2 3).length, (rgs_enum 3).length) = (4, 5) := by
  decide

/-- BladePartition.v `coarsens`: `g'` coarsens `g`; positions that `g` identifies are
identified by `g'` too. -/
def coarsens (g' g : List ℕ) : Prop :=
  ∀ i j, i < g.length → j < g.length → g.getD i 0 = g.getD j 0 → g'.getD i 0 = g'.getD j 0

/-- BladePartition.v `coarsens_refl`. -/
theorem coarsens_refl (g : List ℕ) : coarsens g g := fun _ _ _ _ h => h

/-- BladePartition.v `lex_le`. -/
def lex_le (g1 g2 : List ℕ) : Prop := lexlt g1 g2 ∨ g1 = g2

/-- BladePartition.v `lexlt_asym`. -/
theorem lexlt_asym : ∀ (l1 l2 : List ℕ), lexlt l1 l2 → lexlt l2 l1 → False := by
  intro l1 l2 h
  induction h with
  | lexlt_nil y t => intro h2; cases h2
  | lexlt_head x y s t hxy =>
    intro h2
    cases h2 with
    | lexlt_head _ _ _ _ h => omega
    | lexlt_tail _ _ _ h => omega
  | lexlt_tail x s t _ ih =>
    intro h2
    cases h2 with
    | lexlt_head _ _ _ _ h => omega
    | lexlt_tail _ _ _ h => exact ih h

/-- BladePartition.v `lexlt_irrefl`. -/
theorem lexlt_irrefl (l : List ℕ) : ¬ lexlt l l := fun h => lexlt_asym l l h h

/-- BladePartition.v `first_diff`. -/
theorem first_diff : ∀ (l1 l2 : List ℕ), l1.length = l2.length → l1 ≠ l2 →
    ∃ p x y t1 t2, l1 = p ++ x :: t1 ∧ l2 = p ++ y :: t2 ∧ x ≠ y := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 hl hne
    cases l2 with
    | nil => exact absurd rfl hne
    | cons c l2 => simp at hl
  | cons a l1 ih =>
    intro l2 hl hne
    cases l2 with
    | nil => simp at hl
    | cons c l2 =>
      by_cases eac : a = c
      · subst eac
        have hne' : l1 ≠ l2 := fun e => hne (by rw [e])
        obtain ⟨p, x, y, t1, t2, e1, e2, hxy⟩ := ih l2 (by simpa using hl) hne'
        exact ⟨a :: p, x, y, t1, t2, by rw [e1]; rfl, by rw [e2]; rfl, hxy⟩
      · exact ⟨[], a, c, l1, l2, rfl, rfl, eac⟩

/-- BladePartition.v `lexlt_prefix`. -/
theorem lexlt_prefix : ∀ (p : List ℕ) (x y : ℕ) (t1 t2 : List ℕ),
    x < y → lexlt (p ++ x :: t1) (p ++ y :: t2) := by
  intro p
  induction p with
  | nil => intro x y t1 t2 h; exact lexlt.lexlt_head x y t1 t2 h
  | cons a p ih => intro x y t1 t2 h; exact lexlt.lexlt_tail a _ _ (ih x y t1 t2 h)

/-- BladePartition.v `rgs_blocks_from_app`. -/
theorem rgs_blocks_from_app : ∀ (p q : List ℕ) (b : ℕ),
    rgs_blocks_from b (p ++ q) = rgs_blocks_from (rgs_blocks_from b p) q := by
  intro p
  induction p with
  | nil => intro q b; rfl
  | cons a p ih => intro q b; exact ih q _

/-- BladePartition.v `rgs_ok_app_l`. -/
theorem rgs_ok_app_l : ∀ (p q : List ℕ) (b : ℕ), rgs_ok b (p ++ q) → rgs_ok b p := by
  intro p
  induction p with
  | nil => intro q b _; trivial
  | cons a p ih => intro q b h; exact ⟨h.1, ih q _ h.2⟩

/-- BladePartition.v `rgs_ok_app_r`. -/
theorem rgs_ok_app_r : ∀ (p q : List ℕ) (b : ℕ),
    rgs_ok b (p ++ q) → rgs_ok (rgs_blocks_from b p) q := by
  intro p
  induction p with
  | nil => intro q b h; exact h
  | cons a p ih => intro q b h; exact ih q _ h.2

/-- BladePartition.v `rgs_split_head`: the entry just after a prefix is at most the prefix's
block count. -/
theorem rgs_split_head (p : List ℕ) (x : ℕ) (t : List ℕ) (b : ℕ)
    (h : rgs_ok b (p ++ x :: t)) : x ≤ rgs_blocks_from b p :=
  (rgs_ok_app_r p (x :: t) b h).1

/-- BladePartition.v `rgs_blocks_from_ge`. -/
theorem rgs_blocks_from_ge : ∀ (g : List ℕ) (b : ℕ), b ≤ rgs_blocks_from b g := by
  intro g
  induction g with
  | nil => intro b; exact Nat.le_refl b
  | cons x g ih =>
    intro b
    have := ih (max b (x + 1))
    simp only [rgs_blocks_from]
    omega

/-- BladePartition.v `rgs_values_cover`: labels below the running block count occur in the
prefix. -/
theorem rgs_values_cover : ∀ (g : List ℕ) (b v : ℕ), rgs_ok b g → b ≤ v →
    v < rgs_blocks_from b g → ∃ j, j < g.length ∧ g.getD j 0 = v := by
  intro g
  induction g with
  | nil =>
    intro b v _ hbv hv
    simp only [rgs_blocks_from] at hv
    omega
  | cons x g ih =>
    intro b v hok hbv hv
    obtain ⟨hx, hok'⟩ := hok
    rcases Nat.lt_or_ge v (max b (x + 1)) with hlt | hge
    · exact ⟨0, by simp, by simp; omega⟩
    · obtain ⟨j, hj, hnth⟩ := ih (max b (x + 1)) v hok' hge hv
      exact ⟨j + 1, by simp [hj], by simpa using hnth⟩

/-- BladePartition.v `rgs_entry_lt_blocks`. -/
theorem rgs_entry_lt_blocks : ∀ (g : List ℕ) (b v : ℕ),
    rgs_ok b g → v ∈ g → v < rgs_blocks_from b g := by
  intro g
  induction g with
  | nil => intro b v _ hin; simp at hin
  | cons x g ih =>
    intro b v hok hin
    obtain ⟨_, hok'⟩ := hok
    rcases List.mem_cons.mp hin with rfl | hin'
    · have := rgs_blocks_from_ge g (max b (v + 1))
      simp only [rgs_blocks_from]
      omega
    · exact ih (max b (x + 1)) v hok' hin'

/-- A list read at a position inside its first part. -/
theorem getD_app_l (p q : List ℕ) (j : ℕ) (h : j < p.length) :
    (p ++ q).getD j 0 = p.getD j 0 :=
  List.getD_append p q 0 j h

/-- A list read at the position just after its first part. -/
theorem getD_middle (p : List ℕ) (y : ℕ) (t : List ℕ) : (p ++ y :: t).getD p.length 0 = y := by
  rw [List.getD_append_right p (y :: t) 0 p.length (Nat.le_refl _), Nat.sub_self]
  rfl

/-- BladePartition.v `rgs_lex_extends_refinement` (the keystone): if `g1` coarsens `g2` then
`g1` comes first in the emission order. -/
theorem rgs_lex_extends_refinement (g1 g2 : List ℕ) (h1 : is_rgs g1) (h2 : is_rgs g2)
    (hlen : g1.length = g2.length) (hc : coarsens g1 g2) : lex_le g1 g2 := by
  by_cases e : g1 = g2
  · exact Or.inr e
  · left
    obtain ⟨p, x, y, t1, t2, rfl, rfl, hxy⟩ := first_diff g1 g2 hlen e
    refine lexlt_prefix p x y t1 t2 ?_
    have hx : x ≤ rgs_blocks_from 0 p := rgs_split_head p x t1 0 h1
    have hy : y ≤ rgs_blocks_from 0 p := rgs_split_head p y t2 0 h2
    have hnew : y = rgs_blocks_from 0 p := by
      by_contra hne
      have hyp : y < rgs_blocks_from 0 p := by omega
      obtain ⟨j, hj, hnth⟩ :=
        rgs_values_cover p 0 y (rgs_ok_app_l p (y :: t2) 0 h2) (Nat.zero_le y) hyp
      have hlp : p.length < (p ++ y :: t2).length := by simp
      have hjl : j < (p ++ y :: t2).length := by omega
      have := hc p.length j hlp hjl (by rw [getD_middle, getD_app_l p _ j hj, hnth])
      rw [getD_middle, getD_app_l p _ j hj, hnth] at this
      exact hxy this
    omega

/-- BladePartition.v `idx_of`: the position of the first occurrence. It is `List.idxOf`. -/
abbrev idx_of (v : ℕ) (g : List ℕ) : ℕ := g.idxOf v

/-- BladePartition.v `idx_of_spec`. -/
theorem idx_of_spec (g : List ℕ) (v : ℕ) (h : v ∈ g) :
    idx_of v g < g.length ∧ g.getD (idx_of v g) 0 = v := by
  have hlt : g.idxOf v < g.length := List.idxOf_lt_length_of_mem h
  refine ⟨hlt, ?_⟩
  rw [List.getD_eq_getElem _ _ hlt]
  exact List.getElem_idxOf hlt

/-- BladePartition.v `coarsens_blocks_le`: coarsening cannot increase the block count, by
pigeonhole over the induced map on labels. -/
theorem coarsens_blocks_le (g1 g2 : List ℕ) (h1 : is_rgs g1) (h2 : is_rgs g2)
    (hlen : g1.length = g2.length) (hc : coarsens g1 g2) : rgs_blocks g1 ≤ rgs_blocks g2 := by
  have hincl : List.range' 0 (rgs_blocks g1) ⊆
      (List.range' 0 (rgs_blocks g2)).map fun v => g1.getD (idx_of v g2) 0 := by
    intro v' hv'
    have hv'' := (List.mem_range'_1.mp hv').2
    obtain ⟨i, hi, hnth⟩ := rgs_values_cover g1 0 v' h1 (Nat.zero_le v')
      (by rw [Nat.zero_add] at hv''; exact hv'')
    have hi2 : i < g2.length := by omega
    have hvIn : g2.getD i 0 ∈ g2 := by
      rw [List.getD_eq_getElem _ _ hi2]
      exact List.getElem_mem hi2
    obtain ⟨hj, hjn⟩ := idx_of_spec g2 (g2.getD i 0) hvIn
    refine List.mem_map.mpr ⟨g2.getD i 0, ?_, ?_⟩
    · have := rgs_entry_lt_blocks g2 0 (g2.getD i 0) h2 hvIn
      exact List.mem_range'_1.mpr ⟨Nat.zero_le _, by rw [Nat.zero_add]; exact this⟩
    · rw [← hnth]
      exact hc _ _ hj hi2 hjn
  have := List.Nodup.length_le_of_subset List.nodup_range' hincl
  simpa using this

/-- BladePartition.v `blocks_then_lex`: the fallback order, block count ascending and then
lexicographic. -/
def blocks_then_lex (g1 g2 : List ℕ) : Prop :=
  rgs_blocks g1 < rgs_blocks g2 ∨ (rgs_blocks g1 = rgs_blocks g2 ∧ lex_le g1 g2)

/-- BladePartition.v `fallback_order_extends_refinement`. -/
theorem fallback_order_extends_refinement (g1 g2 : List ℕ) (h1 : is_rgs g1) (h2 : is_rgs g2)
    (hlen : g1.length = g2.length) (hc : coarsens g1 g2) : blocks_then_lex g1 g2 := by
  by_cases e : rgs_blocks g1 = rgs_blocks g2
  · exact Or.inr ⟨e, rgs_lex_extends_refinement g1 g2 h1 h2 hlen hc⟩
  · have := coarsens_blocks_le g1 g2 h1 h2 hlen hc
    exact Or.inl (by omega)

/-- BladePartition.v `Bcell`. -/
def Bcell (g' t : List ℕ) (i j : ℕ) : Bool :=
  if g'.getD i 0 == g'.getD j 0 then t.getD i 0 == t.getD j 0 else true

/-- BladePartition.v `B`: the coarsening indicator of `g'` evaluated at an index tuple `t`,
true exactly when `t` is constant on each block of `g'`. -/
def B (g' t : List ℕ) : Bool :=
  (List.range' 0 g'.length).all fun i => (List.range' 0 g'.length).all fun j => Bcell g' t i j

/-- `Bcell` as a proposition (a helper of `B_spec`). -/
theorem Bcell_true (g' t : List ℕ) (i j : ℕ) :
    Bcell g' t i j = true ↔ (g'.getD i 0 = g'.getD j 0 → t.getD i 0 = t.getD j 0) := by
  unfold Bcell
  generalize g'.getD i 0 = a
  generalize g'.getD j 0 = b
  generalize t.getD i 0 = c
  generalize t.getD j 0 = d
  by_cases e : a = b <;> simp [e]

/-- BladePartition.v `B_spec` (the witness lemma): the indicator's evaluation is the
coarsening relation. -/
theorem B_spec (g' t : List ℕ) : B g' t = true ↔ coarsens t g' := by
  unfold B coarsens
  simp only [List.all_eq_true, List.mem_range'_1, Bcell_true]
  constructor
  · intro h i j hi hj heq
    exact h i ⟨Nat.zero_le _, by omega⟩ j ⟨Nat.zero_le _, by omega⟩ heq
  · intro h i hi j hj heq
    exact h i j (by omega) (by omega) heq

/-- BladePartition.v `witness_matrix`: row is the witness, column is the basis element. -/
def witness_matrix (m : ℕ) : List (List Bool) :=
  (rgs_enum m).map fun ga => (rgs_enum m).map fun gb => B gb ga

/-- BladePartition.v `witness_matrix_entry`. -/
theorem witness_matrix_entry (ga gb : List ℕ) : B gb ga = true ↔ coarsens ga gb :=
  B_spec gb ga

/-- BladePartition.v `witness_diagonal`. -/
theorem witness_diagonal (g : List ℕ) : B g g = true :=
  (B_spec g g).mpr (coarsens_refl g)

/-- BladePartition.v `witness_matrix_unitriangular`: a true entry at (row `a`, column `b`)
forces `a ≤ b`, so the certificate matrix is upper unitriangular under the emission order. -/
theorem witness_matrix_unitriangular (m a b : ℕ) (ha : a < (rgs_enum m).length)
    (hb : b < (rgs_enum m).length)
    (hB : B ((rgs_enum m).getD b []) ((rgs_enum m).getD a []) = true) : a ≤ b := by
  have hB' := (B_spec _ _).mp hB
  by_contra hgt
  have hgt' : b < a := by omega
  have hga : (rgs_enum m).getD a [] ∈ rgs_enum m := by
    rw [List.getD_eq_getElem _ _ ha]
    exact List.getElem_mem ha
  have hgb : (rgs_enum m).getD b [] ∈ rgs_enum m := by
    rw [List.getD_eq_getElem _ _ hb]
    exact List.getElem_mem hb
  obtain ⟨hla, hoka⟩ := rgs_enum_sound m _ hga
  obtain ⟨hlb, hokb⟩ := rgs_enum_sound m _ hgb
  have hord : lexlt ((rgs_enum m).getD b []) ((rgs_enum m).getD a []) :=
    SS_nth lexlt _ (rgs_enum_lex_sorted m) b a [] hgt' ha
  rcases rgs_lex_extends_refinement _ _ hoka hokb (by omega) hB' with hlt | heq
  · exact lexlt_asym _ _ hlt hord
  · rw [heq] at hord
    exact lexlt_irrefl _ hord

/-- BladePartition.v `witness_matrix_diagonal`. -/
theorem witness_matrix_diagonal (m a : ℕ) (_ha : a < (rgs_enum m).length) :
    B ((rgs_enum m).getD a []) ((rgs_enum m).getD a []) = true :=
  witness_diagonal _

/-- BladePartition.v `witness_matrix_2`. -/
theorem witness_matrix_2 : witness_matrix 2 = [[true, true], [false, true]] := by decide

/-- BladePartition.v `witness_matrix_3`. -/
theorem witness_matrix_3 :
    witness_matrix 3 =
      [[true, true, true, true, true],
       [false, true, false, false, true],
       [false, false, true, false, true],
       [false, false, false, true, true],
       [false, false, false, false, true]] := by
  decide +kernel

/-- BladePartition.v `matrix_true_count`. -/
def matrix_true_count (M : List (List Bool)) : ℕ :=
  lsum (M.map fun r => (r.filter fun x => x).length)

/-- BladePartition.v `witness_matrix_4_density`: at `m = 4` the matrix carries 60 true
entries, and 60 is `∑ S(4, j) * Bell j`, the number of comparable pairs in the partition
lattice of a 4-set. -/
theorem witness_matrix_4_density :
    ((witness_matrix 4).length, matrix_true_count (witness_matrix 4),
        lsum ((List.range' 0 5).map fun j => stirling2 4 j * bell j)) = (15, 60, 60) := by
  decide +kernel

/-- BladePartition.v `witness_in_range`: at `N ≥ m` every entry of every witness tuple is a
legal `Idx<N>` value. -/
theorem witness_in_range (m N : ℕ) (g : List ℕ) (v : ℕ) (hg : g ∈ rgs_enum m) (hN : m ≤ N)
    (hv : v ∈ g) : v < N := by
  obtain ⟨hl, hok⟩ := rgs_enum_sound m g hg
  have hlt := rgs_entry_lt_blocks g 0 v hok hv
  have hb := rgs_blocks_from_bound g 0 hok
  omega

end Blade.Partition
