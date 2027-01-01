module

public import BladeRep.Multiplicity

@[expose] public section

/-! Independent product indices. Only the factor weights and value rows are
needed to reduce a product. The materialized column is a reference layout. -/

namespace BladeRep

variable {D E I J : Type} {n k m l : ℕ}

section
variable [Fintype I] [Fintype J]

/-- The inner (right) coordinate varies fastest. -/
def pairRank (x : Layout I n k) (y : Layout J m l) :
    I × J ≃ Fin (Fintype.card I * Fintype.card J) :=
  (x.rank.prodCongr y.rank).trans finProdFinEquiv

theorem pairRank_apply (x : Layout I n k) (y : Layout J m l) (i : I) (j : J) :
    (pairRank x y (i,j)).val = (x.rank i).val * Fintype.card J + (y.rank j).val := by
  change (y.rank j).val + Fintype.card J * (x.rank i).val = _
  ac_rfl

end

namespace Census

/-- A count for each packed value at the very same offset. -/
def column {r : ℕ} (v : Census D I) (rank : I ≃ Fin r) :=
  List.ofFn fun i => v.count (rank.symm i)

theorem column_at {r : ℕ} (v : Census D I) (rank : I ≃ Fin r) (s : I) :
    (v.column rank)[(rank s).val]'(by simp [column]) = v.count s := by
  simp [column]

/-- Reduce a value array against the independent count array. -/
def reduceColumn {R : Type} [CommRing R] {r : ℕ} (v : Census D I) (rank : I ≃ Fin r)
    (values : Fin r → R) (f : R → R) :=
  v.zeros • f 0 + ((v.column rank).zip (List.ofFn values) |>.map fun t =>
    t.1.eval fun b => f (if b then -t.2 else t.2)).sum

private theorem zipFns {A B : Type} {r : ℕ} (a : Fin r → A) (b : Fin r → B) :
    (List.ofFn a).zip (List.ofFn b) = List.ofFn fun i => (a i, b i) := by
  induction r with
  | zero => simp
  | succ r ih => rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.zip_cons_cons, ih]

variable [Fintype D] [Fintype E] [Fintype I] [Fintype J] {p : Census D I} {q : Census E J}

theorem Valid.reduceColumn {R : Type} [CommRing R] {r : ℕ} (hp : p.Valid)
    (rank : I ≃ Fin r) (values : Fin r → R) (f : R → R) :
    p.reduceColumn rank values f =
      ∑ d, f (p.read (fun i b => if b then -values (rank i) else values (rank i)) 0 d) := by
  let g := fun i (b : Bool) => f (if b then -values (rank i) else values (rank i))
  have h (d : D) : f (p.read (fun i b => if b then -values (rank i) else values (rank i)) 0 d)
      = p.read g (f 0) d := by
    unfold read
    cases p.locate d <;> rfl
  simp_rw [h]
  rw [hp, packed, Census.reduceColumn, column, zipFns, List.map_ofFn]
  congr 1
  rw [← Equiv.sum_comp rank.symm (fun i => (p.count i).eval (g i)),
    Finset.sum_eq_multiset_sum, Fin.univ_val_map]
  simp [g, Function.comp_def]

/-- The full weight array factors. Hoist the outer weight once per row. -/
theorem Valid.factor {R : Type} [CommSemiring R] (hp : p.Valid) (hq : q.Valid)
    (v : I → J → R) :
    ∑ d, (p.prod q).read (fun ij _ => v ij.1 ij.2) 0 d =
      ∑ i, ((p.count i).total : R) * ∑ j, ((q.count j).total : R) * v i j := by
  rw [Valid.unsigned (Valid.prod hp hq), smul_zero, zero_add, Fintype.sum_prod_type]
  simp only [Census.prod, Multiplicity.total_mul, nsmul_eq_mul, Nat.cast_mul,
    Finset.mul_sum, mul_assoc]

/-- Every bin counts exactly its own preimage, including its orientation. -/
theorem Valid.histogram [DecidableEq I] (hp : p.Valid) (s : I) (b : Bool) :
    (Finset.univ.filter fun d => p.locate d = some (s,b)).card =
      if b then (p.count s).neg else (p.count s).pos := by
  let g (i : I) (c : Bool) : ℕ := if i = s ∧ c = b then 1 else 0
  have h (d : D) : (if p.locate d = some (s,b) then 1 else 0 : ℕ) = p.read g 0 d := by
    unfold read
    cases p.locate d with
    | none => simp
    | some a => cases a; simp [g]
  rw [Finset.card_filter]
  simp_rw [h]
  rw [hp]
  cases b <;> simp [packed, Multiplicity.eval, g]

end Census

/-- A scalar assigned to a permutation swap squares to one. A general
exchange phase needs more information than the final permutation. -/
theorem swap_phase_sq {G : Type} [Monoid G] (ρ : Equiv.Perm (Fin k) →* G)
    (a b : Fin k) : ρ (Equiv.swap a b) ^ 2 = 1 := by
  rw [sq, ← map_mul, Equiv.swap_mul_self, map_one]

end BladeRep
