module

public import BladeRep.Action
public import BladeRep.Storage
public import Mathlib.Algebra.BigOperators.Fin
public import Std.Data.TreeMap.Lemmas

@[expose] public section

/-! Executable row computation. Each layer is a balanced tree keyed by the
sorted list of column indices. One update per previous orbit and column,
including distinct updates that reach the same new orbit. -/

namespace BladeRep
variable {n k : ℕ} {R : Type} [CommSemiring R]

theorem orbit_prepend (a : Fin n) (g : Word n k) :
    orbit (prepend a g) = Sym.cons a (orbit g) := by
  apply Subtype.ext
  simp [orbit, Sym.cons, Fin.univ_val_map, List.ofFn_succ, prepend]

theorem row_step (A : Mat n R) (f : Word n (k+1)) (t : SIdx n (k+1)) :
    row A f t = ∑ s : SIdx n k, ∑ a : Fin n,
      if Sym.cons a s = t then A (f 0) a * row A (fun i => f i.succ) s else 0 := by
  conv_rhs => rw [Finset.sum_comm]
  rw [row, ← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (k+1) => Fin n), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [row, Finset.mul_sum, Finset.ite_sum_zero]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single_of_mem (orbit g) (Finset.mem_univ _)]
  · change (if orbit (prepend a g) = t then tensor _ A f (prepend a g) else 0) = _
    rw [orbit_prepend]
    simp [tensor, Fin.prod_univ_succ, prepend]
  · intro s _ hs
    simp [Ne.symm hs]

abbrev Table (R : Type) := Std.TreeMap (List ℕ) R

def address (s : SIdx n k) : List ℕ := key (repr s)

theorem address_inj : Function.Injective (address (n := n) (k := k)) :=
  key_inj.comp (Function.LeftInverse.injective orbit_repr)

def addAt (T : Table R) (s : SIdx n k) (v : R) : Table R :=
  let a := address s
  T.insert a (T.getD a 0 + v)

theorem read_addAt (T : Table R) (s t : SIdx n k) (v : R) :
    (addAt T s v).getD (address t) 0 =
      T.getD (address t) 0 + if s = t then v else 0 := by
  by_cases h : s = t
  · subst t
    simp [addAt]
  · have hn : compare (address s) (address t) ≠ .eq :=
      fun he => h (address_inj (Std.LawfulEqCmp.eq_of_compare he))
    simp [addAt, Std.TreeMap.getD_insert, h, hn]

private theorem read_fold {I : Type} (xs : List I) (step : Table R → I → Table R)
    (a : List ℕ) (value : I → R)
    (rule : ∀ T x, (step T x).getD a 0 = T.getD a 0 + value x) (init : Table R) :
    (xs.foldl step init).getD a 0 = init.getD a 0 + (xs.map value).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, rule, List.map_cons, List.sum_cons, add_assoc]

def advance (v : Fin n → R) (k : ℕ) (prev : Table R) : Table R :=
  (states n k).foldl (fun T s =>
    let c := prev.getD (address s) 0
    (List.finRange n).foldl (fun U a => addAt U (Sym.cons a s) (v a * c)) T) ∅

theorem read_advance (v : Fin n → R) (prev : Table R) (t : SIdx n (k+1)) :
    (advance v k prev).getD (address t) 0 =
      ∑ s : SIdx n k, ∑ a : Fin n,
        if Sym.cons a s = t then v a * prev.getD (address s) 0 else 0 := by
  let val := fun (s : SIdx n k) (a : Fin n) =>
    if Sym.cons a s = t then v a * prev.getD (address s) 0 else 0
  unfold advance
  rw [read_fold _ _ _ (fun s => ∑ a, val s a) ?_, states_sum, Std.TreeMap.getD_emptyc, zero_add]
  intro T s
  rw [Fin.sum_univ_def, read_fold _ _ _ (val s)]
  exact fun _ _ => read_addAt ..

def table (A : Mat n R) : {k : ℕ} → Word n k → Table R
  | 0, _ => addAt ∅ (0 : SIdx n 0) 1
  | k+1, f => advance (A (f 0)) k (table A (fun i => f i.succ))

theorem table_correct (A : Mat n R) (f : Word n k) (t : SIdx n k) :
    (table A f).getD (address t) 0 = row A f t := by
  induction k with
  | zero =>
    rw [table, read_addAt]
    have h : ∀ g : Word n 0, orbit g = t := fun _ => Subsingleton.elim _ _
    simp [row, tensor, h, Subsingleton.elim (0 : SIdx n 0) t]
  | succ k ih =>
    rw [table, read_advance, row_step]
    simp_rw [ih]

/-- Look up a coefficient of a canonical row. -/
def computeRow (A : Mat n R) (s : SIdx n k) : SIdx n k → R :=
  let T := table A (repr s)
  fun t => T.getD (address t) 0

theorem computeRow_correct (A : Mat n R) (s t : SIdx n k) :
    computeRow A s t = symHom k A s t := table_correct A (repr s) t

/-- Materialize a row in Blade order after building one shared table. -/
def packedRow (A : Mat n R) (s : SIdx n k) : List R :=
  let T := table A (repr s)
  (states n k).map fun t => T.getD (address t) 0

theorem packedRow_correct (A : Mat n R) (s : SIdx n k) :
    packedRow A s = List.ofFn fun i => symHom k A s ((symmetric n k).rank.symm i) := by
  rw [packedRow, states_enum, List.map_ofFn]
  simp only [table_correct]
  rfl

end BladeRep
