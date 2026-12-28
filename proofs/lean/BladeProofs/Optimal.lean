module

public import Mathlib.Data.Fin.Tuple.Sort
public import BladeProofs.DMWF
public import BladeProofs.Binomial
public import BladeProofs.MixedRadix
public import BladeProofs.Shape
public import BladeProofs.Lowering
public import BladeProofs.Completeness

@[expose] public section

/-!
# BladeOptimal.v: uniform optimality of one nest

The kernel is an oracle known only to lie in a declared law class; a program may query it
adaptively and owes the right output for every kernel in the class. Cells in pairwise distinct
perturbable classes then cost one query each, and the canonical enumeration attains the bound.

Encoding: `insert` and `isort` keep the Rocq recursion and are tied to `List.orderedInsert` and
`List.insertionSort` by `isort_eq_insertionSort`; `index_of` and `xindex` are `List.idxOf`;
`seq a n` is `List.range' a n`; `nth i l d` is `l.getD i d`; `firstn` and `skipn` are `List.take`
and `List.drop`. The Cantor pairing `to_nat` and its inverse `of_nat` are written out as in Rocq's
Stdlib; Mathlib's `Nat.pair` is a different bijection. The section variables and the section
hypotheses a theorem uses are explicit arguments (types implicit). Decidable equality on classes,
a hypothesis of the Rocq sections, is not needed.
-/

namespace Blade.Optimal

open Blade.DMWF Blade.Binomial Blade.MixedRadix Blade.Shape Blade.Lowering Blade.Completeness

/-! ## Part A. Oracle programs -/

/-- BladeOptimal.v `prog`: a program that asks an oracle; what it asks next may depend on every
answer so far. -/
inductive prog (Q A O : Type) : Type
  | Ret : O → prog Q A O
  | Ask : Q → (A → prog Q A O) → prog Q A O

/-- BladeOptimal.v `run`: the result against an oracle. -/
def run {Q A O : Type} : prog Q A O → (Q → A) → O
  | .Ret o, _ => o
  | .Ask q c, k => run (c (k q)) k

/-- BladeOptimal.v `trace`: the queries made against an oracle. -/
def trace {Q A O : Type} : prog Q A O → (Q → A) → List Q
  | .Ret _, _ => []
  | .Ask q c, k => q :: trace (c (k q)) k

/-- BladeOptimal.v `run_agree`: two oracles that agree on every query the program makes against
the first are indistinguishable to it. -/
theorem run_agree {Q A O : Type} : ∀ (P : prog Q A O) (k k' : Q → A),
    (∀ q, q ∈ trace P k → k' q = k q) → run P k' = run P k ∧ trace P k' = trace P k := by
  intro P
  induction P with
  | Ret o => intro k k' _; exact ⟨rfl, rfl⟩
  | Ask q c ih =>
    intro k k' h
    have e : k' q = k q := h q (by simp [trace])
    obtain ⟨hr, ht⟩ := ih (k q) k k' fun q' hq' => h q' (by simp [trace, hq'])
    simp only [run, trace, e, hr, ht, and_self]

/-- BladeOptimal.v `incl_or_witness`: a list sits inside another or has a member that escapes
it. -/
theorem incl_or_witness {Cl : Type} (l t : List Cl) : l ⊆ t ∨ ∃ c, c ∈ l ∧ c ∉ t := by
  by_cases h : l ⊆ t
  · exact Or.inl h
  · right
    simpa [List.subset_def] using h

/-! ## Part B. The orbit lower bound -/

/-- BladeOptimal.v `perturbable`: the law class lets the kernel's value on the cell's class move
without moving it anywhere else. -/
def perturbable {V Cl X A : Type} (cls : V → Cl) (K : (V → A) → Prop) (args : X → V)
    (x : X) : Prop :=
  ∃ pert : (V → A) → (V → A),
    (∀ k, K k → K (pert k)) ∧
    (∀ k v, cls v ≠ cls (args x) → pert k v = k v) ∧
    (∀ k, pert k (args x) ≠ k (args x))

/-- BladeOptimal.v `correct_on`. -/
def correct_on {V X A O : Type} (K : (V → A) → Prop) (args : X → V) (out : O → X → A)
    (R : List X) (P : prog V A O) : Prop :=
  ∀ k, K k → ∀ x, x ∈ R → out (run P k) x = k (args x)

/-- BladeOptimal.v `orbit_lower_bound`: cells in pairwise distinct perturbable classes cost one
query each. -/
theorem orbit_lower_bound {V Cl X A O : Type} (cls : V → Cl) (K : (V → A) → Prop)
    (args : X → V) (out : O → X → A) (R : List X) (P : prog V A O)
    (hnd : (R.map fun x => cls (args x)).Nodup)
    (hpert : ∀ x, x ∈ R → perturbable cls K args x)
    (hcor : correct_on K args out R P) (k : V → A) (hk : K k) :
    R.length ≤ (trace P k).length := by
  rw [← List.length_map (as := R) fun x => cls (args x), ← List.length_map (as := trace P k) cls]
  rcases incl_or_witness (R.map fun x => cls (args x)) ((trace P k).map cls) with
    hincl | ⟨c, hc, hn⟩
  · exact hnd.length_le_of_subset hincl
  · exfalso
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    obtain ⟨pert, hK, hoff, hon⟩ := hpert x hx
    have hag : ∀ q, q ∈ trace P k → pert k q = k q := fun q hq =>
      hoff k q fun e => hn (e ▸ List.mem_map_of_mem hq)
    have h1 := hcor (pert k) (hK k hk) x hx
    have h2 := hcor k hk x hx
    rw [(run_agree P k (pert k) hag).1, h2] at h1
    exact hon k h1.symm

/-! ## Part C. Storage -/

/-- BladeOptimal.v `ask_all`: the non-adaptive program that asks every cell. -/
def ask_all {V A : Type} : List V → List A → prog V A (List A)
  | [], got => .Ret got.reverse
  | q :: cs, got => .Ask q fun a => ask_all cs (a :: got)

/-- BladeOptimal.v `ask_all_run`. -/
theorem ask_all_run {V A : Type} : ∀ (cells : List V) (got : List A) (k : V → A),
    run (ask_all cells got) k = got.reverse ++ cells.map k := by
  intro cells
  induction cells with
  | nil => intro got k; simp [ask_all, run]
  | cons q cs ih => intro got k; simp [ask_all, run, ih]

/-- BladeOptimal.v `ask_all_trace`. -/
theorem ask_all_trace {V A : Type} : ∀ (cells : List V) (got : List A) (k : V → A),
    trace (ask_all cells got) k = cells := by
  intro cells
  induction cells with
  | nil => intro got k; rfl
  | cons q cs ih => intro got k; simp [ask_all, trace, ih]

/-- BladeOptimal.v `orbit_storage_bound`: a store of opaque cells read through a fixed access
map obeys the same bound. -/
theorem orbit_storage_bound {V Cl X A : Type} (cls : V → Cl) (K : (V → A) → Prop)
    (args : X → V) (R : List X) (cells : List V) (acc : X → ℕ) (d : A) (k0 : V → A)
    (hk0 : K k0) (hnd : (R.map fun x => cls (args x)).Nodup)
    (hpert : ∀ x, x ∈ R → perturbable cls K args x)
    (hread : ∀ k, K k → ∀ x, x ∈ R → (cells.map k).getD (acc x) d = k (args x)) :
    R.length ≤ cells.length := by
  rw [← ask_all_trace cells [] k0]
  refine orbit_lower_bound cls K args (fun o x => o.getD (acc x) d) R (ask_all cells []) hnd
    hpert ?_ k0 hk0
  intro k hk x hx
  rw [ask_all_run]
  exact hread k hk x hx

/-! ## Part D. The full-symmetry nest -/

/-- BladeOptimal.v `insert`: insertion into a sorted list. -/
protected def insert (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: l => if x ≤ y then x :: y :: l else y :: Optimal.insert x l

/-- BladeOptimal.v `isort`: a canonical form for value tuples, insertion sort. -/
def isort : List ℕ → List ℕ
  | [] => []
  | x :: l => Optimal.insert x (isort l)

/-- Bridge: `insert` is Mathlib's `List.orderedInsert`. -/
theorem insert_eq_orderedInsert (x : ℕ) (l : List ℕ) :
    Optimal.insert x l = l.orderedInsert (· ≤ ·) x := by
  induction l with
  | nil => rw [Optimal.insert, List.orderedInsert_nil]
  | cons y l ih => rw [Optimal.insert, List.orderedInsert_cons, ih]

/-- Bridge: `isort` is Mathlib's `List.insertionSort`. -/
theorem isort_eq_insertionSort (l : List ℕ) : isort l = l.insertionSort (· ≤ ·) := by
  induction l with
  | nil => rw [isort, List.insertionSort_nil]
  | cons x l ih => rw [isort, List.insertionSort_cons, ih, insert_eq_orderedInsert]

/-- BladeOptimal.v `insert_perm`. -/
theorem insert_perm (x : ℕ) (l : List ℕ) : (x :: l).Perm (Optimal.insert x l) := by
  rw [insert_eq_orderedInsert]
  exact (List.perm_orderedInsert _ x l).symm

/-- BladeOptimal.v `isort_perm`. -/
theorem isort_perm (l : List ℕ) : l.Perm (isort l) := by
  rw [isort_eq_insertionSort]
  exact (List.perm_insertionSort _ l).symm

/-- BladeOptimal.v `isort_length`. -/
theorem isort_length (l : List ℕ) : (isort l).length = l.length :=
  (isort_perm l).length_eq.symm

/-- `isort` sorts. -/
theorem isort_pairwise (l : List ℕ) : (isort l).Pairwise (· ≤ ·) := by
  rw [isort_eq_insertionSort]
  exact List.pairwise_insertionSort _ l

/-- BladeOptimal.v `isort_respects`: the sorted list is a complete invariant of the orbit. -/
theorem isort_respects (l l' : List ℕ) (h : l.Perm l') : isort l = isort l' :=
  (((isort_perm l).symm.trans h).trans (isort_perm l')).eq_of_pairwise' (isort_pairwise l)
    (isort_pairwise l')

/-- BladeOptimal.v `insert_comm`. -/
theorem insert_comm (x y : ℕ) (l : List ℕ) :
    Optimal.insert x (Optimal.insert y l) = Optimal.insert y (Optimal.insert x l) := by
  induction l with
  | nil =>
    simp only [Optimal.insert]
    split_ifs <;> first | rfl | (exfalso; omega) | (rw [show x = y by omega])
  | cons a l ih =>
    simp only [Optimal.insert]
    split_ifs <;> simp only [Optimal.insert] <;> split_ifs <;>
      first
        | rfl
        | (exfalso; omega)
        | rw [ih]
        | rw [show x = y by omega]

/-- BladeOptimal.v `canonical_lb`. -/
theorem canonical_lb : ∀ (r l u : ℕ) (t : List ℕ), canonical r l u t → ∀ x, x ∈ t → l ≤ x := by
  intro r
  induction r with
  | zero =>
    intro l u t h x hx
    cases t with
    | nil => simp at hx
    | cons i t' => exact absurd h (by simp [canonical])
  | succ r ih =>
    intro l u t h x hx
    cases t with
    | nil => exact absurd h (by simp [canonical])
    | cons i t' =>
      obtain ⟨hb, hc⟩ := h
      rcases List.mem_cons.mp hx with rfl | hin
      · exact hb.1
      · exact hb.1.trans (ih i u t' hc x hin)

/-- A canonical index tuple is nondecreasing. -/
theorem canonical_pairwise : ∀ (r l u : ℕ) (t : List ℕ), canonical r l u t →
    t.Pairwise (· ≤ ·) := by
  intro r
  induction r with
  | zero =>
    intro l u t h
    cases t with
    | nil => exact List.Pairwise.nil
    | cons i t' => exact absurd h (by simp [canonical])
  | succ r ih =>
    intro l u t h
    cases t with
    | nil => exact absurd h (by simp [canonical])
    | cons i t' => exact List.pairwise_cons.mpr ⟨canonical_lb r i u t' h.2, ih i u t' h.2⟩

/-- BladeOptimal.v `isort_canonical`: a canonical index tuple is already sorted. -/
theorem isort_canonical (r l u : ℕ) (t : List ℕ) (h : canonical r l u t) : isort t = t :=
  (isort_eq_insertionSort t).trans (canonical_pairwise r l u t h).insertionSort_eq

/-- BladeOptimal.v `insert_canon`. -/
theorem insert_canon : ∀ (r l u : ℕ) (t : List ℕ) (x : ℕ), canonical r l u t → x < u →
    canonical (r + 1) (min l x) u (Optimal.insert x t) := by
  intro r
  induction r with
  | zero =>
    intro l u t x h hx
    cases t with
    | nil => exact ⟨⟨by omega, hx⟩, trivial⟩
    | cons i t' => exact absurd h (by simp [canonical])
  | succ r ih =>
    intro l u t x h hx
    cases t with
    | nil => exact absurd h (by simp [canonical])
    | cons i t' =>
      obtain ⟨hb, hc⟩ := h
      simp only [Optimal.insert]
      split_ifs with hle
      · exact ⟨⟨by omega, hx⟩, ⟨hle, hb.2⟩, hc⟩
      · have h' := ih i u t' x hc hx
        rw [Nat.min_eq_left (by omega)] at h'
        exact ⟨⟨by omega, hb.2⟩, h'⟩

/-- BladeOptimal.v `isort_canon_gen`. -/
theorem isort_canon_gen (l0 u : ℕ) (ix : List ℕ) (h : ∀ x, x ∈ ix → l0 ≤ x ∧ x < u) :
    canonical ix.length l0 u (isort ix) := by
  induction ix with
  | nil => trivial
  | cons a ix ih =>
    have ha := h a (by simp)
    have h' := insert_canon _ _ _ _ a (ih fun x hx => h x (by simp [hx])) ha.2
    rw [Nat.min_eq_left ha.1] at h'
    exact h'

/-- BladeOptimal.v `isort_canon`. -/
theorem isort_canon (n : ℕ) (ix : List ℕ) (h : ∀ x, x ∈ ix → x < n) :
    canonical ix.length 0 n (isort ix) :=
  isort_canon_gen 0 n ix fun x hx => ⟨Nat.zero_le x, h x hx⟩

/-- BladeOptimal.v `tab`: the first `r` values of a function tuple. -/
def tab (r : ℕ) (v : ℕ → ℕ) : List ℕ := (List.range' 0 r).map v

/-- `tab` has length `r`. -/
theorem tab_length (r : ℕ) (v : ℕ → ℕ) : (tab r v).length = r := by simp [tab]

/-- BladeOptimal.v `tab_nth`. -/
theorem tab_nth (l : List ℕ) (d : ℕ) :
    ((List.range' 0 l.length).map fun p => l.getD p d) = l := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range', List.getD_eq_getElem _ _ (by omega)]
  simp

/-- BladeOptimal.v `nth_tab`. -/
theorem nth_tab (r : ℕ) (v : ℕ → ℕ) (x : ℕ) (hx : x < r) : (tab r v).getD x 0 = v x := by
  rw [List.getD_eq_getElem _ _ (by rwa [tab_length])]
  simp [tab]

/-- BladeOptimal.v `map_inj_eq`. -/
theorem map_inj_eq (f : ℕ → ℕ) (hf : ∀ i j, f i = f j → i = j) (l l' : List ℕ)
    (h : l.map f = l'.map f) : l = l' :=
  List.map_injective_iff.mpr (fun i j => hf i j) h

/-- BladeOptimal.v `index_of`: the position of the first occurrence. It is `List.idxOf`. -/
abbrev index_of (t : List ℕ) (l : List (List ℕ)) : ℕ := l.idxOf t

/-- BladeOptimal.v `xindex`: `index_of` at any type with decidable equality. -/
abbrev xindex {X : Type} [DecidableEq X] (t : X) (l : List X) : ℕ := l.idxOf t

/-- BladeOptimal.v `nth_xindex`. -/
theorem nth_xindex {X B : Type} [DecidableEq X] (g : X → B) (d : B) (t : X) (l : List X)
    (h : t ∈ l) : (l.map g).getD (xindex t l) d = g t := by
  have hlt : l.idxOf t < l.length := List.idxOf_lt_length_of_mem h
  rw [List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map,
    List.getElem_idxOf hlt]

/-- BladeOptimal.v `nth_index_of`. -/
theorem nth_index_of {B : Type} (g : List ℕ → B) (d : B) (t : List ℕ) (l : List (List ℕ))
    (h : t ∈ l) : (l.map g).getD (index_of t l) d = g t := by
  have hlt : l.idxOf t < l.length := List.idxOf_lt_length_of_mem h
  rw [List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map,
    List.getElem_idxOf hlt]

/-- BladeOptimal.v `scls`: the class of a tuple, its sorted tabulation. -/
def scls (r : ℕ) (v : ℕ → ℕ) : List ℕ := isort (tab r v)

/-- BladeOptimal.v `Ksym`: the law class at `H = S_r`, local and invariant under every position
permutation. -/
def Ksym (r : ℕ) (f : (ℕ → ℕ) → ℕ) : Prop :=
  (∀ v v' : ℕ → ℕ, (∀ p, p < r → v p = v' p) → f v = f v') ∧
    (∀ s s', perm_pair r s s' → invariant_under f s)

/-- BladeOptimal.v `Kcls`: constant on classes. -/
def Kcls (r : ℕ) (f : (ℕ → ℕ) → ℕ) : Prop :=
  ∀ v v', scls r v = scls r v' → f v = f v'

/-- BladeOptimal.v `scls_local`. -/
theorem scls_local (r : ℕ) (v v' : ℕ → ℕ) (h : ∀ p, p < r → v p = v' p) :
    scls r v = scls r v' := by
  unfold scls tab
  congr 1
  refine List.map_congr_left fun a ha => h a ?_
  have := List.mem_range'_1.mp ha
  omega

/-- BladeOptimal.v `scls_perm`. -/
theorem scls_perm (r : ℕ) (s s' : ℕ → ℕ) (hp : perm_pair r s s') (v : ℕ → ℕ) :
    scls r (fun p => v (s p)) = scls r v := by
  refine isort_respects _ _ ?_
  have h : tab r (fun p => v (s p)) = ((List.range' 0 r).map s).map v := by
    rw [tab, List.map_map]
    rfl
  rw [h]
  exact (map_s_perm r s s' hp).map v

/-- BladeOptimal.v `Kcls_Ksym`. -/
theorem Kcls_Ksym (r : ℕ) (f : (ℕ → ℕ) → ℕ) (h : Kcls r f) : Ksym r f :=
  ⟨fun v v' hv => h v v' (scls_local r v v' hv), fun s s' hp v => h _ _ (scls_perm r s s' hp v)⟩

/-- Two tabulations that are permutations of each other differ by a position permutation with a
two-sided inverse. -/
theorem perm_pair_of_perm (r : ℕ) (v v' : ℕ → ℕ) (h : (tab r v).Perm (tab r v')) :
    ∃ g g', perm_pair r g g' ∧ ∀ p, p < r → v p = v' (g p) := by
  have hof : ∀ w : ℕ → ℕ, tab r w = List.ofFn fun i : Fin r => w i := by
    intro w
    refine List.ext_getElem (by simp [tab]) fun i h1 h2 => ?_
    simp [tab]
  rw [hof, hof] at h
  let f : Fin r → ℕ := fun i => v i
  let f' : Fin r → ℕ := fun i => v' i
  have hs : f ∘ Tuple.sort f = f' ∘ Tuple.sort f' :=
    List.ofFn_injective <|
      ((((Tuple.sort f).ofFn_comp_perm f).trans h).trans
        ((Tuple.sort f').ofFn_comp_perm f').symm).eq_of_pairwise'
        (List.sortedLE_ofFn_iff.mpr (Tuple.monotone_sort f)).pairwise
        (List.sortedLE_ofFn_iff.mpr (Tuple.monotone_sort f')).pairwise
  let σ : Equiv.Perm (Fin r) := (Tuple.sort f).symm.trans (Tuple.sort f')
  have hσ : f = f' ∘ σ := by
    funext i
    simpa [σ] using congrFun hs ((Tuple.sort f).symm i)
  refine ⟨fun p => if hp : p < r then σ ⟨p, hp⟩ else p,
    fun p => if hp : p < r then σ.symm ⟨p, hp⟩ else p, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p hp; simp [hp]
  · intro p hp; simp [hp]
  · intro p hp; simp [hp]
  · intro p hp; simp [hp]
  · intro p hp
    simpa [hp, f, f'] using congrFun hσ ⟨p, hp⟩

/-- BladeOptimal.v `Ksym_Kcls`: the converse, where a list permutation becomes a position
permutation. -/
theorem Ksym_Kcls (r : ℕ) (f : (ℕ → ℕ) → ℕ) (h : Ksym r f) : Kcls r f := by
  obtain ⟨hloc, hinv⟩ := h
  intro v v' e
  have hp : (tab r v).Perm (tab r v') :=
    ((isort_perm _).trans (List.Perm.of_eq e)).trans (isort_perm _).symm
  obtain ⟨g, g', hg, hgv⟩ := perm_pair_of_perm r v v' hp
  exact (hloc v (fun p => v' (g p)) hgv).trans (hinv g g' hg v')

/-- BladeOptimal.v `argsOf`: the value tuple at an index tuple, one array in every position. -/
def argsOf (dat : ℕ → ℕ) (ix : List ℕ) : ℕ → ℕ := fun p => dat (ix.getD p 0)

/-- BladeOptimal.v `argsOf_is_Out`: `argsOf` is the call site of `Blade.Lowering.Out` with one
array in every position. -/
theorem argsOf_is_Out (dat : ℕ → ℕ) (f : (ℕ → ℕ) → ℕ) (ix : List ℕ) :
    f (argsOf dat ix) = Out f (fun _ => 0) (fun _ i => dat i) (fun p => ix.getD p 0) := rfl

/-- BladeOptimal.v `tab_argsOf`. -/
theorem tab_argsOf (r : ℕ) (dat : ℕ → ℕ) (ix : List ℕ) (hl : ix.length = r) :
    tab r (argsOf dat ix) = ix.map dat := by
  subst hl
  conv_rhs => rw [← tab_nth ix 0, List.map_map]
  rfl

/-- BladeOptimal.v `scls_args_sorted`. -/
theorem scls_args_sorted (r : ℕ) (dat : ℕ → ℕ) (ix : List ℕ) (hl : ix.length = r) :
    scls r (argsOf dat (isort ix)) = scls r (argsOf dat ix) := by
  unfold scls
  rw [tab_argsOf r dat _ (by rw [isort_length, hl]), tab_argsOf r dat ix hl]
  exact isort_respects _ _ ((isort_perm ix).symm.map dat)

/-- `isort` separates lists up to permutation. -/
theorem perm_of_isort_eq (l l' : List ℕ) (h : isort l = isort l') : l.Perm l' :=
  ((isort_perm l).trans (List.Perm.of_eq h)).trans (isort_perm l').symm

/-- BladeOptimal.v `perm_map_inj`. -/
theorem perm_map_inj (f : ℕ → ℕ) (hf : ∀ i j, f i = f j → i = j) (l l' : List ℕ)
    (h : (l.map f).Perm (l'.map f)) : l.Perm l' :=
  (List.map_perm_map_iff fun i j => hf i j).mp h

/-- BladeOptimal.v `canon_perm_eq`: two canonical tuples that are permutations of each other are
equal. -/
theorem canon_perm_eq (r l u : ℕ) (t t' : List ℕ) (h : canonical r l u t)
    (h' : canonical r l u t') (hp : t.Perm t') : t = t' := by
  rw [← isort_canonical r l u t h, ← isort_canonical r l u t' h']
  exact isort_respects _ _ hp

/-- BladeOptimal.v `scls_args_inj`: distinct canonical cells have distinct classes. -/
theorem scls_args_inj (r : ℕ) (dat : ℕ → ℕ) (dat_inj : ∀ i j, dat i = dat j → i = j)
    (n : ℕ) (ix iy : List ℕ) (hx : canonical r 0 n ix) (hy : canonical r 0 n iy)
    (e : scls r (argsOf dat ix) = scls r (argsOf dat iy)) : ix = iy := by
  unfold scls at e
  rw [tab_argsOf r dat ix (canonical_length r 0 n ix hx),
    tab_argsOf r dat iy (canonical_length r 0 n iy hy)] at e
  exact canon_perm_eq r 0 n ix iy hx hy (perm_map_inj dat dat_inj ix iy (perm_of_isort_eq _ _ e))

/-- Every class of `Ksym` can be moved alone, whatever the argument map. -/
theorem Ksym_perturbable {X : Type} (r : ℕ) (args : X → ℕ → ℕ) (x : X) :
    perturbable (scls r) (Ksym r) args x := by
  refine ⟨fun k v => if scls r v = scls r (args x) then k v + 1 else k v, ?_, ?_, ?_⟩
  · intro k hk
    refine Kcls_Ksym r _ fun v v' e => ?_
    simp only [e, Ksym_Kcls r k hk v v' e]
  · intro k v hne
    simp [hne]
  · intro k
    simp

/-- BladeOptimal.v `sym_perturbable`. -/
theorem sym_perturbable (r : ℕ) (dat : ℕ → ℕ) (x : List ℕ) :
    perturbable (scls r) (Ksym r) (argsOf dat) x :=
  Ksym_perturbable r (argsOf dat) x

/-- The classes of the canonical cells are pairwise distinct. -/
theorem canonical_classes_nodup (r : ℕ) (dat : ℕ → ℕ) (dat_inj : ∀ i j, dat i = dat j → i = j)
    (n : ℕ) : ((enum r 0 n).map fun x => scls r (argsOf dat x)).Nodup :=
  (enum_NoDup r 0 n).map_on fun x hx y hy e =>
    scls_args_inj r dat dat_inj n x y (enum_sound _ _ _ _ hx) (enum_sound _ _ _ _ hy) e

/-- BladeOptimal.v `sym_nest_lower_bound` (T1): any program correct on the canonical cells for
every kernel in the law class asks at least `C(n + r - 1, r)` questions. -/
theorem sym_nest_lower_bound (r : ℕ) (dat : ℕ → ℕ) (dat_inj : ∀ i j, dat i = dat j → i = j)
    (n : ℕ) {O : Type} (out : O → List ℕ → ℕ) (P : prog (ℕ → ℕ) ℕ O)
    (hcor : ∀ f, Ksym r f → ∀ ix, canonical r 0 n ix → out (run P f) ix = f (argsOf dat ix))
    (f : (ℕ → ℕ) → ℕ) (hf : Ksym r f) : C (n + r - 1) r ≤ (trace P f).length := by
  rw [← storage_cardinality]
  exact orbit_lower_bound (scls r) (Ksym r) (argsOf dat) out (enum r 0 n) P
    (canonical_classes_nodup r dat dat_inj n) (fun x _ => sym_perturbable r dat x)
    (fun k hk x hx => hcor k hk x (enum_sound _ _ _ _ hx)) f hf

/-- BladeOptimal.v `sym_nest_storage_bound` (T1'): the same count bounds any opaque-cell
store. -/
theorem sym_nest_storage_bound (r : ℕ) (dat : ℕ → ℕ) (dat_inj : ∀ i j, dat i = dat j → i = j)
    (n : ℕ) (cells : List (ℕ → ℕ)) (acc : List ℕ → ℕ)
    (hread : ∀ f, Ksym r f → ∀ ix, canonical r 0 n ix →
      (cells.map f).getD (acc ix) 0 = f (argsOf dat ix)) :
    C (n + r - 1) r ≤ cells.length := by
  rw [← storage_cardinality]
  exact orbit_storage_bound (scls r) (Ksym r) (argsOf dat) (enum r 0 n) cells acc 0 (fun _ => 0)
    (Kcls_Ksym r _ fun _ _ _ => rfl) (canonical_classes_nodup r dat dat_inj n)
    (fun x _ => sym_perturbable r dat x)
    (fun k hk x hx => hread k hk x (enum_sound _ _ _ _ hx))

/-- BladeOptimal.v `sym_prog`: ask every canonical cell. -/
def sym_prog (r : ℕ) (dat : ℕ → ℕ) (n : ℕ) : prog (ℕ → ℕ) ℕ (List ℕ) :=
  ask_all ((enum r 0 n).map (argsOf dat)) []

/-- BladeOptimal.v `sym_out`: read a cell by sorting its index tuple. -/
def sym_out (r n : ℕ) (o ix : List ℕ) : ℕ := o.getD (index_of (isort ix) (enum r 0 n)) 0

/-- BladeOptimal.v `sym_nest_attained` (T2): the canonical enumeration attains the bound and
answers every cell of the dense index space. -/
theorem sym_nest_attained (r : ℕ) (dat : ℕ → ℕ) (n : ℕ) :
    (∀ f, Ksym r f → ∀ ix : List ℕ, ix.length = r → (∀ x, x ∈ ix → x < n) →
        sym_out r n (run (sym_prog r dat n) f) ix = f (argsOf dat ix)) ∧
      (∀ f, (trace (sym_prog r dat n) f).length = C (n + r - 1) r) := by
  constructor
  · intro f hf ix hl hb
    unfold sym_out sym_prog
    rw [ask_all_run, List.reverse_nil, List.nil_append, List.map_map]
    have hin : isort ix ∈ enum r 0 n :=
      enum_complete _ _ _ _ (hl ▸ isort_canon n ix hb)
    refine (nth_index_of (f ∘ argsOf dat) 0 _ _ hin).trans ?_
    exact Ksym_Kcls r f hf _ _ (scls_args_sorted r dat ix hl)
  · intro f
    rw [sym_prog, ask_all_trace, List.length_map, storage_cardinality]

/-- BladeOptimal.v `uniform_optimality_sym`: no correct program asks fewer questions than the
canonical enumeration. -/
theorem uniform_optimality_sym (r : ℕ) (dat : ℕ → ℕ) (dat_inj : ∀ i j, dat i = dat j → i = j)
    (n : ℕ) {O : Type} (out : O → List ℕ → ℕ) (P : prog (ℕ → ℕ) ℕ O)
    (hcor : ∀ f, Ksym r f → ∀ ix, canonical r 0 n ix → out (run P f) ix = f (argsOf dat ix))
    (f : (ℕ → ℕ) → ℕ) (hf : Ksym r f) :
    (trace (sym_prog r dat n) f).length ≤ (trace P f).length := by
  rw [(sym_nest_attained r dat n).2 f]
  exact sym_nest_lower_bound r dat dat_inj n out P hcor f hf

/-- BladeOptimal.v `nongeneric_data_beats_bound`: with a constant array every cell is the same
query, so one question beats the orbit count. -/
theorem nongeneric_data_beats_bound :
    ∃ P : prog (ℕ → ℕ) ℕ ℕ,
      (∀ (f : (ℕ → ℕ) → ℕ) (ix : List ℕ), run P f = f (argsOf (fun _ => 0) ix)) ∧
      (∀ f, (trace P f).length = 1) ∧
      1 < C (3 + 2 - 1) 2 :=
  ⟨.Ask (fun _ => 0) fun a => .Ret a, fun _ _ => rfl, fun _ => rfl, by decide⟩

/-! ## Part E. The signed case at `r = 2` -/

/-- BladeOptimal.v `spairs`: the strict pairs `i < j < n`. -/
def spairs : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n + 1 => spairs n ++ (List.range' 0 n).map fun i => (i, n)

/-- BladeOptimal.v `spairs_length`. -/
theorem spairs_length (n : ℕ) : (spairs n).length = C n 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [C] at ih ⊢
    rw [spairs, List.length_append, List.length_map, List.length_range', ih,
      Nat.choose_succ_succ' n 1, Nat.choose_one_right, Nat.add_comm]

/-- BladeOptimal.v `spairs_in`. -/
theorem spairs_in (n i j : ℕ) : (i, j) ∈ spairs n ↔ i < j ∧ j < n := by
  induction n with
  | zero => simp [spairs]
  | succ n ih =>
    simp only [spairs, List.mem_append, ih, List.mem_map, List.mem_range'_1, Prod.mk.injEq]
    constructor
    · rintro (h | ⟨x, hx, rfl, rfl⟩) <;> omega
    · intro h
      by_cases e : j = n
      · exact Or.inr ⟨i, by omega, rfl, e.symm⟩
      · exact Or.inl (by omega)

/-- BladeOptimal.v `spairs_NoDup`. -/
theorem spairs_NoDup (n : ℕ) : (spairs n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [spairs]
    refine List.nodup_append'.mpr ⟨ih, ?_, ?_⟩
    · exact List.Nodup.map (fun x y e => (Prod.mk.inj e).1) List.nodup_range'
    · rintro ⟨i, j⟩ h1 h2
      have := (spairs_in n i j).mp h1
      obtain ⟨x, _, e⟩ := List.mem_map.mp h2
      have := (Prod.mk.inj e).2
      omega

/-- BladeOptimal.v `acls`: the class of a value pair. -/
def acls (v : ℕ → ℕ) : List ℕ := isort [v 0, v 1]

/-- BladeOptimal.v `Kanti`: the sign-tracked law class at `r = 2`. -/
def Kanti (f : (ℕ → ℕ) → ℤ) : Prop :=
  (∀ v v' : ℕ → ℕ, v 0 = v' 0 → v 1 = v' 1 → f v = f v') ∧
    antiinvariant_under f (fun z => -z) swap

/-- BladeOptimal.v `pargs`. -/
def pargs (dat : ℕ → ℕ) (x : ℕ × ℕ) : ℕ → ℕ := fun p => dat ([x.1, x.2].getD p 0)

/-- BladeOptimal.v `sigma`: the orientation of a value pair. -/
def sigma (v : ℕ → ℕ) : ℤ := if v 0 < v 1 then 1 else if v 1 < v 0 then -1 else 0

/-- BladeOptimal.v `acls_swap`. -/
theorem acls_swap (v : ℕ → ℕ) : acls (fun p => v (swap p)) = acls v :=
  isort_respects _ _ (List.Perm.swap _ _ _)

/-- BladeOptimal.v `sigma_swap`. -/
theorem sigma_swap (v : ℕ → ℕ) : sigma (fun p => v (swap p)) = -sigma v := by
  simp only [sigma, swap]
  split_ifs <;> first | rfl | omega

/-- BladeOptimal.v `anti_perturbable`: a strict pair's class can be coherently oriented. -/
theorem anti_perturbable (dat : ℕ → ℕ) (dat_inj : ∀ i j, dat i = dat j → i = j)
    (x : ℕ × ℕ) (hlt : x.1 < x.2) : perturbable acls Kanti (pargs dat) x := by
  refine ⟨fun k v => k v + if acls v = acls (pargs dat x) then sigma v else 0, ?_, ?_, ?_⟩
  · rintro k ⟨hloc, hanti⟩
    refine ⟨fun v v' e0 e1 => ?_, fun v => ?_⟩
    · simp only [acls, sigma, e0, e1, hloc v v' e0 e1]
      rfl
    · simp only [acls_swap, sigma_swap, hanti v]
      split_ifs <;> omega
  · intro k v hne
    simp [hne]
  · intro k
    have hne : dat x.1 ≠ dat x.2 := fun e => by have := dat_inj _ _ e; omega
    have hs : sigma (pargs dat x) ≠ 0 := by
      have h0 : pargs dat x 0 = dat x.1 := rfl
      have h1 : pargs dat x 1 = dat x.2 := rfl
      simp only [sigma, h0, h1]
      split_ifs <;> omega
    simpa using hs

/-- BladeOptimal.v `acls_pargs_inj`. -/
theorem acls_pargs_inj (dat : ℕ → ℕ) (dat_inj : ∀ i j, dat i = dat j → i = j) (n : ℕ)
    (x y : ℕ × ℕ) (hx : x ∈ spairs n) (hy : y ∈ spairs n)
    (e : acls (pargs dat x) = acls (pargs dat y)) : x = y := by
  obtain ⟨i, j⟩ := x
  obtain ⟨i', j'⟩ := y
  have hx' := (spairs_in n i j).mp hx
  have hy' := (spairs_in n i' j').mp hy
  have hp : [i, j].Perm [i', j'] := perm_map_inj dat dat_inj _ _ (perm_of_isort_eq _ _ e)
  have h : [i, j] = [i', j'] :=
    canon_perm_eq 2 0 n _ _ ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
      ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩ hp
  simp only [List.cons.injEq, and_true] at h
  rw [h.1, h.2]

/-- BladeOptimal.v `antisym_lower_bound` (T1, signed): `C(n, 2)` queries are forced. -/
theorem antisym_lower_bound (dat : ℕ → ℕ) (dat_inj : ∀ i j, dat i = dat j → i = j) (n : ℕ)
    {O : Type} (out : O → ℕ × ℕ → ℤ) (P : prog (ℕ → ℕ) ℤ O)
    (hcor : ∀ f, Kanti f → ∀ x, x ∈ spairs n → out (run P f) x = f (pargs dat x))
    (f : (ℕ → ℕ) → ℤ) (hf : Kanti f) : C n 2 ≤ (trace P f).length := by
  rw [← spairs_length]
  refine orbit_lower_bound acls Kanti (pargs dat) out (spairs n) P
    ((spairs_NoDup n).map_on fun x hx y hy e => acls_pargs_inj dat dat_inj n x y hx hy e)
    ?_ hcor f hf
  rintro ⟨i, j⟩ hx
  exact anti_perturbable dat dat_inj _ ((spairs_in n i j).mp hx).1

/-- BladeOptimal.v `antisym_diagonal_forced_zero`: every kernel in the class vanishes on the
diagonal. -/
theorem antisym_diagonal_forced_zero (dat : ℕ → ℕ) (f : (ℕ → ℕ) → ℤ) (hf : Kanti f) (i : ℕ) :
    f (pargs dat (i, i)) = 0 := by
  obtain ⟨hloc, hanti⟩ := hf
  have h := hanti (pargs dat (i, i))
  rw [hloc (fun p => pargs dat (i, i) (swap p)) (pargs dat (i, i)) rfl rfl] at h
  change _ = -_ at h
  omega

/-- BladeOptimal.v `anti_prog`: ask every strict pair. -/
def anti_prog (dat : ℕ → ℕ) (n : ℕ) : prog (ℕ → ℕ) ℤ (List ℤ) :=
  ask_all ((spairs n).map (pargs dat)) []

/-- BladeOptimal.v `anti_out`: mirrored cells are negated, the diagonal is zero. -/
def anti_out (n : ℕ) (o : List ℤ) (x : ℕ × ℕ) : ℤ :=
  if x.1 < x.2 then o.getD (xindex x (spairs n)) 0
  else if x.2 < x.1 then -o.getD (xindex (x.2, x.1) (spairs n)) 0
  else 0

/-- BladeOptimal.v `antisym_attained` (T2, signed): the strict enumeration attains the bound and
serves every cell of the dense square. -/
theorem antisym_attained (dat : ℕ → ℕ) (n : ℕ) :
    (∀ f, Kanti f → ∀ i j, i < n → j < n →
        anti_out n (run (anti_prog dat n) f) (i, j) = f (pargs dat (i, j))) ∧
      (∀ f, (trace (anti_prog dat n) f).length = C n 2) := by
  constructor
  · intro f hf i j hi hj
    unfold anti_out anti_prog
    rw [ask_all_run, List.reverse_nil, List.nil_append, List.map_map]
    split_ifs with h1 h2
    · exact nth_xindex (f ∘ pargs dat) 0 (i, j) _ ((spairs_in n i j).mpr ⟨h1, hj⟩)
    · have hr := nth_xindex (f ∘ pargs dat) 0 (j, i) _ ((spairs_in n j i).mpr ⟨h2, hi⟩)
      have ha := hf.2 (pargs dat (i, j))
      rw [hf.1 (fun p => pargs dat (i, j) (swap p)) (pargs dat (j, i)) rfl rfl] at ha
      change _ = -_ at ha
      simp only [Function.comp_apply] at hr
      rw [hr]
      omega
    · obtain rfl : i = j := by simp only at h1 h2; omega
      exact (antisym_diagonal_forced_zero dat f hf i).symm
  · intro f
    rw [anti_prog, ask_all_trace, List.length_map, spairs_length]

/-! ## Part F. `H ∩ Stab` proper: a symmetric kernel over several arrays -/

/-- BladeOptimal.v `canonical_ub`. -/
theorem canonical_ub : ∀ (r l u : ℕ) (t : List ℕ), canonical r l u t → ∀ x, x ∈ t → x < u := by
  intro r
  induction r with
  | zero =>
    intro l u t h x hx
    cases t with
    | nil => simp at hx
    | cons i t' => exact absurd h (by simp [canonical])
  | succ r ih =>
    intro l u t h x hx
    cases t with
    | nil => exact absurd h (by simp [canonical])
    | cons i t' =>
      rcases List.mem_cons.mp hx with rfl | hin
      · exact h.1.2
      · exact ih i u t' h.2 x hin

/-- BladeOptimal.v `canonical_weaken`. -/
theorem canonical_weaken (r l l0 u : ℕ) (t : List ℕ) (h : canonical r l u t) (hl : l0 ≤ l) :
    canonical r l0 u t := by
  cases r with
  | zero =>
    cases t with
    | nil => trivial
    | cons i t' => exact absurd h (by simp [canonical])
  | succ r =>
    cases t with
    | nil => exact absurd h (by simp [canonical])
    | cons i t' => exact ⟨⟨hl.trans h.1.1, h.1.2⟩, h.2⟩

/-- BladeOptimal.v `arity`: the total rank of a shape. -/
def arity (s : Blade.DMWF.Shape) : ℕ := lsum (s.map IxRec.ix_r)

/-- BladeOptimal.v `svals`: the value tuple at a cell; block `j` reads array `j`. -/
def svals (D : ℕ → ℕ → ℕ) : ℕ → Blade.DMWF.Shape → List ℕ → List ℕ
  | _, [], _ => []
  | j, c :: s, t => (t.take c.ix_r).map (D j) ++ svals D (j + 1) s (t.drop c.ix_r)

/-- BladeOptimal.v `shargs`. -/
def shargs (D : ℕ → ℕ → ℕ) (s : Blade.DMWF.Shape) (t : List ℕ) : ℕ → ℕ :=
  fun p => (svals D 0 s t).getD p 0

/-- BladeOptimal.v `sdense`: a dense cell; block lengths and per-block bounds, nothing
sorted. -/
def sdense : Blade.DMWF.Shape → List ℕ → Prop
  | [], _ => True
  | c :: s, t => (t.take c.ix_r).length = c.ix_r ∧
      (∀ x, x ∈ t.take c.ix_r → c.ix_l ≤ x ∧ x < c.ix_u) ∧ sdense s (t.drop c.ix_r)

/-- BladeOptimal.v `svals_cons`. -/
theorem svals_cons (D : ℕ → ℕ → ℕ) (j : ℕ) (c : IxRec) (s : Blade.DMWF.Shape) (t1 t2 : List ℕ)
    (hl : t1.length = c.ix_r) :
    svals D j (c :: s) (t1 ++ t2) = t1.map (D j) ++ svals D (j + 1) s t2 := by
  simp only [svals, ← hl, List.take_left, List.drop_left]

/-- BladeOptimal.v `svals_grp`. -/
theorem svals_grp (D : ℕ → ℕ → ℕ) (grp : ℕ → ℕ) (grp_D : ∀ a i, grp (D a i) = a) :
    ∀ (s : Blade.DMWF.Shape) (j : ℕ) (t : List ℕ) (x : ℕ), x ∈ svals D j s t → j ≤ grp x := by
  intro s
  induction s with
  | nil => intro j t x hx; simp [svals] at hx
  | cons c s ih =>
    intro j t x hx
    simp only [svals, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨i, _, rfl⟩ | hx
    · exact (grp_D j i).ge
    · have := ih _ _ _ hx
      omega

/-- BladeOptimal.v `svals_length`. -/
theorem svals_length (D : ℕ → ℕ → ℕ) : ∀ (s : Blade.DMWF.Shape) (j : ℕ) (t : List ℕ),
    sdense s t → (svals D j s t).length = arity s := by
  intro s
  induction s with
  | nil => intro j t _; rfl
  | cons c s ih =>
    intro j t hd
    obtain ⟨hl, _, hd⟩ := hd
    rw [svals, List.length_append, List.length_map, hl, ih _ _ hd]
    simp [arity, lsum]

/-- BladeOptimal.v `enumShape_dense`. -/
theorem enumShape_dense : ∀ (s : Blade.DMWF.Shape) (t : List ℕ), t ∈ enumShape s →
    sdense s t := by
  intro s
  induction s with
  | nil => intro t _; trivial
  | cons c s ih =>
    intro t ht
    obtain ⟨t1, t2, rfl, h1, h2⟩ := enumShape_cons_inv c s t ht
    have hl : t1.length = c.ix_r := enum_elem_length _ _ _ _ h1
    have hc := enum_sound _ _ _ _ h1
    simp only [sdense, ← hl, List.take_left, List.drop_left]
    refine ⟨trivial, fun x hx => ⟨canonical_lb _ _ _ _ hc x hx, canonical_ub _ _ _ _ hc x hx⟩,
      ih t2 h2⟩

/-- BladeOptimal.v `svals_separate`: separation across blocks. Generic data remembers its array,
so a permutation of the whole value tuple restricts to one per block. -/
theorem svals_separate (D : ℕ → ℕ → ℕ) (grp : ℕ → ℕ) (grp_D : ∀ a i, grp (D a i) = a)
    (D_inj : ∀ a i j, D a i = D a j → i = j) :
    ∀ (s : Blade.DMWF.Shape) (j : ℕ) (t t' : List ℕ), t ∈ enumShape s → t' ∈ enumShape s →
      (svals D j s t).Perm (svals D j s t') → t = t' := by
  intro s
  induction s with
  | nil =>
    intro j t t' ht ht' _
    simp only [enumShape, List.mem_singleton] at ht ht'
    rw [ht, ht']
  | cons c s ih =>
    intro j t t' ht ht' hp
    obtain ⟨t1, t2, rfl, h1, h2⟩ := enumShape_cons_inv c s t ht
    obtain ⟨t1', t2', rfl, h1', h2'⟩ := enumShape_cons_inv c s t' ht'
    rw [svals_cons D j c s t1 t2 (enum_elem_length _ _ _ _ h1),
      svals_cons D j c s t1' t2' (enum_elem_length _ _ _ _ h1')] at hp
    have hin : ∀ (tt : List ℕ) (x : ℕ), x ∈ tt.map (D j) → grp x = j := by
      intro tt x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact grp_D j i
    have hout : ∀ (tt : List ℕ) (x : ℕ), x ∈ svals D (j + 1) s tt → grp x ≠ j := by
      intro tt x hx
      have := svals_grp D grp grp_D _ _ _ _ hx
      omega
    have a1 : ∀ tt : List ℕ, (tt.map (D j)).filter (fun x => decide (grp x = j)) =
        tt.map (D j) := fun tt =>
      List.filter_eq_self.mpr fun x hx => by simpa using hin tt x hx
    have a2 : ∀ tt : List ℕ, (tt.map (D j)).filter (fun x => !decide (grp x = j)) = [] := fun tt =>
      List.filter_eq_nil_iff.mpr fun x hx => by simpa using hin tt x hx
    have a3 : ∀ tt : List ℕ, (svals D (j + 1) s tt).filter (fun x => decide (grp x = j)) = [] :=
      fun tt => List.filter_eq_nil_iff.mpr fun x hx => by simpa using hout tt x hx
    have a4 : ∀ tt : List ℕ, (svals D (j + 1) s tt).filter (fun x => !decide (grp x = j)) =
        svals D (j + 1) s tt := fun tt =>
      List.filter_eq_self.mpr fun x hx => by simpa using hout tt x hx
    have hf1 := hp.filter fun x => decide (grp x = j)
    have hf2 := hp.filter fun x => !decide (grp x = j)
    rw [List.filter_append, List.filter_append, a1, a1, a3, a3, List.append_nil,
      List.append_nil] at hf1
    rw [List.filter_append, List.filter_append, a2, a2, a4, a4, List.nil_append,
      List.nil_append] at hf2
    rw [canon_perm_eq _ _ _ _ _ (enum_sound _ _ _ _ h1) (enum_sound _ _ _ _ h1')
      (perm_map_inj (D j) (D_inj j) _ _ hf1), ih (j + 1) t2 t2' h2 h2' hf2]

/-- BladeOptimal.v `scls_shargs`. -/
theorem scls_shargs (D : ℕ → ℕ → ℕ) (s : Blade.DMWF.Shape) (t : List ℕ) (hd : sdense s t) :
    scls (arity s) (shargs D s t) = isort (svals D 0 s t) := by
  unfold scls tab shargs
  rw [← svals_length D s 0 t hd, tab_nth]

/-- BladeOptimal.v `scls_shargs_inj`. -/
theorem scls_shargs_inj (D : ℕ → ℕ → ℕ) (grp : ℕ → ℕ) (grp_D : ∀ a i, grp (D a i) = a)
    (D_inj : ∀ a i j, D a i = D a j → i = j) (s : Blade.DMWF.Shape) (t t' : List ℕ)
    (ht : t ∈ enumShape s) (ht' : t' ∈ enumShape s)
    (e : scls (arity s) (shargs D s t) = scls (arity s) (shargs D s t')) : t = t' := by
  rw [scls_shargs D s t (enumShape_dense s t ht), scls_shargs D s t' (enumShape_dense s t' ht')]
    at e
  exact svals_separate D grp grp_D D_inj s 0 t t' ht ht' (perm_of_isort_eq _ _ e)

/-- BladeOptimal.v `young_perturbable`. -/
theorem young_perturbable (D : ℕ → ℕ → ℕ) (s : Blade.DMWF.Shape) (x : List ℕ) :
    perturbable (scls (arity s)) (Ksym (arity s)) (shargs D s) x :=
  Ksym_perturbable (arity s) (shargs D s) x

/-- BladeOptimal.v `young_nest_lower_bound` (T1 at `G = S_R ∩ Stab`): the product of the
per-block multiset counts is forced. -/
theorem young_nest_lower_bound (D : ℕ → ℕ → ℕ) (grp : ℕ → ℕ) (grp_D : ∀ a i, grp (D a i) = a)
    (D_inj : ∀ a i j, D a i = D a j → i = j) (s : Blade.DMWF.Shape) {O : Type}
    (out : O → List ℕ → ℕ) (P : prog (ℕ → ℕ) ℕ O)
    (hcor : ∀ f, Ksym (arity s) f → ∀ t, t ∈ enumShape s → out (run P f) t = f (shargs D s t))
    (f : (ℕ → ℕ) → ℕ) (hf : Ksym (arity s) f) : shapeCard s ≤ (trace P f).length := by
  rw [shapeCard_is_length]
  exact orbit_lower_bound (scls (arity s)) (Ksym (arity s)) (shargs D s) out (enumShape s) P
    ((enumShape_NoDup s).map_on fun x hx y hy e =>
      scls_shargs_inj D grp grp_D D_inj s x y hx hy e)
    (fun x _ => young_perturbable D s x) hcor f hf

/-- BladeOptimal.v `scanon`: canonicalize block by block. -/
def scanon : Blade.DMWF.Shape → List ℕ → List ℕ
  | [], _ => []
  | c :: s, t => isort (t.take c.ix_r) ++ scanon s (t.drop c.ix_r)

/-- BladeOptimal.v `scanon_in`. -/
theorem scanon_in : ∀ (s : Blade.DMWF.Shape) (t : List ℕ), sdense s t →
    scanon s t ∈ enumShape s := by
  intro s
  induction s with
  | nil => intro t _; simp [scanon, enumShape]
  | cons c s ih =>
    intro t hd
    obtain ⟨hl, hb, hd⟩ := hd
    refine enumShape_cons_intro c s _ _ (enum_complete _ _ _ _ ?_) (ih _ hd)
    have h := isort_canon_gen c.ix_l c.ix_u _ hb
    rwa [hl] at h

/-- BladeOptimal.v `scanon_vals`. -/
theorem scanon_vals (D : ℕ → ℕ → ℕ) : ∀ (s : Blade.DMWF.Shape) (j : ℕ) (t : List ℕ),
    sdense s t → (svals D j s (scanon s t)).Perm (svals D j s t) := by
  intro s
  induction s with
  | nil => intro j t _; exact List.Perm.refl _
  | cons c s ih =>
    intro j t hd
    obtain ⟨hl, _, hd⟩ := hd
    rw [scanon, svals_cons D j c s _ _ (by rw [isort_length, hl]), svals]
    exact ((isort_perm _).symm.map _).append (ih _ _ hd)

/-- BladeOptimal.v `young_prog`. -/
def young_prog (D : ℕ → ℕ → ℕ) (s : Blade.DMWF.Shape) : prog (ℕ → ℕ) ℕ (List ℕ) :=
  ask_all ((enumShape s).map (shargs D s)) []

/-- BladeOptimal.v `young_out`. -/
def young_out (s : Blade.DMWF.Shape) (o t : List ℕ) : ℕ :=
  o.getD (index_of (scanon s t) (enumShape s)) 0

/-- BladeOptimal.v `young_nest_attained` (T2 at `G = S_R ∩ Stab`). -/
theorem young_nest_attained (D : ℕ → ℕ → ℕ) (s : Blade.DMWF.Shape) :
    (∀ f, Ksym (arity s) f → ∀ t, sdense s t →
        young_out s (run (young_prog D s) f) t = f (shargs D s t)) ∧
      (∀ f, (trace (young_prog D s) f).length = shapeCard s) := by
  constructor
  · intro f hf t hd
    unfold young_out young_prog
    rw [ask_all_run, List.reverse_nil, List.nil_append, List.map_map]
    have hin := scanon_in s t hd
    refine (nth_index_of (f ∘ shargs D s) 0 _ _ hin).trans ?_
    refine Ksym_Kcls (arity s) f hf _ _ ?_
    rw [scls_shargs D s _ (enumShape_dense s _ hin), scls_shargs D s t hd]
    exact isort_respects _ _ (scanon_vals D s 0 t hd)
  · intro f
    rw [young_prog, ask_all_trace, List.length_map, shapeCard_is_length]

/-- BladeOptimal.v `uniform_optimality_young`: uniform optimality at `G = H ∩ Stab`. -/
theorem uniform_optimality_young (D : ℕ → ℕ → ℕ) (grp : ℕ → ℕ) (grp_D : ∀ a i, grp (D a i) = a)
    (D_inj : ∀ a i j, D a i = D a j → i = j) (s : Blade.DMWF.Shape) {O : Type}
    (out : O → List ℕ → ℕ) (P : prog (ℕ → ℕ) ℕ O)
    (hcor : ∀ f, Ksym (arity s) f → ∀ t, t ∈ enumShape s → out (run P f) t = f (shargs D s t))
    (f : (ℕ → ℕ) → ℕ) (hf : Ksym (arity s) f) :
    (trace (young_prog D s) f).length ≤ (trace P f).length := by
  rw [(young_nest_attained D s).2 f]
  exact young_nest_lower_bound D grp grp_D D_inj s out P hcor f hf

/-- BladeOptimal.v `sgrp`: which array a position holds. -/
def sgrp : ℕ → Blade.DMWF.Shape → ℕ → ℕ
  | j, [], _ => j
  | j, c :: s, p => if p < c.ix_r then j else sgrp (j + 1) s (p - c.ix_r)

/-- BladeOptimal.v `svals_nth`. -/
theorem svals_nth (D : ℕ → ℕ → ℕ) : ∀ (s : Blade.DMWF.Shape) (j : ℕ) (t : List ℕ) (p : ℕ),
    sdense s t → p < arity s → (svals D j s t).getD p 0 = D (sgrp j s p) (t.getD p 0) := by
  intro s
  induction s with
  | nil => intro j t p _ hp; simp [arity, lsum] at hp
  | cons c s ih =>
    intro j t p hd hp
    obtain ⟨hl, _, hd⟩ := hd
    have hp' : p < c.ix_r + arity s := by simpa [arity, lsum] using hp
    rw [svals, sgrp]
    conv_rhs => rw [← List.take_append_drop c.ix_r t]
    split_ifs with h
    · rw [List.getD_append _ _ _ _ (by rw [List.length_map]; omega),
        List.getD_append _ _ _ _ (by omega),
        List.getD_eq_getElem _ _ (by rw [List.length_map]; omega),
        List.getD_eq_getElem _ _ (by omega), List.getElem_map]
    · rw [List.getD_append_right _ _ _ _ (by rw [List.length_map]; omega),
        List.getD_append_right _ _ _ _ (by omega), List.length_map, hl]
      exact ih _ _ _ hd (by omega)

/-- BladeOptimal.v `shargs_is_Out`: `shargs` is the call site of `Blade.Lowering.Out` at binding
`sgrp 0 s`. -/
theorem shargs_is_Out (D : ℕ → ℕ → ℕ) (s : Blade.DMWF.Shape) (t : List ℕ) (f : (ℕ → ℕ) → ℕ)
    (hf : Ksym (arity s) f) (hd : sdense s t) :
    f (shargs D s t) = Out f (sgrp 0 s) D (fun p => t.getD p 0) :=
  hf.1 _ _ fun p hp => svals_nth D s 0 t p hd hp

/-- The triangular number in Rocq Stdlib's `Cantor.to_nat`: `0 + 1 + ... + n`. -/
def cantor_tri : ℕ → ℕ
  | 0 => 0
  | i + 1 => (i + 1) + cantor_tri i

/-- Rocq Stdlib's `Cantor.to_nat`: the diagonal pairing, `y + (0 + 1 + ... + (y + x))`. -/
def to_nat (p : ℕ × ℕ) : ℕ := p.2 + cantor_tri (p.2 + p.1)

/-- Rocq Stdlib's `Cantor.of_nat`: walk the diagonals. -/
def of_nat : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
    match of_nat n with
    | (x + 1, y) => (x, y + 1)
    | (0, y) => (y + 1, 0)

theorem of_nat_of_eq : ∀ (n : ℕ) (p : ℕ × ℕ), to_nat p = n → of_nat n = p := by
  intro n
  induction n with
  | zero =>
    rintro ⟨x, y⟩ h
    cases y with
    | succ y => simp only [to_nat] at h; omega
    | zero =>
      cases x with
      | zero => rfl
      | succ x => simp only [to_nat, Nat.zero_add, cantor_tri] at h; omega
  | succ n ih =>
    rintro ⟨x, y⟩ h
    cases y with
    | succ y =>
      have e : of_nat n = (x + 1, y) := ih (x + 1, y) (by
        simp only [to_nat] at h ⊢
        rw [show y + (x + 1) = y + 1 + x by omega]
        omega)
      simp only [of_nat, e]
    | zero =>
      cases x with
      | zero => simp only [to_nat, cantor_tri, Nat.add_zero] at h; omega
      | succ x =>
        have e : of_nat n = (0, x) := ih (0, x) (by
          have t : cantor_tri (0 + (x + 1)) = (x + 1) + cantor_tri x := by
            rw [Nat.zero_add, cantor_tri]
          simp only [to_nat, Nat.add_zero, t] at h ⊢
          omega)
        simp only [of_nat, e]

/-- Rocq Stdlib's `Cantor.cancel_of_to`. -/
theorem of_nat_to_nat (p : ℕ × ℕ) : of_nat (to_nat p) = p := of_nat_of_eq _ p rfl

/-- BladeOptimal.v `to_nat_inj`. -/
theorem to_nat_inj (p p' : ℕ × ℕ) (e : to_nat p = to_nat p') : p = p' := by
  rw [← of_nat_to_nat p, ← of_nat_to_nat p', e]

/-- BladeOptimal.v `cD`: generic data; the pairing tags every value with its array. -/
def cD (a i : ℕ) : ℕ := to_nat (a, i)

/-- BladeOptimal.v `cgrp`. -/
def cgrp (v : ℕ) : ℕ := (of_nat v).1

/-- BladeOptimal.v `cgrp_cD`. -/
theorem cgrp_cD (a i : ℕ) : cgrp (cD a i) = a := by rw [cgrp, cD, of_nat_to_nat]

/-- BladeOptimal.v `cD_inj`. -/
theorem cD_inj (a i j : ℕ) (e : cD a i = cD a j) : i = j := congrArg Prod.snd (to_nat_inj _ _ e)

/-- BladeOptimal.v `uniform_optimality_young_nat`: Part F with every hypothesis discharged. -/
theorem uniform_optimality_young_nat (s : Blade.DMWF.Shape) {O : Type} (out : O → List ℕ → ℕ)
    (P : prog (ℕ → ℕ) ℕ O)
    (hcor : ∀ f, Ksym (arity s) f → ∀ t, t ∈ enumShape s → out (run P f) t = f (shargs cD s t))
    (f : (ℕ → ℕ) → ℕ) (hf : Ksym (arity s) f) :
    shapeCard s ≤ (trace P f).length ∧ (trace (young_prog cD s) f).length = shapeCard s :=
  ⟨young_nest_lower_bound cD cgrp cgrp_cD cD_inj s out P hcor f hf,
    (young_nest_attained cD s).2 f⟩

end Blade.Optimal
