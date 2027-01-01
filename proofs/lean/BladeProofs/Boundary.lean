module

public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Data.List.Permutation
public import BladeProofs.DMWF
public import BladeProofs.Binomial
public import BladeProofs.Optimal

@[expose] public section

/-!
# BladeBoundary.v: the scope boundary of the orbit bound

`Blade.Optimal.orbit_lower_bound` holds on every law class whose classes can be moved one at a
time. The separable kernels `f (a, b) = g a + g b`, a subclass of the symmetric ones, are free on
no class; for them `n` queries answer the whole `n × n` square against `C(n + 1, 2)` orbits,
while the opaque-cell storage bound still holds.

Encoding: `list_sum` is `List.sum`; `remove Nat.eq_dec x l` is `l.filter (· ≠ x)`; `Forall P l`
is a bounded quantifier over membership; `Z.to_nat` is `Int.toNat`; values are in `ℕ`, so `/ 2`
is natural division as in Rocq. The section variables and hypotheses are explicit arguments.
Decidable equality on classes, a hypothesis in Rocq, is not needed.
-/

namespace Blade.Boundary

open Blade.DMWF Blade.Binomial Blade.Optimal

/-! ## Part A. The support bound -/

/-- BladeBoundary.v `sperturbable`: the law class lets the kernel move at the cell while every
query that does not touch the cell's class stays put. -/
def sperturbable {V Cl X A : Type} (supp : V → List Cl) (K : (V → A) → Prop) (args : X → V)
    (tgt : X → Cl) (x : X) : Prop :=
  ∃ pert : (V → A) → (V → A),
    (∀ k, K k → K (pert k)) ∧
    (∀ k v, tgt x ∉ supp v → pert k v = k v) ∧
    (∀ k, pert k (args x) ≠ k (args x))

/-- BladeBoundary.v `supp_flat_length`. -/
theorem supp_flat_length {V Cl : Type} (supp : V → List Cl) (w : ℕ) (l : List V)
    (hw : ∀ v, (supp v).length ≤ w) : (l.flatMap supp).length ≤ w * l.length := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
    have := hw v
    omega

/-- BladeBoundary.v `support_lower_bound`: when a query touches at most `w` classes, distinct
targets that can be bumped alone cost `1 / w` query each. -/
theorem support_lower_bound {V Cl X A Res : Type} (supp : V → List Cl) (K : (V → A) → Prop)
    (args : X → V) (tgt : X → Cl) (out : Res → X → A) (w : ℕ) (R : List X) (P : prog V A Res)
    (hw : ∀ v, (supp v).length ≤ w) (hnd : (R.map tgt).Nodup)
    (hpert : ∀ x, x ∈ R → sperturbable supp K args tgt x)
    (hcor : ∀ k, K k → ∀ x, x ∈ R → out (run P k) x = k (args x)) (k : V → A) (hk : K k) :
    R.length ≤ w * (trace P k).length := by
  refine Nat.le_trans ?_ (supp_flat_length supp w (trace P k) hw)
  rw [← List.length_map (as := R) tgt]
  rcases incl_or_witness (R.map tgt) ((trace P k).flatMap supp) with hincl | ⟨c, hc, hn⟩
  · exact hnd.length_le_of_subset hincl
  · exfalso
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    obtain ⟨pert, hK, hoff, hon⟩ := hpert x hx
    have hag : ∀ q, q ∈ trace P k → pert k q = k q := fun q hq =>
      hoff k q fun hin => hn (List.mem_flatMap.mpr ⟨q, hq, hin⟩)
    have h1 := hcor (pert k) (hK k hk) x hx
    rw [(run_agree P k (pert k) hag).1, hcor k hk x hx] at h1
    exact hon k h1.symm

/-- BladeBoundary.v `perturbable_is_sperturbable`: `perturbable` is the width-1 instance. -/
theorem perturbable_is_sperturbable {V Cl X A : Type} (cls : V → Cl) (K : (V → A) → Prop)
    (args : X → V) (x : X) (h : perturbable cls K args x) :
    sperturbable (fun v => [cls v]) K args (fun y => cls (args y)) x := by
  obtain ⟨pert, hK, hoff, hon⟩ := h
  exact ⟨pert, hK, fun k v hn => hoff k v fun e => hn (List.mem_singleton.mpr e.symm), hon⟩

/-- BladeBoundary.v `orbit_bound_from_support`: the conclusion of
`Blade.Optimal.orbit_lower_bound` is the support bound at `w = 1`. -/
theorem orbit_bound_from_support {V Cl X A Res : Type} (cls : V → Cl) (K : (V → A) → Prop)
    (args : X → V) (out : Res → X → A) (R : List X) (P : prog V A Res)
    (hnd : (R.map fun x => cls (args x)).Nodup)
    (hp : ∀ x, x ∈ R → perturbable cls K args x)
    (hcor : ∀ k, K k → ∀ x, x ∈ R → out (run P k) x = k (args x)) (k : V → A) (hk : K k) :
    R.length ≤ (trace P k).length := by
  rw [← Nat.one_mul (trace P k).length]
  exact support_lower_bound (fun v => [cls v]) K args (fun x => cls (args x)) out 1 R P
    (fun _ => Nat.le_refl 1) hnd
    (fun x hx => perturbable_is_sperturbable cls K args x (hp x hx)) hcor k hk

/-! ## Part B. The separable class -/

/-- BladeBoundary.v `Ksep`: binary kernels that are a sum of one function of each argument. -/
def Ksep (f : (ℕ → ℕ) → ℕ) : Prop := ∃ g : ℕ → ℕ, ∀ v, f v = g (v 0) + g (v 1)

/-- BladeBoundary.v `scls2_eq`. -/
theorem scls2_eq (v v' : ℕ → ℕ) (e : scls 2 v = scls 2 v') :
    (v 0 = v' 0 ∧ v 1 = v' 1) ∨ (v 0 = v' 1 ∧ v 1 = v' 0) := by
  have h : [v 0, v 1].Perm [v' 0, v' 1] := perm_of_isort_eq _ _ e
  have h' := List.perm_pair.mp h
  simpa using h'

/-- BladeBoundary.v `Ksep_Ksym`: every separable kernel is symmetric. -/
theorem Ksep_Ksym (f : (ℕ → ℕ) → ℕ) (h : Ksep f) : Ksym 2 f := by
  obtain ⟨g, hg⟩ := h
  refine Kcls_Ksym 2 f fun v v' e => ?_
  rw [hg v, hg v']
  rcases scls2_eq v v' e with ⟨e0, e1⟩ | ⟨e0, e1⟩
  · rw [e0, e1]
  · rw [e0, e1, Nat.add_comm]

/-- BladeBoundary.v `Ksep_zero`. -/
theorem Ksep_zero : Ksep (fun _ => 0) := ⟨fun _ => 0, fun _ => rfl⟩

/-- BladeBoundary.v `half_double`. -/
theorem half_double (a : ℕ) : (a + a) / 2 = a := by omega

/-- BladeBoundary.v `nth_map_seq`. -/
theorem nth_map_seq (h : ℕ → ℕ) (n i : ℕ) (hi : i < n) :
    ((List.range' 0 n).map h).getD i 0 = h i :=
  nth_tab n h i hi

/-- BladeBoundary.v `sep_determined`: the dependency between orbits. -/
theorem sep_determined (dat : ℕ → ℕ) (f : (ℕ → ℕ) → ℕ) (hf : Ksep f) (i j : ℕ) :
    2 * f (argsOf dat [i, j]) = f (argsOf dat [i, i]) + f (argsOf dat [j, j]) := by
  obtain ⟨g, hg⟩ := hf
  rw [hg, hg, hg]
  change 2 * (g (dat i) + g (dat j)) = g (dat i) + g (dat i) + (g (dat j) + g (dat j))
  omega

/-- BladeBoundary.v `dg`: the diagonal tuple at an index. -/
def dg (dat : ℕ → ℕ) (x : ℕ) : ℕ → ℕ := argsOf dat [x, x]

/-- BladeBoundary.v `sep_prog`: ask the `n` diagonal tuples. -/
def sep_prog (dat : ℕ → ℕ) (n : ℕ) : prog (ℕ → ℕ) ℕ (List ℕ) :=
  ask_all ((List.range' 0 n).map (dg dat)) []

/-- BladeBoundary.v `sep_out`: answer `(i, j)` as `f (i, i) / 2 + f (j, j) / 2`. -/
def sep_out (o ix : List ℕ) : ℕ :=
  o.getD (ix.getD 0 0) 0 / 2 + o.getD (ix.getD 1 0) 0 / 2

/-- BladeBoundary.v `sep_read`. -/
theorem sep_read (dat : ℕ → ℕ) (f : (ℕ → ℕ) → ℕ) (hf : Ksep f) (n : ℕ) (ix : List ℕ)
    (hl : ix.length = 2) (hb : ∀ x, x ∈ ix → x < n) :
    sep_out (((List.range' 0 n).map (dg dat)).map f) ix = f (argsOf dat ix) := by
  obtain ⟨g, hg⟩ := hf
  obtain ⟨i, j, rfl⟩ := List.length_eq_two.mp hl
  have hi : i < n := hb i (by simp)
  have hj : j < n := hb j (by simp)
  have h : ∀ x, x < n → (((List.range' 0 n).map (dg dat)).map f).getD x 0 =
      g (dat x) + g (dat x) := by
    intro x hx
    rw [List.map_map, nth_map_seq _ n x hx, Function.comp_apply, hg]
    rfl
  change (((List.range' 0 n).map (dg dat)).map f).getD i 0 / 2 +
    (((List.range' 0 n).map (dg dat)).map f).getD j 0 / 2 = _
  rw [h i hi, h j hj, hg, half_double, half_double]
  rfl

/-- BladeBoundary.v `sep_prog_correct`: the diagonal answers every cell of the dense square. -/
theorem sep_prog_correct (dat : ℕ → ℕ) (n : ℕ) (f : (ℕ → ℕ) → ℕ) (hf : Ksep f) (ix : List ℕ)
    (hl : ix.length = 2) (hb : ∀ x, x ∈ ix → x < n) :
    sep_out (run (sep_prog dat n) f) ix = f (argsOf dat ix) := by
  rw [sep_prog, ask_all_run]
  exact sep_read dat f hf n ix hl hb

/-- BladeBoundary.v `sep_prog_trace`. -/
theorem sep_prog_trace (dat : ℕ → ℕ) (n : ℕ) (f : (ℕ → ℕ) → ℕ) :
    (trace (sep_prog dat n) f).length = n := by
  rw [sep_prog, ask_all_trace, List.length_map, List.length_range']

/-- BladeBoundary.v `separable_beats_orbit_bound`. -/
theorem separable_beats_orbit_bound (n : ℕ) (hn : 2 ≤ n) : n < C (n + 2 - 1) 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 : m + 2 + 2 - 1 = (m + 1 + 1) + 1 := by omega
  simp only [C]
  rw [h1, Nat.choose_succ_succ' _ 1, Nat.choose_succ_succ' _ 1, Nat.choose_one_right,
    Nat.choose_one_right]
  omega

/-- BladeBoundary.v `sep_prog_not_sym_correct`: the structured program is wrong on some symmetric
kernel. -/
theorem sep_prog_not_sym_correct (dat : ℕ → ℕ) (Hinj : ∀ i j, dat i = dat j → i = j) (n : ℕ)
    (hn : 2 ≤ n) (out : List ℕ → List ℕ → ℕ) :
    ¬ ∀ f, Ksym 2 f → ∀ ix, canonical 2 0 n ix →
      out (run (sep_prog dat n) f) ix = f (argsOf dat ix) := by
  intro hcor
  have h := sym_nest_lower_bound 2 dat Hinj n out (sep_prog dat n) hcor (fun _ => 0)
    (Ksep_Ksym _ Ksep_zero)
  rw [sep_prog_trace] at h
  have := separable_beats_orbit_bound n hn
  omega

/-- BladeBoundary.v `structured_kernel_beats_bound`: the witness against the query bound. -/
theorem structured_kernel_beats_bound (dat : ℕ → ℕ) (Hinj : ∀ i j, dat i = dat j → i = j)
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ (P : prog (ℕ → ℕ) ℕ (List ℕ)) (out : List ℕ → List ℕ → ℕ),
      (∀ f, Ksep f → ∀ ix : List ℕ, ix.length = 2 → (∀ x, x ∈ ix → x < n) →
        out (run P f) ix = f (argsOf dat ix)) ∧
      (∀ f, (trace P f).length = n) ∧
      n < C (n + 2 - 1) 2 ∧
      (∀ f, Ksep f → Ksym 2 f) ∧
      (∀ (Res : Type) (out' : Res → List ℕ → ℕ) (Q : prog (ℕ → ℕ) ℕ Res),
        (∀ f, Ksym 2 f → ∀ ix, canonical 2 0 n ix → out' (run Q f) ix = f (argsOf dat ix)) →
        ∀ f, Ksym 2 f → C (n + 2 - 1) 2 ≤ (trace Q f).length) :=
  ⟨sep_prog dat n, sep_out, sep_prog_correct dat n, sep_prog_trace dat n,
    separable_beats_orbit_bound n hn, Ksep_Ksym,
    fun _ out' Q hcor f hf => sym_nest_lower_bound 2 dat Hinj n out' Q hcor f hf⟩

/-- BladeBoundary.v `sep_lower_bound`: the support bound at width 2; at least `n / 2` questions
of every separable kernel. -/
theorem sep_lower_bound (dat : ℕ → ℕ) (Hinj : ∀ i j, dat i = dat j → i = j) (n : ℕ)
    {Res : Type} (out : Res → ℕ → ℕ) (P : prog (ℕ → ℕ) ℕ Res)
    (hcor : ∀ f, Ksep f → ∀ x, x < n → out (run P f) x = f (dg dat x))
    (f : (ℕ → ℕ) → ℕ) (hf : Ksep f) : n ≤ 2 * (trace P f).length := by
  have h := support_lower_bound (fun v : ℕ → ℕ => [v 0, v 1]) Ksep (dg dat) dat out 2
    (List.range' 0 n) P (fun _ => Nat.le_refl 2)
    (List.Nodup.map (fun x y e => Hinj x y e) List.nodup_range') ?_ ?_ f hf
  · rwa [List.length_range'] at h
  · intro x _
    refine ⟨fun k v => k v + (if v 0 = dat x then 1 else 0) + (if v 1 = dat x then 1 else 0),
      ?_, ?_, ?_⟩
    · rintro k ⟨g, hg⟩
      refine ⟨fun a => g a + if a = dat x then 1 else 0, fun v => ?_⟩
      simp only [hg v]
      omega
    · intro k v hn
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
      simp [Ne.symm hn.1, Ne.symm hn.2]
    · intro k
      have h0 : dg dat x 0 = dat x := rfl
      have h1 : dg dat x 1 = dat x := rfl
      simp only [h0, h1, ite_true]
      omega
  · intro k hk x hx
    have := List.mem_range'_1.mp hx
    exact hcor k hk x (by omega)

/-! ### `n / 2` is tight at the zero kernel -/

/-- BladeBoundary.v `ask_then`: ask a list of queries, then continue on the answers. -/
def ask_then {V A Res : Type} : List V → List A → (List A → prog V A Res) → prog V A Res
  | [], got, kont => kont got.reverse
  | q :: qs, got, kont => .Ask q fun a => ask_then qs (a :: got) kont

/-- BladeBoundary.v `ask_then_run`. -/
theorem ask_then_run {V A Res : Type} (qs : List V) (got : List A)
    (kont : List A → prog V A Res) (k : V → A) :
    run (ask_then qs got kont) k = run (kont (got.reverse ++ qs.map k)) k := by
  induction qs generalizing got with
  | nil => simp [ask_then]
  | cons q qs ih => simp [ask_then, run, ih]

/-- BladeBoundary.v `ask_then_trace`. -/
theorem ask_then_trace {V A Res : Type} (qs : List V) (got : List A)
    (kont : List A → prog V A Res) (k : V → A) :
    trace (ask_then qs got kont) k = qs ++ trace (kont (got.reverse ++ qs.map k)) k := by
  induction qs generalizing got with
  | nil => simp [ask_then]
  | cons q qs ih => simp [ask_then, trace, ih]

/-- BladeBoundary.v `cover`: a pair cover of `0 .. n - 1` with `⌈n / 2⌉` pairs. -/
def cover : ℕ → List (ℕ × ℕ)
  | 0 => []
  | 1 => [(0, 0)]
  | m + 2 => (m, m + 1) :: cover m

/-- BladeBoundary.v `cover_spec`. -/
theorem cover_spec : ∀ n : ℕ,
    (n ≤ 2 * (cover n).length ∧ 2 * (cover n).length ≤ n + 1) ∧
      (∀ x, x < n → ∃ a b, (a, b) ∈ cover n ∧ (x = a ∨ x = b))
  | 0 => ⟨by decide, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  | 1 => ⟨by decide, fun x hx => ⟨0, 0, by simp [cover], Or.inl (by omega)⟩⟩
  | m + 2 => by
    obtain ⟨hlen, hcov⟩ := cover_spec m
    refine ⟨by rw [cover, List.length_cons]; omega, fun x hx => ?_⟩
    rw [cover]
    by_cases hl : x < m
    · obtain ⟨a, b, hin, e⟩ := hcov x hl
      exact ⟨a, b, List.mem_cons_of_mem _ hin, e⟩
    · exact ⟨m, m + 1, List.mem_cons_self, by omega⟩

/-- BladeBoundary.v `list_sum_map_zero`. -/
theorem list_sum_map_zero {B : Type} (l : List B) : (l.map fun _ => 0).sum = 0 := by
  rw [List.map_const', List.sum_replicate_nat, Nat.mul_zero]

/-- BladeBoundary.v `pq`. -/
def pq (dat : ℕ → ℕ) (ab : ℕ × ℕ) : ℕ → ℕ := argsOf dat [ab.1, ab.2]

/-- BladeBoundary.v `zero_first_prog`: ask a pair cover; if every answer is zero stop, otherwise
ask the diagonal. -/
def zero_first_prog (dat : ℕ → ℕ) (n : ℕ) : prog (ℕ → ℕ) ℕ (List ℕ) :=
  ask_then ((cover n).map (pq dat)) [] fun l =>
    if l.sum = 0 then .Ret []
    else ask_then ((List.range' 0 n).map (dg dat)) [] fun l' => .Ret l'

/-- BladeBoundary.v `zero_cover_g`. -/
theorem zero_cover_g (dat : ℕ → ℕ) (f : (ℕ → ℕ) → ℕ) (g : ℕ → ℕ)
    (hg : ∀ v, f v = g (v 0) + g (v 1)) (n x : ℕ) (hx : x < n)
    (hs : (((cover n).map (pq dat)).map f).sum = 0) : g (dat x) = 0 := by
  obtain ⟨a, b, hin, e⟩ := (cover_spec n).2 x hx
  have h0 : f (pq dat (a, b)) = 0 :=
    List.sum_eq_zero_iff.mp hs _ (List.mem_map_of_mem (List.mem_map_of_mem hin))
  rw [hg] at h0
  change g (dat a) + g (dat b) = 0 at h0
  rcases e with rfl | rfl <;> omega

/-- BladeBoundary.v `zero_first_correct`. -/
theorem zero_first_correct (dat : ℕ → ℕ) (n : ℕ) (f : (ℕ → ℕ) → ℕ) (hf : Ksep f)
    (ix : List ℕ) (hl : ix.length = 2) (hb : ∀ x, x ∈ ix → x < n) :
    sep_out (run (zero_first_prog dat n) f) ix = f (argsOf dat ix) := by
  rw [zero_first_prog, ask_then_run, List.reverse_nil, List.nil_append]
  split_ifs with z
  · obtain ⟨g, hg⟩ := hf
    obtain ⟨i, j, rfl⟩ := List.length_eq_two.mp hl
    rw [hg]
    change _ = g (dat i) + g (dat j)
    rw [zero_cover_g dat f g hg n i (hb i (by simp)) z,
      zero_cover_g dat f g hg n j (hb j (by simp)) z]
    simp [run, sep_out]
  · rw [ask_then_run, List.reverse_nil, List.nil_append]
    exact sep_read dat f hf n ix hl hb

/-- BladeBoundary.v `zero_first_trace_zero`. -/
theorem zero_first_trace_zero (dat : ℕ → ℕ) (n : ℕ) :
    (trace (zero_first_prog dat n) (fun _ => 0)).length = (cover n).length := by
  rw [zero_first_prog, ask_then_trace, List.reverse_nil, List.nil_append,
    ite_eq_left (list_sum_map_zero _), trace, List.append_nil, List.length_map]

/-- BladeBoundary.v `sep_lower_bound_attained_at_zero`: a program correct on every cell that asks
`⌈n / 2⌉` questions of the zero kernel. -/
theorem sep_lower_bound_attained_at_zero (dat : ℕ → ℕ) (n : ℕ) :
    ∃ P : prog (ℕ → ℕ) ℕ (List ℕ),
      (∀ f, Ksep f → ∀ ix : List ℕ, ix.length = 2 → (∀ x, x ∈ ix → x < n) →
        sep_out (run P f) ix = f (argsOf dat ix)) ∧
      (n ≤ 2 * (trace P (fun _ => 0)).length ∧ 2 * (trace P (fun _ => 0)).length ≤ n + 1) := by
  refine ⟨zero_first_prog dat n, zero_first_correct dat n, ?_⟩
  rw [zero_first_trace_zero]
  exact (cover_spec n).1

/-! ### The worst case is `n` -/

/-- BladeBoundary.v `lval`: the value of a signed literal. -/
def lval (h : ℕ → ℤ) (l : ℕ × Bool) : ℤ := if l.2 then h l.1 else -h l.1

/-- BladeBoundary.v `csat`: a signed pair constraint holds. -/
def csat (h : ℕ → ℤ) (c : (ℕ × Bool) × (ℕ × Bool)) : Prop := lval h c.1 + lval h c.2 = 0

/-- BladeBoundary.v `lsub`: substitute `h b := ± h a` in a literal. -/
def lsub (b a : ℕ) (flip : Bool) (l : ℕ × Bool) : ℕ × Bool :=
  if l.1 = b then (a, if flip then !l.2 else l.2) else l

/-- BladeBoundary.v `csub`. -/
def csub (b a : ℕ) (flip : Bool) (c : (ℕ × Bool) × (ℕ × Bool)) : (ℕ × Bool) × (ℕ × Bool) :=
  (lsub b a flip c.1, lsub b a flip c.2)

/-- BladeBoundary.v `hsub`. -/
def hsub (h : ℕ → ℤ) (b a : ℕ) (flip : Bool) : ℕ → ℤ :=
  fun z => if z = b then (if flip then -h a else h a) else h z

/-- BladeBoundary.v `lval_sub`. -/
theorem lval_sub (h : ℕ → ℤ) (b a : ℕ) (flip : Bool) (l : ℕ × Bool) :
    lval (hsub h b a flip) l = lval h (lsub b a flip l) := by
  obtain ⟨x, s⟩ := l
  by_cases e : x = b
  · cases flip <;> cases s <;> simp [lval, lsub, hsub, e]
  · simp [lval, lsub, hsub, e]

/-- BladeBoundary.v `ckill`: kill a value, `h a := 0`, in a constraint. -/
def ckill (a : ℕ) (c : (ℕ × Bool) × (ℕ × Bool)) : (ℕ × Bool) × (ℕ × Bool) :=
  if c.1.1 = a then
    (if c.2.1 = a then ((a, true), (a, false)) else ((c.2.1, true), (c.2.1, true)))
  else if c.2.1 = a then ((c.1.1, true), (c.1.1, true))
  else c

/-- BladeBoundary.v `hkill`. -/
def hkill (h : ℕ → ℤ) (a : ℕ) : ℕ → ℤ := fun z => if z = a then 0 else h z

/-- BladeBoundary.v `csat_kill`. -/
theorem csat_kill (h : ℕ → ℤ) (a : ℕ) (c : (ℕ × Bool) × (ℕ × Bool))
    (hc : csat h (ckill a c)) : csat (hkill h a) c := by
  obtain ⟨⟨x, s⟩, ⟨y, t⟩⟩ := c
  by_cases ex : x = a <;> by_cases ey : y = a <;> cases s <;> cases t <;>
    simp [csat, ckill, lval, hkill, ex, ey] at hc ⊢ <;> omega

/-- BladeBoundary.v `remove_length_NoDup`. -/
theorem remove_length_NoDup (x : ℕ) (l : List ℕ) (h : l.Nodup) :
    l.length ≤ (l.filter fun y => y ≠ x).length + 1 := by
  induction l with
  | nil => simp
  | cons y l ih =>
    obtain ⟨hn, hnd⟩ := List.nodup_cons.mp h
    by_cases e : y = x
    · subst e
      rw [List.filter_cons_of_neg (by simp), List.filter_eq_self.mpr, List.length_cons]
      intro z hz
      simp only [decide_eq_true_eq]
      rintro rfl
      exact hn hz
    · rw [List.filter_cons_of_pos (by simpa using e), List.length_cons, List.length_cons]
      have := ih hnd
      omega

/-- BladeBoundary.v `shift_exists`: fewer signed pair constraints than target values leave a
`-1 / 0 / +1` shift that keeps them all and moves a target. -/
theorem shift_exists : ∀ (m : ℕ) (E : List ((ℕ × Bool) × (ℕ × Bool))) (T : List ℕ),
    E.length = m → T.Nodup → m < T.length →
    ∃ h : ℕ → ℤ, (∀ z, -1 ≤ h z ∧ h z ≤ 1) ∧ (∀ c, c ∈ E → csat h c) ∧
      ∃ t, t ∈ T ∧ h t ≠ 0 := by
  intro m
  induction m with
  | zero =>
    intro E T hE _ hlt
    obtain rfl := List.length_eq_zero_iff.mp hE
    obtain ⟨t, ht⟩ := List.exists_mem_of_length_pos hlt
    refine ⟨fun z => if z = t then 1 else 0, fun z => ?_, by simp, t, ht, by simp⟩
    dsimp only
    split_ifs <;> omega
  | succ m ih =>
    intro E T hE hnd hlt
    cases E with
    | nil => simp at hE
    | cons e E =>
      rw [List.length_cons, Nat.add_right_cancel_iff] at hE
      obtain ⟨⟨a, s⟩, ⟨b, s'⟩⟩ := e
      by_cases eab : a = b
      · subst eab
        by_cases es : s = s'
        · subst es
          have hlT := remove_length_NoDup a T hnd
          obtain ⟨h, hr, hF, t, ht, hh⟩ := ih (E.map (ckill a)) (T.filter fun y => y ≠ a)
            (by rw [List.length_map, hE]) (hnd.filter _) (by omega)
          obtain ⟨ht, nt⟩ := List.mem_filter.mp ht
          rw [decide_eq_true_eq] at nt
          refine ⟨hkill h a, fun z => ?_, fun c hc => ?_, t, ht, ?_⟩
          · unfold hkill
            split_ifs
            · omega
            · exact hr z
          · rcases List.mem_cons.mp hc with rfl | hc
            · cases s <;> simp [csat, lval, hkill]
            · exact csat_kill h a c (hF _ (List.mem_map_of_mem hc))
          · rwa [hkill, ite_eq_right nt]
        · obtain ⟨h, hr, hF, ht⟩ := ih E T hE hnd (by omega)
          refine ⟨h, hr, fun c hc => ?_, ht⟩
          rcases List.mem_cons.mp hc with rfl | hc
          · cases s <;> cases s' <;> simp_all [csat, lval]
          · exact hF c hc
      · have hlT := remove_length_NoDup b T hnd
        obtain ⟨h, hr, hF, t, ht, hh⟩ := ih (E.map (csub b a (s == s')))
          (T.filter fun y => y ≠ b) (by rw [List.length_map, hE]) (hnd.filter _) (by omega)
        obtain ⟨ht, nt⟩ := List.mem_filter.mp ht
        rw [decide_eq_true_eq] at nt
        refine ⟨hsub h b a (s == s'), fun z => ?_, fun c hc => ?_, t, ht, ?_⟩
        · have := hr a
          have := hr z
          unfold hsub
          split_ifs <;> omega
        · rcases List.mem_cons.mp hc with rfl | hc
          · cases s <;> cases s' <;> simp [csat, lval, hsub, eab]
          · have := hF _ (List.mem_map_of_mem hc)
            unfold csat at this ⊢
            rw [lval_sub, lval_sub]
            exact this
        · rwa [hsub, ite_eq_right nt]

/-- BladeBoundary.v `to_nat_shift_pair`. -/
theorem to_nat_shift_pair (a b : ℕ) (u w : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (_hu : -1 ≤ u ∧ u ≤ 1) (hw : -1 ≤ w ∧ w ≤ 1) (hs : u + w = 0) :
    ((a : ℤ) + u).toNat + ((b : ℤ) + w).toNat = a + b := by omega

/-- BladeBoundary.v `Ksep_two`. -/
theorem Ksep_two : Ksep (fun _ => 2) := ⟨fun _ => 1, fun _ => rfl⟩

/-- BladeBoundary.v `sep_positive_lower_bound`: at least `n` questions of every separable kernel
whose `g` is everywhere at least 1. -/
theorem sep_positive_lower_bound (dat : ℕ → ℕ) (Hinj : ∀ i j, dat i = dat j → i = j) (n : ℕ)
    {Res : Type} (out : Res → ℕ → ℕ) (P : prog (ℕ → ℕ) ℕ Res)
    (hcor : ∀ f, Ksep f → ∀ x, x < n → out (run P f) x = f (dg dat x))
    (f : (ℕ → ℕ) → ℕ) (g : ℕ → ℕ) (hg : ∀ v, f v = g (v 0) + g (v 1)) (hpos : ∀ z, 1 ≤ g z) :
    n ≤ (trace P f).length := by
  by_contra hlt
  let mk : (ℕ → ℕ) → (ℕ × Bool) × (ℕ × Bool) := fun q => ((q 0, true), (q 1, true))
  obtain ⟨h, hr, hF, t, ht, hh⟩ := shift_exists _ ((trace P f).map mk)
    ((List.range' 0 n).map dat) rfl
    (List.Nodup.map (fun x y e => Hinj x y e) List.nodup_range')
    (by rw [List.length_map, List.length_map, List.length_range']; omega)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
  have hxn : x < n := by
    have := List.mem_range'_1.mp hx
    omega
  let g' : ℕ → ℕ := fun a => ((g a : ℤ) + h a).toNat
  let f' : (ℕ → ℕ) → ℕ := fun v => g' (v 0) + g' (v 1)
  have hag : ∀ q, q ∈ trace P f → f' q = f q := by
    intro q hq
    have hc := hF _ (List.mem_map_of_mem hq)
    rw [hg q]
    exact to_nat_shift_pair _ _ _ _ (hpos _) (hpos _) (hr _) (hr _)
      (by simpa [csat, lval, mk] using hc)
  have h1 := hcor f' ⟨g', fun _ => rfl⟩ x hxn
  rw [(run_agree P f f' hag).1, hcor f ⟨g, hg⟩ x hxn, hg] at h1
  change g (dat x) + g (dat x) =
    ((g (dat x) : ℤ) + h (dat x)).toNat + ((g (dat x) : ℤ) + h (dat x)).toNat at h1
  have := hr (dat x)
  have := hpos (dat x)
  omega

/-- BladeBoundary.v `sep_worst_case_lower_bound`: in particular, of the constant kernel 2. -/
theorem sep_worst_case_lower_bound (dat : ℕ → ℕ) (Hinj : ∀ i j, dat i = dat j → i = j) (n : ℕ)
    {Res : Type} (out : Res → ℕ → ℕ) (P : prog (ℕ → ℕ) ℕ Res)
    (hcor : ∀ f, Ksep f → ∀ x, x < n → out (run P f) x = f (dg dat x)) :
    n ≤ (trace P (fun _ => 2)).length :=
  sep_positive_lower_bound dat Hinj n out P hcor (fun _ => 2) (fun _ => 1) (fun _ => rfl)
    fun _ => Nat.le_refl 1

/-- BladeBoundary.v `sep_query_complexity`: the worst-case query count of the separable class is
exactly `n`. -/
theorem sep_query_complexity (dat : ℕ → ℕ) (Hinj : ∀ i j, dat i = dat j → i = j) (n : ℕ) :
    (∀ f, Ksep f → ∀ ix : List ℕ, ix.length = 2 → (∀ x, x ∈ ix → x < n) →
      sep_out (run (sep_prog dat n) f) ix = f (argsOf dat ix)) ∧
    (∀ f, (trace (sep_prog dat n) f).length = n) ∧
    (∀ (Res : Type) (out : Res → ℕ → ℕ) (P : prog (ℕ → ℕ) ℕ Res),
      (∀ f, Ksep f → ∀ x, x < n → out (run P f) x = f (dg dat x)) →
      n ≤ (trace P (fun _ => 2)).length ∧ ∀ f, Ksep f → n ≤ 2 * (trace P f).length) :=
  ⟨sep_prog_correct dat n, sep_prog_trace dat n, fun _ out P hcor =>
    ⟨sep_worst_case_lower_bound dat Hinj n out P hcor, sep_lower_bound dat Hinj n out P hcor⟩⟩

/-! ### The storage half is not beaten -/

/-- BladeBoundary.v `canonical2_inv`. -/
theorem canonical2_inv (n : ℕ) (ix : List ℕ) (h : canonical 2 0 n ix) :
    ∃ i j, ix = [i, j] ∧ (i ≤ j ∧ j < n) := by
  match ix, h with
  | [i, j], h => exact ⟨i, j, rfl, h.2.1⟩

/-- BladeBoundary.v `sep_canonical_separate`: separable kernels still tell the canonical cells
apart. -/
theorem sep_canonical_separate (dat : ℕ → ℕ) (Hinj : ∀ i j, dat i = dat j → i = j) (n : ℕ)
    (ix iy : List ℕ) (hx : canonical 2 0 n ix) (hy : canonical 2 0 n iy)
    (hall : ∀ f, Ksep f → f (argsOf dat ix) = f (argsOf dat iy)) : ix = iy := by
  obtain ⟨i, j, rfl, hij⟩ := canonical2_inv n ix hx
  obtain ⟨i', j', rfl, hij'⟩ := canonical2_inv n iy hy
  have heq : ∀ a b, (dat a = dat b) = (a = b) := fun a b =>
    propext ⟨Hinj a b, congrArg dat⟩
  have hind : ∀ a, (if i = a then 1 else 0) + (if j = a then 1 else 0) =
      (if i' = a then 1 else 0) + (if j' = a then 1 else 0) := by
    intro a
    have h := hall (fun v => (if v 0 = dat a then 1 else 0) + (if v 1 = dat a then 1 else 0))
      ⟨fun z => if z = dat a then 1 else 0, fun _ => rfl⟩
    change (if dat i = dat a then 1 else 0) + (if dat j = dat a then 1 else 0) =
      (if dat i' = dat a then 1 else 0) + (if dat j' = dat a then 1 else 0) at h
    simpa only [heq] using h
  have ei := hind i
  have ej := hind j
  have hc : i = i' ∧ j = j' := by
    split_ifs at ei ej <;> omega
  rw [hc.1, hc.2]

/-- BladeBoundary.v `sep_storage_bound`: an opaque-cell store for the separable class still needs
`C(n + 1, 2)` cells. -/
theorem sep_storage_bound (dat : ℕ → ℕ) (Hinj : ∀ i j, dat i = dat j → i = j) (n : ℕ)
    (cells : List (ℕ → ℕ)) (acc : List ℕ → ℕ)
    (hread : ∀ f, Ksep f → ∀ ix, canonical 2 0 n ix →
      (cells.map f).getD (acc ix) 0 = f (argsOf dat ix)) :
    C (n + 2 - 1) 2 ≤ cells.length := by
  rw [← storage_cardinality, ← List.length_map (as := enum 2 0 n) acc,
    ← List.length_range' (s := 0) (n := cells.length) (step := 1)]
  refine List.Nodup.length_le_of_subset ((enum_NoDup 2 0 n).map_on fun x hx y hy e => ?_)
    fun a ha => ?_
  · have hx' := enum_sound _ _ _ _ hx
    have hy' := enum_sound _ _ _ _ hy
    refine sep_canonical_separate dat Hinj n x y hx' hy' fun f hf => ?_
    rw [← hread f hf x hx', ← hread f hf y hy', e]
  · obtain ⟨ix, hix, rfl⟩ := List.mem_map.mp ha
    rw [List.mem_range'_1]
    refine ⟨Nat.zero_le _, ?_⟩
    by_contra hge
    have h := hread (fun _ => 2) Ksep_two ix (enum_sound _ _ _ _ hix)
    rw [List.getD_eq_default _ _ (by rw [List.length_map]; omega)] at h
    omega

/-! ## Part C. The free class and the boundary -/

/-- BladeBoundary.v `free_on`: every cell's class can be moved alone inside the law class. -/
def free_on {V Cl X A : Type} (cls : V → Cl) (K : (V → A) → Prop) (args : X → V)
    (R : List X) : Prop :=
  ∀ x, x ∈ R → perturbable cls K args x

/-- BladeBoundary.v `Ksym_free`. -/
theorem Ksym_free (r : ℕ) (dat : ℕ → ℕ) (n : ℕ) :
    free_on (scls r) (Ksym r) (argsOf dat) (enum r 0 n) :=
  fun x _ => sym_perturbable r dat x

/-- BladeBoundary.v `indicator_closed`: closed under adding the indicator of a class. -/
def indicator_closed (r : ℕ) (K : ((ℕ → ℕ) → ℕ) → Prop) : Prop :=
  ∀ k c, K k → K (fun v => k v + if scls r v = c then 1 else 0)

/-- BladeBoundary.v `indicator_closed_free`. -/
theorem indicator_closed_free (r : ℕ) (K : ((ℕ → ℕ) → ℕ) → Prop) (hK : indicator_closed r K)
    (dat : ℕ → ℕ) (R : List (List ℕ)) : free_on (scls r) K (argsOf dat) R := by
  intro x _
  refine ⟨fun k v => k v + if scls r v = scls r (argsOf dat x) then 1 else 0,
    fun k hk => hK k _ hk, fun k v hne => ?_, fun k => ?_⟩
  · simp [hne]
  · simp

/-- BladeBoundary.v `Ksym_indicator_closed`. -/
theorem Ksym_indicator_closed (r : ℕ) : indicator_closed r (Ksym r) := by
  intro k c hk
  refine Kcls_Ksym r _ fun v v' e => ?_
  simp only [e, Ksym_Kcls r k hk v v' e]

/-- BladeBoundary.v `canon_out`: read a canonical cell at its position. -/
def canon_out (r n : ℕ) (o ix : List ℕ) : ℕ := o.getD (index_of ix (enum r 0 n)) 0

/-- BladeBoundary.v `canonical_task_attained`: asking every canonical cell answers the canonical
cells for any kernel. -/
theorem canonical_task_attained (r : ℕ) (dat : ℕ → ℕ) (n : ℕ) :
    (∀ (f : (ℕ → ℕ) → ℕ) (ix : List ℕ), canonical r 0 n ix →
      canon_out r n (run (sym_prog r dat n) f) ix = f (argsOf dat ix)) ∧
    (∀ f, (trace (sym_prog r dat n) f).length = C (n + r - 1) r) := by
  refine ⟨fun f ix hix => ?_, (sym_nest_attained r dat n).2⟩
  rw [canon_out, sym_prog, ask_all_run, List.reverse_nil, List.nil_append, List.map_map]
  exact nth_index_of (f ∘ argsOf dat) 0 ix _ (enum_complete _ _ _ _ hix)

/-- BladeBoundary.v `free_class_bound`: the orbit bound for every law class free on the canonical
cells. -/
theorem free_class_bound (r : ℕ) (dat : ℕ → ℕ) (Hinj : ∀ i j, dat i = dat j → i = j)
    (K : ((ℕ → ℕ) → ℕ) → Prop) (n : ℕ) {Res : Type} (out : Res → List ℕ → ℕ)
    (P : prog (ℕ → ℕ) ℕ Res) (hfree : free_on (scls r) K (argsOf dat) (enum r 0 n))
    (hcor : ∀ f, K f → ∀ ix, canonical r 0 n ix → out (run P f) ix = f (argsOf dat ix))
    (f : (ℕ → ℕ) → ℕ) (hf : K f) : C (n + r - 1) r ≤ (trace P f).length := by
  rw [← storage_cardinality]
  exact orbit_lower_bound (scls r) K (argsOf dat) out (enum r 0 n) P
    (canonical_classes_nodup r dat Hinj n) hfree
    (fun k hk x hx => hcor k hk x (enum_sound _ _ _ _ hx)) f hf

/-- BladeBoundary.v `separable_nowhere_free`: the separable class is free on no class. -/
theorem separable_nowhere_free (dat : ℕ → ℕ) (ix : List ℕ) :
    ¬ perturbable (scls 2) Ksep (argsOf dat) ix := by
  rintro ⟨pert, hK, hoff, hon⟩
  generalize argsOf dat ix = w at hoff hon
  obtain ⟨g, hg⟩ := hK (fun _ => 0) Ksep_zero
  have hz : ∀ v : ℕ → ℕ, ¬ ((v 0 = w 0 ∧ v 1 = w 1) ∨ (v 0 = w 1 ∧ v 1 = w 0)) →
      g (v 0) + g (v 1) = 0 := by
    intro v hv
    rw [← hg v]
    exact hoff (fun _ => 0) v fun e => hv (scls2_eq v w e)
  have hne := hon fun _ => 0
  rw [hg w] at hne
  by_cases e : w 0 = w 1
  · have h : g (w 0) + g (w 0 + 1) = 0 :=
      hz (fun p => if p = 0 then w 0 else w 0 + 1) (by simp; omega)
    rw [← e] at hne
    omega
  · have h0 : g (w 0) + g (w 0) = 0 := hz (fun _ => w 0) (by omega)
    have h1 : g (w 1) + g (w 1) = 0 := hz (fun _ => w 1) (by omega)
    omega

/-- BladeBoundary.v `separable_not_free`. -/
theorem separable_not_free (dat : ℕ → ℕ) (n : ℕ) (hn : 2 ≤ n) :
    ¬ free_on (scls 2) Ksep (argsOf dat) (enum 2 0 n) := fun h =>
  separable_nowhere_free dat [0, 1] <| h _ <| enum_complete _ _ _ _
    ⟨⟨Nat.le_refl 0, by omega⟩, ⟨Nat.zero_le 1, by omega⟩, trivial⟩

/-- BladeBoundary.v `Ksep_not_indicator_closed`. -/
theorem Ksep_not_indicator_closed : ¬ indicator_closed 2 Ksep := fun h =>
  separable_nowhere_free (fun i => i) [0, 1] <|
    indicator_closed_free 2 Ksep h (fun i => i) [[0, 1]] _ List.mem_cons_self

/-- BladeBoundary.v `orbit_bound_boundary`: the package. The bound holds, and is attained on the
canonical-cell task, on every free class; the separable class beats the query bound but not the
storage bound. The converse is open. -/
theorem orbit_bound_boundary (dat : ℕ → ℕ) (Hinj : ∀ i j, dat i = dat j → i = j) :
    (∀ (r : ℕ) (K : ((ℕ → ℕ) → ℕ) → Prop) (n : ℕ) (Res : Type) (out : Res → List ℕ → ℕ)
        (P : prog (ℕ → ℕ) ℕ Res),
      free_on (scls r) K (argsOf dat) (enum r 0 n) →
      (∀ f, K f → ∀ ix, canonical r 0 n ix → out (run P f) ix = f (argsOf dat ix)) →
      ∀ f, K f → C (n + r - 1) r ≤ (trace P f).length) ∧
    (∀ r n : ℕ,
      (∀ (f : (ℕ → ℕ) → ℕ) (ix : List ℕ), canonical r 0 n ix →
        canon_out r n (run (sym_prog r dat n) f) ix = f (argsOf dat ix)) ∧
      (∀ f, (trace (sym_prog r dat n) f).length = C (n + r - 1) r)) ∧
    (∀ r n : ℕ, free_on (scls r) (Ksym r) (argsOf dat) (enum r 0 n)) ∧
    (∀ f, Ksep f → Ksym 2 f) ∧
    (∀ ix, ¬ perturbable (scls 2) Ksep (argsOf dat) ix) ∧
    (∀ n : ℕ, 2 ≤ n →
      (∀ f, Ksep f → ∀ ix : List ℕ, ix.length = 2 → (∀ x, x ∈ ix → x < n) →
        sep_out (run (sep_prog dat n) f) ix = f (argsOf dat ix)) ∧
      (∀ f, (trace (sep_prog dat n) f).length = n) ∧
      n < C (n + 2 - 1) 2) ∧
    (∀ (n : ℕ) (cells : List (ℕ → ℕ)) (acc : List ℕ → ℕ),
      (∀ f, Ksep f → ∀ ix, canonical 2 0 n ix →
        (cells.map f).getD (acc ix) 0 = f (argsOf dat ix)) →
      C (n + 2 - 1) 2 ≤ cells.length) :=
  ⟨fun r K n _ out P => free_class_bound r dat Hinj K n out P,
    fun r n => canonical_task_attained r dat n,
    fun r n => Ksym_free r dat n,
    Ksep_Ksym,
    separable_nowhere_free dat,
    fun n hn => ⟨sep_prog_correct dat n, sep_prog_trace dat n, separable_beats_orbit_bound n hn⟩,
    sep_storage_bound dat Hinj⟩

/-- BladeBoundary.v `genericity_two_sides`: the data-side and the kernel-side refutations, both
at `n = 3`, are the two hypotheses of `orbit_lower_bound` failing. -/
theorem genericity_two_sides :
    (¬ ((enum 2 0 3).map fun ix => scls 2 (argsOf (fun _ => 0) ix)).Nodup) ∧
    (∃ P : prog (ℕ → ℕ) ℕ ℕ,
      (∀ (f : (ℕ → ℕ) → ℕ) (ix : List ℕ), run P f = f (argsOf (fun _ => 0) ix)) ∧
      (∀ f, (trace P f).length = 1) ∧ 1 < C (3 + 2 - 1) 2) ∧
    (∀ dat : ℕ → ℕ, ¬ perturbable (scls 2) Ksep (argsOf dat) [0, 1]) ∧
    (∀ dat : ℕ → ℕ, (∀ i j, dat i = dat j → i = j) →
      ∃ (P : prog (ℕ → ℕ) ℕ (List ℕ)) (out : List ℕ → List ℕ → ℕ),
        (∀ f, Ksep f → ∀ ix : List ℕ, ix.length = 2 → (∀ x, x ∈ ix → x < 3) →
          out (run P f) ix = f (argsOf dat ix)) ∧
        (∀ f, (trace P f).length = 3) ∧ 3 < C (3 + 2 - 1) 2) := by
  refine ⟨by decide, nongeneric_data_beats_bound, fun dat => separable_nowhere_free dat [0, 1],
    fun dat Hinj => ?_⟩
  obtain ⟨P, out, hc, ht, hlt, _⟩ := structured_kernel_beats_bound dat Hinj 3 (by omega)
  exact ⟨P, out, hc, ht, hlt⟩

/-! ## Part D. Pins -/

/-- BladeBoundary.v `pin_n3`. -/
theorem pin_n3 :
    C (3 + 2 - 1) 2 = 6 ∧
      (trace (sep_prog (fun i => i) 3) (fun _ => 0)).length = 3 := by decide

/-- BladeBoundary.v `pin_n5`. -/
theorem pin_n5 :
    C (5 + 2 - 1) 2 = 15 ∧
      (trace (sep_prog (fun i => i) 5) (fun _ => 0)).length = 5 ∧
      (trace (zero_first_prog (fun i => i) 5) (fun _ => 0)).length = 3 := by decide

end Blade.Boundary
