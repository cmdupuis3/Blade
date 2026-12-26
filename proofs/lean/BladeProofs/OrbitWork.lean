module

public import Mathlib
public import BladeProofs.DMWF
public import BladeProofs.Binomial
public import BladeProofs.Optimal

@[expose] public section

/-!
# BladeOrbitWork.v: the orbit work of a composed computation

Output cells are terms over data leaves and several kernel symbols, some declared commutative,
and every symbol is an oracle. A program correct for every oracle in the law class asks at least
as many questions as its targets have distinct subterm classes modulo the laws; the memoized
evaluator asks exactly that many in the free model.

Encoding: `nodup qry_dec` is `List.dedup`; `list_prod` is `List.product`; `incl` is `⊆`; the
Cantor pairing `to_nat` is the one in `Blade.Optimal`. The section variables and the section
hypotheses a theorem uses are explicit arguments, in the Rocq order.
-/

namespace Blade.OrbitWork

open Blade.DMWF Blade.Binomial Blade.Optimal

/-- BladeOrbitWork.v `tm`: terms over data leaves and unary and binary kernel symbols. -/
inductive tm : Type
  | Leaf : ℕ → tm
  | App1 : ℕ → tm → tm
  | App2 : ℕ → tm → tm → tm
deriving DecidableEq, Repr

/-- BladeOrbitWork.v `qry`: one kernel application to values. -/
inductive qry : Type
  | Q1 : ℕ → ℕ → qry
  | Q2 : ℕ → ℕ → ℕ → qry
deriving DecidableEq, Repr

open tm qry

/-- BladeOrbitWork.v `sub`: `u` is a subterm. -/
inductive sub (u : tm) : tm → Prop
  | sub_refl : sub u u
  | sub_1 : ∀ s t1, sub u t1 → sub u (App1 s t1)
  | sub_2l : ∀ s t1 t2, sub u t1 → sub u (App2 s t1 t2)
  | sub_2r : ∀ s t1 t2, sub u t2 → sub u (App2 s t1 t2)

/-- BladeOrbitWork.v `cq`: the canonical form of a query under the declared laws. -/
def cq (comm : ℕ → Bool) : qry → qry
  | Q1 s a => Q1 s a
  | Q2 s a b => if comm s then (if a ≤ b then Q2 s a b else Q2 s b a) else Q2 s a b

/-- BladeOrbitWork.v `cq_shape`. -/
theorem cq_shape (comm : ℕ → Bool) (s a b : ℕ) : ∃ x y,
    cq comm (Q2 s a b) = Q2 s x y ∧ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
  simp only [cq]
  split_ifs
  · exact ⟨a, b, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨b, a, rfl, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨a, b, rfl, Or.inl ⟨rfl, rfl⟩⟩

/-- BladeOrbitWork.v `cq_swap`. -/
theorem cq_swap (comm : ℕ → Bool) (s a b : ℕ) (h : comm s = true) :
    cq comm (Q2 s a b) = cq comm (Q2 s b a) := by
  simp only [cq, h, ite_true]
  split_ifs
  · rw [show a = b by omega]
  · rfl
  · rfl
  · omega

/-- BladeOrbitWork.v `Kc`: the law class; the declared symbols really are commutative. -/
def Kc (comm : ℕ → Bool) (k : qry → ℕ) : Prop :=
  ∀ s a b, comm s = true → k (Q2 s a b) = k (Q2 s b a)

/-- BladeOrbitWork.v `Kc_cq`. -/
theorem Kc_cq (comm : ℕ → Bool) (k : qry → ℕ) (hk : Kc comm k) (q : qry) :
    k (cq comm q) = k q := by
  cases q with
  | Q1 s a => rfl
  | Q2 s a b =>
    simp only [cq]
    split_ifs with h
    · rfl
    · exact hk s b a h
    · rfl

/-- BladeOrbitWork.v `eval`. -/
def eval (leaf : ℕ → ℕ) (k : qry → ℕ) : tm → ℕ
  | Leaf i => leaf i
  | App1 s t1 => k (Q1 s (eval leaf k t1))
  | App2 s t1 t2 => k (Q2 s (eval leaf k t1) (eval leaf k t2))

/-- BladeOrbitWork.v `classes`: the canonical queries an evaluation meets, root first. -/
def classes (comm : ℕ → Bool) (leaf : ℕ → ℕ) (k : qry → ℕ) : tm → List qry
  | Leaf _ => []
  | App1 s t1 => cq comm (Q1 s (eval leaf k t1)) :: classes comm leaf k t1
  | App2 s t1 t2 => cq comm (Q2 s (eval leaf k t1) (eval leaf k t2)) ::
      (classes comm leaf k t1 ++ classes comm leaf k t2)

/-- BladeOrbitWork.v `rootc`: the class of the root. -/
def rootc (comm : ℕ → Bool) (leaf : ℕ → ℕ) (k : qry → ℕ) : tm → Option qry
  | Leaf _ => none
  | App1 s t1 => some (cq comm (Q1 s (eval leaf k t1)))
  | App2 s t1 t2 => some (cq comm (Q2 s (eval leaf k t1) (eval leaf k t2)))

/-- BladeOrbitWork.v `kidc`: the classes below the root. -/
def kidc (comm : ℕ → Bool) (leaf : ℕ → ℕ) (k : qry → ℕ) : tm → List qry
  | Leaf _ => []
  | App1 _ t1 => classes comm leaf k t1
  | App2 _ t1 t2 => classes comm leaf k t1 ++ classes comm leaf k t2

/-- BladeOrbitWork.v `all_classes`. -/
def all_classes (comm : ℕ → Bool) (leaf : ℕ → ℕ) (k : qry → ℕ) (ts : List tm) : List qry :=
  ts.flatMap (classes comm leaf k)

/-! ## Attainment: the memoized evaluator -/

/-- BladeOrbitWork.v `memo`. -/
abbrev memo := List (qry × ℕ)

/-- BladeOrbitWork.v `lookup`. -/
def lookup (q : qry) : memo → Option ℕ
  | [] => none
  | (q', v) :: m => if q = q' then some v else lookup q m

/-- BladeOrbitWork.v `lookup_some`. -/
theorem lookup_some (q : qry) (m : memo) (v : ℕ) (h : lookup q m = some v) : (q, v) ∈ m := by
  induction m with
  | nil => simp [lookup] at h
  | cons p m ih =>
    obtain ⟨q', v'⟩ := p
    rw [lookup] at h
    split_ifs at h with e
    · simp only [Option.some.injEq] at h
      subst e h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- BladeOrbitWork.v `lookup_none`. -/
theorem lookup_none (q : qry) (m : memo) (h : lookup q m = none) : q ∉ m.map Prod.fst := by
  induction m with
  | nil => simp
  | cons p m ih =>
    obtain ⟨q', v'⟩ := p
    rw [lookup] at h
    split_ifs at h with e
    rw [List.map_cons, List.mem_cons]
    rintro (e' | hin)
    · exact e e'
    · exact ih h hin

/-- BladeOrbitWork.v `askM`: look the canonical query up before asking it. -/
def askM (comm : ℕ → Bool) {O : Type} (q : qry) (m : memo) (cont : ℕ → memo → prog qry ℕ O) :
    prog qry ℕ O :=
  match lookup (cq comm q) m with
  | some v => cont v m
  | none => .Ask (cq comm q) fun v => cont v ((cq comm q, v) :: m)

/-- BladeOrbitWork.v `evalM`. -/
def evalM (comm : ℕ → Bool) (leaf : ℕ → ℕ) {O : Type} :
    tm → memo → (ℕ → memo → prog qry ℕ O) → prog qry ℕ O
  | Leaf i, m, cont => cont (leaf i) m
  | App1 s t1, m, cont => evalM comm leaf t1 m fun v1 m1 => askM comm (Q1 s v1) m1 cont
  | App2 s t1 t2, m, cont =>
    evalM comm leaf t1 m fun v1 m1 =>
      evalM comm leaf t2 m1 fun v2 m2 => askM comm (Q2 s v1 v2) m2 cont

/-- BladeOrbitWork.v `evalAll`. -/
def evalAll (comm : ℕ → Bool) (leaf : ℕ → ℕ) :
    List tm → memo → List ℕ → prog qry ℕ (List ℕ)
  | [], _, acc => .Ret acc.reverse
  | t :: ts, m, acc => evalM comm leaf t m fun v m' => evalAll comm leaf ts m' (v :: acc)

/-- BladeOrbitWork.v `memo_prog`: evaluate bottom-up, asking each canonical query once. -/
def memo_prog (comm : ℕ → Bool) (leaf : ℕ → ℕ) (targets : List tm) : prog qry ℕ (List ℕ) :=
  evalAll comm leaf targets [] []

/-- BladeOrbitWork.v `mok`: the memo holds the oracle's values. -/
def mok (k : qry → ℕ) (m : memo) : Prop := ∀ q v, (q, v) ∈ m → k q = v

/-- BladeOrbitWork.v `askM_spec`. -/
theorem askM_spec (comm : ℕ → Bool) (k : qry → ℕ) (hk : Kc comm k) {O : Type} (q : qry)
    (m : memo) (cont : ℕ → memo → prog qry ℕ O) (hok : mok k m) (hnd : (m.map Prod.fst).Nodup) :
    ∃ (m' : memo) (newq : List qry),
      mok k m' ∧ (m'.map Prod.fst).Nodup ∧
      m'.map Prod.fst = newq.reverse ++ m.map Prod.fst ∧
      newq ⊆ [cq comm q] ∧
      run (askM comm q m cont) k = run (cont (k q) m') k ∧
      trace (askM comm q m cont) k = newq ++ trace (cont (k q) m') k := by
  unfold askM
  cases e : lookup (cq comm q) m with
  | some v =>
    have h := hok _ _ (lookup_some _ _ _ e)
    rw [Kc_cq comm k hk q] at h
    subst h
    exact ⟨m, [], hok, hnd, rfl, List.nil_subset _, rfl, rfl⟩
  | none =>
    refine ⟨(cq comm q, k q) :: m, [cq comm q], ?_, ?_, rfl, List.Subset.refl _, ?_, ?_⟩
    · intro q' v hin
      rcases List.mem_cons.mp hin with e' | hin
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
        exact Kc_cq comm k hk q
      · exact hok q' v hin
    · exact List.nodup_cons.mpr ⟨lookup_none _ _ e, hnd⟩
    · simp only [run, Kc_cq comm k hk q]
    · simp only [trace, Kc_cq comm k hk q, List.singleton_append]

/-- BladeOrbitWork.v `evalM_spec`. -/
theorem evalM_spec (comm : ℕ → Bool) (leaf : ℕ → ℕ) (k : qry → ℕ) (hk : Kc comm k) :
    ∀ (t : tm) {O : Type} (cont : ℕ → memo → prog qry ℕ O) (m : memo),
      mok k m → (m.map Prod.fst).Nodup →
      ∃ (m' : memo) (newq : List qry),
        mok k m' ∧ (m'.map Prod.fst).Nodup ∧
        m'.map Prod.fst = newq.reverse ++ m.map Prod.fst ∧
        newq ⊆ classes comm leaf k t ∧
        run (evalM comm leaf t m cont) k = run (cont (eval leaf k t) m') k ∧
        trace (evalM comm leaf t m cont) k = newq ++ trace (cont (eval leaf k t) m') k := by
  intro t
  induction t with
  | Leaf i =>
    intro O cont m hok hnd
    exact ⟨m, [], hok, hnd, rfl, List.nil_subset _, rfl, rfl⟩
  | App1 s t1 ih1 =>
    intro O cont m hok hnd
    obtain ⟨m1, n1, hok1, hnd1, hk1, hin1, hr1, ht1⟩ :=
      ih1 (fun v1 m1 => askM comm (Q1 s v1) m1 cont) m hok hnd
    obtain ⟨m2, n2, hok2, hnd2, hk2, hin2, hr2, ht2⟩ :=
      askM_spec comm k hk (Q1 s (eval leaf k t1)) m1 cont hok1 hnd1
    refine ⟨m2, n1 ++ n2, hok2, hnd2, ?_, ?_, ?_, ?_⟩
    · rw [hk2, hk1, List.reverse_append, List.append_assoc]
    · rw [classes, List.append_subset]
      exact ⟨fun x hx => List.mem_cons_of_mem _ (hin1 hx),
        fun x hx => List.mem_cons.mpr (Or.inl (List.mem_singleton.mp (hin2 hx)))⟩
    · rw [evalM, hr1, hr2, eval]
    · rw [evalM, ht1, ht2, eval, List.append_assoc]
  | App2 s t1 t2 ih1 ih2 =>
    intro O cont m hok hnd
    obtain ⟨m1, n1, hok1, hnd1, hk1, hin1, hr1, ht1⟩ :=
      ih1 (fun v1 m1 => evalM comm leaf t2 m1 fun v2 m2 => askM comm (Q2 s v1 v2) m2 cont)
        m hok hnd
    obtain ⟨m2, n2, hok2, hnd2, hk2, hin2, hr2, ht2⟩ :=
      ih2 (fun v2 m2 => askM comm (Q2 s (eval leaf k t1) v2) m2 cont) m1 hok1 hnd1
    obtain ⟨m3, n3, hok3, hnd3, hk3, hin3, hr3, ht3⟩ :=
      askM_spec comm k hk (Q2 s (eval leaf k t1) (eval leaf k t2)) m2 cont hok2 hnd2
    refine ⟨m3, n1 ++ (n2 ++ n3), hok3, hnd3, ?_, ?_, ?_, ?_⟩
    · rw [hk3, hk2, hk1, List.reverse_append, List.reverse_append, List.append_assoc,
        List.append_assoc]
    · rw [classes, List.append_subset, List.append_subset]
      exact ⟨fun x hx => List.mem_cons_of_mem _ (List.mem_append_left _ (hin1 hx)),
        fun x hx => List.mem_cons_of_mem _ (List.mem_append_right _ (hin2 hx)),
        fun x hx => List.mem_cons.mpr (Or.inl (List.mem_singleton.mp (hin3 hx)))⟩
    · rw [evalM, hr1, hr2, hr3, eval]
    · rw [evalM, ht1, ht2, ht3, eval, List.append_assoc, List.append_assoc]

/-- BladeOrbitWork.v `evalAll_spec`. -/
theorem evalAll_spec (comm : ℕ → Bool) (leaf : ℕ → ℕ) (k : qry → ℕ) (hk : Kc comm k) :
    ∀ (ts : List tm) (m : memo) (acc : List ℕ), mok k m → (m.map Prod.fst).Nodup →
      run (evalAll comm leaf ts m acc) k = acc.reverse ++ ts.map (eval leaf k) ∧
      ((trace (evalAll comm leaf ts m acc) k).reverse ++ m.map Prod.fst).Nodup ∧
      trace (evalAll comm leaf ts m acc) k ⊆ all_classes comm leaf k ts := by
  intro ts
  induction ts with
  | nil =>
    intro m acc _ hnd
    refine ⟨?_, hnd, List.nil_subset _⟩
    simp [evalAll, run]
  | cons t ts ih =>
    intro m acc hok hnd
    obtain ⟨m1, n1, hok1, hnd1, hk1, hin1, hr1, ht1⟩ :=
      evalM_spec comm leaf k hk t (fun v m' => evalAll comm leaf ts m' (v :: acc)) m hok hnd
    obtain ⟨hr2, hnd2, hin2⟩ := ih m1 (eval leaf k t :: acc) hok1 hnd1
    rw [evalAll, hr1, ht1]
    refine ⟨?_, ?_, ?_⟩
    · rw [hr2]
      simp
    · rw [List.reverse_append, List.append_assoc, ← hk1]
      exact hnd2
    · rw [all_classes, List.flatMap_cons, List.append_subset]
      exact ⟨fun x hx => List.mem_append_left _ (hin1 hx),
        fun x hx => List.mem_append_right _ (hin2 hx)⟩

/-- BladeOrbitWork.v `memo_prog_correct`. -/
theorem memo_prog_correct (comm : ℕ → Bool) (leaf : ℕ → ℕ) (k : qry → ℕ) (hk : Kc comm k)
    (targets : List tm) : run (memo_prog comm leaf targets) k = targets.map (eval leaf k) :=
  (evalAll_spec comm leaf k hk targets [] [] (by simp [mok]) List.nodup_nil).1

/-- BladeOrbitWork.v `memo_prog_cost`: at most one question per class. -/
theorem memo_prog_cost (comm : ℕ → Bool) (leaf : ℕ → ℕ) (k : qry → ℕ) (hk : Kc comm k)
    (targets : List tm) :
    (trace (memo_prog comm leaf targets) k).length ≤
      (all_classes comm leaf k targets).dedup.length := by
  obtain ⟨_, hnd, hin⟩ :=
    evalAll_spec comm leaf k hk targets [] [] (by simp [mok]) List.nodup_nil
  rw [List.map_nil, List.append_nil, List.nodup_reverse] at hnd
  exact hnd.length_le_of_subset fun x hx => List.mem_dedup.mpr (hin hx)

/-! ## The lower bound: the free model -/

/-- BladeOrbitWork.v `kfree`: the oracle that is a perfect hash of its canonical query. -/
def kfree (comm : ℕ → Bool) (hash : qry → ℕ) (q : qry) : ℕ := hash (cq comm q)

/-- BladeOrbitWork.v `kfree_Kc`. -/
theorem kfree_Kc (comm : ℕ → Bool) (hash : qry → ℕ) : Kc comm (kfree comm hash) := by
  intro s a b h
  rw [kfree, kfree, cq_swap comm s a b h]

/-- BladeOrbitWork.v `kp`: the adversary, the free oracle moved to the spare value on one
class. -/
def kp (comm : ℕ → Bool) (hash : qry → ℕ) (fresh : ℕ) (c0 q : qry) : ℕ :=
  if cq comm q = c0 then fresh else kfree comm hash q

/-- BladeOrbitWork.v `kp_Kc`. -/
theorem kp_Kc (comm : ℕ → Bool) (hash : qry → ℕ) (fresh : ℕ) (c0 : qry) :
    Kc comm (kp comm hash fresh c0) := by
  intro s a b h
  rw [kp, kp, cq_swap comm s a b h, kfree_Kc comm hash s a b h]

/-- BladeOrbitWork.v `below_same`: below the perturbed class nothing changes. -/
theorem below_same (comm : ℕ → Bool) (leaf : ℕ → ℕ) (hash : qry → ℕ) (fresh : ℕ) (c0 : qry)
    (x : tm) (hn : c0 ∉ classes comm leaf (kfree comm hash) x) :
    eval leaf (kp comm hash fresh c0) x = eval leaf (kfree comm hash) x := by
  induction x with
  | Leaf i => rfl
  | App1 s x1 ih1 =>
    rw [classes, List.mem_cons, not_or] at hn
    rw [eval, ih1 hn.2, eval, kp, ite_eq_right (Ne.symm hn.1)]
  | App2 s x1 x2 ih1 ih2 =>
    rw [classes, List.mem_cons, not_or, List.mem_append, not_or] at hn
    rw [eval, ih1 hn.2.1, ih2 hn.2.2, eval, kp, ite_eq_right (Ne.symm hn.1)]

/-- BladeOrbitWork.v `root_fresh`: at the perturbed class the value is the spare one. -/
theorem root_fresh (comm : ℕ → Bool) (leaf : ℕ → ℕ) (hash : qry → ℕ) (fresh : ℕ) (c0 : qry)
    (u : tm) (hr : rootc comm leaf (kfree comm hash) u = some c0)
    (hn : c0 ∉ kidc comm leaf (kfree comm hash) u) :
    eval leaf (kp comm hash fresh c0) u = fresh := by
  cases u with
  | Leaf i => simp [rootc] at hr
  | App1 s u1 =>
    rw [rootc, Option.some.injEq] at hr
    rw [eval, below_same comm leaf hash fresh c0 u1 hn, kp, ite_eq_left hr]
  | App2 s u1 u2 =>
    rw [rootc, Option.some.injEq] at hr
    rw [kidc, List.mem_append, not_or] at hn
    rw [eval, below_same comm leaf hash fresh c0 u1 hn.1,
      below_same comm leaf hash fresh c0 u2 hn.2, kp, ite_eq_left hr]

/-- BladeOrbitWork.v `taint`: the values that contain the spare one. -/
inductive taint (comm : ℕ → Bool) (hash : qry → ℕ) (fresh : ℕ) : ℕ → Prop
  | taint_fresh : taint comm hash fresh fresh
  | taint_1 : ∀ s a, taint comm hash fresh a → taint comm hash fresh (hash (cq comm (Q1 s a)))
  | taint_2l : ∀ s a b, taint comm hash fresh a →
      taint comm hash fresh (hash (cq comm (Q2 s a b)))
  | taint_2r : ∀ s a b, taint comm hash fresh b →
      taint comm hash fresh (hash (cq comm (Q2 s a b)))

/-- BladeOrbitWork.v `clean`: the values the free model builds from the data. -/
inductive clean (comm : ℕ → Bool) (leaf : ℕ → ℕ) (hash : qry → ℕ) : ℕ → Prop
  | clean_leaf : ∀ i, clean comm leaf hash (leaf i)
  | clean_1 : ∀ s a, clean comm leaf hash a → clean comm leaf hash (hash (cq comm (Q1 s a)))
  | clean_2 : ∀ s a b, clean comm leaf hash a → clean comm leaf hash b →
      clean comm leaf hash (hash (cq comm (Q2 s a b)))

/-- BladeOrbitWork.v `clean_eval`. -/
theorem clean_eval (comm : ℕ → Bool) (leaf : ℕ → ℕ) (hash : qry → ℕ) (t : tm) :
    clean comm leaf hash (eval leaf (kfree comm hash) t) := by
  induction t with
  | Leaf i => exact .clean_leaf i
  | App1 s t1 ih1 => exact .clean_1 s _ ih1
  | App2 s t1 t2 ih1 ih2 => exact .clean_2 s _ _ ih1 ih2

/-- BladeOrbitWork.v `taint_up`: a tainted argument taints the result. -/
theorem taint_up (comm : ℕ → Bool) (leaf : ℕ → ℕ) (hash : qry → ℕ) (fresh : ℕ) (c0 : qry)
    (u t : tm) (hs : sub u t) (hu : eval leaf (kp comm hash fresh c0) u = fresh) :
    taint comm hash fresh (eval leaf (kp comm hash fresh c0) t) := by
  induction hs with
  | sub_refl =>
    rw [hu]
    exact .taint_fresh
  | sub_1 s t1 _ ih =>
    rw [eval, kp]
    split_ifs
    · exact .taint_fresh
    · exact .taint_1 s _ ih
  | sub_2l s t1 t2 _ ih =>
    rw [eval, kp]
    split_ifs
    · exact .taint_fresh
    · exact .taint_2l s _ _ ih
  | sub_2r s t1 t2 _ ih =>
    rw [eval, kp]
    split_ifs
    · exact .taint_fresh
    · exact .taint_2r s _ _ ih

/-- BladeOrbitWork.v `taint_inv`. -/
theorem taint_inv (comm : ℕ → Bool) (hash : qry → ℕ) (fresh v : ℕ)
    (h : taint comm hash fresh v) :
    v = fresh ∨
    (∃ s a, taint comm hash fresh a ∧ v = hash (cq comm (Q1 s a))) ∨
    (∃ s a b, (taint comm hash fresh a ∨ taint comm hash fresh b) ∧
      v = hash (cq comm (Q2 s a b))) := by
  cases h with
  | taint_fresh => exact Or.inl rfl
  | taint_1 s a h => exact Or.inr (Or.inl ⟨s, a, h, rfl⟩)
  | taint_2l s a b h => exact Or.inr (Or.inr ⟨s, a, b, Or.inl h, rfl⟩)
  | taint_2r s a b h => exact Or.inr (Or.inr ⟨s, a, b, Or.inr h, rfl⟩)

/-- BladeOrbitWork.v `cq_Q2_not_Q1`. -/
theorem cq_Q2_not_Q1 (comm : ℕ → Bool) (s a b s' a' : ℕ) :
    cq comm (Q2 s a b) ≠ Q1 s' a' := by
  obtain ⟨x, y, e, _⟩ := cq_shape comm s a b
  simp [e]

/-- BladeOrbitWork.v `cq_Q2_eq`. -/
theorem cq_Q2_eq (comm : ℕ → Bool) (s a b s' a' b' : ℕ)
    (e : cq comm (Q2 s a b) = cq comm (Q2 s' a' b')) :
    (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a) := by
  obtain ⟨x, y, ex, hxy⟩ := cq_shape comm s a b
  obtain ⟨x', y', ex', hxy'⟩ := cq_shape comm s' a' b'
  rw [ex, ex', Q2.injEq] at e
  omega

/-- BladeOrbitWork.v `clean_not_taint`: no free-model value is tainted. -/
theorem clean_not_taint (comm : ℕ → Bool) (leaf : ℕ → ℕ) (hash : qry → ℕ) (fresh : ℕ)
    (hash_inj : ∀ q q', hash q = hash q' → q = q') (hash_leaf : ∀ q i, hash q ≠ leaf i)
    (fresh_leaf : ∀ i, fresh ≠ leaf i) (fresh_hash : ∀ q, fresh ≠ hash q)
    (v : ℕ) (hc : clean comm leaf hash v) (ht : taint comm hash fresh v) : False := by
  induction hc with
  | clean_leaf i =>
    rcases taint_inv comm hash fresh _ ht with e | ⟨s', a', _, e⟩ | ⟨s', a', b', _, e⟩
    · exact fresh_leaf i e.symm
    · exact hash_leaf _ i e.symm
    · exact hash_leaf _ i e.symm
  | clean_1 s a _ iha =>
    rcases taint_inv comm hash fresh _ ht with e | ⟨s', a', ht', e⟩ | ⟨s', a', b', _, e⟩
    · exact fresh_hash _ e.symm
    · have e' := hash_inj _ _ e
      simp only [cq, Q1.injEq] at e'
      exact iha (e'.2 ▸ ht')
    · exact cq_Q2_not_Q1 comm _ _ _ _ _ (hash_inj _ _ e).symm
  | clean_2 s a b _ _ iha ihb =>
    rcases taint_inv comm hash fresh _ ht with e | ⟨s', a', _, e⟩ | ⟨s', a', b', ht', e⟩
    · exact fresh_hash _ e.symm
    · exact cq_Q2_not_Q1 comm _ _ _ _ _ (hash_inj _ _ e)
    · rcases cq_Q2_eq comm _ _ _ _ _ _ (hash_inj _ _ e) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ht'.elim iha ihb
      · exact ht'.elim ihb iha

/-- BladeOrbitWork.v `min_bad`: every term has all its classes in `S`, or contains a minimal
subterm whose class escapes `S`. -/
theorem min_bad (comm : ℕ → Bool) (leaf : ℕ → ℕ) (hash : qry → ℕ) (S : List qry) (t : tm) :
    (∀ c, c ∈ classes comm leaf (kfree comm hash) t → c ∈ S) ∨
    (∃ u c0, sub u t ∧ rootc comm leaf (kfree comm hash) u = some c0 ∧ c0 ∉ S ∧
      ∀ c, c ∈ kidc comm leaf (kfree comm hash) u → c ∈ S) := by
  induction t with
  | Leaf i => exact Or.inl fun c hc => absurd hc (by simp [classes])
  | App1 s t1 ih1 =>
    rcases ih1 with g1 | ⟨u, c0, hs, h⟩
    · by_cases hi : cq comm (Q1 s (eval leaf (kfree comm hash) t1)) ∈ S
      · left
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hi
        · exact g1 c hc
      · exact Or.inr ⟨App1 s t1, _, .sub_refl, rfl, hi, g1⟩
    · exact Or.inr ⟨u, c0, .sub_1 _ _ hs, h⟩
  | App2 s t1 t2 ih1 ih2 =>
    rcases ih1 with g1 | ⟨u, c0, hs, h⟩
    · rcases ih2 with g2 | ⟨u, c0, hs, h⟩
      · have g : ∀ c, c ∈ kidc comm leaf (kfree comm hash) (App2 s t1 t2) → c ∈ S :=
          fun c hc => (List.mem_append.mp hc).elim (g1 c) (g2 c)
        by_cases hi : cq comm (Q2 s (eval leaf (kfree comm hash) t1)
            (eval leaf (kfree comm hash) t2)) ∈ S
        · left
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact hi
          · exact g c hc
        · exact Or.inr ⟨App2 s t1 t2, _, .sub_refl, rfl, hi, g⟩
      · exact Or.inr ⟨u, c0, .sub_2r _ _ _ hs, h⟩
    · exact Or.inr ⟨u, c0, .sub_2l _ _ _ hs, h⟩

/-- BladeOrbitWork.v `orbit_work_lower_bound` (T3, lower bound): a program correct for every
oracle in the law class asks at least as many questions as its targets have distinct subterm
classes. -/
theorem orbit_work_lower_bound (comm : ℕ → Bool) (leaf : ℕ → ℕ) (hash : qry → ℕ) (fresh : ℕ)
    (hash_inj : ∀ q q', hash q = hash q' → q = q') (hash_leaf : ∀ q i, hash q ≠ leaf i)
    (fresh_leaf : ∀ i, fresh ≠ leaf i) (fresh_hash : ∀ q, fresh ≠ hash q)
    (targets : List tm) (P : prog qry ℕ (List ℕ))
    (hcor : ∀ k, Kc comm k → run P k = targets.map (eval leaf k)) :
    (all_classes comm leaf (kfree comm hash) targets).dedup.length ≤
      (trace P (kfree comm hash)).length := by
  rw [← List.length_map (as := trace P (kfree comm hash)) (cq comm)]
  refine (List.nodup_dedup _).length_le_of_subset fun c hc => ?_
  by_contra hni
  obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hc)
  rcases min_bad comm leaf hash ((trace P (kfree comm hash)).map (cq comm)) t with
    g | ⟨u, c0, hs, hr, hn, hk⟩
  · exact hni (g c hct)
  · have hag : ∀ q, q ∈ trace P (kfree comm hash) →
        kp comm hash fresh c0 q = kfree comm hash q := by
      intro q hq
      rw [kp, ite_eq_right]
      rintro rfl
      exact hn (List.mem_map_of_mem hq)
    have hrun := (run_agree P (kfree comm hash) (kp comm hash fresh c0) hag).1
    rw [hcor _ (kp_Kc comm hash fresh c0), hcor _ (kfree_Kc comm hash)] at hrun
    have et := List.map_inj_left.mp hrun t ht
    have hu : eval leaf (kp comm hash fresh c0) u = fresh :=
      root_fresh comm leaf hash fresh c0 u hr fun h => hn (hk c0 h)
    refine clean_not_taint comm leaf hash fresh hash_inj hash_leaf fresh_leaf fresh_hash _
      (clean_eval comm leaf hash t) ?_
    rw [← et]
    exact taint_up comm leaf hash fresh c0 u t hs hu

/-- BladeOrbitWork.v `orbit_work_attained` (T3, attainment): in the free model the memoized
evaluator asks exactly one question per class. -/
theorem orbit_work_attained (comm : ℕ → Bool) (leaf : ℕ → ℕ) (hash : qry → ℕ) (fresh : ℕ)
    (hash_inj : ∀ q q', hash q = hash q' → q = q') (hash_leaf : ∀ q i, hash q ≠ leaf i)
    (fresh_leaf : ∀ i, fresh ≠ leaf i) (fresh_hash : ∀ q, fresh ≠ hash q) (targets : List tm) :
    (trace (memo_prog comm leaf targets) (kfree comm hash)).length =
      (all_classes comm leaf (kfree comm hash) targets).dedup.length :=
  Nat.le_antisymm (memo_prog_cost comm leaf _ (kfree_Kc comm hash) targets)
    (orbit_work_lower_bound comm leaf hash fresh hash_inj hash_leaf fresh_leaf fresh_hash targets
      _ fun k hk => memo_prog_correct comm leaf k hk targets)

/-- BladeOrbitWork.v `uniform_optimality_pipeline`: no correct program beats the memoized
evaluator in the free model. -/
theorem uniform_optimality_pipeline (comm : ℕ → Bool) (leaf : ℕ → ℕ) (hash : qry → ℕ) (fresh : ℕ)
    (hash_inj : ∀ q q', hash q = hash q' → q = q') (hash_leaf : ∀ q i, hash q ≠ leaf i)
    (fresh_leaf : ∀ i, fresh ≠ leaf i) (fresh_hash : ∀ q, fresh ≠ hash q)
    (targets : List tm) (P : prog qry ℕ (List ℕ))
    (hcor : ∀ k, Kc comm k → run P k = targets.map (eval leaf k)) :
    (trace (memo_prog comm leaf targets) (kfree comm hash)).length ≤
      (trace P (kfree comm hash)).length := by
  rw [orbit_work_attained comm leaf hash fresh hash_inj hash_leaf fresh_leaf fresh_hash]
  exact orbit_work_lower_bound comm leaf hash fresh hash_inj hash_leaf fresh_leaf fresh_hash
    targets P hcor

/-! ## The orbit work formula on the two-node pipeline `Out(i, j) = g(h(A i), h(A j))` -/

/-- BladeOrbitWork.v `cell`. -/
def cell (sh sg : ℕ) (ij : ℕ × ℕ) : tm :=
  App2 sg (App1 sh (Leaf ij.1)) (App1 sh (Leaf ij.2))

/-- BladeOrbitWork.v `dense`. -/
def dense (n : ℕ) : List (ℕ × ℕ) := List.range' 0 n ×ˢ List.range' 0 n

/-- BladeOrbitWork.v `targets2`. -/
def targets2 (sh sg n : ℕ) : List tm := (dense n).map (cell sh sg)

/-- BladeOrbitWork.v `hval`. -/
def hval (leaf : ℕ → ℕ) (hash : qry → ℕ) (sh i : ℕ) : ℕ := hash (Q1 sh (leaf i))

/-- BladeOrbitWork.v `hval_inj`. -/
theorem hval_inj (leaf : ℕ → ℕ) (hash : qry → ℕ) (hash_inj : ∀ q q', hash q = hash q' → q = q')
    (leaf_inj : ∀ i j, leaf i = leaf j → i = j) (sh i j : ℕ)
    (e : hval leaf hash sh i = hval leaf hash sh j) : i = j :=
  leaf_inj i j (Q1.inj (hash_inj _ _ e)).2

/-- BladeOrbitWork.v `classes_cell`. -/
theorem classes_cell (comm : ℕ → Bool) (leaf : ℕ → ℕ) (hash : qry → ℕ) (sh sg i j : ℕ) :
    classes comm leaf (kfree comm hash) (cell sh sg (i, j)) =
      [cq comm (Q2 sg (hval leaf hash sh i) (hval leaf hash sh j)),
        Q1 sh (leaf i), Q1 sh (leaf j)] := rfl

/-- BladeOrbitWork.v `hnode`: node `h`'s classes. -/
def hnode (leaf : ℕ → ℕ) (sh n : ℕ) : List qry :=
  (List.range' 0 n).map fun i => Q1 sh (leaf i)

/-- BladeOrbitWork.v `gnode`: node `g`'s classes. -/
def gnode (comm : ℕ → Bool) (leaf : ℕ → ℕ) (hash : qry → ℕ) (sh sg n : ℕ) : List qry :=
  (enum 2 0 n).map fun t =>
    cq comm (Q2 sg (hval leaf hash sh (t.getD 0 0)) (hval leaf hash sh (t.getD 1 0)))

/-- BladeOrbitWork.v `canonical2`. -/
theorem canonical2 (n : ℕ) (t : List ℕ) (h : canonical 2 0 n t) :
    ∃ i j, t = [i, j] ∧ i ≤ j ∧ j < n := by
  match t, h with
  | [i, j], h => exact ⟨i, j, rfl, h.2.1.1, h.2.1.2⟩

/-- BladeOrbitWork.v `gnode_NoDup`. -/
theorem gnode_NoDup (comm : ℕ → Bool) (leaf : ℕ → ℕ) (hash : qry → ℕ)
    (hash_inj : ∀ q q', hash q = hash q' → q = q')
    (leaf_inj : ∀ i j, leaf i = leaf j → i = j) (sh sg n : ℕ) :
    (gnode comm leaf hash sh sg n).Nodup := by
  refine (enum_NoDup 2 0 n).map_on fun t ht t' ht' e => ?_
  obtain ⟨i, j, rfl, hij, _⟩ := canonical2 n t (enum_sound _ _ _ _ ht)
  obtain ⟨i', j', rfl, hij', _⟩ := canonical2 n t' (enum_sound _ _ _ _ ht')
  have hi := hval_inj leaf hash hash_inj leaf_inj sh
  rcases cq_Q2_eq comm _ _ _ _ _ _ e with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have e1' : i' = i := hi _ _ e1
    have e2' : j' = j := hi _ _ e2
    rw [e1', e2']
  · have e1' : i' = j := hi _ _ e1
    have e2' : j' = i := hi _ _ e2
    rw [show i' = i by omega, show j' = j by omega]

/-- BladeOrbitWork.v `nodes_NoDup`. -/
theorem nodes_NoDup (comm : ℕ → Bool) (leaf : ℕ → ℕ) (hash : qry → ℕ)
    (hash_inj : ∀ q q', hash q = hash q' → q = q')
    (leaf_inj : ∀ i j, leaf i = leaf j → i = j) (sh sg n : ℕ) :
    (hnode leaf sh n ++ gnode comm leaf hash sh sg n).Nodup := by
  refine List.nodup_append'.mpr ⟨?_, gnode_NoDup comm leaf hash hash_inj leaf_inj sh sg n, ?_⟩
  · exact List.Nodup.map (fun x y e => leaf_inj x y (Q1.inj e).2) List.nodup_range'
  · intro q h1 h2
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1
    obtain ⟨t, _, e⟩ := List.mem_map.mp h2
    exact cq_Q2_not_Q1 comm _ _ _ _ _ e

/-- BladeOrbitWork.v `g_class_in`. -/
theorem g_class_in (comm : ℕ → Bool) (leaf : ℕ → ℕ) (hash : qry → ℕ) (sh sg : ℕ)
    (sg_comm : comm sg = true) (n i j : ℕ) (hi : i < n) (hj : j < n) :
    cq comm (Q2 sg (hval leaf hash sh i) (hval leaf hash sh j)) ∈
      gnode comm leaf hash sh sg n := by
  rcases Nat.le_total i j with h | h
  · exact List.mem_map.mpr ⟨[i, j], enum_complete _ _ _ _
      ⟨⟨Nat.zero_le _, hi⟩, ⟨h, hj⟩, trivial⟩, rfl⟩
  · exact List.mem_map.mpr ⟨[j, i], enum_complete _ _ _ _
      ⟨⟨Nat.zero_le _, hj⟩, ⟨h, hi⟩, trivial⟩, cq_swap comm sg _ _ sg_comm⟩

/-- BladeOrbitWork.v `nodes_are_the_classes`. -/
theorem nodes_are_the_classes (comm : ℕ → Bool) (leaf : ℕ → ℕ) (hash : qry → ℕ) (sh sg : ℕ)
    (sg_comm : comm sg = true) (n : ℕ) (q : qry) :
    q ∈ all_classes comm leaf (kfree comm hash) (targets2 sh sg n) ↔
      q ∈ hnode leaf sh n ++ gnode comm leaf hash sh sg n := by
  have hd : ∀ i j, (i, j) ∈ dense n ↔ i < n ∧ j < n := by
    intro i j
    rw [dense, List.mem_product, List.mem_range'_1, List.mem_range'_1]
    omega
  have hm : ∀ i, i ∈ List.range' 0 n ↔ i < n := by
    intro i
    rw [List.mem_range'_1]
    omega
  constructor
  · intro h
    obtain ⟨t, ht, hq⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hi, hj⟩ := (hd i j).mp hij
    rw [classes_cell] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact List.mem_append_right _ (g_class_in comm leaf hash sh sg sg_comm n i j hi hj)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨i, (hm i).mpr hi, rfl⟩)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨j, (hm j).mpr hj, rfl⟩)
  · intro h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      have hi' := (hm i).mp hi
      refine List.mem_flatMap.mpr ⟨cell sh sg (i, i),
        List.mem_map_of_mem ((hd i i).mpr ⟨hi', hi'⟩), ?_⟩
      rw [classes_cell]
      simp
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
      obtain ⟨i, j, rfl, hij, hj⟩ := canonical2 n t (enum_sound _ _ _ _ ht)
      refine List.mem_flatMap.mpr ⟨cell sh sg (i, j),
        List.mem_map_of_mem ((hd i j).mpr ⟨by omega, hj⟩), ?_⟩
      rw [classes_cell]
      exact List.mem_cons_self

/-- BladeOrbitWork.v `two_node_orbit_work`: `W = n + C(n + 1, 2)`. -/
theorem two_node_orbit_work (comm : ℕ → Bool) (leaf : ℕ → ℕ) (hash : qry → ℕ)
    (hash_inj : ∀ q q', hash q = hash q' → q = q')
    (leaf_inj : ∀ i j, leaf i = leaf j → i = j) (sh sg : ℕ) (sg_comm : comm sg = true) (n : ℕ) :
    (all_classes comm leaf (kfree comm hash) (targets2 sh sg n)).dedup.length =
      n + C (n + 1) 2 := by
  have hp : (all_classes comm leaf (kfree comm hash) (targets2 sh sg n)).dedup.Perm
      (hnode leaf sh n ++ gnode comm leaf hash sh sg n) :=
    (List.perm_ext_iff_of_nodup (List.nodup_dedup _)
      (nodes_NoDup comm leaf hash hash_inj leaf_inj sh sg n)).mpr fun q =>
        List.mem_dedup.trans (nodes_are_the_classes comm leaf hash sh sg sg_comm n q)
  rw [hp.length_eq, List.length_append, hnode, gnode, List.length_map, List.length_map,
    List.length_range', storage_cardinality]
  rfl

/-- BladeOrbitWork.v `two_node_fused_work`: the fused nest meets `3 n²` class occurrences. -/
theorem two_node_fused_work (comm : ℕ → Bool) (leaf : ℕ → ℕ) (hash : qry → ℕ) (sh sg n : ℕ) :
    (all_classes comm leaf (kfree comm hash) (targets2 sh sg n)).length = 3 * (n * n) := by
  have h : ∀ l : List (ℕ × ℕ),
      ((l.map (cell sh sg)).flatMap (classes comm leaf (kfree comm hash))).length =
        3 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons ij l ih =>
      obtain ⟨i, j⟩ := ij
      rw [List.map_cons, List.flatMap_cons, List.length_append, ih, classes_cell]
      simp only [List.length_cons, List.length_nil]
      omega
  rw [all_classes, targets2, h, dense, List.length_product, List.length_range']

/-- BladeOrbitWork.v `two_node_optimal`: forced and attained. -/
theorem two_node_optimal (comm : ℕ → Bool) (leaf : ℕ → ℕ) (hash : qry → ℕ) (fresh : ℕ)
    (hash_inj : ∀ q q', hash q = hash q' → q = q') (hash_leaf : ∀ q i, hash q ≠ leaf i)
    (fresh_leaf : ∀ i, fresh ≠ leaf i) (fresh_hash : ∀ q, fresh ≠ hash q)
    (leaf_inj : ∀ i j, leaf i = leaf j → i = j) (sh sg : ℕ) (sg_comm : comm sg = true) (n : ℕ)
    (P : prog qry ℕ (List ℕ))
    (hcor : ∀ k, Kc comm k → run P k = (targets2 sh sg n).map (eval leaf k)) :
    n + C (n + 1) 2 ≤ (trace P (kfree comm hash)).length ∧
      (trace (memo_prog comm leaf (targets2 sh sg n)) (kfree comm hash)).length =
        n + C (n + 1) 2 := by
  rw [orbit_work_attained comm leaf hash fresh hash_inj hash_leaf fresh_leaf fresh_hash,
    ← two_node_orbit_work comm leaf hash hash_inj leaf_inj sh sg sg_comm n]
  exact ⟨orbit_work_lower_bound comm leaf hash fresh hash_inj hash_leaf fresh_leaf fresh_hash _ P
    hcor, rfl⟩

/-! ## The free model exists over `ℕ` -/

/-- BladeOrbitWork.v `cleaf`. -/
def cleaf (i : ℕ) : ℕ := 3 * i

/-- BladeOrbitWork.v `cfresh`. -/
def cfresh : ℕ := 2

/-- BladeOrbitWork.v `ccode`. -/
def ccode : qry → ℕ
  | Q1 s a => 2 * to_nat (s, a)
  | Q2 s a b => 2 * to_nat (s, to_nat (a, b)) + 1

/-- BladeOrbitWork.v `chash`. -/
def chash (q : qry) : ℕ := 3 * ccode q + 1

/-- BladeOrbitWork.v `chash_inj`. -/
theorem chash_inj (q q' : qry) (e : chash q = chash q') : q = q' := by
  have ec : ccode q = ccode q' := by
    simp only [chash] at e
    omega
  cases q with
  | Q1 s a =>
    cases q' with
    | Q1 s' a' =>
      simp only [ccode] at ec
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj
        (to_nat_inj _ _ (show to_nat (s, a) = to_nat (s', a') by omega))
      rfl
    | Q2 s' a' b' =>
      simp only [ccode] at ec
      omega
  | Q2 s a b =>
    cases q' with
    | Q1 s' a' =>
      simp only [ccode] at ec
      omega
    | Q2 s' a' b' =>
      simp only [ccode] at ec
      obtain ⟨rfl, e2⟩ := Prod.mk.inj (to_nat_inj _ _
        (show to_nat (s, to_nat (a, b)) = to_nat (s', to_nat (a', b')) by omega))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (to_nat_inj _ _ e2)
      rfl

/-- BladeOrbitWork.v `chash_cleaf`. -/
theorem chash_cleaf (q : qry) (i : ℕ) : chash q ≠ cleaf i := by
  unfold chash cleaf
  omega

/-- BladeOrbitWork.v `cfresh_cleaf`. -/
theorem cfresh_cleaf (i : ℕ) : cfresh ≠ cleaf i := by
  unfold cfresh cleaf
  omega

/-- BladeOrbitWork.v `cfresh_chash`. -/
theorem cfresh_chash (q : qry) : cfresh ≠ chash q := by
  unfold cfresh chash
  omega

/-- BladeOrbitWork.v `orbit_work_nat`: T3 over `ℕ`, with every hypothesis discharged. -/
theorem orbit_work_nat (comm : ℕ → Bool) (targets : List tm) :
    (∀ k, Kc comm k → run (memo_prog comm cleaf targets) k = targets.map (eval cleaf k)) ∧
    (∀ P : prog qry ℕ (List ℕ),
      (∀ k, Kc comm k → run P k = targets.map (eval cleaf k)) →
      (trace (memo_prog comm cleaf targets) (kfree comm chash)).length ≤
        (trace P (kfree comm chash)).length) :=
  ⟨fun k hk => memo_prog_correct comm cleaf k hk targets,
    uniform_optimality_pipeline comm cleaf chash cfresh chash_inj chash_cleaf cfresh_cleaf
      cfresh_chash targets⟩

/-- BladeOrbitWork.v `two_node_orbit_work_nat`: the two-node count, closed; `h` is symbol 0 and
`g` is symbol 1, declared commutative. -/
theorem two_node_orbit_work_nat (n : ℕ) (P : prog qry ℕ (List ℕ)) :
    let comm : ℕ → Bool := fun s => s == 1
    (∀ k, Kc comm k → run P k = (targets2 0 1 n).map (eval cleaf k)) →
    n + C (n + 1) 2 ≤ (trace P (kfree comm chash)).length ∧
      (trace (memo_prog comm cleaf (targets2 0 1 n)) (kfree comm chash)).length =
        n + C (n + 1) 2 := by
  intro comm hcor
  exact two_node_optimal comm cleaf chash cfresh chash_inj chash_cleaf cfresh_cleaf cfresh_chash
    (fun i j e => by unfold cleaf at e; omega) 0 1 rfl n P hcor

/-- BladeOrbitWork.v `two_node_computed`: 9 questions against 27 class occurrences at
`n = 3`. -/
theorem two_node_computed :
    let comm : ℕ → Bool := fun s => s == 1
    let ktest : qry → ℕ := fun q => match q with
      | Q1 _ a => 10 + a
      | Q2 _ a b => 100 + 7 * (a + b) + a * b
    (trace (memo_prog comm (fun i => i) (targets2 0 1 3)) ktest).length = 9 ∧
    (all_classes comm (fun i => i) ktest (targets2 0 1 3)).length = 27 ∧
    3 + C (3 + 1) 2 = 9 := by
  decide

end Blade.OrbitWork
