module

public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Int.Cast.Basic
public import BladeProofs.DMWF
public import BladeProofs.Shape
public import BladeProofs.TrinityAsym
public import BladeProofs.Binomial
public import BladeProofs.Compute
public import BladeProofs.Monad
public import BladeProofs.MixedRadix
public import BladeProofs.Optimal
public import BladeProofs.Object

@[expose] public section

/-!
# BladeInduction.v: recursive arrays as the induction along the leading axis

A `let rec` is a fold along the recursion ordinal whose step reads the prefix built so far through
an integer read that is zero off the prefix. Part A: it is the unique solution of its own
recurrence. Part B: its work, `N` questions for a scalar recurrence and `N * shapeCard s` over
slices of shape `s`, is forced and attained. Part C: it commutes with the quotient of the
remaining axes. Part D: the `while` guard. Part E: the array the recurrence denotes.

Encoding: the ordinals read are `ℤ`, as in Rocq. The Boolean window test
`(0 <=? k) && (k <? Z.of_nat n)` is the decidable `0 ≤ k ∧ k < (n : ℤ)` in an `if`; `repeat x k`
is `List.replicate k x`; `concat` is `List.flatten`; `list_prod l l'` is `l ×ˢ l'`
(`List.product`); `hd d l` is `l.headD d`. A value type `V` is an implicit argument, its zero `vz` an explicit one.
-/

namespace Blade.Induction

open Blade.DMWF Blade.Shape Blade.Compute Blade.MixedRadix Blade.Optimal Blade.Object

/-! ## Part A. The semantics as a well-founded fixpoint -/

section Rec

variable {V : Type} (vz : V)

/-- BladeInduction.v `zread`: the zero-extended read of a buffer holding the slices `[0, n)`. -/
def zread (b : List V) (n : ℕ) (k : ℤ) : V :=
  if 0 ≤ k ∧ k < (n : ℤ) then b.getD k.toNat vz else vz

/-- BladeInduction.v `lr_buf`: the one buffer. Slice `m` is written once, from the read of the
buffer at extent `m`, and appended. -/
def lr_buf (step : ℕ → (ℤ → V) → V) : ℕ → List V
  | 0 => []
  | m + 1 => let b := lr_buf step m; b ++ [step m (zread vz b m)]

/-- BladeInduction.v `rec_build`. -/
def rec_build (step : ℕ → (ℤ → V) → V) (N n : ℕ) : V := (lr_buf vz step N).getD n vz

/-- BladeInduction.v `prefix_read`: the prefix binding of the inductive arm, the same family at
extent `n`. -/
def prefix_read (step : ℕ → (ℤ → V) → V) (n : ℕ) : ℤ → V := zread vz (lr_buf vz step n) n

/-- BladeInduction.v `lr_buf_length`. -/
theorem lr_buf_length (step : ℕ → (ℤ → V) → V) (n : ℕ) : (lr_buf vz step n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [lr_buf, ih]

/-- BladeInduction.v `lr_buf_extends`. -/
theorem lr_buf_extends (step : ℕ → (ℤ → V) → V) (n m : ℕ) (h : n ≤ m) :
    ∃ rest, lr_buf vz step m = lr_buf vz step n ++ rest := by
  induction h with
  | refl => exact ⟨[], (List.append_nil _).symm⟩
  | @step m _ ih =>
    obtain ⟨rest, e⟩ := ih
    exact ⟨rest ++ [step m (zread vz (lr_buf vz step m) m)], by
      rw [← List.append_assoc, ← e, lr_buf]⟩

/-- BladeInduction.v `rec_build_stable`: extents `n ≤ m` agree on `[0, n)`. -/
theorem rec_build_stable (step : ℕ → (ℤ → V) → V) (n m k : ℕ) (hle : n ≤ m) (hk : k < n) :
    rec_build vz step n k = rec_build vz step m k := by
  obtain ⟨rest, e⟩ := lr_buf_extends vz step n m hle
  rw [rec_build, rec_build, e, List.getD_append _ _ _ _ (by rwa [lr_buf_length])]

/-- BladeInduction.v `rec_build_last`. -/
theorem rec_build_last (step : ℕ → (ℤ → V) → V) (n : ℕ) :
    rec_build vz step (n + 1) n = step n (prefix_read vz step n) := by
  rw [rec_build, lr_buf, List.getD_append_right _ _ _ _ (by rw [lr_buf_length]), lr_buf_length,
    Nat.sub_self]
  rfl

/-- BladeInduction.v `prefix_read_spec`: the family at extent `n`, zero outside `[0, n)`. -/
theorem prefix_read_spec (step : ℕ → (ℤ → V) → V) (n : ℕ) (k : ℤ) :
    prefix_read vz step n k =
      if 0 ≤ k ∧ k < (n : ℤ) then rec_build vz step n k.toNat else vz := rfl

/-- BladeInduction.v `prefix_read_at`. -/
theorem prefix_read_at (step : ℕ → (ℤ → V) → V) (n N : ℕ) (k : ℤ) (hle : n ≤ N)
    (hk : 0 ≤ k ∧ k < (n : ℤ)) : prefix_read vz step n k = rec_build vz step N k.toNat := by
  rw [prefix_read_spec, ite_eq_left hk]
  exact rec_build_stable vz step n N _ hle (by omega)

/-- BladeInduction.v `letrec_is_wf_fixpoint`. -/
theorem letrec_is_wf_fixpoint (step : ℕ → (ℤ → V) → V) (N n : ℕ) (hn : n < N) :
    rec_build vz step N n = step n (prefix_read vz step n) := by
  rw [← rec_build_stable vz step (n + 1) N n hn (Nat.lt_succ_self n), rec_build_last]

/-- BladeInduction.v `rec_build_beyond`: past the extent the buffer reads zero. -/
theorem rec_build_beyond (step : ℕ → (ℤ → V) → V) (N n : ℕ) (hn : N ≤ n) :
    rec_build vz step N n = vz :=
  List.getD_eq_default _ _ (by rwa [lr_buf_length])

/-- BladeInduction.v `letrec_prefix_stable`. -/
theorem letrec_prefix_stable (step : ℕ → (ℤ → V) → V) (N N' : ℕ) (h : N ≤ N') (n : ℕ)
    (hn : n < N) : rec_build vz step N n = rec_build vz step N' n :=
  rec_build_stable vz step N N' n h hn

/-- BladeInduction.v `ext_step`: the step sees its read only pointwise. -/
def ext_step (step : ℕ → (ℤ → V) → V) : Prop :=
  ∀ n p p', (∀ k, p k = p' k) → step n p = step n p'

/-- BladeInduction.v `letrec_unique`: any solution of the recurrence on `[0, N)` is
`rec_build`. -/
theorem letrec_unique (step : ℕ → (ℤ → V) → V) (hext : ext_step step) (N : ℕ) (x : ℕ → V)
    (hx : ∀ n, n < N →
      x n = step n fun k => if 0 ≤ k ∧ k < (n : ℤ) then x k.toNat else vz)
    (n : ℕ) (hn : n < N) : x n = rec_build vz step N n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [hx n hn, letrec_is_wf_fixpoint vz step N n hn]
    refine hext _ _ _ fun k => ?_
    rw [prefix_read_spec]
    split_ifs with hk
    · rw [rec_build_stable vz step n N k.toNat (by omega) (by omega)]
      exact ih _ (by omega) (by omega)
    · rfl

/-- BladeInduction.v `letrec_fixpoint_self`: `rec_build` at extent `N` solves the recurrence whose
prefix read is `rec_build` itself, zero-extended. -/
theorem letrec_fixpoint_self (step : ℕ → (ℤ → V) → V) (hext : ext_step step) (N n : ℕ)
    (hn : n < N) :
    rec_build vz step N n =
      step n fun k => if 0 ≤ k ∧ k < (n : ℤ) then rec_build vz step N k.toNat else vz := by
  rw [letrec_is_wf_fixpoint vz step N n hn]
  refine hext _ _ _ fun k => ?_
  rw [prefix_read_spec]
  split_ifs with hk
  · exact rec_build_stable vz step n N k.toNat (by omega) (by omega)
  · rfl

/-- BladeInduction.v `zread_outside`. -/
theorem zread_outside (b : List V) (n : ℕ) (k : ℤ) (hk : ¬(0 ≤ k ∧ k < (n : ℤ))) :
    zread vz b n k = vz :=
  ite_eq_right hk

/-- BladeInduction.v `letrec_respects_zero_history`: steps that agree on every zero-extended read
build the same buffer. -/
theorem letrec_respects_zero_history (step step' : ℕ → (ℤ → V) → V)
    (h : ∀ (n : ℕ) p, (∀ k, ¬(0 ≤ k ∧ k < (n : ℤ)) → p k = vz) → step n p = step' n p) (n : ℕ) :
    lr_buf vz step n = lr_buf vz step' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [lr_buf]
    rw [ih, h n _ fun k hk => zread_outside vz _ n k hk]

/-- BladeInduction.v `letrec_zero_history`: reading `prefix(n - j)` unconditionally builds what
the hand-guarded `if n >= j then prefix(n - j) else ZERO` builds. -/
theorem letrec_zero_history (j : ℕ) (h : ℕ → V → (ℤ → V) → V) (N n : ℕ) :
    rec_build vz (fun n p => h n (p ((n : ℤ) - (j : ℤ))) p) N n =
      rec_build vz (fun n p => h n (if j ≤ n then p ((n - j : ℕ) : ℤ) else vz) p) N n := by
  unfold rec_build
  congr 1
  refine letrec_respects_zero_history vz _ _ (fun m p hp => ?_) N
  split_ifs with e
  · rw [Nat.cast_sub e]
  · rw [hp _ (by omega)]

/-- BladeInduction.v `prefix_read_negative`. -/
theorem prefix_read_negative (step : ℕ → (ℤ → V) → V) (n j : ℕ) (h : n < j) :
    prefix_read vz step n ((n : ℤ) - (j : ℤ)) = vz :=
  zread_outside vz _ _ _ (by omega)

/-- BladeInduction.v `prefix_read_not_yet`. -/
theorem prefix_read_not_yet (step : ℕ → (ℤ → V) → V) (n : ℕ) (k : ℤ) (h : (n : ℤ) ≤ k) :
    prefix_read vz step n k = vz :=
  zread_outside vz _ _ _ (by omega)

/-- BladeInduction.v `seeded`: the seed arm `| zero :: s -> zero :: seed`. -/
def seeded (seed : V) (step : ℕ → (ℤ → V) → V) : ℕ → (ℤ → V) → V := fun n p =>
  match n with
  | 0 => seed
  | _ + 1 => step n p

/-- BladeInduction.v `seeded_zero`. -/
theorem seeded_zero (seed : V) (step : ℕ → (ℤ → V) → V) (N : ℕ) (h : 0 < N) :
    rec_build vz (seeded seed step) N 0 = seed :=
  letrec_is_wf_fixpoint vz (seeded seed step) N 0 h

/-! ## Part B. Work -/

/-- BladeInduction.v `kstep`: the step as an oracle; a question is an ordinal and the prefix read
the step is applied to. -/
def kstep (step : ℕ → (ℤ → V) → V) : ℕ × (ℤ → V) → V := fun q => step q.1 q.2

/-- BladeInduction.v `lr_sweep`: the canonical sweep. -/
def lr_sweep : ℕ → ℕ → List V → prog (ℕ × (ℤ → V)) V (List V)
  | 0, _, b => .Ret b
  | f + 1, n, b => .Ask (n, zread vz b n) fun a => lr_sweep f (n + 1) (b ++ [a])

/-- BladeInduction.v `sweep_prog`. -/
def sweep_prog (N : ℕ) : prog (ℕ × (ℤ → V)) V (List V) := lr_sweep vz N 0 []

/-- BladeInduction.v `lr_sweep_run`. -/
theorem lr_sweep_run (step : ℕ → (ℤ → V) → V) (f n : ℕ) :
    run (lr_sweep vz f n (lr_buf vz step n)) (kstep step) = lr_buf vz step (n + f) := by
  induction f generalizing n with
  | zero => rfl
  | succ f ih =>
    rw [lr_sweep, run, show n + (f + 1) = n + 1 + f by omega, ← ih (n + 1)]
    rfl

/-- BladeInduction.v `lr_sweep_trace`. -/
theorem lr_sweep_trace (step : ℕ → (ℤ → V) → V) (f n : ℕ) :
    trace (lr_sweep vz f n (lr_buf vz step n)) (kstep step) =
      (List.range' n f).map fun m => (m, prefix_read vz step m) := by
  induction f generalizing n with
  | zero => rfl
  | succ f ih =>
    rw [lr_sweep, trace, List.range'_succ, List.map_cons, ← ih (n + 1)]
    rfl

/-- BladeInduction.v `letrec_work`: the sweep computes the family and asks the step exactly `N`
times, once per ordinal, in order, each time with the prefix binding. -/
theorem letrec_work (step : ℕ → (ℤ → V) → V) (N : ℕ) :
    run (sweep_prog vz N) (kstep step) = lr_buf vz step N ∧
      trace (sweep_prog vz N) (kstep step) =
        (List.range' 0 N).map (fun m => (m, prefix_read vz step m)) ∧
      (trace (sweep_prog vz N) (kstep step)).map Prod.fst = List.range' 0 N ∧
      (trace (sweep_prog vz N) (kstep step)).length = N := by
  have hr : run (sweep_prog vz N) (kstep step) = lr_buf vz step (0 + N) :=
    lr_sweep_run vz step N 0
  have ht : trace (sweep_prog vz N) (kstep step) = _ := lr_sweep_trace vz step N 0
  refine ⟨by rw [hr, Nat.zero_add], ht, ?_, ?_⟩
  · rw [ht, List.map_map]
    exact List.map_id _
  · rw [ht, List.length_map, List.length_range']

/-- BladeInduction.v `sweep_correct`. -/
theorem sweep_correct (step : ℕ → (ℤ → V) → V) (N n : ℕ) :
    (run (sweep_prog vz N) (kstep step)).getD n vz = rec_build vz step N n := by
  rw [(letrec_work vz step N).1, rec_build]

/-- BladeInduction.v `lr_buf_agree_below`. -/
theorem lr_buf_agree_below (step step' : ℕ → (ℤ → V) → V) (n : ℕ)
    (h : ∀ m p, m < n → step m p = step' m p) : lr_buf vz step n = lr_buf vz step' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [lr_buf]
    rw [ih fun m p hm => h m p (by omega), h n _ (Nat.lt_succ_self n)]

/-- BladeInduction.v `ord_perturbable`: the law class lets the step move at ordinal `n`,
everywhere along that ordinal, without moving it at any other ordinal. -/
def ord_perturbable (K : (ℕ → (ℤ → V) → V) → Prop) (n : ℕ) : Prop :=
  ∃ pert : (ℕ → (ℤ → V) → V) → ℕ → (ℤ → V) → V,
    (∀ s, K s → K (pert s)) ∧
    (∀ s m p, m ≠ n → pert s m p = s m p) ∧
    (∀ s p, pert s n p ≠ s n p)

/-- BladeInduction.v `letrec_lower_bound`: if every ordinal is perturbable in the law class, every
correct program asks at every ordinal. -/
theorem letrec_lower_bound (K : (ℕ → (ℤ → V) → V) → Prop) {O : Type} (out : O → ℕ → V)
    (P : prog (ℕ × (ℤ → V)) V O) (N : ℕ) (hpert : ∀ n, n < N → ord_perturbable K n)
    (hcor : ∀ step, K step → ∀ n, n < N →
      out (run P (kstep step)) n = rec_build vz step N n)
    (step : ℕ → (ℤ → V) → V) (hk : K step) :
    (∀ n, n < N → n ∈ (trace P (kstep step)).map Prod.fst) ∧
      N ≤ (trace P (kstep step)).length := by
  have hall : ∀ n, n < N → n ∈ (trace P (kstep step)).map Prod.fst := by
    intro n hn
    by_contra hni
    obtain ⟨pert, hK, hoff, hon⟩ := hpert n hn
    have hag : ∀ q, q ∈ trace P (kstep step) → kstep (pert step) q = kstep step q := by
      intro q hq
      refine hoff _ _ _ fun e => hni ?_
      rw [← e]
      exact List.mem_map_of_mem hq
    have hrun := (run_agree P (kstep step) (kstep (pert step)) hag).1
    have h1 := hcor (pert step) (hK step hk) n hn
    rw [hrun, hcor step hk n hn, letrec_is_wf_fixpoint vz _ N n hn,
      letrec_is_wf_fixpoint vz _ N n hn, prefix_read, prefix_read,
      lr_buf_agree_below vz (pert step) step n fun m p hm => hoff _ _ _ (by omega)] at h1
    exact hon step _ h1.symm
  refine ⟨hall, ?_⟩
  have := (List.nodup_range' (s := 0) (n := N) (step := 1)).length_le_of_subset
    (l₂ := (trace P (kstep step)).map Prod.fst) fun n hn => hall n (by
      have := List.mem_range'_1.mp hn
      omega)
  simpa using this

end Rec

/-- BladeInduction.v `local_in`: `R n k` says which prefix ordinals the step at `n` may read. -/
def local_in (R : ℕ → ℤ → Prop) (step : ℕ → (ℤ → ℕ) → ℕ) : Prop :=
  ∀ n p p', (∀ k, R n k → p k = p' k) → step n p = step n p'

/-- BladeInduction.v `bump`. -/
def bump (n0 : ℕ) (step : ℕ → (ℤ → ℕ) → ℕ) : ℕ → (ℤ → ℕ) → ℕ :=
  fun m p => if m = n0 then step m p + 1 else step m p

/-- BladeInduction.v `local_in_perturbable`. -/
theorem local_in_perturbable (R : ℕ → ℤ → Prop) (n : ℕ) : ord_perturbable (local_in R) n := by
  refine ⟨bump n, fun s hs m p p' hp => ?_, fun s m p hm => ite_eq_right hm, fun s p => ?_⟩
  · simp only [bump, hs m p p' hp]
  · simp [bump]

/-- BladeInduction.v `letrec_work_optimal`: no program correct for every `R`-local step asks fewer
than `N` times, and the sweep asks exactly `N`. -/
theorem letrec_work_optimal (R : ℕ → ℤ → Prop) (N : ℕ) {O : Type} (out : O → ℕ → ℕ)
    (P : prog (ℕ × (ℤ → ℕ)) ℕ O)
    (hcor : ∀ step, local_in R step → ∀ n, n < N →
      out (run P (kstep step)) n = rec_build 0 step N n)
    (step : ℕ → (ℤ → ℕ) → ℕ) (hs : local_in R step) :
    N ≤ (trace P (kstep step)).length ∧ (trace (sweep_prog 0 N) (kstep step)).length = N :=
  ⟨(letrec_lower_bound 0 (local_in R) out P N (fun n _ => local_in_perturbable R n) hcor step
    hs).2, (letrec_work 0 step N).2.2.2⟩

/-- BladeInduction.v `letrec_work_optimal_causal`. -/
theorem letrec_work_optimal_causal (N : ℕ) {O : Type} (out : O → ℕ → ℕ)
    (P : prog (ℕ × (ℤ → ℕ)) ℕ O)
    (hcor : ∀ step, local_in (fun n k => 0 ≤ k ∧ k < (n : ℤ)) step → ∀ n, n < N →
      out (run P (kstep step)) n = rec_build 0 step N n)
    (step : ℕ → (ℤ → ℕ) → ℕ) (hs : local_in (fun n k => 0 ≤ k ∧ k < (n : ℤ)) step) :
    N ≤ (trace P (kstep step)).length :=
  (letrec_work_optimal _ N out P hcor step hs).1

/-- BladeInduction.v `fib_step`: Fibonacci with a seed and implicit zero history. -/
def fib_step : ℕ → (ℤ → ℕ) → ℕ :=
  seeded 1 fun n p => p ((n : ℤ) - 1) + p ((n : ℤ) - 2)

/-- BladeInduction.v `fib_pin`. -/
theorem fib_pin : rec_build 0 fib_step 10 9 = 55 ∧
    lr_buf 0 fib_step 10 = [1, 1, 2, 3, 5, 8, 13, 21, 34, 55] := by decide +kernel

/-! ## Part C. Composition with the group side -/

/-- BladeInduction.v `enumShape_lead`. -/
theorem enumShape_lead (N : ℕ) (s : Blade.DMWF.Shape) :
    enumShape (⟨1, 0, N⟩ :: s) =
      (List.range' 0 N).flatMap fun i => (enumShape s).map (List.cons i) := by
  simp only [enumShape, enumIx, enum1_singletons, Nat.sub_zero, List.flatMap_map]
  rfl

/-- BladeInduction.v `scanon_lead`: a rank-1 leading record is never moved by canonicalizing. -/
theorem scanon_lead (l u : ℕ) (s : Blade.DMWF.Shape) (n : ℕ) (t : List ℕ) :
    scanon (⟨1, l, u⟩ :: s) (n :: t) = n :: scanon s t := rfl

/-- BladeInduction.v `block_perm_lead`. -/
theorem block_perm_lead (l u : ℕ) (s : Blade.DMWF.Shape) (n n' : ℕ) (t t' : List ℕ) :
    block_perm (⟨1, l, u⟩ :: s) (n :: t) (n' :: t') ↔ n = n' ∧ block_perm s t t' := by
  simp [block_perm]

/-- BladeInduction.v `shape_dense_lead`. -/
theorem shape_dense_lead (N : ℕ) (s : Blade.DMWF.Shape) (n : ℕ) (t : List ℕ) :
    shape_dense (⟨1, 0, N⟩ :: s) (n :: t) ↔ n < N ∧ shape_dense s t := by
  simp [shape_dense, dense_tuple]

/-- BladeInduction.v `groupCard_lead`. -/
theorem groupCard_lead (N : ℕ) : groupCard ⟨1, 0, N⟩ = N := by
  rw [groupCard, mscard1, Nat.sub_zero]

/-- BladeInduction.v `cell_step`: ordinal, canonical tuple of the slice, dense prefix read. -/
abbrev cell_step : Type := ℕ → List ℕ → (ℤ → List ℕ → ℕ) → ℕ

/-- BladeInduction.v `dread`: the dense prefix read, not canonicalized. -/
def dread (b : List (List ℕ → ℕ)) (n : ℕ) (k : ℤ) (t : List ℕ) : ℕ :=
  if 0 ≤ k ∧ k < (n : ℤ) then b.getD k.toNat (fun _ => 0) t else 0

/-- BladeInduction.v `dbuf`: the dense recurrence, slices as functions on all tuples. -/
def dbuf (cs : cell_step) : ℕ → List (List ℕ → ℕ)
  | 0 => []
  | m + 1 => let b := dbuf cs m; b ++ [fun t => cs m t (dread b m)]

/-- BladeInduction.v `dbuf_length`. -/
theorem dbuf_length (cs : cell_step) (n : ℕ) : (dbuf cs n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [dbuf, ih]

/-- BladeInduction.v `dbuf_extends`. -/
theorem dbuf_extends (cs : cell_step) (n m : ℕ) (h : n ≤ m) :
    ∃ rest, dbuf cs m = dbuf cs n ++ rest := by
  induction h with
  | refl => exact ⟨[], (List.append_nil _).symm⟩
  | @step m _ ih =>
    obtain ⟨rest, e⟩ := ih
    exact ⟨rest ++ [fun t => cs m t (dread (dbuf cs m) m)], by
      rw [← List.append_assoc, ← e, dbuf]⟩

/-- BladeInduction.v `dbuf_nth`. -/
theorem dbuf_nth (cs : cell_step) (N k : ℕ) (hk : k < N) :
    (dbuf cs N).getD k (fun _ => 0) = fun t => cs k t (dread (dbuf cs k) k) := by
  obtain ⟨rest, e⟩ := dbuf_extends cs (k + 1) N hk
  rw [e, List.getD_append _ _ _ _ (by rw [dbuf_length]; omega), dbuf,
    List.getD_append_right _ _ _ _ (by rw [dbuf_length]), dbuf_length, Nat.sub_self]
  rfl

section Shaped

variable (s : Blade.DMWF.Shape)

/-- BladeInduction.v `cread`: the dense read of a prefix buffer of stored slices, a bounds test on
the ordinal, then the canonicalizing storage access. -/
def cread (b : List (List ℕ)) (n : ℕ) (k : ℤ) (t : List ℕ) : ℕ :=
  if 0 ≤ k ∧ k < (n : ℤ) then
    (b.getD k.toNat []).getD (index_of (scanon s t) (enumShape s)) 0
  else 0

/-- BladeInduction.v `tbuf`: the one buffer; slice `m` is the step at every transversal tuple. -/
def tbuf (cs : cell_step) : ℕ → List (List ℕ)
  | 0 => []
  | m + 1 => let b := tbuf cs m; b ++ [(enumShape s).map fun c => cs m c (cread s b m)]

/-- BladeInduction.v `tprefix`. -/
def tprefix (cs : cell_step) (n : ℕ) : ℤ → List ℕ → ℕ := cread s (tbuf s cs n) n

/-- BladeInduction.v `slice_arr`: slice `n` as the one object's array over `s`. -/
def slice_arr (cs : cell_step) (n : ℕ) : Arr ℕ := (s, fun c => cs n c (tprefix s cs n))

/-- BladeInduction.v `traj`: the trajectory, the array over `⟨1, 0, N⟩ :: s`. -/
def traj (cs : cell_step) (N : ℕ) : Arr ℕ :=
  (⟨1, 0, N⟩ :: s, fun t =>
    match t with
    | [] => 0
    | n :: t' => (slice_arr s cs n).2 t')

/-- BladeInduction.v `tbuf_length`. -/
theorem tbuf_length (cs : cell_step) (n : ℕ) : (tbuf s cs n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tbuf, ih]

/-- BladeInduction.v `tbuf_extends`. -/
theorem tbuf_extends (cs : cell_step) (n m : ℕ) (h : n ≤ m) :
    ∃ rest, tbuf s cs m = tbuf s cs n ++ rest := by
  induction h with
  | refl => exact ⟨[], (List.append_nil _).symm⟩
  | @step m _ ih =>
    obtain ⟨rest, e⟩ := ih
    exact ⟨rest ++ [(enumShape s).map fun c => cs m c (cread s (tbuf s cs m) m)], by
      rw [← List.append_assoc, ← e, tbuf]⟩

/-- BladeInduction.v `tbuf_nth`: the stored slice `k` is the slice array's materialization. -/
theorem tbuf_nth (cs : cell_step) (N k : ℕ) (hk : k < N) :
    (tbuf s cs N).getD k [] = veval (slice_arr s cs k) := by
  obtain ⟨rest, e⟩ := tbuf_extends s cs (k + 1) N hk
  rw [e, List.getD_append _ _ _ _ (by rw [tbuf_length]; omega), tbuf,
    List.getD_append_right _ _ _ _ (by rw [tbuf_length]), tbuf_length, Nat.sub_self]
  rfl

/-- BladeInduction.v `tprefix_is_qread`: the step reads the prefix only through `qread`. -/
theorem tprefix_is_qread (cs : cell_step) (n : ℕ) (k : ℤ) (t : List ℕ) (hd : shape_dense s t)
    (hk : 0 ≤ k ∧ k < (n : ℤ)) :
    tprefix s cs n k t = qread (slice_arr s cs k.toNat) t := by
  rw [tprefix, cread, ite_eq_left hk, tbuf_nth s cs n k.toNat (by omega)]
  exact qread_is_storage (slice_arr s cs k.toNat) 0 t hd

/-- BladeInduction.v `tprefix_outside`. -/
theorem tprefix_outside (cs : cell_step) (n : ℕ) (k : ℤ) (t : List ℕ)
    (hk : ¬(0 ≤ k ∧ k < (n : ℤ))) : tprefix s cs n k t = 0 :=
  ite_eq_right hk

/-- BladeInduction.v `traj_veval`. -/
theorem traj_veval (cs : cell_step) (N : ℕ) : veval (traj s cs N) = (tbuf s cs N).flatten := by
  have h : veval (traj s cs N) =
      (List.range' 0 N).flatMap fun i => veval (slice_arr s cs i) := by
    simp only [veval, traj, enumShape_lead, List.map_flatMap, List.map_map]
    rfl
  rw [h]
  clear h
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [List.range'_1_concat, List.flatMap_append, ih, tbuf, List.flatten_append,
      List.flatMap_singleton, List.flatten_singleton, Nat.zero_add]
    rfl

/-- BladeInduction.v `traj_storage`: `N` cells, times the orbit count of the rest. -/
theorem traj_storage (cs : cell_step) (N : ℕ) :
    (veval (traj s cs N)).length = N * shapeCard s := by
  rw [veval_one_per_orbit, traj, shapeCard_cons, groupCard_lead]

/-- BladeInduction.v `orb_inv`: the step sees the cell only through its canonical form, for every
reader. -/
def orb_inv (cs : cell_step) : Prop :=
  ∀ n t t' rd, scanon s t = scanon s t' → cs n t rd = cs n t' rd

/-- BladeInduction.v `rd_dense_ext`: the step reads the prefix only at dense tuples. -/
def rd_dense_ext (cs : cell_step) : Prop :=
  ∀ n t rd rd', (∀ k u, shape_dense s u → rd k u = rd' k u) → cs n t rd = cs n t rd'

/-- BladeInduction.v `scanon_idem`. -/
theorem scanon_idem (t : List ℕ) (hd : shape_dense s t) :
    scanon s (scanon s t) = scanon s t :=
  scanon_fixes s _ (scanon_in_shape s t hd)

/-! ### The weaker premises -/

/-- BladeInduction.v `inv_reader`: a reader that is symmetric on dense tuples. -/
def inv_reader (rd : ℤ → List ℕ → ℕ) : Prop :=
  ∀ k u u', shape_dense s u → shape_dense s u' → block_perm s u u' → rd k u = rd k u'

/-- BladeInduction.v `dense_agree`. -/
def dense_agree (rd rd' : ℤ → List ℕ → ℕ) : Prop :=
  ∀ k u, shape_dense s u → rd k u = rd' k u

/-- BladeInduction.v `orb_inv_sym`: invariance for orbit-invariant readers, at dense cells. -/
def orb_inv_sym (cs : cell_step) : Prop :=
  ∀ n t t' rd, inv_reader s rd → shape_dense s t → shape_dense s t' → block_perm s t t' →
    cs n t rd = cs n t' rd

/-- BladeInduction.v `rd_dense_ext_sym`. -/
def rd_dense_ext_sym (cs : cell_step) : Prop :=
  ∀ n t rd rd', shape_dense s t → inv_reader s rd → inv_reader s rd' → dense_agree s rd rd' →
    cs n t rd = cs n t rd'

/-- BladeInduction.v `orb_inv_gives_sym`. -/
theorem orb_inv_gives_sym (cs : cell_step) (h : orb_inv s cs) : orb_inv_sym s cs :=
  fun n t t' rd _ _ _ hb => h n t t' rd (block_perm_scanon_eq s t t' hb)

/-- BladeInduction.v `rd_dense_ext_gives_sym`. -/
theorem rd_dense_ext_gives_sym (cs : cell_step) (h : rd_dense_ext s cs) :
    rd_dense_ext_sym s cs :=
  fun n t rd rd' _ _ _ hag => h n t rd rd' hag

/-- BladeInduction.v `tprefix_inv_reader`: the stored prefix is orbit-invariant by
construction. -/
theorem tprefix_inv_reader (cs : cell_step) (n : ℕ) : inv_reader s (tprefix s cs n) := by
  intro k u u' _ _ hb
  rw [tprefix, cread, cread, block_perm_scanon_eq s u u' hb]

/-- BladeInduction.v `inv_reader_of_agree`. -/
theorem inv_reader_of_agree (rd rd' : ℤ → List ℕ → ℕ) (hinv : inv_reader s rd')
    (hag : dense_agree s rd rd') : inv_reader s rd := by
  intro k u u' hu hu' hb
  rw [hag k u hu, hag k u' hu']
  exact hinv k u u' hu hu' hb

/-- BladeInduction.v `prefix_agree_from`. -/
theorem prefix_agree_from (cs : cell_step) (n : ℕ)
    (ih : ∀ m t, m < n → shape_dense s t →
      cs m t (dread (dbuf cs m) m) = cs m (scanon s t) (tprefix s cs m)) :
    dense_agree s (dread (dbuf cs n) n) (tprefix s cs n) := by
  intro k u hu
  by_cases hk : 0 ≤ k ∧ k < (n : ℤ)
  · rw [tprefix_is_qread s cs n k u hu hk, dread, ite_eq_left hk, dbuf_nth cs n k.toNat (by omega)]
    exact ih k.toNat u (by omega) hu
  · rw [tprefix_outside s cs n k u hk, dread, ite_eq_right hk]

/-- BladeInduction.v `dense_is_canonical_sym`. -/
theorem dense_is_canonical_sym (cs : cell_step) (hinv : orb_inv_sym s cs)
    (hext : rd_dense_ext_sym s cs) (n : ℕ) (t : List ℕ) (hd : shape_dense s t) :
    cs n t (dread (dbuf cs n) n) = cs n (scanon s t) (tprefix s cs n) := by
  induction n using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    have hag := prefix_agree_from s cs n fun m u hm hu => ih m hm u hu
    have htp := tprefix_inv_reader s cs n
    rw [hext n t _ _ hd (inv_reader_of_agree s _ _ htp hag) htp hag]
    exact hinv n t _ _ htp hd (enumShape_shape_dense s _ (scanon_in_shape s t hd))
      (scanon_block_perm s t hd)

/-- BladeInduction.v `dense_prefix_is_orbit_invariant`: every generated dense prefix read is an
orbit-invariant reader and agrees with the stored prefix on dense tuples. -/
theorem dense_prefix_is_orbit_invariant (cs : cell_step) (hinv : orb_inv_sym s cs)
    (hext : rd_dense_ext_sym s cs) (n : ℕ) :
    inv_reader s (dread (dbuf cs n) n) ∧
      dense_agree s (dread (dbuf cs n) n) (tprefix s cs n) := by
  have hag := prefix_agree_from s cs n fun m t _ hd => dense_is_canonical_sym s cs hinv hext m t hd
  exact ⟨inv_reader_of_agree s _ _ (tprefix_inv_reader s cs n) hag, hag⟩

/-- BladeInduction.v `dense_agrees_with_quotient_sym`. -/
theorem dense_agrees_with_quotient_sym (cs : cell_step) (N : ℕ) (hinv : orb_inv_sym s cs)
    (hext : rd_dense_ext_sym s cs) (n : ℕ) (t : List ℕ) (hn : n < N) (hd : shape_dense s t) :
    (dbuf cs N).getD n (fun _ => 0) t = qread (traj s cs N) (n :: t) := by
  rw [dbuf_nth cs N n hn]
  exact dense_is_canonical_sym s cs hinv hext n t hd

/-- BladeInduction.v `qread_traj_is_plain_read_sym`. -/
theorem qread_traj_is_plain_read_sym (cs : cell_step) (N : ℕ) (hinv : orb_inv_sym s cs) (n : ℕ)
    (t : List ℕ) (hd : shape_dense s t) :
    qread (traj s cs N) (n :: t) = (traj s cs N).2 (n :: t) :=
  (hinv n t _ _ (tprefix_inv_reader s cs n) hd
    (enumShape_shape_dense s _ (scanon_in_shape s t hd)) (scanon_block_perm s t hd)).symm

/-- BladeInduction.v `letrec_commutes_with_quotient_sym`: the composition law under the weaker
premises. -/
theorem letrec_commutes_with_quotient_sym (cs : cell_step) (N : ℕ) (hinv : orb_inv_sym s cs)
    (hext : rd_dense_ext_sym s cs) :
    (veval (traj s cs N)).length = N * shapeCard s ∧
      veval (traj s cs N) = (tbuf s cs N).flatten ∧
      (∀ n t, n < N → shape_dense s t →
        (dbuf cs N).getD n (fun _ => 0) t = qread (traj s cs N) (n :: t) ∧
          qread (traj s cs N) (n :: t) = (traj s cs N).2 (n :: t) ∧
          (veval (traj s cs N)).getD
              (index_of (n :: scanon s t) (enumShape (traj s cs N).1)) 0 =
            qread (traj s cs N) (n :: t)) ∧
      (∀ n n' t t', block_perm (traj s cs N).1 (n :: t) (n' :: t') → n = n') ∧
      (∀ n t t', n < N → shape_dense s t → shape_dense s t' → block_perm s t t' →
        (dbuf cs N).getD n (fun _ => 0) t = (dbuf cs N).getD n (fun _ => 0) t') := by
  refine ⟨traj_storage s cs N, traj_veval s cs N, fun n t hn hd => ⟨?_, ?_, ?_⟩,
    fun n n' t t' hb => ((block_perm_lead _ _ _ _ _ _ _).mp hb).1, fun n t t' hn hd hd' hb => ?_⟩
  · exact dense_agrees_with_quotient_sym s cs N hinv hext n t hn hd
  · exact qread_traj_is_plain_read_sym s cs N hinv n t hd
  · exact qread_is_storage (traj s cs N) 0 (n :: t)
      ((shape_dense_lead N s n t).mpr ⟨hn, hd⟩)
  · rw [dense_agrees_with_quotient_sym s cs N hinv hext n t hn hd,
      dense_agrees_with_quotient_sym s cs N hinv hext n t' hn hd']
    exact qread_invariant (traj s cs N) _ _ ((shape_dense_lead N s n t).mpr ⟨hn, hd⟩)
      ((shape_dense_lead N s n t').mpr ⟨hn, hd'⟩)
      ((block_perm_lead _ _ _ _ _ _ _).mpr ⟨rfl, hb⟩)

/-! ### The original premises, which imply the weaker ones -/

/-- BladeInduction.v `dense_is_canonical`. -/
theorem dense_is_canonical (cs : cell_step) (hinv : orb_inv s cs) (hext : rd_dense_ext s cs)
    (n : ℕ) (t : List ℕ) (hd : shape_dense s t) :
    cs n t (dread (dbuf cs n) n) = cs n (scanon s t) (tprefix s cs n) :=
  dense_is_canonical_sym s cs (orb_inv_gives_sym s cs hinv) (rd_dense_ext_gives_sym s cs hext) n
    t hd

/-- BladeInduction.v `dense_agrees_with_quotient`: the dense recurrence, read at a dense cell, is
the quotient trajectory's canonicalizing read. -/
theorem dense_agrees_with_quotient (cs : cell_step) (N : ℕ) (hinv : orb_inv s cs)
    (hext : rd_dense_ext s cs) (n : ℕ) (t : List ℕ) (hn : n < N) (hd : shape_dense s t) :
    (dbuf cs N).getD n (fun _ => 0) t = qread (traj s cs N) (n :: t) :=
  dense_agrees_with_quotient_sym s cs N (orb_inv_gives_sym s cs hinv)
    (rd_dense_ext_gives_sym s cs hext) n t hn hd

/-- BladeInduction.v `qread_traj_is_plain_read`. -/
theorem qread_traj_is_plain_read (cs : cell_step) (N : ℕ) (hinv : orb_inv s cs) (n : ℕ)
    (t : List ℕ) (hd : shape_dense s t) :
    qread (traj s cs N) (n :: t) = (traj s cs N).2 (n :: t) :=
  qread_traj_is_plain_read_sym s cs N (orb_inv_gives_sym s cs hinv) n t hd

/-- BladeInduction.v `letrec_commutes_with_quotient`: the composition law. -/
theorem letrec_commutes_with_quotient (cs : cell_step) (N : ℕ) (hinv : orb_inv s cs)
    (hext : rd_dense_ext s cs) :
    (veval (traj s cs N)).length = N * shapeCard s ∧
      veval (traj s cs N) = (tbuf s cs N).flatten ∧
      (∀ n t, n < N → shape_dense s t →
        (dbuf cs N).getD n (fun _ => 0) t = qread (traj s cs N) (n :: t) ∧
          qread (traj s cs N) (n :: t) = (traj s cs N).2 (n :: t) ∧
          (veval (traj s cs N)).getD
              (index_of (n :: scanon s t) (enumShape (traj s cs N).1)) 0 =
            qread (traj s cs N) (n :: t)) ∧
      (∀ n n' t t', block_perm (traj s cs N).1 (n :: t) (n' :: t') → n = n') ∧
      (∀ n t t', n < N → shape_dense s t → shape_dense s t' → block_perm s t t' →
        (dbuf cs N).getD n (fun _ => 0) t = (dbuf cs N).getD n (fun _ => 0) t') :=
  letrec_commutes_with_quotient_sym s cs N (orb_inv_gives_sym s cs hinv)
    (rd_dense_ext_gives_sym s cs hext)

end Shaped

/-- BladeInduction.v `bad_cs`: answers the first coordinate of the cell. -/
def bad_cs : cell_step := fun _ c _ => c.headD 0

/-- BladeInduction.v `orb_inv_needed_pin`: without `orb_inv` the canonicalizing read is not the
plain read. -/
theorem orb_inv_needed_pin :
    qread (traj [⟨2, 0, 3⟩] bad_cs 1) [0, 2, 0] = 0 ∧
      (traj [⟨2, 0, 3⟩] bad_cs 1).2 [0, 2, 0] = 2 := by decide +kernel

/-! ### Work with array slices -/

/-- BladeInduction.v `cquery`: an ordinal, a cell tuple and the prefix's dense read. -/
abbrev cquery : Type := (ℕ × List ℕ) × (ℤ → List ℕ → ℕ)

/-- BladeInduction.v `kcell`. -/
def kcell (cs : cell_step) : cquery → ℕ := fun q => cs q.1.1 q.1.2 q.2

/-- BladeInduction.v `slice_ask`: ask the step at every cell of one slice, then continue. -/
def slice_ask (m : ℕ) (rd : ℤ → List ℕ → ℕ) : List (List ℕ) → List ℕ →
    (List ℕ → prog cquery ℕ (List (List ℕ))) → prog cquery ℕ (List (List ℕ))
  | [], got, cont => cont got
  | c :: cells, got, cont => .Ask ((m, c), rd) fun a => slice_ask m rd cells (got ++ [a]) cont

/-- BladeInduction.v `slice_ask_run`. -/
theorem slice_ask_run (k : cquery → ℕ) (m : ℕ) (rd : ℤ → List ℕ → ℕ) (cells : List (List ℕ))
    (got : List ℕ) (cont : List ℕ → prog cquery ℕ (List (List ℕ))) :
    run (slice_ask m rd cells got cont) k =
      run (cont (got ++ cells.map fun c => k ((m, c), rd))) k := by
  induction cells generalizing got with
  | nil => rw [List.map_nil, List.append_nil, slice_ask]
  | cons c cells ih => rw [slice_ask, run, ih, List.map_cons, List.append_assoc]; rfl

/-- BladeInduction.v `slice_ask_trace`. -/
theorem slice_ask_trace (k : cquery → ℕ) (m : ℕ) (rd : ℤ → List ℕ → ℕ) (cells : List (List ℕ))
    (got : List ℕ) (cont : List ℕ → prog cquery ℕ (List (List ℕ))) :
    trace (slice_ask m rd cells got cont) k =
      (cells.map fun c => ((m, c), rd)) ++
        trace (cont (got ++ cells.map fun c => k ((m, c), rd))) k := by
  induction cells generalizing got with
  | nil => rw [List.map_nil, List.map_nil, List.append_nil, slice_ask, List.nil_append]
  | cons c cells ih => rw [slice_ask, trace, ih, List.map_cons, List.map_cons, List.append_assoc]; rfl

section ShapedWork

variable (s : Blade.DMWF.Shape)

/-- BladeInduction.v `tsweep`. -/
def tsweep : ℕ → ℕ → List (List ℕ) → prog cquery ℕ (List (List ℕ))
  | 0, _, b => .Ret b
  | f + 1, n, b =>
      slice_ask n (cread s b n) (enumShape s) [] fun v => tsweep f (n + 1) (b ++ [v])

/-- BladeInduction.v `tsweep_prog`. -/
def tsweep_prog (N : ℕ) : prog cquery ℕ (List (List ℕ)) := tsweep s N 0 []

/-- BladeInduction.v `tsweep_run`. -/
theorem tsweep_run (cs : cell_step) (f n : ℕ) :
    run (tsweep s f n (tbuf s cs n)) (kcell cs) = tbuf s cs (n + f) := by
  induction f generalizing n with
  | zero => rfl
  | succ f ih =>
    rw [tsweep, slice_ask_run, show n + (f + 1) = n + 1 + f by omega, ← ih (n + 1)]
    rfl

/-- BladeInduction.v `tsweep_trace`. -/
theorem tsweep_trace (cs : cell_step) (f n : ℕ) :
    ((trace (tsweep s f n (tbuf s cs n)) (kcell cs)).map fun q => (q.1.1, q.1.2)) =
      List.range' n f ×ˢ enumShape s := by
  induction f generalizing n with
  | zero => rfl
  | succ f ih =>
    rw [tsweep, slice_ask_trace, List.map_append, List.map_map, List.range'_succ,
      List.product_cons, ← ih (n + 1)]
    rfl

/-- BladeInduction.v `letrec_work_shape`: the sweep computes the trajectory with
`N * shapeCard s` questions, one per (ordinal, orbit) pair, ordinal-major. -/
theorem letrec_work_shape (cs : cell_step) (N : ℕ) :
    run (tsweep_prog s N) (kcell cs) = tbuf s cs N ∧
      ((trace (tsweep_prog s N) (kcell cs)).map fun q => (q.1.1, q.1.2)) =
        List.range' 0 N ×ˢ enumShape s ∧
      (trace (tsweep_prog s N) (kcell cs)).length = N * shapeCard s := by
  have hr : run (tsweep_prog s N) (kcell cs) = tbuf s cs (0 + N) := tsweep_run s cs N 0
  have ht : ((trace (tsweep_prog s N) (kcell cs)).map fun q => (q.1.1, q.1.2)) = _ :=
    tsweep_trace s cs N 0
  refine ⟨by rw [hr, Nat.zero_add], ht, ?_⟩
  have hl := congrArg List.length ht
  rwa [List.length_map, List.length_product, List.length_range', ← shapeCard_is_length] at hl

/-- BladeInduction.v `bumpc`. -/
def bumpc (n0 : ℕ) (c0 : List ℕ) (cs : cell_step) : cell_step := fun n t rd =>
  if n = n0 then if scanon s t = c0 then cs n t rd + 1 else cs n t rd else cs n t rd

/-- BladeInduction.v `tbuf_agree_below`. -/
theorem tbuf_agree_below (cs cs' : cell_step) (n : ℕ)
    (h : ∀ m c rd, m < n → cs m c rd = cs' m c rd) : tbuf s cs n = tbuf s cs' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tbuf]
    rw [ih fun m c rd hm => h m c rd (by omega)]
    congr 2
    exact List.map_congr_left fun c _ => h n c _ (Nat.lt_succ_self n)

/-- BladeInduction.v `letrec_work_shape_lower_bound`: for orbit-invariant cell steps every
(ordinal, orbit) pair is asked. -/
theorem letrec_work_shape_lower_bound {Ob : Type} (out : Ob → ℕ → List ℕ → ℕ)
    (P : prog cquery ℕ Ob) (N : ℕ)
    (hcor : ∀ cs, orb_inv s cs → ∀ n c, n < N → c ∈ enumShape s →
      out (run P (kcell cs)) n c = cs n c (tprefix s cs n))
    (cs : cell_step) (hinv : orb_inv s cs) :
    (∀ n c, n < N → c ∈ enumShape s →
        (n, c) ∈ (trace P (kcell cs)).map fun q => (q.1.1, scanon s q.1.2)) ∧
      N * shapeCard s ≤ (trace P (kcell cs)).length := by
  have hall : ∀ n c, n < N → c ∈ enumShape s →
      (n, c) ∈ (trace P (kcell cs)).map fun q => (q.1.1, scanon s q.1.2) := by
    intro n c hn hc
    by_contra hni
    have hK : orb_inv s (bumpc s n c cs) := by
      intro m t t' rd e
      simp only [bumpc, e, hinv m t t' rd e]
    have hag : ∀ q, q ∈ trace P (kcell cs) → kcell (bumpc s n c cs) q = kcell cs q := by
      rintro ⟨⟨m, t⟩, rd⟩ hq
      simp only [kcell, bumpc]
      split_ifs with hm ht
      · subst hm ht
        exact absurd (List.mem_map_of_mem hq) hni
      · rfl
      · rfl
    have hrun := (run_agree P (kcell cs) (kcell (bumpc s n c cs)) hag).1
    have h1 := hcor (bumpc s n c cs) hK n c hn hc
    have hb : tprefix s (bumpc s n c cs) n = tprefix s cs n := by
      rw [tprefix, tprefix, tbuf_agree_below s (bumpc s n c cs) cs n fun m c' rd hm =>
        ite_eq_right (by omega)]
    rw [hrun, hcor cs hinv n c hn hc, hb, bumpc, ite_eq_left rfl, ite_eq_left (scanon_fixes s c hc)] at h1
    omega
  refine ⟨hall, ?_⟩
  have := ((List.nodup_range' (s := 0) (n := N) (step := 1)).product
    (enumShape_NoDup s)).length_le_of_subset
      (l₂ := (trace P (kcell cs)).map fun q => (q.1.1, scanon s q.1.2)) (by
    rintro ⟨n, c⟩ hin
    obtain ⟨h1, h2⟩ := List.mem_product.mp hin
    have := List.mem_range'_1.mp h1
    exact hall n c (by omega) h2)
  rwa [List.length_product, List.length_range', ← shapeCard_is_length, List.length_map] at this

/-- BladeInduction.v `sweep_out`: slice `n` of the buffer at the cell's transversal position. -/
def sweep_out (b : List (List ℕ)) (n : ℕ) (c : List ℕ) : ℕ :=
  (b.getD n []).getD (index_of c (enumShape s)) 0

/-- BladeInduction.v `letrec_work_shape_optimal`: forced and attained. -/
theorem letrec_work_shape_optimal (N : ℕ) :
    (∀ cs n c, n < N → c ∈ enumShape s →
        sweep_out s (run (tsweep_prog s N) (kcell cs)) n c = cs n c (tprefix s cs n)) ∧
      (∀ (Ob : Type) (out : Ob → ℕ → List ℕ → ℕ) (P : prog cquery ℕ Ob),
        (∀ cs, orb_inv s cs → ∀ n c, n < N → c ∈ enumShape s →
          out (run P (kcell cs)) n c = cs n c (tprefix s cs n)) →
        ∀ cs, orb_inv s cs → N * shapeCard s ≤ (trace P (kcell cs)).length) ∧
      (∀ cs, (trace (tsweep_prog s N) (kcell cs)).length = N * shapeCard s) := by
  refine ⟨fun cs n c hn hc => ?_, fun Ob out P hcor cs hinv =>
    (letrec_work_shape_lower_bound s out P N hcor cs hinv).2,
    fun cs => (letrec_work_shape s cs N).2.2⟩
  rw [sweep_out, (letrec_work_shape s cs N).1, tbuf_nth s cs N n hn]
  exact nth_index_of _ 0 c (enumShape s) hc

end ShapedWork

/-! ## Part D. The `while` guard -/

/-- BladeInduction.v `first_false`: the first `m < n` with `g m = false`, else `n`. -/
def first_false (g : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | m + 1 => let f := first_false g m; if f < m then f else if g m then m + 1 else m

/-- BladeInduction.v `first_false_le`. -/
theorem first_false_le (g : ℕ → Bool) (n : ℕ) : first_false g n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [first_false]
    split_ifs <;> omega

/-- BladeInduction.v `first_false_true`. -/
theorem first_false_true (g : ℕ → Bool) (n m : ℕ) (hm : m < first_false g n) : g m = true := by
  induction n with
  | zero => exact absurd hm (Nat.not_lt_zero m)
  | succ n ih =>
    have hle := first_false_le g n
    simp only [first_false] at hm
    split_ifs at hm with h1 h2
    · exact ih hm
    · by_cases hmn : m = n
      · rw [hmn, h2]
      · exact ih (by omega)
    · exact ih (by omega)

/-- BladeInduction.v `first_false_false`. -/
theorem first_false_false (g : ℕ → Bool) (n : ℕ) (h : first_false g n < n) :
    g (first_false g n) = false := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    simp only [first_false] at h ⊢
    split_ifs at h ⊢ with h1 h2
    · exact ih h1
    · omega
    · simpa using h2

/-- BladeInduction.v `first_false_full`. -/
theorem first_false_full (g : ℕ → Bool) (n : ℕ) :
    first_false g n = n ↔ ∀ m, m < n → g m = true := by
  constructor
  · intro e m hm
    exact first_false_true g n m (by omega)
  · intro h
    by_contra hne
    have hlt : first_false g n < n := by
      have := first_false_le g n
      omega
    have := first_false_false g n hlt
    rw [h _ hlt] at this
    exact Bool.noConfusion this

section Guard

variable {V : Type} (vz : V) (step : ℕ → (ℤ → V) → V) (guard : ℕ → (ℤ → V) → Bool)

/-- BladeInduction.v `gbuf`: the guarded sweep with its running flag. -/
def gbuf : ℕ → List V × Bool
  | 0 => ([], true)
  | m + 1 =>
    match gbuf m with
    | (b, go) =>
      if go && guard m (zread vz b m) then (b ++ [step m (zread vz b m)], true)
      else (b ++ [zread vz b m ((m : ℤ) - 1)], false)

/-- BladeInduction.v `gp`: the guard as the unguarded build sees it. -/
def gp (m : ℕ) : Bool := guard m (prefix_read vz step m)

/-- BladeInduction.v `gstop`: the stopping ordinal. -/
def gstop (N : ℕ) : ℕ := first_false (gp vz step guard) N

/-- BladeInduction.v `frz`: the slice that is frozen. -/
def frz (s : ℕ) : V := prefix_read vz step s ((s : ℤ) - 1)

/-- BladeInduction.v `rec_build_guard`. -/
def rec_build_guard (N n : ℕ) : V := (gbuf vz step guard N).1.getD n vz

/-- BladeInduction.v `guard_aborts`: the BL8010 abort. -/
def guard_aborts (N : ℕ) : Bool := (gbuf vz step guard N).2

/-- BladeInduction.v `rec_guard_result`. -/
def rec_guard_result (N : ℕ) : Option (List V) :=
  match gbuf vz step guard N with
  | (b, go) => if go then none else some b

omit step guard in
/-- BladeInduction.v `nth_repeat_tail`. -/
theorem nth_repeat_tail (b : List V) (x : V) (k n : ℕ) (h1 : b.length ≤ n)
    (h2 : n < b.length + k) : (b ++ List.replicate k x).getD n vz = x := by
  rw [List.getD_append_right _ _ _ _ h1, List.getD_replicate _ (by omega)]

/-- BladeInduction.v `gstop_S`. -/
theorem gstop_S (n : ℕ) : gstop vz step guard (n + 1) =
    if gstop vz step guard n < n then gstop vz step guard n
    else if gp vz step guard n then n + 1 else n := rfl

/-- BladeInduction.v `gstop_le`. -/
theorem gstop_le (N : ℕ) : gstop vz step guard N ≤ N := first_false_le _ N

/-- BladeInduction.v `gbuf_spec`: the guarded sweep in closed form, the unguarded buffer up to the
stopping ordinal, then the frozen slice repeated to the extent. -/
theorem gbuf_spec (n : ℕ) :
    gbuf vz step guard n =
      (lr_buf vz step (gstop vz step guard n) ++
          List.replicate (n - gstop vz step guard n) (frz vz step (gstop vz step guard n)),
        decide (gstop vz step guard n = n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hle := gstop_le vz step guard n
    simp only [gbuf, ih]
    rw [gstop_S]
    by_cases e : gstop vz step guard n < n
    · rw [ite_eq_left e, decide_eq_false (by omega), Bool.false_and, ite_eq_right Bool.false_ne_true,
        decide_eq_false (by omega)]
      rw [show zread vz _ n ((n : ℤ) - 1) = frz vz step (gstop vz step guard n) from by
        rw [zread, ite_eq_left (by omega)]
        exact nth_repeat_tail vz _ _ _ _ (by rw [lr_buf_length]; omega)
          (by rw [lr_buf_length]; omega)]
      rw [show n + 1 - gstop vz step guard n = n - gstop vz step guard n + 1 by omega,
        List.replicate_succ', List.append_assoc]
    · have hs : gstop vz step guard n = n := by omega
      rw [ite_eq_right e, hs, Nat.sub_self, List.replicate_zero, List.append_nil, decide_eq_true rfl,
        Bool.true_and]
      change (if gp vz step guard n = true then _ else _) = _
      by_cases g : gp vz step guard n = true
      · rw [ite_eq_left g, ite_eq_left g, Nat.sub_self, List.replicate_zero, List.append_nil,
          decide_eq_true rfl]
        rfl
      · rw [ite_eq_right g, ite_eq_right g, decide_eq_false (by omega), Nat.add_sub_cancel_left]
        rfl

/-- BladeInduction.v `letrec_guard_total`: every ordinal holds a slice. -/
theorem letrec_guard_total (N : ℕ) : (gbuf vz step guard N).1.length = N := by
  rw [gbuf_spec, List.length_append, lr_buf_length, List.length_replicate]
  have := gstop_le vz step guard N
  omega

/-- BladeInduction.v `letrec_guard_prefix_agrees`: below the stop, guarded and unguarded builds
coincide. -/
theorem letrec_guard_prefix_agrees (N n : ℕ) (hn : n < gstop vz step guard N) :
    rec_build_guard vz step guard N n = rec_build vz step N n := by
  rw [rec_build_guard, gbuf_spec, List.getD_append _ _ _ _ (by rwa [lr_buf_length])]
  exact rec_build_stable vz step _ N n (gstop_le vz step guard N) hn

/-- BladeInduction.v `letrec_guard_frozen`: from the stop on, the slot holds the last written
slice, zero if the guard failed at ordinal 0. -/
theorem letrec_guard_frozen (N n : ℕ) (hn : gstop vz step guard N ≤ n ∧ n < N) :
    rec_build_guard vz step guard N n = frz vz step (gstop vz step guard N) ∧
      rec_build_guard vz step guard N n =
        rec_build_guard vz step guard N (gstop vz step guard N - 1) ∧
      (gstop vz step guard N = 0 → rec_build_guard vz step guard N n = vz) := by
  have hfz : ∀ m, gstop vz step guard N ≤ m ∧ m < N →
      rec_build_guard vz step guard N m = frz vz step (gstop vz step guard N) := by
    intro m hm
    rw [rec_build_guard, gbuf_spec]
    exact nth_repeat_tail vz _ _ _ _ (by rw [lr_buf_length]; omega) (by rw [lr_buf_length]; omega)
  refine ⟨hfz n hn, ?_, fun e0 => ?_⟩
  · rw [hfz n hn]
    by_cases h0 : gstop vz step guard N = 0
    · exact (hfz _ (by omega)).symm
    · rw [letrec_guard_prefix_agrees vz step guard N _ (by omega), frz,
        prefix_read_at vz step _ N _ (gstop_le vz step guard N) (by omega)]
      congr 1
      omega
  · rw [hfz n hn, e0]
    exact zread_outside vz [] 0 (((0 : ℕ) : ℤ) - 1) (by omega)

/-- BladeInduction.v `letrec_guard_budget`: the sweep ends with its flag up (BL8010) exactly when
the guard held at every ordinal of the budget. -/
theorem letrec_guard_budget (N : ℕ) :
    (guard_aborts vz step guard N = true ↔
        ∀ n, n < N → guard n (prefix_read vz step n) = true) ∧
      (rec_guard_result vz step guard N = none ↔ guard_aborts vz step guard N = true) ∧
      (guard_aborts vz step guard N = false →
        rec_guard_result vz step guard N = some (gbuf vz step guard N).1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [guard_aborts, gbuf_spec, decide_eq_true_iff]
    exact first_false_full (gp vz step guard) N
  · simp only [rec_guard_result, guard_aborts]
    split_ifs with h <;> simp [h]
  · intro h
    simp only [guard_aborts] at h
    simp [rec_guard_result, h]

/-- BladeInduction.v `letrec_guard_stops`: a stop is a false guard after true ones. -/
theorem letrec_guard_stops (N : ℕ) (h : gstop vz step guard N < N) :
    guard (gstop vz step guard N) (prefix_read vz step (gstop vz step guard N)) = false ∧
      (∀ n, n < gstop vz step guard N → guard n (prefix_read vz step n) = true) ∧
      guard_aborts vz step guard N = false := by
  refine ⟨first_false_false (gp vz step guard) N h,
    fun n hn => first_false_true (gp vz step guard) N n hn, ?_⟩
  rw [guard_aborts, gbuf_spec]
  exact decide_eq_false (by omega)

end Guard

/-- BladeInduction.v `seeded_guard`: the guard is not consulted at ordinal 0. -/
def seeded_guard {V : Type} (g : ℕ → (ℤ → V) → Bool) : ℕ → (ℤ → V) → Bool :=
  fun n p => n == 0 || g n p

/-- BladeInduction.v `letrec_seeded_guard`: under a seed arm the stop is at least 1 and slice 0 is
the seed. -/
theorem letrec_seeded_guard {V : Type} (vz seed : V) (step : ℕ → (ℤ → V) → V)
    (g : ℕ → (ℤ → V) → Bool) (N : ℕ) (hN : 0 < N) :
    1 ≤ gstop vz (seeded seed step) (seeded_guard g) N ∧
      rec_build_guard vz (seeded seed step) (seeded_guard g) N 0 = seed := by
  have hs : 1 ≤ gstop vz (seeded seed step) (seeded_guard g) N := by
    by_contra h
    have e : gstop vz (seeded seed step) (seeded_guard g) N = 0 := by omega
    have f := (letrec_guard_stops vz (seeded seed step) (seeded_guard g) N (by omega)).1
    rw [e] at f
    simp [seeded_guard] at f
  exact ⟨hs, by rw [letrec_guard_prefix_agrees _ _ _ _ _ hs, seeded_zero vz seed step N hN]⟩

/-- BladeInduction.v `dbl_step`: doubling from the seed 1. -/
def dbl_step : ℕ → (ℤ → ℕ) → ℕ := seeded 1 fun n p => 2 * p ((n : ℤ) - 1)

/-- BladeInduction.v `dbl_guard`: while the previous slice is below 10. -/
def dbl_guard : ℕ → (ℤ → ℕ) → Bool := fun n p => decide (p ((n : ℤ) - 1) < 10)

/-- BladeInduction.v `guard_frozen_pin`. -/
theorem guard_frozen_pin :
    (gbuf 0 dbl_step dbl_guard 8).1 = [1, 2, 4, 8, 16, 16, 16, 16] ∧
      gstop 0 dbl_step dbl_guard 8 = 5 ∧
      rec_guard_result 0 dbl_step dbl_guard 8 = some [1, 2, 4, 8, 16, 16, 16, 16] ∧
      rec_guard_result 0 dbl_step dbl_guard 4 = none := by decide +kernel

/-- BladeInduction.v `seeded_guard_pin`. -/
theorem seeded_guard_pin :
    (gbuf 0 dbl_step (seeded_guard fun _ _ => false) 4).1 = [1, 1, 1, 1] ∧
      gstop 0 dbl_step (seeded_guard fun _ _ => false) 4 = 1 := by decide +kernel

/-! ## Part E. The calculus hook -/

/-- BladeInduction.v `rec_arr`: the rank-1 array over the leading axis that a scalar recurrence
denotes. -/
def rec_arr (step : ℕ → (ℤ → ℕ) → ℕ) (N : ℕ) : Arr ℕ :=
  ([⟨1, 0, N⟩], fun t => rec_build 0 step N (t.headD 0))

/-- BladeInduction.v `letrec_veval`. -/
theorem letrec_veval (step : ℕ → (ℤ → ℕ) → ℕ) (N : ℕ) :
    veval (rec_arr step N) = lr_buf 0 step N ∧
      veval (rec_arr step N) = (List.range' 0 N).map (rec_build 0 step N) ∧
      (∀ n, n < N → qread (rec_arr step N) [n] = step n (prefix_read 0 step n)) := by
  have e : veval (rec_arr step N) = (List.range' 0 N).map (rec_build 0 step N) := by
    simp only [veval, rec_arr, enumShape_single_eq, enumIx, enum1_singletons, Nat.sub_zero,
      List.map_map]
    rfl
  refine ⟨?_, e, fun n hn => letrec_is_wf_fixpoint 0 step N n hn⟩
  have m := tab_nth (lr_buf 0 step N) 0
  rw [lr_buf_length] at m
  rw [e]
  exact m

/-- BladeInduction.v `lift_step`: the scalar recurrence as a cell step over the empty shape. -/
def lift_step (step : ℕ → (ℤ → ℕ) → ℕ) : cell_step := fun n _ rd => step n fun k => rd k []

/-- BladeInduction.v `letrec_scalar_is_shape_nil`: the scalar recurrence is the `s = []` instance
of the shaped one. -/
theorem letrec_scalar_is_shape_nil (step : ℕ → (ℤ → ℕ) → ℕ) (hext : ext_step step) (N : ℕ) :
    tbuf [] (lift_step step) N = (lr_buf 0 step N).map (fun x => [x]) ∧
      veval (traj [] (lift_step step) N) = veval (rec_arr step N) := by
  have hb : tbuf [] (lift_step step) N = (lr_buf 0 step N).map (fun x => [x]) := by
    induction N with
    | zero => rfl
    | succ M ih =>
      simp only [tbuf, lr_buf, List.map_append, ih]
      congr 1
      refine congrArg (fun x => [[x]]) (hext _ _ _ fun k => ?_)
      by_cases hk : 0 ≤ k ∧ k < (M : ℤ)
      · have hl : k.toNat < (lr_buf 0 step M).length := by rw [lr_buf_length]; omega
        rw [cread, zread, ite_eq_left hk, ite_eq_left hk,
          show ((lr_buf 0 step M).map fun x => [x]).getD k.toNat [] =
            [(lr_buf 0 step M).getD k.toNat 0] by simp [List.getD_eq_getElem?_getD, hl]]
        rfl
      · rw [cread, zread, ite_eq_right hk, ite_eq_right hk]
  refine ⟨hb, ?_⟩
  rw [traj_veval, hb, (letrec_veval step N).1]
  exact List.flatMap_singleton' _

/-- BladeInduction.v `rec_arr_pin`. -/
theorem rec_arr_pin : veval (rec_arr fib_step 10) = [1, 1, 2, 3, 5, 8, 13, 21, 34, 55] ∧
    qread (rec_arr fib_step 10) [9] = 55 := by decide +kernel

/-- BladeInduction.v `sym_step`: the step reads the previous slice at the reversed tuple. -/
def sym_step : cell_step := fun n c rd =>
  match n with
  | 0 => lsum c
  | m + 1 => rd (m : ℤ) c.reverse + 1

/-- BladeInduction.v `sym_traj_pin`. -/
theorem sym_traj_pin :
    (veval (traj [⟨2, 0, 3⟩] sym_step 4)).length = 24 ∧
      qread (traj [⟨2, 0, 3⟩] sym_step 4) [3, 2, 0] = 5 ∧
      qread (traj [⟨2, 0, 3⟩] sym_step 4) [3, 0, 2] = 5 := by decide +kernel

/-- BladeInduction.v `sym_dense_pin`. -/
theorem sym_dense_pin :
    (dbuf sym_step 4).getD 3 (fun _ => 0) [2, 0] = 5 ∧
      (dbuf sym_step 4).getD 3 (fun _ => 0) [0, 2] = 5 := by decide +kernel

/-- BladeInduction.v `sym_step_not_orb_inv`. -/
theorem sym_step_not_orb_inv : ¬orb_inv [⟨2, 0, 3⟩] sym_step := fun h =>
  absurd (h 1 [0, 1] [1, 0] (fun _ c => c.headD 0) (by decide +kernel)) (by decide +kernel)

/-- BladeInduction.v `sym_step_not_rd_dense_ext`. -/
theorem sym_step_not_rd_dense_ext : ¬rd_dense_ext [⟨2, 0, 3⟩] sym_step := by
  intro h
  have h := h 1 [] (fun _ _ => 0) (fun _ c => match c with | [] => 1 | _ => 0) (by
    intro k u hu
    cases u with
    | nil => exact absurd hu.1.1 (by decide)
    | cons a u => rfl)
  exact absurd h (by decide +kernel)

/-- BladeInduction.v `single_dense`. -/
theorem single_dense (r l u : ℕ) (t : List ℕ) :
    shape_dense [⟨r, l, u⟩] t ↔ dense_tuple r l u t := by
  simp only [shape_dense]
  constructor
  · rintro ⟨h, hs⟩
    rwa [List.take_of_length_le (List.drop_eq_nil_iff.mp hs)] at h
  · intro h
    have hle : t.length ≤ r := h.1.le
    rw [List.take_of_length_le hle]
    exact ⟨h, List.drop_eq_nil_iff.mpr hle⟩

/-- BladeInduction.v `single_block_perm`. -/
theorem single_block_perm (r l u : ℕ) (t t' : List ℕ) (h : dense_tuple r l u t)
    (h' : dense_tuple r l u t') : block_perm [⟨r, l, u⟩] t t' ↔ t.Perm t' := by
  simp only [block_perm]
  rw [List.take_of_length_le h.1.le, List.take_of_length_le h'.1.le,
    List.drop_eq_nil_iff.mpr h.1.le, List.drop_eq_nil_iff.mpr h'.1.le]
  exact and_iff_left rfl

/-- BladeInduction.v `dense_tuple_rev`. -/
theorem dense_tuple_rev (r l u : ℕ) (t : List ℕ) (h : dense_tuple r l u t) :
    dense_tuple r l u t.reverse :=
  dense_perm r l u t _ h (List.reverse_perm t).symm

/-- BladeInduction.v `sym_step_orb_inv_sym`. -/
theorem sym_step_orb_inv_sym (r l u : ℕ) : orb_inv_sym [⟨r, l, u⟩] sym_step := by
  intro n t t' rd hrd hd hd' hb
  have hd := (single_dense r l u t).mp hd
  have hd' := (single_dense r l u t').mp hd'
  have hb := (single_block_perm r l u t t' hd hd').mp hb
  cases n with
  | zero => exact hb.sum_eq
  | succ m =>
    have hr := dense_tuple_rev _ _ _ _ hd
    have hr' := dense_tuple_rev _ _ _ _ hd'
    exact congrArg (· + 1) (hrd _ _ _ ((single_dense _ _ _ _).mpr hr)
      ((single_dense _ _ _ _).mpr hr') ((single_block_perm _ _ _ _ _ hr hr').mpr
        (((List.reverse_perm t).trans hb).trans (List.reverse_perm t').symm)))

/-- BladeInduction.v `sym_step_rd_dense_ext_sym`. -/
theorem sym_step_rd_dense_ext_sym (r l u : ℕ) : rd_dense_ext_sym [⟨r, l, u⟩] sym_step := by
  intro n t rd rd' hd _ _ hag
  cases n with
  | zero => rfl
  | succ m =>
    exact congrArg (· + 1) (hag _ _ ((single_dense _ _ _ _).mpr
      (dense_tuple_rev _ _ _ _ ((single_dense _ _ _ _).mp hd))))

/-- BladeInduction.v `sym_step_commutes_with_quotient`: the general agreement for `sym_step`, over
every record, extent, ordinal and dense cell. -/
theorem sym_step_commutes_with_quotient (r l u N : ℕ) :
    (veval (traj [⟨r, l, u⟩] sym_step N)).length = N * shapeCard [⟨r, l, u⟩] ∧
      (∀ n t, n < N → shape_dense [⟨r, l, u⟩] t →
        (dbuf sym_step N).getD n (fun _ => 0) t =
          qread (traj [⟨r, l, u⟩] sym_step N) (n :: t)) ∧
      (∀ n t t', n < N → shape_dense [⟨r, l, u⟩] t → shape_dense [⟨r, l, u⟩] t' → t.Perm t' →
        (dbuf sym_step N).getD n (fun _ => 0) t = (dbuf sym_step N).getD n (fun _ => 0) t') ∧
      (∀ n, inv_reader [⟨r, l, u⟩] (dread (dbuf sym_step n) n)) := by
  have hinv := sym_step_orb_inv_sym r l u
  have hext := sym_step_rd_dense_ext_sym r l u
  obtain ⟨hlen, _, hag, _, hsym⟩ :=
    letrec_commutes_with_quotient_sym [⟨r, l, u⟩] sym_step N hinv hext
  exact ⟨hlen, fun n t hn hd => (hag n t hn hd).1,
    fun n t t' hn hd hd' hp => hsym n t t' hn hd hd' ((single_block_perm r l u t t'
      ((single_dense r l u t).mp hd) ((single_dense r l u t').mp hd')).mpr hp),
    fun n => (dense_prefix_is_orbit_invariant [⟨r, l, u⟩] sym_step hinv hext n).1⟩

end Blade.Induction
