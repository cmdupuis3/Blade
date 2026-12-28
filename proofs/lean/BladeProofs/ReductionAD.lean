module

public import Mathlib.Tactic.Ring
public import BladeProofs.Binomial
public import BladeProofs.Summary
public import BladeProofs.MomentClosure
public import BladeProofs.RankBound
public import BladeProofs.RankDomain
public import BladeProofs.Prouhet
public import BladeProofs.Newton
public import BladeProofs.ReduceCompiler

@[expose] public section

/-!
# BladeReductionAD.v: exact recurrence reduction and the derivative rules

A model of the forward and reverse rules of `src/Grad*.fs` on polynomial expressions. The forward
rule computes the tangent of the dual numbers; the reverse rule is its transpose, for an expression,
for a straight-line block and for a recurrence swept backwards over its stored trajectory. When a
summary satisfies `q ∘ F = G ∘ q` in the dual numbers, both modes commute with the reduction. The
compiled fragment is an instance, and one concrete program is done in both modes with the actual
output of `compile`.

Encoding. The ring is `[CommRing K]`; the dual numbers are Mathlib's `DualNumber K`; `ksumf f n` is
`∑ i ∈ Finset.range n, f i`; `fold_right` is `List.foldr`. `ex_G0` and `ex_G1`, which the Rocq file
obtains by evaluation, are written out here, and `ex_Gs_cases` checks them against the output of the
compiler.
-/

namespace Blade.ReductionAD

open Blade.Summary Blade.MomentClosure Blade.ReduceCompiler

section EmittedRules

variable {K : Type} [CommRing K]

/-! ## Part A. The two expression rules -/

/-- BladeReductionAD.v `tan`: the forward rule. -/
def tan : pexp K → (ℕ → K) → (ℕ → K) → K
  | .PVar i, _, v => v i
  | .PConst _, _, _ => 0
  | .PAdd e1 e2, x, v => tan e1 x v + tan e2 x v
  | .PMul e1 e2, x, v => tan e1 x v * pev e2 x + pev e1 x * tan e2 x v

/-- BladeReductionAD.v `adj`: the reverse rule. The cotangent `c` is pushed down the expression and
accumulated in the cotangent of every variable reached. -/
def adj : pexp K → (ℕ → K) → K → (ℕ → K) → ℕ → K
  | .PVar i, _, c, g => setv g i (g i + c)
  | .PConst _, _, _, g => g
  | .PAdd e1 e2, x, c, g => adj e2 x c (adj e1 x c g)
  | .PMul e1 e2, x, c, g => adj e2 x (c * pev e1 x) (adj e1 x (c * pev e2 x) g)

/-- BladeReductionAD.v `tan_is_dual`: the forward rule computes the tangent of the dual numbers. -/
theorem tan_is_dual (e : pexp K) (x v : ℕ → K) : tan e x v = D e x v := by
  unfold D
  induction e with
  | PVar i => rfl
  | PConst c => rfl
  | PAdd e1 e2 ih1 ih2 => rw [tan, pevD, TrivSqZeroExt.snd_add, ih1, ih2]
  | PMul e1 e2 ih1 ih2 =>
    rw [tan, pevD, DualNumber.snd_mul, ih1, ih2, pevD_fst_lift, pevD_fst_lift]
    ring

/-- BladeReductionAD.v `pevD_is_tan`. -/
theorem pevD_is_tan (e : pexp K) (x v : ℕ → K) :
    pevD e (lift x v) = dmk (pev e x) (tan e x v) :=
  TrivSqZeroExt.ext (pevD_fst_lift e x v) (tan_is_dual e x v).symm

/-- BladeReductionAD.v `tan_below`. -/
theorem tan_below (n : ℕ) (e : pexp K) (x x' v v' : ℕ → K) (hb : pbelow n e = true)
    (hx : ∀ i, i < n → x i = x' i) (hv : ∀ i, i < n → v i = v' i) : tan e x v = tan e x' v' := by
  induction e with
  | PVar i => exact hv i (of_decide_eq_true hb)
  | PConst c => rfl
  | PAdd e1 e2 ih1 ih2 =>
    rw [pbelow, Bool.and_eq_true] at hb
    rw [tan, tan, ih1 hb.1, ih2 hb.2]
  | PMul e1 e2 ih1 ih2 =>
    rw [pbelow, Bool.and_eq_true] at hb
    rw [tan, tan, ih1 hb.1, ih2 hb.2, pev_below n e1 x x' hb.1 hx, pev_below n e2 x x' hb.2 hx]

omit [CommRing K] in
/-- BladeReductionAD.v `pbelow_mono`. -/
theorem pbelow_mono (n M : ℕ) (e : pexp K) (hle : n ≤ M) (hb : pbelow n e = true) :
    pbelow M e = true := by
  induction e with
  | PVar i => exact decide_eq_true ((of_decide_eq_true hb : i < n).trans_le hle)
  | PConst c => rfl
  | PAdd e1 e2 ih1 ih2 =>
    rw [pbelow, Bool.and_eq_true] at hb ⊢
    exact ⟨ih1 hb.1, ih2 hb.2⟩
  | PMul e1 e2 ih1 ih2 =>
    rw [pbelow, Bool.and_eq_true] at hb ⊢
    exact ⟨ih1 hb.1, ih2 hb.2⟩

/-- BladeReductionAD.v `dot`: the pairing over the first `M` variables. -/
def dot (M : ℕ) (g v : ℕ → K) : K := ∑ i ∈ Finset.range M, g i * v i

/-- BladeReductionAD.v `dot_accum`. -/
theorem dot_accum (M : ℕ) (g v : ℕ → K) (i : ℕ) (c : K) (hi : i < M) :
    dot M (setv g i (g i + c)) v = dot M g v + c * v i := by
  have e : ∀ j ∈ Finset.range M,
      setv g i (g i + c) j * v j = g j * v j + if j = i then c * v i else 0 := fun j _ => by
    unfold setv
    split
    · next h => rw [h, add_mul]
    · rw [add_zero]
  rw [dot, Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_range.mpr hi), dot]

/-- BladeReductionAD.v `dot_consume`: consuming the cotangent of a variable that is redefined. -/
theorem dot_consume (M : ℕ) (g v : ℕ → K) (n : ℕ) (t : K) (hn : n < M) :
    dot M (setv g n 0) v + g n * t = dot M g (setv v n t) := by
  have e : ∀ j ∈ Finset.range M,
      g j * setv v n t j = setv g n 0 j * v j + if j = n then g n * t else 0 := fun j _ => by
    unfold setv
    split
    · next h => rw [h, zero_mul, zero_add]
    · rw [add_zero]
  rw [dot, dot, Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_range.mpr hn)]

/-- BladeReductionAD.v `adj_pairing`: the reverse rule is the transpose of the forward rule. -/
theorem adj_pairing (e : pexp K) (x : ℕ → K) : ∀ (c : K) (g v : ℕ → K) (M : ℕ),
    pbelow M e = true → dot M (adj e x c g) v = dot M g v + c * tan e x v := by
  induction e with
  | PVar i => intro c g v M hb; exact dot_accum M g v i c (of_decide_eq_true hb)
  | PConst a => intro c g v M _; rw [adj, tan, mul_zero, add_zero]
  | PAdd e1 e2 ih1 ih2 =>
    intro c g v M hb
    rw [pbelow, Bool.and_eq_true] at hb
    rw [adj, ih2 c _ v M hb.2, ih1 c g v M hb.1, tan]
    ring
  | PMul e1 e2 ih1 ih2 =>
    intro c g v M hb
    rw [pbelow, Bool.and_eq_true] at hb
    rw [adj, ih2 _ _ v M hb.2, ih1 _ g v M hb.1, tan]
    ring

/-! ## Part B. Straight-line blocks: statement `k` binds variable `n + k` -/

/-- BladeReductionAD.v `block`. -/
abbrev block (K : Type) : Type := List (pexp K)

/-- BladeReductionAD.v `bscoped`. -/
def bscoped (n : ℕ) : block K → Bool
  | [] => true
  | e :: b' => pbelow n e && bscoped (n + 1) b'

/-- BladeReductionAD.v `exec`. -/
def exec (n : ℕ) : block K → (ℕ → K) → ℕ → K
  | [], x => x
  | e :: b', x => exec (n + 1) b' (setv x n (pev e x))

/-- BladeReductionAD.v `texec`: a tangent statement beside every primal statement. -/
def texec (n : ℕ) : block K → (ℕ → K) → (ℕ → K) → ℕ → K
  | [], _, v => v
  | e :: b', x, v => texec (n + 1) b' (setv x n (pev e x)) (setv v n (tan e x v))

/-- BladeReductionAD.v `rsweep`: the reverse sweep, reading the forward values `xf` that the primal
pass left behind. -/
def rsweep (n : ℕ) : block K → (ℕ → K) → (ℕ → K) → ℕ → K
  | [], _, g => g
  | e :: b', xf, g =>
    let g' := rsweep (n + 1) b' xf g
    adj e xf (g' n) (setv g' n 0)

/-- BladeReductionAD.v `exec_below`. -/
theorem exec_below (b : block K) : ∀ (n : ℕ) (x : ℕ → K) (i : ℕ), i < n → exec n b x i = x i := by
  induction b with
  | nil => intro n x i _; rfl
  | cons e b ih =>
    intro n x i hi
    rw [exec, ih _ _ _ (by omega), setv, ite_eq_right hi.ne]

/-- BladeReductionAD.v `sweep_pairing`: reverse mode is the transpose of forward mode, block by
block. -/
theorem sweep_pairing (b : block K) : ∀ (n : ℕ) (x v g : ℕ → K) (M : ℕ), bscoped n b = true →
    n + b.length ≤ M → dot M (rsweep n b (exec n b x) g) v = dot M g (texec n b x v) := by
  induction b with
  | nil => intro n x v g M _ _; rfl
  | cons e b ih =>
    intro n x v g M hs hM
    rw [bscoped, Bool.and_eq_true] at hs
    rw [List.length_cons] at hM
    have hx : ∀ i, i < n → exec (n + 1) b (setv x n (pev e x)) i = x i := fun i hi => by
      rw [exec_below b _ _ i (by omega), setv, ite_eq_right hi.ne]
    rw [rsweep, exec, texec]
    simp only
    rw [adj_pairing e _ _ _ v M (pbelow_mono n M e (by omega) hs.1),
      tan_below n e _ x v v hs.1 hx fun _ _ => rfl, dot_consume M _ v n _ (by omega)]
    exact ih (n + 1) _ _ g M hs.2 (by omega)

/-! ## Part C. Vector maps and recurrences -/

/-- BladeReductionAD.v `vmap`. -/
def vmap (Fs : ℕ → pexp K) (x : ℕ → K) : ℕ → K := fun j => pev (Fs j) x

/-- BladeReductionAD.v `vtan`. -/
def vtan (Fs : ℕ → pexp K) (x v : ℕ → K) : ℕ → K := fun j => tan (Fs j) x v

/-- BladeReductionAD.v `vacc`. -/
def vacc (Fs : ℕ → pexp K) (x g : ℕ → K) : ℕ → (ℕ → K) → ℕ → K
  | 0, acc => acc
  | k' + 1, acc => vacc Fs x g k' (adj (Fs k') x (g k') acc)

/-- BladeReductionAD.v `vadj`. -/
def vadj (Fs : ℕ → pexp K) (mo : ℕ) (x g : ℕ → K) : ℕ → K := vacc Fs x g mo fun _ => 0

/-- BladeReductionAD.v `dot_zero`. -/
theorem dot_zero (M : ℕ) (v : ℕ → K) : dot M (fun _ => 0) v = 0 := by simp [dot]

/-- BladeReductionAD.v `vacc_pairing`. -/
theorem vacc_pairing (Fs : ℕ → pexp K) (x g : ℕ → K) (mi : ℕ) (v : ℕ → K) (k : ℕ) :
    ∀ acc : ℕ → K, (∀ j, j < k → pbelow mi (Fs j) = true) →
      dot mi (vacc Fs x g k acc) v = dot mi acc v + dot k g (vtan Fs x v) := by
  induction k with
  | zero => intro acc _; simp [vacc, dot]
  | succ k ih =>
    intro acc hb
    have e : dot (k + 1) g (vtan Fs x v) = dot k g (vtan Fs x v) + g k * tan (Fs k) x v :=
      Finset.sum_range_succ _ _
    rw [vacc, ih _ fun j hj => hb j (by omega), adj_pairing _ _ _ _ _ _ (hb k (by omega)), e]
    ring

/-- BladeReductionAD.v `vadj_pairing`. -/
theorem vadj_pairing (Fs : ℕ → pexp K) (mi mo : ℕ) (x g v : ℕ → K)
    (hb : ∀ j, j < mo → pbelow mi (Fs j) = true) :
    dot mi (vadj Fs mo x g) v = dot mo g (vtan Fs x v) := by
  rw [vadj, vacc_pairing Fs x g mi v mo _ hb, dot_zero, zero_add]

/-- BladeReductionAD.v `frun`. -/
def frun (Fs : ℕ → pexp K) : ℕ → (ℕ → K) → ℕ → K
  | 0, x => x
  | T' + 1, x => frun Fs T' (vmap Fs x)

/-- BladeReductionAD.v `trun`: the tangents of `T` steps. -/
def trun (Fs : ℕ → pexp K) : ℕ → (ℕ → K) → (ℕ → K) → ℕ → K
  | 0, _, v => v
  | T' + 1, x, v => trun Fs T' (vmap Fs x) (vtan Fs x v)

/-- BladeReductionAD.v `tape`: the states the forward pass went through. -/
def tape (Fs : ℕ → pexp K) : ℕ → (ℕ → K) → List (ℕ → K)
  | 0, _ => []
  | T' + 1, x => x :: tape Fs T' (vmap Fs x)

/-- BladeReductionAD.v `carry_sweep`: the descending sweep. The last stored state is used first. -/
def carry_sweep (Fs : ℕ → pexp K) (m : ℕ) (tp : List (ℕ → K)) (g : ℕ → K) : ℕ → K :=
  tp.foldr (fun xt acc => vadj Fs m xt acc) g

/-- BladeReductionAD.v `carry_pairing`: the sweep over the stored trajectory is the transpose of the
tangent run. -/
theorem carry_pairing (Fs : ℕ → pexp K) (m T : ℕ) : ∀ x v g : ℕ → K,
    (∀ j, j < m → pbelow m (Fs j) = true) →
      dot m (carry_sweep Fs m (tape Fs T x) g) v = dot m g (trun Fs T x v) := by
  induction T with
  | zero => intro x v g _; rfl
  | succ T ih =>
    intro x v g hb
    rw [tape, carry_sweep, List.foldr_cons, vadj_pairing Fs m m x _ v hb, trun]
    exact ih _ _ g hb

/-! ## Part D. Reduction commutes with both modes -/

/-- BladeReductionAD.v `dot_ext`. -/
theorem dot_ext (M : ℕ) (g g' v v' : ℕ → K) (hg : ∀ i, i < M → g i = g' i)
    (hv : ∀ i, i < M → v i = v' i) : dot M g v = dot M g' v' :=
  Finset.sum_congr rfl fun i hi => by
    rw [hg i (Finset.mem_range.mp hi), hv i (Finset.mem_range.mp hi)]

/-- BladeReductionAD.v `dot_unit`. -/
theorem dot_unit (M : ℕ) (g : ℕ → K) (i : ℕ) (hi : i < M) : dot M g (unitR i) = g i := by
  rw [dot, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)
    fun l _ hne => by rw [unitR, ite_eq_right hne, mul_zero], unitR, ite_eq_left rfl, mul_one]

/-- Not in the Rocq file, where it is proved inline: a run reads the state below `m` only. -/
theorem frun_below (Gs : ℕ → pexp K) (m : ℕ) (hG : ∀ j, j < m → pbelow m (Gs j) = true) (T : ℕ) :
    ∀ a b : ℕ → K, (∀ i, i < m → a i = b i) → ∀ j, j < m → frun Gs T a j = frun Gs T b j := by
  induction T with
  | zero => intro a b hab j hj; exact hab j hj
  | succ T ih =>
    intro a b hab j hj
    exact ih _ _ (fun i hi => pev_below m (Gs i) a b (hG i hi) hab) j hj

/-- Not in the Rocq file, where it is proved inline: a tangent run reads the state and the tangent
below `m` only. -/
theorem trun_below (Gs : ℕ → pexp K) (m : ℕ) (hG : ∀ j, j < m → pbelow m (Gs j) = true) (T : ℕ) :
    ∀ a b s t : ℕ → K, (∀ i, i < m → a i = b i) → (∀ i, i < m → s i = t i) →
      ∀ j, j < m → trun Gs T a s j = trun Gs T b t j := by
  induction T with
  | zero => intro a b s t _ hst j hj; exact hst j hj
  | succ T ih =>
    intro a b s t hab hst j hj
    exact ih _ _ _ _ (fun i hi => pev_below m (Gs i) a b (hG i hi) hab)
      (fun i hi => tan_below m (Gs i) a b s t (hG i hi) hab hst) j hj

/-- BladeReductionAD.v `dual_env`. -/
theorem dual_env (Es : ℕ → pexp K) (x v : ℕ → K) (i : ℕ) :
    pevD (Es i) (lift x v) = lift (vmap Es x) (vtan Es x v) i := pevD_is_tan (Es i) x v

section Commute

variable {Fs qs Gs : ℕ → pexp K} {mx mz : ℕ}

/-- Not in the Rocq file, where it is proved twice inline: the certificate at a lifted point. -/
theorem cert_dual (hcert : ∀ (rho : ℕ → DualNumber K) (j : ℕ), j < mz →
      pevD (qs j) (fun i => pevD (Fs i) rho) = pevD (Gs j) fun i => pevD (qs i) rho)
    (x v : ℕ → K) (j : ℕ) (hj : j < mz) :
    dmk (pev (qs j) (vmap Fs x)) (tan (qs j) (vmap Fs x) (vtan Fs x v)) =
      dmk (pev (Gs j) (vmap qs x)) (tan (Gs j) (vmap qs x) (vtan qs x v)) := by
  have h := hcert (lift x v) j hj
  rwa [pevD_ext (qs j) _ _ (dual_env Fs x v), pevD_ext (Gs j) _ _ (dual_env qs x v), pevD_is_tan,
    pevD_is_tan] at h

/-- BladeReductionAD.v `cert_value`. -/
theorem cert_value (hcert : ∀ (rho : ℕ → DualNumber K) (j : ℕ), j < mz →
      pevD (qs j) (fun i => pevD (Fs i) rho) = pevD (Gs j) fun i => pevD (qs i) rho)
    (x : ℕ → K) (j : ℕ) (hj : j < mz) : pev (qs j) (vmap Fs x) = pev (Gs j) (vmap qs x) :=
  congrArg TrivSqZeroExt.fst (cert_dual hcert x (fun _ => 0) j hj)

/-- BladeReductionAD.v `cert_tangent`: the instance of the chain rule, from the certificate read in
the dual numbers. -/
theorem cert_tangent (hcert : ∀ (rho : ℕ → DualNumber K) (j : ℕ), j < mz →
      pevD (qs j) (fun i => pevD (Fs i) rho) = pevD (Gs j) fun i => pevD (qs i) rho)
    (x v : ℕ → K) (j : ℕ) (hj : j < mz) :
    tan (qs j) (vmap Fs x) (vtan Fs x v) = tan (Gs j) (vmap qs x) (vtan qs x v) :=
  congrArg TrivSqZeroExt.snd (cert_dual hcert x v j hj)

/-- BladeReductionAD.v `reduction_commutes_forward`: forward mode on the reduced program, from the
pushed tangent, carries the pushed tangent of the original run at every horizon. -/
theorem reduction_commutes_forward (hG : ∀ j, j < mz → pbelow mz (Gs j) = true)
    (hcert : ∀ (rho : ℕ → DualNumber K) (j : ℕ), j < mz →
      pevD (qs j) (fun i => pevD (Fs i) rho) = pevD (Gs j) fun i => pevD (qs i) rho) (T : ℕ) :
    ∀ (x v : ℕ → K) (j : ℕ), j < mz →
      frun Gs T (vmap qs x) j = vmap qs (frun Fs T x) j ∧
        trun Gs T (vmap qs x) (vtan qs x v) j = vtan qs (frun Fs T x) (trun Fs T x v) j := by
  induction T with
  | zero => intro x v j _; exact ⟨rfl, rfl⟩
  | succ T ih =>
    intro x v j hj
    obtain ⟨i1, i2⟩ := ih (vmap Fs x) (vtan Fs x v) j hj
    have ev : ∀ i, i < mz → vmap Gs (vmap qs x) i = vmap qs (vmap Fs x) i := fun i hi =>
      (cert_value hcert x i hi).symm
    have et : ∀ i, i < mz → vtan Gs (vmap qs x) (vtan qs x v) i =
        vtan qs (vmap Fs x) (vtan Fs x v) i := fun i hi => (cert_tangent hcert x v i hi).symm
    exact ⟨(frun_below Gs mz hG T _ _ ev j hj).trans i1,
      (trun_below Gs mz hG T _ _ _ _ ev et j hj).trans i2⟩

/-- BladeReductionAD.v `reduction_commutes_reverse`: sweeping the reduced program and pulling back
through the summary at the initial state equals pulling back at the final state and sweeping the
original program. -/
theorem reduction_commutes_reverse (hF : ∀ j, j < mx → pbelow mx (Fs j) = true)
    (hq : ∀ j, j < mz → pbelow mx (qs j) = true) (hG : ∀ j, j < mz → pbelow mz (Gs j) = true)
    (hcert : ∀ (rho : ℕ → DualNumber K) (j : ℕ), j < mz →
      pevD (qs j) (fun i => pevD (Fs i) rho) = pevD (Gs j) fun i => pevD (qs i) rho)
    (T : ℕ) (x h : ℕ → K) (i : ℕ) (hi : i < mx) :
    vadj qs mz x (carry_sweep Gs mz (tape Gs T (vmap qs x)) h) i =
      carry_sweep Fs mx (tape Fs T x) (vadj qs mz (frun Fs T x) h) i := by
  rw [← dot_unit mx (vadj qs mz x _) i hi, ← dot_unit mx (carry_sweep Fs mx _ _) i hi,
    vadj_pairing qs mx mz x _ _ hq, carry_pairing Gs mz T _ _ h hG, carry_pairing Fs mx T x _ _ hF,
    vadj_pairing qs mx mz _ h _ hq]
  exact dot_ext mz _ _ _ _ (fun _ _ => rfl) fun j hj =>
    (reduction_commutes_forward hG hcert T x _ j hj).2

end Commute

end EmittedRules

/-! ## Part E. The compiled fragment -/

/-- BladeReductionAD.v `compile_sound_dual`: the compiler theorem read in the dual numbers, at every
extent. -/
theorem compile_sound_dual {K : Type} [CommRing K] (P : prog) (gs : List (pexp ℤ))
    (hwf : wf P = true) (hc : compile P = some gs) (hs : strip (p_n P) P.p_co = P.p_co) (N : ℕ)
    (th : ℕ → DualNumber K) (w : List Unit) (xs : List (DualNumber K)) (hN : xs.length = N) :
    trace (sstep P th) (sobs P th) w xs =
      trace (rstep gs P.p_r P.p_m N th) (robs P N th) w (qr P.p_r xs) :=
  compile_sound_unstripped P gs hwf hc hs N th w xs hN

/-- BladeReductionAD.v `ex_S`. -/
def ex_S : pexp ℤ := .PAdd (.PVar 0) (.PAdd (.PVar 1) (.PVar 2))

/-- BladeReductionAD.v `ex_Q`. -/
def ex_Q : pexp ℤ :=
  .PAdd (.PMul (.PVar 0) (.PVar 0))
    (.PAdd (.PMul (.PVar 1) (.PVar 1)) (.PMul (.PVar 2) (.PVar 2)))

/-- BladeReductionAD.v `ex_Fs`: the source program `ex_affine` on three particles; variable 3 is the
parameter. -/
def ex_Fs (i : ℕ) : pexp ℤ :=
  if i < 3 then .PAdd (.PMul (.PAdd (.PConst 1) ex_S) (.PVar i)) (.PVar 3) else .PVar i

/-- BladeReductionAD.v `ex_qs`: the summary `(S, Q, theta, N)`. -/
def ex_qs : ℕ → pexp ℤ
  | 0 => ex_S
  | 1 => ex_Q
  | 2 => .PVar 3
  | _ => .PConst 3

/-- BladeReductionAD.v `ex_Gs`: the output of the compiler. -/
def ex_Gs (j : ℕ) : pexp ℤ :=
  match compile ex_affine with
  | some gs => zmap ℤ (gs.getD j (.PVar j))
  | none => .PVar j

/-- BladeReductionAD.v `ex_G0`: what the compiler emitted for `S`, as closed syntax. -/
def ex_G0 : pexp ℤ :=
  .PAdd (.PMul (.PMul (.PMul (.PConst 1) (.PConst 1)) (.PMul (.PVar 2) (.PConst 1))) (.PVar 3))
    (.PAdd (.PMul (.PMul (.PMul (.PConst 1)
      (.PMul (.PAdd (.PConst 1) (.PVar 0)) (.PConst 1))) (.PConst 1)) (.PVar 0)) (.PConst 0))

/-- BladeReductionAD.v `ex_G1`: what the compiler emitted for `Q`, as closed syntax. -/
def ex_G1 : pexp ℤ :=
  .PAdd (.PMul (.PMul (.PMul (.PConst 1) (.PConst 1))
      (.PMul (.PVar 2) (.PMul (.PVar 2) (.PConst 1)))) (.PVar 3))
    (.PAdd (.PMul (.PMul (.PMul (.PConst 2)
        (.PMul (.PAdd (.PConst 1) (.PVar 0)) (.PConst 1))) (.PMul (.PVar 2) (.PConst 1))) (.PVar 0))
      (.PAdd (.PMul (.PMul (.PMul (.PConst 1) (.PMul (.PAdd (.PConst 1) (.PVar 0))
        (.PMul (.PAdd (.PConst 1) (.PVar 0)) (.PConst 1)))) (.PConst 1)) (.PVar 1)) (.PConst 0)))

/-- BladeReductionAD.v `ex_Gs_cases`. -/
theorem ex_Gs_cases :
    ex_Gs 0 = ex_G0 ∧ ex_Gs 1 = ex_G1 ∧ ex_Gs 2 = .PVar 2 ∧ ex_Gs 3 = .PVar 3 := by
  decide +kernel

/-- BladeReductionAD.v `ex_certificate_dual`. -/
theorem ex_certificate_dual (rho : ℕ → DualNumber ℤ) (j : ℕ) (hj : j < 4) :
    pevD (ex_qs j) (fun i => pevD (ex_Fs i) rho) =
      pevD (ex_Gs j) fun i => pevD (ex_qs i) rho := by
  obtain ⟨g0, g1, g2, g3⟩ := ex_Gs_cases
  have c0 : dmk (0 : ℤ) 0 = 0 := rfl
  have c1 : dmk (1 : ℤ) 0 = 1 := rfl
  have c2 : dmk (2 : ℤ) 0 = 2 := rfl
  have c3 : dmk (3 : ℤ) 0 = 3 := rfl
  match j, hj with
  | 0, _ =>
    rw [g0]
    simp only [ex_G0, ex_qs, ex_S, ex_Fs, pevD, c0, c1, c3, show (0 : ℕ) < 3 by decide,
      show (1 : ℕ) < 3 by decide, show (2 : ℕ) < 3 by decide, ite_true]
    ring
  | 1, _ =>
    rw [g1]
    simp only [ex_G1, ex_qs, ex_S, ex_Q, ex_Fs, pevD, c0, c1, c2, c3, show (0 : ℕ) < 3 by decide,
      show (1 : ℕ) < 3 by decide, show (2 : ℕ) < 3 by decide, ite_true]
    ring
  | 2, _ => rw [g2]; rfl
  | 3, _ => rw [g3]; rfl

/-- BladeReductionAD.v `ex_affine_reverse_commutes`: a gradient with respect to the three particles
and the parameter, through `T` steps, computed by sweeping four summary numbers. -/
theorem ex_affine_reverse_commutes (T : ℕ) (x h : ℕ → ℤ) (i : ℕ) (hi : i < 4) :
    vadj ex_qs 4 x (carry_sweep ex_Gs 4 (tape ex_Gs T (vmap ex_qs x)) h) i =
      carry_sweep ex_Fs 4 (tape ex_Fs T x) (vadj ex_qs 4 (frun ex_Fs T x) h) i :=
  reduction_commutes_reverse (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ex_certificate_dual T x h i hi

end Blade.ReductionAD
