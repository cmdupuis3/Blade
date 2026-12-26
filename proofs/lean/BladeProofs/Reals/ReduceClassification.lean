module

public import Mathlib
public import BladeProofs.Binomial
public import BladeProofs.Summary
public import BladeProofs.MomentClosure
public import BladeProofs.RankDomain
public import BladeProofs.Prouhet
public import BladeProofs.Newton
public import BladeProofs.ReduceCompiler
public import BladeProofs.Reals.SmoothRank
public import BladeProofs.Reals.RealCollision
public import BladeProofs.Reals.RealDensity

/-!
# reals/BladeReduceClassification.v: the classifier of `BladeReduceCompiler.v` is exact over `ℝ`

* `real_compile_sound`: accepted programs, the compiler theorem at `K = ℝ`.
* `refused_no_reduction`: refused programs have, at the parameter values of the witness point, no
  update function of the summary, continuous or not, at any extent `N ≥ d r`.
* `classification_exact`: on every well-formed program the classifier answers, and the answer is
  right in both directions.
* `special_value_program_refused`: `x' = x + θ x²` is affine at `θ = 0` and is still refused.

Encoding: as in `BladeProofs.ReduceCompiler`; the compiler's `phi` is the cast `ℤ → ℝ`.
-/

@[expose] public noncomputable section

namespace Blade.Reals.ReduceClassification

open Blade.Summary Blade.MomentClosure Blade.Prouhet Blade.ReduceCompiler
open Blade.Reals.RealDensity (closure_refused_R_polynomial)

/-- reals/BladeReduceClassification.v `real_compile_sound`. -/
theorem real_compile_sound (P : prog) (gs : List (pexp ℤ)) (hwf : wf P = true)
    (hc : compile P = some gs) (N : ℕ) (th : ℕ → ℝ) (w : List Unit) (xs : List ℝ)
    (hN : xs.length = N) :
    trace (sstep P th) (sobs P th) w xs =
      trace (rstep gs P.p_r P.p_m N th) (robs P N th) w (qr P.p_r xs) :=
  compile_sound P gs hwf hc N th w xs hN

/-- reals/BladeReduceClassification.v `freeze`: the leading coefficient with the parameters
frozen, a polynomial in the summary alone. -/
def freeze (r : ℕ) (th : ℕ → ℝ) (e : pexp ℝ) : pexp ℝ :=
  psubst (fun i => if i < r then .PVar i else .PConst (th (i - r))) e

/-- reals/BladeReduceClassification.v `freeze_ev`. -/
theorem freeze_ev (r : ℕ) (th : ℕ → ℝ) (e : pexp ℝ) (z : List ℝ) :
    pev (freeze r th e) (fun i => z.getD i 0) = pev e (cenv r z th) := by
  rw [freeze, pev_subst]
  refine pev_ext e _ _ fun i => ?_
  rw [cenv]
  split_ifs <;> rfl

/-- reals/BladeReduceClassification.v `wf_parts`. -/
theorem wf_parts (P : prog) (h : wf P = true) :
    1 ≤ P.p_r ∧ (∀ e, e ∈ P.p_co → pbelow (p_n P) e = true) ∧ pbelow (p_n P) P.p_ob = true :=
  have h' := (wf_iff P).mp h
  ⟨h'.1.1, h'.1.2, h'.2⟩

/-- reals/BladeReduceClassification.v `refused_no_reduction`: at the witness parameters of a
refused program there is no update function of the summary, at any extent `N ≥ d r`. -/
theorem refused_no_reduction (P : prog) (d : ℕ) (A : pexp ℤ) (z : List ℤ) (hwf : wf P = true)
    (hcl : classify P = .Refused d A z) (N : ℕ) (hN : d * P.p_r ≤ N)
    (G : Unit → List ℝ → List ℝ) :
    ¬∀ u y, y.length = N → qr P.p_r (sstep P (wtheta ℝ P.p_r z) u y) = G u (qr P.p_r y) := by
  intro hclosed
  obtain ⟨hr, hco, _⟩ := wf_parts P hwf
  obtain ⟨hd, hlen, hA, hnr⟩ := classify_refused P d A z hcl
  have hz : tailzero ℝ P := tailzero_domain P hwf
  have hdL : d < P.p_co.length := by
    have e := congrArg List.length (strip_split (p_n P) P.p_co).1
    rw [List.length_append] at e
    omega
  have hAb : pbelow (p_n P) A = true := by
    rw [hA, List.getD_eq_getElem _ _ hdL]
    exact hco _ (List.getElem_mem hdL)
  refine closure_refused_R_polynomial d P.p_r N (coefK P (wtheta ℝ P.p_r z))
    (freeze P.p_r (wtheta ℝ P.p_r z) (zmap ℝ A)) hd hr hN (fun zz _ => ?_)
    ⟨wsummary ℝ P.p_r z, ?_, ?_⟩ G fun u y hy => ?_
  · rw [freeze_ev, coefK, ← hA]
    rfl
  · have lz := (nonroot_some A (p_n P) z hnr).1
    rw [p_n] at lz
    rw [wsummary, List.length_map, List.length_take]
    omega
  · rw [freeze_ev]
    change zev A _ ≠ 0
    rw [zev_below (p_n P) A _ (fun i => (zenv z i : ℝ)) hAb fun i hi =>
      cenv_witness P.p_r P.p_m z i hi]
    exact nonroot_some_K A (p_n P) z hnr
  · rw [← sstep_truncated P _ d y hz hlen]
    exact hclosed u y hy

/-- reals/BladeReduceClassification.v `classification_exact`: on every well-formed program the
compiler answers, and its answer is right: an accepted program has a reduced program that simulates
it at every extent and every parameter vector; a refused one has none, at the witness parameters,
at any extent `N ≥ d r`. -/
theorem classification_exact (P : prog) (hwf : wf P = true) :
    match classify P with
    | .Reduced _ _ =>
      ∃ gs, compile P = some gs ∧
        ∀ (N : ℕ) (th : ℕ → ℝ) (w : List Unit) (xs : List ℝ), xs.length = N →
          trace (sstep P th) (sobs P th) w xs =
            trace (rstep gs P.p_r P.p_m N th) (robs P N th) w (qr P.p_r xs)
    | .Refused d _ z =>
      2 ≤ d ∧ compile P = none ∧
        ∀ N, d * P.p_r ≤ N → ∀ G : Unit → List ℝ → List ℝ,
          ¬∀ u y, y.length = N →
            qr P.p_r (sstep P (wtheta ℝ P.p_r z) u y) = G u (qr P.p_r y)
    | .Unknown => False := by
  cases hcl : classify P with
  | Reduced a1 a0 =>
    have hc : compile P = some (rprog_of P.p_r P.p_m a1 a0) := by rw [compile, hcl]
    exact ⟨_, hc, real_compile_sound P _ hwf hc⟩
  | Refused d A z =>
    exact ⟨(classify_refused P d A z hcl).1, by rw [compile, hcl],
      refused_no_reduction P d A z hwf hcl⟩
  | Unknown => exact classify_total P hcl

/-- reals/BladeReduceClassification.v `special_value_program_refused`: `x' = x + θ₀ x²` is affine at
`θ₀ = 0`, yet must be refused, because at `θ₀ = 1` no update function of `S` exists for `N ≥ 2`. -/
theorem special_value_program_refused (N : ℕ) (hN : 2 ≤ N) (G : Unit → List ℝ → List ℝ) :
    ¬∀ u y, y.length = N →
      qr 1 (sstep ex_special_value (wtheta ℝ 1 [0, 1]) u y) = G u (qr 1 y) :=
  refused_no_reduction ex_special_value 2 (.PVar 1) [0, 1] (by decide) compiler_runs.2.2.2.1 N
    hN G

end Blade.Reals.ReduceClassification
