module

public import Mathlib.Tactic.Ring
public import BladeProofs.Binomial
public import BladeProofs.Summary
public import BladeProofs.MomentClosure
public import BladeProofs.RankBound
public import BladeProofs.RankDomain
public import BladeProofs.Prouhet
public import BladeProofs.Newton

@[expose] public section

/-!
# BladeReduceCompiler.v: a compiler for exact recurrence reduction

The source fragment: one array of particles, every particle updated by `x' = sum_j a_j x^j`, with
`a_j` integer polynomial expressions in the moments `p_1 .. p_r` of the array and in parameters. The
zero test searches the integer grid; over a ring without zero divisors and of characteristic zero it
is sound and complete. `classify` strips the identically zero top coefficients and accepts what is
left when it is affine; `compile` generates the reduced program on `r` numbers, uniformly in the
extent. The generated program is a reduction certificate, so every prefix observation of every
finite execution agrees. `compile_checked` validates the source first, and its soundness has no
premise on the source.

Encoding.
- The abstract ring is `[CommRing K]`; `K_integral` is `[NoZeroDivisors K]` and `K_char0` is
  `[CharZero K]`, each only where the Rocq theorem uses it.
- `phi` (`gen_phiZ`) is the cast `ℤ → K`, the only ring map there is.
- `option` is `Option`, `find` is `List.find?`, `flat_map` is `List.flatMap`, `forallb` is
  `List.all`,
  `last l d` is `l.getLastD d`, `skipn` is `List.drop`, `unit` is `Unit`.
- `Forall P l` is `∀ e ∈ l, P e`.
-/

namespace Blade.ReduceCompiler

open Blade.Binomial Blade.Summary Blade.MomentClosure Blade.RankBound Blade.Prouhet

deriving instance DecidableEq for pexp

/-- Not in the Rocq file: an entry of a mapped `seq 0 n`. -/
theorem getD_map_range' {A : Type} (g : ℕ → A) (n i : ℕ) (d : A) (hi : i < n) :
    ((List.range' 0 n).map g).getD i d = g i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

/-! ## Part A. Integer syntax, read in any commutative ring -/

/-- BladeReduceCompiler.v `pdeg`. -/
def pdeg {T : Type} : pexp T → ℕ
  | .PVar _ => 1
  | .PConst _ => 0
  | .PAdd e1 e2 => max (pdeg e1) (pdeg e2)
  | .PMul e1 e2 => pdeg e1 + pdeg e2

/-- BladeReduceCompiler.v `pbelow`: every variable of `e` is below `n`. -/
def pbelow {T : Type} (n : ℕ) : pexp T → Bool
  | .PVar i => decide (i < n)
  | .PConst _ => true
  | .PAdd e1 e2 => pbelow n e1 && pbelow n e2
  | .PMul e1 e2 => pbelow n e1 && pbelow n e2

/-- BladeReduceCompiler.v `setv`. -/
def setv {T : Type} (rho : ℕ → T) (v : ℕ) (s : T) : ℕ → T := fun i => if i = v then s else rho i

/-- Not in the Rocq file: `setv` is Mathlib's `Function.update`. -/
theorem setv_eq_update {T : Type} (rho : ℕ → T) (v : ℕ) (s : T) :
    setv rho v s = Function.update rho v s := by
  funext i
  simp [setv, Function.update_apply]

section Reading

variable {K : Type} [CommRing K]

/-- BladeReduceCompiler.v `zmap`. -/
def zmap (K : Type) [CommRing K] : pexp ℤ → pexp K
  | .PVar i => .PVar i
  | .PConst c => .PConst (c : K)
  | .PAdd e1 e2 => .PAdd (zmap K e1) (zmap K e2)
  | .PMul e1 e2 => .PMul (zmap K e1) (zmap K e2)

/-- BladeReduceCompiler.v `zev`: an integer expression read in `K`. -/
def zev (e : pexp ℤ) (rho : ℕ → K) : K := pev (zmap K e) rho

/-- BladeReduceCompiler.v `zev_const`. -/
theorem zev_const (c : ℤ) (rho : ℕ → K) : zev (.PConst c) rho = (c : K) := rfl

/-- BladeReduceCompiler.v `zev_add`. -/
theorem zev_add (e1 e2 : pexp ℤ) (rho : ℕ → K) :
    zev (.PAdd e1 e2) rho = zev e1 rho + zev e2 rho := rfl

/-- BladeReduceCompiler.v `zev_mul`. -/
theorem zev_mul (e1 e2 : pexp ℤ) (rho : ℕ → K) :
    zev (.PMul e1 e2) rho = zev e1 rho * zev e2 rho := rfl

/-- BladeReduceCompiler.v `zev_phi`. -/
theorem zev_phi (e : pexp ℤ) (z : ℕ → ℤ) : zev e (fun i => (z i : K)) = ((pev e z : ℤ) : K) := by
  induction e with
  | PVar i => rfl
  | PConst c => rfl
  | PAdd e1 e2 ih1 ih2 => rw [zev_add, ih1, ih2, pev, Int.cast_add]
  | PMul e1 e2 ih1 ih2 => rw [zev_mul, ih1, ih2, pev, Int.cast_mul]

/-- BladeReduceCompiler.v `zmap_pdeg`. -/
theorem zmap_pdeg (e : pexp ℤ) : pdeg (zmap K e) = pdeg e := by
  induction e with
  | PVar i => rfl
  | PConst c => rfl
  | PAdd e1 e2 ih1 ih2 => rw [zmap, pdeg, pdeg, ih1, ih2]
  | PMul e1 e2 ih1 ih2 => rw [zmap, pdeg, pdeg, ih1, ih2]

/-- BladeReduceCompiler.v `zmap_pbelow`. -/
theorem zmap_pbelow (n : ℕ) (e : pexp ℤ) : pbelow n (zmap K e) = pbelow n e := by
  induction e with
  | PVar i => rfl
  | PConst c => rfl
  | PAdd e1 e2 ih1 ih2 => rw [zmap, pbelow, pbelow, ih1, ih2]
  | PMul e1 e2 ih1 ih2 => rw [zmap, pbelow, pbelow, ih1, ih2]

/-- BladeReduceCompiler.v `pev_below`. -/
theorem pev_below (n : ℕ) (e : pexp K) (rho rho' : ℕ → K) (hb : pbelow n e = true)
    (h : ∀ i, i < n → rho i = rho' i) : pev e rho = pev e rho' := by
  induction e with
  | PVar i => exact h i (of_decide_eq_true hb)
  | PConst c => rfl
  | PAdd e1 e2 ih1 ih2 =>
    rw [pbelow, Bool.and_eq_true] at hb
    rw [pev, pev, ih1 hb.1, ih2 hb.2]
  | PMul e1 e2 ih1 ih2 =>
    rw [pbelow, Bool.and_eq_true] at hb
    rw [pev, pev, ih1 hb.1, ih2 hb.2]

/-- BladeReduceCompiler.v `zev_below`. -/
theorem zev_below (n : ℕ) (e : pexp ℤ) (rho rho' : ℕ → K) (hb : pbelow n e = true)
    (h : ∀ i, i < n → rho i = rho' i) : zev e rho = zev e rho' :=
  pev_below n (zmap K e) rho rho' (by rw [zmap_pbelow]; exact hb) h

/-- BladeReduceCompiler.v `uni_rep`: in one variable at a time, a polynomial expression is a
coefficient list of length one more than its degree. -/
theorem uni_rep (e : pexp K) (v : ℕ) (rho : ℕ → K) :
    ∃ l : List K, l.length = pdeg e + 1 ∧ ∀ s, pev e (setv rho v s) = peval l s := by
  induction e with
  | PVar i =>
    by_cases h : i = v
    · exact ⟨[0, 1], rfl, fun s => by simp [pev, setv, h, peval]⟩
    · exact ⟨[rho i, 0], rfl, fun s => by simp [pev, setv, h, peval]⟩
  | PConst c => exact ⟨[c], rfl, fun s => by simp [pev, peval]⟩
  | PAdd e1 e2 ih1 ih2 =>
    obtain ⟨l1, L1, E1⟩ := ih1
    obtain ⟨l2, L2, E2⟩ := ih2
    refine ⟨padd l1 l2, ?_, fun s => by rw [pev, peval_padd, E1, E2]⟩
    rw [padd_length, L1, L2, pdeg, Nat.add_max_add_right]
  | PMul e1 e2 ih1 ih2 =>
    obtain ⟨l1, L1, E1⟩ := ih1
    obtain ⟨l2, L2, E2⟩ := ih2
    exact ⟨pmul l1 l2, pmul_length l1 l2 _ _ L1 L2, fun s => by rw [pev, peval_pmul, E1, E2]⟩

omit [CommRing K] in
/-- BladeReduceCompiler.v `setv_same`. -/
theorem setv_same (rho : ℕ → K) (v i : ℕ) : setv rho v (rho v) i = rho i := by
  unfold setv
  split
  · next h => rw [h]
  · rfl

/-! ## Part B. The zero test -/

/-- BladeReduceCompiler.v `gridK`. -/
def gridK (K : Type) [CommRing K] (D : ℕ) : List K :=
  (List.range' 0 (D + 1)).map fun n : ℕ => (n : K)

/-- BladeReduceCompiler.v `gridK_NoDup`. -/
theorem gridK_NoDup [CharZero K] (D : ℕ) : (gridK K D).Nodup :=
  List.Nodup.map Nat.cast_injective List.nodup_range'

/-- BladeReduceCompiler.v `gridK_length`. -/
theorem gridK_length (D : ℕ) : (gridK K D).length = D + 1 := by simp [gridK]

/-- BladeReduceCompiler.v `Forall_zero_peval`. -/
theorem Forall_zero_peval (l : List K) (s : K) (h : ∀ c ∈ l, c = 0) : peval l s = 0 := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [peval, h c List.mem_cons_self, ih fun d hd => h d (List.mem_cons_of_mem _ hd), mul_zero,
      add_zero]

/-- BladeReduceCompiler.v `grid_complete`: an expression that vanishes on the grid `{0..D}^n`, with
`D` its degree, vanishes everywhere. -/
theorem grid_complete [NoZeroDivisors K] [CharZero K] (e : pexp K) (n : ℕ)
    (h : ∀ rho : ℕ → K, (∀ i, i < n → rho i ∈ gridK K (pdeg e)) → pev e rho = 0) :
    ∀ rho : ℕ → K, pev e rho = 0 := by
  induction n with
  | zero => exact fun rho => h rho fun i hi => absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    refine ih fun rho hrho => ?_
    obtain ⟨l, Ll, El⟩ := uni_rep e n rho
    have hF : ∀ c ∈ l, c = 0 := by
      refine many_roots (gridK K (pdeg e)) (gridK_NoDup _) l (by rw [gridK_length, Ll])
        fun a ha => ?_
      rw [← El]
      refine h _ fun i hi => ?_
      unfold setv
      split
      · exact ha
      · exact hrho i (by omega)
    rw [← pev_ext e _ _ (setv_same rho n), El]
    exact Forall_zero_peval l _ hF

end Reading

/-- BladeReduceCompiler.v `tuples`: the integer grid `{0..D}^n`. -/
def tuples : ℕ → ℕ → List (List ℤ)
  | 0, _ => [[]]
  | n' + 1, D =>
    (tuples n' D).flatMap fun t => (List.range' 0 (D + 1)).map fun c : ℕ => (c : ℤ) :: t

/-- BladeReduceCompiler.v `zenv`. -/
def zenv (z : List ℤ) : ℕ → ℤ := fun i => z.getD i 0

/-- BladeReduceCompiler.v `nonroot`: a grid point where the expression is not zero. -/
def nonroot (e : pexp ℤ) (n : ℕ) : Option (List ℤ) :=
  (tuples n (pdeg e)).find? fun z => !(pev e (zenv z) == 0)

/-- BladeReduceCompiler.v `tuples_length`. -/
theorem tuples_length (n : ℕ) : ∀ (D : ℕ) (z : List ℤ), z ∈ tuples n D → z.length = n := by
  induction n with
  | zero => intro D z h; rw [List.mem_singleton.mp h]; rfl
  | succ n ih =>
    intro D z h
    obtain ⟨t, ht, hz⟩ := List.mem_flatMap.mp h
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hz
    rw [List.length_cons, ih D t ht]

/-- BladeReduceCompiler.v `tuples_complete`. -/
theorem tuples_complete (n : ℕ) : ∀ (D : ℕ) (f : ℕ → ℕ), (∀ i, i < n → f i ≤ D) →
    ((List.range' 0 n).map fun i => (f i : ℤ)) ∈ tuples n D := by
  induction n with
  | zero => intro D f _; exact List.mem_singleton.mpr rfl
  | succ n ih =>
    intro D f hf
    have e : ((List.range' 0 (n + 1)).map fun i => (f i : ℤ)) =
        (f 0 : ℤ) :: (List.range' 0 n).map fun i => (f (i + 1) : ℤ) := by
      rw [List.range'_succ, List.map_cons, Nat.zero_add,
        show List.range' 1 n = (List.range' 0 n).map (1 + ·) by simp [List.map_add_range'],
        List.map_map]
      congr 1
      exact List.map_congr_left fun i _ => by rw [Function.comp_apply, Nat.add_comm]
    rw [e]
    refine List.mem_flatMap.mpr ⟨_, ih D (fun i => f (i + 1)) fun i hi => hf _ (by omega), ?_⟩
    refine List.mem_map.mpr ⟨f 0, List.mem_range'_1.mpr ⟨Nat.zero_le _, ?_⟩, rfl⟩
    have := hf 0 (by omega)
    omega

/-- BladeReduceCompiler.v `nonroot_some`. -/
theorem nonroot_some (e : pexp ℤ) (n : ℕ) (z : List ℤ) (h : nonroot e n = some z) :
    z.length = n ∧ pev e (zenv z) ≠ 0 :=
  ⟨tuples_length n _ z (List.mem_of_find?_eq_some h), by simpa using List.find?_some h⟩

section ZeroTest

variable {K : Type} [CommRing K]

/-- BladeReduceCompiler.v `nonroot_none`: the search is complete. No nonroot on the grid means that
the expression is zero as a function on `K`. -/
theorem nonroot_none [NoZeroDivisors K] [CharZero K] (e : pexp ℤ) (n : ℕ)
    (hb : pbelow n e = true) (hnone : nonroot e n = none) (rho : ℕ → K) : zev e rho = 0 := by
  refine grid_complete (zmap K e) n (fun rho hrho => ?_) rho
  rw [zmap_pdeg] at hrho
  have hf : ∀ i, ∃ c : ℕ, i < n → c ≤ pdeg e ∧ rho i = (c : K) := by
    intro i
    by_cases hi : i < n
    · obtain ⟨c, hc, hc'⟩ := List.mem_map.mp (hrho i hi)
      rw [List.mem_range'_1] at hc
      exact ⟨c, fun _ => ⟨by omega, hc'.symm⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose f hf using hf
  have hz := tuples_complete n (pdeg e) f fun i hi => (hf i hi).1
  have h0 := List.find?_eq_none.mp hnone _ hz
  rw [Bool.not_eq_true, Bool.not_eq_false', beq_iff_eq] at h0
  change zev e rho = 0
  rw [zev_below n e rho (fun i => ((zenv ((List.range' 0 n).map fun i => (f i : ℤ)) i : ℤ) : K)) hb
    fun i hi => by rw [(hf i hi).2, zenv, getD_map_range' _ n i 0 hi, Int.cast_natCast],
    zev_phi, h0, Int.cast_zero]

/-- BladeReduceCompiler.v `nonroot_some_K`: a nonroot found on the grid is one in `K`. -/
theorem nonroot_some_K [CharZero K] (e : pexp ℤ) (n : ℕ) (z : List ℤ)
    (h : nonroot e n = some z) : zev e (fun i => (zenv z i : K)) ≠ 0 := by
  rw [zev_phi, Int.cast_ne_zero]
  exact (nonroot_some e n z h).2

end ZeroTest

/-! ## Part C. The source fragment -/

/-- BladeReduceCompiler.v `prog`: a source program. Variable `i < r` is `p_(i+1)`, and
`r ≤ i < r + m` is the parameter `theta_(i-r)`. -/
structure prog : Type where
  p_r : ℕ
  p_m : ℕ
  p_co : List (pexp ℤ)
  p_ob : pexp ℤ

/-- BladeReduceCompiler.v `p_n`. -/
def p_n (P : prog) : ℕ := P.p_r + P.p_m

/-- BladeReduceCompiler.v `wf`. -/
def wf (P : prog) : Bool :=
  decide (1 ≤ P.p_r) && P.p_co.all (pbelow (p_n P)) && pbelow (p_n P) P.p_ob

/-- Not in the Rocq file: `wf` as a proposition. -/
theorem wf_iff (P : prog) : wf P = true ↔
    (1 ≤ P.p_r ∧ ∀ e ∈ P.p_co, pbelow (p_n P) e = true) ∧ pbelow (p_n P) P.p_ob = true := by
  simp [wf]

/-- BladeReduceCompiler.v `iszero`: the zero test. -/
def iszero (n : ℕ) (e : pexp ℤ) : Bool :=
  match nonroot e n with
  | none => true
  | some _ => false

/-- BladeReduceCompiler.v `strip`: the coefficient list without its identically zero top. -/
def strip (n : ℕ) : List (pexp ℤ) → List (pexp ℤ)
  | [] => []
  | a :: l' => match strip n l' with
    | [] => if iszero n a then [] else [a]
    | b :: s => a :: b :: s

/-- BladeReduceCompiler.v `stail`. -/
def stail (n : ℕ) (l : List (pexp ℤ)) : List (pexp ℤ) := l.drop (strip n l).length

/-- BladeReduceCompiler.v `strip_split`. -/
theorem strip_split (n : ℕ) (l : List (pexp ℤ)) :
    l = strip n l ++ stail n l ∧ ∀ e ∈ stail n l, iszero n e = true := by
  induction l with
  | nil => simp [strip, stail]
  | cons a l ih =>
    obtain ⟨E, Ht⟩ := ih
    simp only [stail, strip] at E Ht ⊢
    cases hs : strip n l with
    | nil =>
      rw [hs] at Ht
      cases hz : iszero n a with
      | true => simpa [hz] using Ht
      | false => simpa using Ht
    | cons b s =>
      rw [hs] at E Ht
      refine ⟨?_, by simpa using Ht⟩
      simpa using E

/-- BladeReduceCompiler.v `strip_last`. -/
theorem strip_last (n : ℕ) (l : List (pexp ℤ)) (h : strip n l ≠ []) :
    iszero n ((strip n l).getLastD (.PConst 0)) = false := by
  induction l with
  | nil => exact absurd rfl h
  | cons a l ih =>
    rw [strip] at h ⊢
    cases hs : strip n l with
    | nil =>
      rw [hs] at h
      cases hz : iszero n a with
      | true => simp [hz] at h
      | false => simpa using hz
    | cons b s =>
      rw [hs] at ih
      simpa using ih (by simp)

/-- BladeReduceCompiler.v `iszero_const0`. -/
theorem iszero_const0 (n : ℕ) : iszero n (.PConst 0) = true := by
  unfold iszero
  cases h : nonroot (.PConst 0) n with
  | none => rfl
  | some z => exact absurd rfl (nonroot_some _ n z h).2

/-- BladeReduceCompiler.v `last_as_nth`. -/
theorem last_as_nth {A : Type} (l : List A) (d : A) :
    l.getLastD d = l.getD (l.length - 1) d := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]

/-- BladeReduceCompiler.v `verdict`. -/
inductive verdict : Type
  | Reduced (a1 a0 : pexp ℤ)
  | Refused (d : ℕ) (A : pexp ℤ) (z : List ℤ)
  | Unknown
  deriving DecidableEq

open verdict

/-- BladeReduceCompiler.v `classify`. -/
def classify (P : prog) : verdict :=
  match strip (p_n P) P.p_co with
  | [] => Reduced (.PConst 0) (.PConst 0)
  | [a0] => Reduced (.PConst 0) a0
  | [a0, a1] => Reduced a1 a0
  | _ :: _ :: a2 :: s =>
    match nonroot ((a2 :: s).getLastD (.PConst 0)) (p_n P) with
    | some z => Refused (s.length + 2) ((a2 :: s).getLastD (.PConst 0)) z
    | none => Unknown

/-- Not in the Rocq file: the last case of `classify`. The zero test cannot fail there. -/
theorem classify_long (P : prog) (a0 a1 a2 : pexp ℤ) (s : List (pexp ℤ))
    (hs : strip (p_n P) P.p_co = a0 :: a1 :: a2 :: s) :
    ∃ z, nonroot ((a2 :: s).getLastD (.PConst 0)) (p_n P) = some z ∧
      classify P = Refused (s.length + 2) ((a2 :: s).getLastD (.PConst 0)) z := by
  have hL := strip_last (p_n P) P.p_co (by simp [hs])
  rw [hs, show (a0 :: a1 :: a2 :: s).getLastD (.PConst 0) = (a2 :: s).getLastD (.PConst 0) from rfl,
    iszero] at hL
  cases hz : nonroot ((a2 :: s).getLastD (.PConst 0)) (p_n P) with
  | none => rw [hz] at hL; cases hL
  | some z => exact ⟨z, rfl, by simp only [classify, hs, hz]⟩

/-- BladeReduceCompiler.v `classify_total`: on this fragment the third outcome never occurs. -/
theorem classify_total (P : prog) : classify P ≠ Unknown := by
  rcases hs : strip (p_n P) P.p_co with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, s⟩⟩⟩
  · simp [classify, hs]
  · simp [classify, hs]
  · simp [classify, hs]
  · obtain ⟨z, _, h⟩ := classify_long P a0 a1 a2 s hs
    rw [h]
    simp

/-- BladeReduceCompiler.v `classify_refused`: what a refusal certifies. The effective degree is at
least 2, and the leading coefficient comes with an integer point where it is not zero. -/
theorem classify_refused (P : prog) (d : ℕ) (A : pexp ℤ) (z : List ℤ)
    (h : classify P = Refused d A z) :
    2 ≤ d ∧ d + 1 = (strip (p_n P) P.p_co).length ∧ A = P.p_co.getD d (.PConst 0) ∧
      nonroot A (p_n P) = some z := by
  have E := (strip_split (p_n P) P.p_co).1
  rcases hs : strip (p_n P) P.p_co with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, s⟩⟩⟩
  · simp [classify, hs] at h
  · simp [classify, hs] at h
  · simp [classify, hs] at h
  · obtain ⟨z', hz, h'⟩ := classify_long P a0 a1 a2 s hs
    rw [h'] at h
    injection h with hd hA hz'
    subst hd hA hz'
    refine ⟨by omega, by simp, ?_, hz⟩
    rw [hs] at E
    rw [E, List.getD_append _ _ _ _ (by simp), List.getD_cons_succ, List.getD_cons_succ,
      last_as_nth]
    simp

/-- BladeReduceCompiler.v `psumE`. -/
def psumE : List (pexp ℤ) → pexp ℤ
  | [] => .PConst 0
  | e :: l' => .PAdd e (psumE l')

/-- BladeReduceCompiler.v `Mv`: the variable of the `j`-th moment; the extent is variable `r + m`.
-/
def Mv (r m : ℕ) : ℕ → pexp ℤ
  | 0 => .PVar (r + m)
  | j' + 1 => .PVar j'

/-- BladeReduceCompiler.v `Gk`: the generated expression for the next `p_k`. -/
def Gk (r m : ℕ) (a1 a0 : pexp ℤ) (k : ℕ) : pexp ℤ :=
  psumE ((List.range' 0 (k + 1)).map fun j =>
    .PMul (.PMul (.PMul (.PConst ((C k j : ℕ) : ℤ)) (ppow a1 j)) (ppow a0 (k - j))) (Mv r m j))

/-- BladeReduceCompiler.v `rprog_of`. -/
def rprog_of (r m : ℕ) (a1 a0 : pexp ℤ) : List (pexp ℤ) := (List.range' 1 r).map (Gk r m a1 a0)

/-- BladeReduceCompiler.v `compile`. -/
def compile (P : prog) : Option (List (pexp ℤ)) :=
  match classify P with
  | Reduced a1 a0 => some (rprog_of P.p_r P.p_m a1 a0)
  | _ => none

section Semantics

variable {K : Type} [CommRing K]

/-- BladeReduceCompiler.v `cenv`: summary first, then the parameters. -/
def cenv (r : ℕ) (z : List K) (th : ℕ → K) : ℕ → K :=
  fun i => if i < r then z.getD i 0 else th (i - r)

/-- BladeReduceCompiler.v `renv`: summary, parameters, and the extent. -/
def renv (r m N : ℕ) (z : List K) (th : ℕ → K) : ℕ → K :=
  fun i => if i < r then z.getD i 0 else if i < r + m then th (i - r) else (N : K)

/-- BladeReduceCompiler.v `coefK`. -/
def coefK (P : prog) (th : ℕ → K) (j : ℕ) (z : List K) : K :=
  zev (P.p_co.getD j (.PConst 0)) (cenv P.p_r z th)

/-- BladeReduceCompiler.v `sstep`: the original execution, on all particles. -/
def sstep (P : prog) (th : ℕ → K) (_ : Unit) (xs : List K) : List K :=
  Fgen (P.p_co.length - 1) P.p_r (coefK P th) xs

/-- BladeReduceCompiler.v `sobs`. -/
def sobs (P : prog) (th : ℕ → K) (xs : List K) : K := zev P.p_ob (cenv P.p_r (qr P.p_r xs) th)

/-- BladeReduceCompiler.v `rstep`: the reduced execution, on `r` numbers whatever the extent is. -/
def rstep (gs : List (pexp ℤ)) (r m N : ℕ) (th : ℕ → K) (_ : Unit) (z : List K) : List K :=
  gs.map fun g => zev g (renv r m N z th)

/-- BladeReduceCompiler.v `robs`. -/
def robs (P : prog) (N : ℕ) (th : ℕ → K) (z : List K) : K :=
  zev P.p_ob (renv P.p_r P.p_m N z th)

/-- BladeReduceCompiler.v `zev_psumE`. -/
theorem zev_psumE (l : List (pexp ℤ)) (rho : ℕ → K) :
    zev (psumE l) rho = (l.map fun e => zev e rho).sum := by
  induction l with
  | nil => rw [psumE, zev_const, Int.cast_zero]; rfl
  | cons e l ih => rw [psumE, zev_add, ih, List.map_cons, List.sum_cons]

/-- BladeReduceCompiler.v `zev_ppow`. -/
theorem zev_ppow (e : pexp ℤ) (k : ℕ) (rho : ℕ → K) : zev (ppow e k) rho = zev e rho ^ k := by
  induction k with
  | zero => rw [ppow, zev_const, Int.cast_one, pow_zero]
  | succ k ih => rw [ppow, zev_mul, ih, pow_succ']

/-- BladeReduceCompiler.v `env_agree`. -/
theorem env_agree (r m N : ℕ) (z : List K) (th : ℕ → K) (i : ℕ) (hi : i < r + m) :
    renv r m N z th i = cenv r z th i := by
  simp only [renv, cenv, hi, ite_true]

/-- BladeReduceCompiler.v `zev_Gk`. -/
theorem zev_Gk (r m N : ℕ) (a1 a0 : pexp ℤ) (k : ℕ) (z : List K) (th : ℕ → K) (hk : k ≤ r)
    (h1 : pbelow (r + m) a1 = true) (h0 : pbelow (r + m) a0 = true) :
    zev (Gk r m a1 a0 k) (renv r m N z th) =
      ((List.range' 0 (k + 1)).map fun j =>
        (C k j : K) * zev a1 (cenv r z th) ^ j * zev a0 (cenv r z th) ^ (k - j) *
          mom N z j).sum := by
  rw [Gk, zev_psumE, List.map_map]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range'_1] at hj
  rw [Function.comp_apply, zev_mul, zev_mul, zev_mul, zev_ppow, zev_ppow, zev_const,
    Int.cast_natCast, zev_below (r + m) a1 _ (cenv r z th) h1 (env_agree r m N z th),
    zev_below (r + m) a0 _ (cenv r z th) h0 (env_agree r m N z th)]
  congr 1
  cases j with
  | zero =>
    change renv r m N z th (r + m) = (N : K)
    rw [renv, ite_eq_right (by omega), ite_eq_right (by omega)]
  | succ j =>
    change renv r m N z th j = z.getD j 0
    rw [renv, ite_eq_left (by omega)]

/-- BladeReduceCompiler.v `rstep_Gm`. -/
theorem rstep_Gm (r m N : ℕ) (a1 a0 : pexp ℤ) (th : ℕ → K) (z : List K)
    (h1 : pbelow (r + m) a1 = true) (h0 : pbelow (r + m) a0 = true) :
    rstep (rprog_of r m a1 a0) r m N th () z =
      Gm r N (fun (_ : Unit) z => zev a1 (cenv r z th)) (fun _ z => zev a0 (cenv r z th)) () z := by
  rw [rstep, rprog_of, Gm, List.map_map]
  refine List.map_congr_left fun k hk => ?_
  rw [List.mem_range'_1] at hk
  exact zev_Gk r m N a1 a0 k z th (by omega) h1 h0

/-- BladeReduceCompiler.v `peval_app_zero`. -/
theorem peval_app_zero (l t : List K) (x : K) (ht : ∀ c ∈ t, c = 0) :
    peval (l ++ t) x = peval l x := by
  induction l with
  | nil => exact Forall_zero_peval t x ht
  | cons c l ih => rw [List.cons_append, peval, peval, ih]

/-- BladeReduceCompiler.v `map_nth_seq`. -/
theorem map_nth_seq {A B : Type} (f : A → B) (l : List A) (d : A) :
    ((List.range' 0 l.length).map fun j => f (l.getD j d)) = l.map f := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.length_map] at h2
  simp [h2]

/-- BladeReduceCompiler.v `tailzero`: the tail that the zero test stripped is zero on `K`. -/
def tailzero (K : Type) [CommRing K] (P : prog) : Prop :=
  ∀ e ∈ stail (p_n P) P.p_co, ∀ rho : ℕ → K, zev e rho = 0

/-- BladeReduceCompiler.v `sstep_stripped`. -/
theorem sstep_stripped (P : prog) (th : ℕ → K) (xs : List K) (t : K) (hz : tailzero K P) :
    peval (coefs (P.p_co.length - 1) P.p_r (coefK P th) xs) t =
      peval ((strip (p_n P) P.p_co).map fun e => zev e (cenv P.p_r (qr P.p_r xs) th)) t := by
  have hfull : peval (coefs (P.p_co.length - 1) P.p_r (coefK P th) xs) t =
      peval (P.p_co.map fun e => zev e (cenv P.p_r (qr P.p_r xs) th)) t := by
    unfold coefs coefK
    cases hc : P.p_co with
    | nil => simp [peval, zev_const]
    | cons c l =>
      rw [show (c :: l).length - 1 + 1 = (c :: l).length by simp,
        map_nth_seq (fun e => zev e (cenv P.p_r (qr P.p_r xs) th)) (c :: l) (.PConst 0)]
  rw [hfull]
  conv_lhs => rw [(strip_split (p_n P) P.p_co).1, List.map_append]
  refine peval_app_zero _ _ t fun c hc => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  exact hz e he _

/-- BladeReduceCompiler.v `reduced_below`. -/
theorem reduced_below (P : prog) (a1 a0 : pexp ℤ) (hwf : wf P = true)
    (h : classify P = Reduced a1 a0) :
    pbelow (p_n P) a1 = true ∧ pbelow (p_n P) a0 = true := by
  have hin : ∀ e ∈ strip (p_n P) P.p_co, pbelow (p_n P) e = true := fun e he => by
    refine ((wf_iff P).mp hwf).1.2 e ?_
    rw [(strip_split (p_n P) P.p_co).1]
    exact List.mem_append_left _ he
  rcases hs : strip (p_n P) P.p_co with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, s⟩⟩⟩
  · simp only [classify, hs, Reduced.injEq] at h
    rw [← h.1, ← h.2]
    exact ⟨rfl, rfl⟩
  · simp only [classify, hs, Reduced.injEq] at h
    rw [← h.1, ← h.2]
    exact ⟨rfl, hin b0 (by simp [hs])⟩
  · simp only [classify, hs, Reduced.injEq] at h
    rw [← h.1, ← h.2]
    exact ⟨hin b1 (by simp [hs]), hin b0 (by simp [hs])⟩
  · obtain ⟨z, _, h'⟩ := classify_long P b0 b1 b2 s hs
    rw [h'] at h
    cases h

/-- BladeReduceCompiler.v `sstep_affine`. -/
theorem sstep_affine (P : prog) (a1 a0 : pexp ℤ) (th : ℕ → K) (xs : List K) (hz : tailzero K P)
    (h : classify P = Reduced a1 a0) :
    sstep P th () xs =
      Fm P.p_r (fun (_ : Unit) z => zev a1 (cenv P.p_r z th))
        (fun _ z => zev a0 (cenv P.p_r z th)) () xs := by
  rw [sstep, Fgen, Fm]
  refine List.map_congr_left fun t _ => ?_
  rw [sstep_stripped P th xs t hz, aff]
  rcases hs : strip (p_n P) P.p_co with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, s⟩⟩⟩
  · simp only [classify, hs, Reduced.injEq] at h
    simp [← h.1, ← h.2, peval, zev_const]
  · simp only [classify, hs, Reduced.injEq] at h
    simp [← h.1, ← h.2, peval, zev_const]
  · simp only [classify, hs, Reduced.injEq] at h
    simp only [← h.1, ← h.2, peval, List.map_cons, List.map_nil]
    ring
  · obtain ⟨z, _, h'⟩ := classify_long P b0 b1 b2 s hs
    rw [h'] at h
    cases h

/-- BladeReduceCompiler.v `compile_certificate`: for every extent and every parameter vector, the
generated program is a reduction certificate for the source program. -/
theorem compile_certificate (P : prog) (gs : List (pexp ℤ)) (hwf : wf P = true)
    (hc : compile P = some gs) (hz : tailzero K P) (N : ℕ) (th : ℕ → K) :
    certificate (sstep P th) (qr P.p_r) (sobs P th) (fun xs => xs.length = N)
      (rstep gs P.p_r P.p_m N th) (robs P N th) := by
  unfold compile at hc
  cases hcl : classify P with
  | Refused d A z => simp [hcl] at hc
  | Unknown => simp [hcl] at hc
  | Reduced a1 a0 =>
    simp only [hcl, Option.some.injEq] at hc
    subst hc
    obtain ⟨h1, h0⟩ := reduced_below P a1 a0 hwf hcl
    refine ⟨fun u xs hN => ?_, fun u xs hN => ?_, fun xs _ => ?_⟩
    · rw [sstep, Fgen_length]
      exact hN
    · rw [sstep_affine P a1 a0 th xs hz hcl, rstep_Gm P.p_r P.p_m N a1 a0 th _ h1 h0]
      exact moment_step_closed P.p_r N _ _ () xs hN
    · exact (zev_below (p_n P) _ _ _ ((wf_iff P).mp hwf).2 (env_agree _ _ N _ th)).symm

/-- BladeReduceCompiler.v `compile_sound_gen`: every prefix observation of every finite execution
agrees. -/
theorem compile_sound_gen (P : prog) (gs : List (pexp ℤ)) (hwf : wf P = true)
    (hc : compile P = some gs) (hz : tailzero K P) (N : ℕ) (th : ℕ → K) (w : List Unit)
    (xs : List K) (hN : xs.length = N) :
    trace (sstep P th) (sobs P th) w xs =
      trace (rstep gs P.p_r P.p_m N th) (robs P N th) w (qr P.p_r xs) :=
  summary_trace_sound (compile_certificate P gs hwf hc hz N th) w xs hN

/-- BladeReduceCompiler.v `compile_sound_unstripped`: over any commutative ring, when the zero test
had nothing to strip. -/
theorem compile_sound_unstripped (P : prog) (gs : List (pexp ℤ)) (hwf : wf P = true)
    (hc : compile P = some gs) (hs : strip (p_n P) P.p_co = P.p_co) (N : ℕ) (th : ℕ → K)
    (w : List Unit) (xs : List K) (hN : xs.length = N) :
    trace (sstep P th) (sobs P th) w xs =
      trace (rstep gs P.p_r P.p_m N th) (robs P N th) w (qr P.p_r xs) :=
  compile_sound_gen P gs hwf hc (fun e he => by simp [stail, hs] at he) N th w xs hN

end Semantics

section DomainSemantics

variable {K : Type} [CommRing K] [NoZeroDivisors K] [CharZero K]

/-- BladeReduceCompiler.v `tailzero_domain`. -/
theorem tailzero_domain (P : prog) (hwf : wf P = true) : tailzero K P := by
  intro e he rho
  have h := (strip_split (p_n P) P.p_co).2 e he
  rw [iszero] at h
  cases hn : nonroot e (p_n P) with
  | some z => simp [hn] at h
  | none =>
    refine nonroot_none e (p_n P) (((wf_iff P).mp hwf).1.2 e ?_) hn rho
    exact List.mem_of_mem_drop he

/-- BladeReduceCompiler.v `compile_sound`: over a ring without zero divisors and of characteristic
zero the zero test is exact, so nothing is assumed about the stripped tail. -/
theorem compile_sound (P : prog) (gs : List (pexp ℤ)) (hwf : wf P = true)
    (hc : compile P = some gs) (N : ℕ) (th : ℕ → K) (w : List Unit) (xs : List K)
    (hN : xs.length = N) :
    trace (sstep P th) (sobs P th) w xs =
      trace (rstep gs P.p_r P.p_m N th) (robs P N th) w (qr P.p_r xs) :=
  compile_sound_gen P gs hwf hc (tailzero_domain P hwf) N th w xs hN

end DomainSemantics

/-! ### The checked entry point -/

/-- BladeReduceCompiler.v `compile_checked`. -/
def compile_checked (P : prog) : Option (List (pexp ℤ)) := if wf P then compile P else none

/-- BladeReduceCompiler.v `compile_checked_some`. -/
theorem compile_checked_some (P : prog) (gs : List (pexp ℤ)) (h : compile_checked P = some gs) :
    wf P = true ∧ compile P = some gs := by
  unfold compile_checked at h
  split at h
  · next hwf => exact ⟨hwf, h⟩
  · cases h

/-- BladeReduceCompiler.v `compile_checked_wf`. -/
theorem compile_checked_wf (P : prog) (h : wf P = true) : compile_checked P = compile P := by
  simp [compile_checked, h]

/-- BladeReduceCompiler.v `compile_checked_malformed`. -/
theorem compile_checked_malformed (P : prog) (h : wf P = false) : compile_checked P = none := by
  simp [compile_checked, h]

/-- BladeReduceCompiler.v `compile_checked_certificate`. -/
theorem compile_checked_certificate {K : Type} [CommRing K] (P : prog) (gs : List (pexp ℤ))
    (hc : compile_checked P = some gs) (hz : tailzero K P) (N : ℕ) (th : ℕ → K) :
    certificate (sstep P th) (qr P.p_r) (sobs P th) (fun xs => xs.length = N)
      (rstep gs P.p_r P.p_m N th) (robs P N th) :=
  compile_certificate P gs (compile_checked_some P gs hc).1 (compile_checked_some P gs hc).2 hz N th

/-- BladeReduceCompiler.v `compile_checked_sound`: every program that the checked entry accepts is
reduced soundly, with no further premise. -/
theorem compile_checked_sound {K : Type} [CommRing K] [NoZeroDivisors K] [CharZero K] (P : prog)
    (gs : List (pexp ℤ)) (hc : compile_checked P = some gs) (N : ℕ) (th : ℕ → K) (w : List Unit)
    (xs : List K) (hN : xs.length = N) :
    trace (sstep P th) (sobs P th) w xs =
      trace (rstep gs P.p_r P.p_m N th) (robs P N th) w (qr P.p_r xs) :=
  compile_sound P gs (compile_checked_some P gs hc).1 (compile_checked_some P gs hc).2 N th w xs hN

/-! ## Part D. What a refusal says about the source program -/

section Refusal

variable {K : Type} [CommRing K]

/-- BladeReduceCompiler.v `wtheta`: the parameter vector read off a witness point. -/
def wtheta (K : Type) [CommRing K] (r : ℕ) (z : List ℤ) : ℕ → K := fun i => (zenv z (r + i) : K)

/-- BladeReduceCompiler.v `wsummary`. -/
def wsummary (K : Type) [CommRing K] (r : ℕ) (z : List ℤ) : List K :=
  (z.take r).map fun c : ℤ => (c : K)

/-- BladeReduceCompiler.v `nth_firstn_lt`. -/
theorem nth_firstn_lt {A : Type} (l : List A) (r i : ℕ) (d : A) (hi : i < r) :
    (l.take r).getD i d = l.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]

/-- BladeReduceCompiler.v `cenv_witness`. -/
theorem cenv_witness (r m : ℕ) (z : List ℤ) (i : ℕ) (_hi : i < r + m) :
    cenv r (wsummary K r z) (wtheta K r z) i = (zenv z i : K) := by
  unfold cenv
  split
  · next h =>
    have e := List.getD_map (n := i) (z.take r) (0 : ℤ) (fun c : ℤ => (c : K))
    rw [Int.cast_zero, nth_firstn_lt z r i 0 h] at e
    exact e
  · next h => rw [wtheta, show r + (i - r) = i by omega]

/-- BladeReduceCompiler.v `sstep_truncated`: a refused program is the degree-`d` update that the
negative theorems speak about. -/
theorem sstep_truncated (P : prog) (th : ℕ → K) (d : ℕ) (xs : List K) (hz : tailzero K P)
    (hd : d + 1 = (strip (p_n P) P.p_co).length) :
    sstep P th () xs = Fgen d P.p_r (coefK P th) xs := by
  rw [sstep, Fgen, Fgen]
  refine List.map_congr_left fun t _ => ?_
  rw [sstep_stripped P th xs t hz]
  congr 1
  rw [coefs, hd, ← map_nth_seq _ (strip (p_n P) P.p_co) (.PConst 0)]
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range'_1] at hj
  rw [coefK]
  conv_rhs => rw [(strip_split (p_n P) P.p_co).1, List.getD_append _ _ _ _ (by omega)]

end Refusal

/-! ## Part E. The compiler, run -/

/-- BladeReduceCompiler.v `ex_affine`: `x' = (1 + p_1) x + theta_0`, observing `p_2`. -/
def ex_affine : prog := ⟨2, 1, [.PVar 2, .PAdd (.PConst 1) (.PVar 0)], .PVar 1⟩

/-- BladeReduceCompiler.v `ex_square`: `x' = x^2`, observing `p_2`. -/
def ex_square : prog := ⟨2, 0, [.PConst 0, .PConst 0, .PConst 1], .PVar 1⟩

/-- BladeReduceCompiler.v `ex_fake_square`: `x' = x + (p_1 - p_1) x^2`. -/
def ex_fake_square : prog :=
  ⟨2, 0, [.PConst 0, .PConst 1, .PAdd (.PVar 0) (.PMul (.PConst (-1)) (.PVar 0))], .PVar 1⟩

/-- BladeReduceCompiler.v `ex_special_value`: `x' = x + theta_0 x^2`, affine at `theta_0 = 0`
only. -/
def ex_special_value : prog := ⟨1, 1, [.PConst 0, .PConst 1, .PVar 1], .PVar 0⟩

/-- BladeReduceCompiler.v `compiler_runs`. -/
theorem compiler_runs :
    classify ex_affine = Reduced (.PAdd (.PConst 1) (.PVar 0)) (.PVar 2) ∧
      classify ex_square = Refused 2 (.PConst 1) [0, 0] ∧
      classify ex_fake_square = Reduced (.PConst 1) (.PConst 0) ∧
      classify ex_special_value = Refused 2 (.PVar 1) [0, 1] ∧
      wf ex_affine = true ∧ wf ex_square = true ∧
      wf ex_fake_square = true ∧ wf ex_special_value = true := by
  decide +kernel

/-- BladeReduceCompiler.v `compiled_affine_runs`: the generated program for `ex_affine`, at three
particles `[1, 2, 3]` and `theta_0 = 5`, returns the moments of `[12, 19, 26]`. -/
theorem compiled_affine_runs :
    (compile ex_affine).map (fun gs => rstep gs 2 1 3 (fun _ => (5 : ℤ)) () [6, 14]) =
      some [57, 1181] := by
  decide +kernel

/-- BladeReduceCompiler.v `escaped_variable`: `x' = p_2` with `r = 1`, so variable 1 is out of
scope. -/
def escaped_variable : prog := ⟨1, 0, [.PVar 1], .PVar 0⟩

/-- BladeReduceCompiler.v `compile_does_not_validate_wf`: the unchecked `compile` accepts a
malformed
program, and its reduced run disagrees with the source. -/
theorem compile_does_not_validate_wf :
    wf escaped_variable = false ∧
      sstep escaped_variable (fun _ => (7 : ℤ)) () [2] = [7] ∧
      (compile escaped_variable).map (fun gs => rstep gs 1 0 1 (fun _ => (7 : ℤ)) () [2]) =
        some [0] := by
  decide +kernel

/-- BladeReduceCompiler.v `compile_checked_refuses_escaped`. -/
theorem compile_checked_refuses_escaped : compile_checked escaped_variable = none := by
  decide +kernel

/-- BladeReduceCompiler.v `rank_zero_prog`. -/
def rank_zero_prog : prog := ⟨0, 0, [], .PConst 0⟩

/-- BladeReduceCompiler.v `compile_checked_refuses_rank_zero`. -/
theorem compile_checked_refuses_rank_zero :
    wf rank_zero_prog = false ∧ compile_checked rank_zero_prog = none := by
  decide +kernel

/-- BladeReduceCompiler.v `compile_checked_runs`. -/
theorem compile_checked_runs :
    compile_checked ex_affine = compile ex_affine ∧
      compile_checked ex_square = none ∧
      compile_checked ex_fake_square = compile ex_fake_square ∧
      compile_checked ex_special_value = none := by
  decide +kernel

end Blade.ReduceCompiler
