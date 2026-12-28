module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import BladeProofs.Binomial
public import BladeProofs.Summary
public import BladeProofs.MomentClosure
public import BladeProofs.Prouhet
public import BladeProofs.RankBound

@[expose] public section

/-!
# BladeProuhetShift.v: P8's refusal at a smaller extent, and for a polynomial leading coefficient

* Part A, translation. For `x ↦ x^d` a pair that agrees only on `p_0 .. p_r` and disagrees at some
  `p_m`, `r < m ≤ d r`, already refutes closure (`power_refused_translated`): moved by
  `y ↦ t y + 1`, the difference of the `(dr)`-th power sums is a nonzero polynomial in `t`, which a
  closing `G` would force to vanish at `t = 0 .. dr`. With Prouhet's stage `r + 1` every extent
  `N ≥ 2^r` is refused (`power_never_closes_2r`).
* Part B, free entries. `closure_refused_polynomial`: the refusal for every update whose leading
  coefficient is a polynomial in the summary, nonzero at some `r`-vector, at every extent
  `N ≥ 2^(dr-1) + deg(a_d) (2^r - 1)`. Common blocks appended to a collision pair move the summary
  in triangular directions, so a polynomial that vanishes at every grid choice vanishes everywhere
  (`blocks_vanishing_is_identical`).
* Part C, a smaller seed. From `(0,3,3) / (1,1,4)` every extent `N ≥ 3 2^(r-2)`, `r ≥ 2`, is
  refused for `x ↦ x^d` (`power_never_closes_seeded`).

Encoding: as in `Prouhet`. The integral domain of characteristic 0 is a `CommRing R` with
`NoZeroDivisors R`, `Nontrivial R` and `CharZero R`; `Forall P l` is `∀ c ∈ l, P c`; `fact` is
`Nat.factorial`. The Rocq file takes the root count from `BladeNewton.v` (`many_roots_dom`); here
it is `RankBound.many_roots`, the same theorem.
-/

namespace Blade.ProuhetShift

open Blade.Binomial Blade.Summary Blade.MomentClosure Blade.Prouhet

section ProuhetShift

variable {R : Type} [CommRing R]

/-! ## Small facts -/

/-- BladeProuhetShift.v `Forall_nth_zero`. -/
theorem Forall_nth_zero (l : List R) (j : ℕ) (H : ∀ c ∈ l, c = 0) : l.getD j 0 = 0 := by
  rcases Nat.lt_or_ge j l.length with h | h
  · rw [List.getD_eq_getElem _ _ h]
    exact H _ (List.getElem_mem h)
  · exact List.getD_eq_default _ _ h

/-- BladeProuhetShift.v `peval_Forall_zero`. -/
theorem peval_Forall_zero (l : List R) (x : R) (H : ∀ c ∈ l, c = 0) : peval l x = 0 := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [peval, H c List.mem_cons_self, ih fun c hc => H c (List.mem_cons_of_mem _ hc), mul_zero,
      add_zero]

/-- BladeProuhetShift.v `line_coefs_zero`: a coefficient list of length at most `D + 1` that
vanishes at the `D + 1` points `beta + n delta`, `delta ≠ 0`, is zero. -/
theorem line_coefs_zero [NoZeroDivisors R] [CharZero R] (L : List R) (D : ℕ) (beta delta : R)
    (HL : L.length ≤ D + 1) (Hd : delta ≠ 0)
    (Hz : ∀ n, n ≤ D → peval L (beta + (n : R) * delta) = 0) : ∀ c ∈ L, c = 0 := by
  refine RankBound.many_roots ((List.range' 0 (D + 1)).map fun n : ℕ => beta + (n : R) * delta)
    (List.Nodup.map (fun n m h => ?_) List.nodup_range') L (by simpa using HL) fun a ha => ?_
  · exact Nat.cast_injective (mul_right_cancel₀ Hd (add_left_cancel h))
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_range'_1] at hn
    exact Hz n (by omega)

/-- BladeProuhetShift.v `line_vanish`. -/
theorem line_vanish [NoZeroDivisors R] [CharZero R] (L : List R) (D : ℕ) (beta delta : R)
    (HL : L.length ≤ D + 1) (Hd : delta ≠ 0)
    (Hz : ∀ n, n ≤ D → peval L (beta + (n : R) * delta) = 0) (x : R) : peval L x = 0 :=
  peval_Forall_zero L x (line_coefs_zero L D beta delta HL Hd Hz)

/-- BladeProuhetShift.v `qr_nth`. -/
theorem qr_nth (r j : ℕ) (y : List R) (Hj : 1 ≤ j ∧ j ≤ r) :
    (qr r y).getD (j - 1) 0 = psum j y := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  exact mom_qr r y.length y (i + 1) rfl Hj.2

/-- BladeProuhetShift.v `qr_length`. -/
theorem qr_length (r : ℕ) (y : List R) : (qr r y).length = r := by simp [qr]

/-! ## Part A. The translation lemma -/

/-- BladeProuhetShift.v `rsum_sub_map`. -/
theorem rsum_sub_map {A : Type} (f g : A → R) (l : List A) :
    (l.map f).sum - (l.map g).sum = (l.map fun j => f j - g j).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    ring

/-- BladeProuhetShift.v `peval_map_seq`. -/
theorem peval_map_seq (g : ℕ → R) (s : ℕ) : ∀ (k : ℕ) (t : R),
    peval ((List.range' k s).map g) t =
      ((List.range' 0 s).map fun j => g (k + j) * t ^ j).sum := by
  induction s with
  | zero => intro k t; rfl
  | succ s ih =>
    intro k t
    rw [List.range'_succ, List.map_cons, peval, ih, sum_map_range', sum_map_range',
      Finset.sum_range_succ', add_comm, Finset.mul_sum, Nat.add_zero, pow_zero, mul_one]
    refine congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)
    rw [show k + (j + 1) = k + 1 + j by omega]
    ring

/-- BladeProuhetShift.v `dp_aff_poly`: the affine map `y ↦ t y + 1` turns the difference of the
`n`-th power sums into a polynomial in `t` with coefficients `C(n, l) Dp l`, low order first. -/
theorem dp_aff_poly (n : ℕ) (t : R) (A B : List R) :
    Dp n (A.map (aff t 1)) (B.map (aff t 1)) =
      peval ((List.range' 0 (n + 1)).map fun l => (C n l : R) * Dp l A B) t := by
  rw [peval_map_seq, Dp, affine_moment_tower_closed, affine_moment_tower_closed, rsum_sub_map]
  refine congrArg _ (List.map_congr_left fun l _ => ?_)
  rw [Nat.zero_add, one_pow, Dp]
  ring

/-- BladeProuhetShift.v `psum_pow`. -/
theorem psum_pow (d j : ℕ) (y : List R) : psum j (y.map fun t => t ^ d) = psum (d * j) y := by
  rw [psum, psum, List.map_map]
  exact congrArg _ (List.map_congr_left fun t _ => (pow_mul t d j).symm)

/-- BladeProuhetShift.v `power_closure_moments`: a closing `G` forces `p_(dj)` to agree wherever
the summary does. -/
theorem power_closure_moments (d r N : ℕ) (G : Unit → List R → List R) (x x' : List R)
    (H : ∀ u y, y.length = N → qr r (y.map fun t => t ^ d) = G u (qr r y)) (Hx : x.length = N)
    (Hx' : x'.length = N) (Hq : qr r x = qr r x') (j : ℕ) (Hj : 1 ≤ j ∧ j ≤ r) :
    psum (d * j) x = psum (d * j) x' := by
  have e : qr r (x.map fun t => t ^ d) = qr r (x'.map fun t => t ^ d) := by
    rw [H () x Hx, H () x' Hx', Hq]
  rw [← psum_pow, ← psum_pow, ← qr_nth r j _ Hj, e, qr_nth r j _ Hj]

/-- BladeProuhetShift.v `power_refused_translated`, the translation lemma: agreement on
`p_0 .. p_r` and a disagreement at some `p_m` with `r < m ≤ d r` refute every update function of the
first `r` power sums for `x ↦ x^d`. -/
theorem power_refused_translated [NoZeroDivisors R] [Nontrivial R] [CharZero R] (d r N m : ℕ)
    (x x' : List R) (Hx : x.length = N) (Hx' : x'.length = N)
    (Hlow : ∀ k, k ≤ r → psum k x = psum k x') (Hm : r < m ∧ m ≤ d * r)
    (Hne : psum m x ≠ psum m x') (G : Unit → List R → List R) :
    ¬ ∀ u y, y.length = N → qr r (y.map fun t => t ^ d) = G u (qr r y) := by
  intro H
  have hr : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · simp at Hm
      omega
    · exact h
  have hcl : ∀ c ∈ (List.range' 0 (d * r + 1)).map fun l => (C (d * r) l : R) * Dp l x x',
      c = 0 := by
    refine line_coefs_zero _ (d * r) 0 1 (by simp) one_ne_zero fun n _ => ?_
    have hq : qr r (x.map (aff (0 + (n : R) * 1) 1)) = qr r (x'.map (aff (0 + (n : R) * 1) 1)) := by
      refine qr_congr r _ _ fun k _ hk => D_zero_eq _ _ _ ?_
      rw [aff_low _ _ _ _ _ fun j hj => sub_eq_zero.2 (Hlow j (by omega)), Dp, Hlow k hk, sub_self,
        mul_zero]
    rw [← dp_aff_poly, Dp, power_closure_moments d r N G _ _ H (by rwa [List.length_map])
      (by rwa [List.length_map]) hq r ⟨hr, le_rfl⟩, sub_self]
  have h := Forall_nth_zero _ m hcl
  rw [nth_map_lt _ _ m 0 0 (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
    List.getElem_range', Nat.zero_add, Nat.one_mul] at h
  rcases mul_eq_zero.1 h with hc | hc
  · exact Nat.choose_ne_zero Hm.2 (Nat.cast_eq_zero.1 hc)
  · exact Hne (D_zero_eq m x x' hc)

/-- BladeProuhetShift.v `power_never_closes_2r`: P8's refusal for `x ↦ x^d` at every extent from
`2^r` on. -/
theorem power_never_closes_2r [NoZeroDivisors R] [Nontrivial R] [CharZero R] (d r N : ℕ)
    (Hd : 2 ≤ d) (Hr : 1 ≤ r) (HN : 2 ^ r ≤ N) (G : Unit → List R → List R) :
    ¬ ∀ u y, y.length = N → qr r (y.map fun t => t ^ d) = G u (qr r y) := by
  obtain ⟨h1, h2, h3, h4⟩ := pte_x_spec (R := R) (r + 1) N (by omega) (by simpa using HN)
  exact power_refused_translated d r N (r + 1) _ _ h1 h2 (fun k hk => h3 k (by omega))
    ⟨by omega, by nlinarith⟩ h4 G

/-! ## Part B. Free entries -/

/-- BladeProuhetShift.v `lead_forced_zero`: a closing `G` forces the leading coefficient to vanish
at every collision. -/
theorem lead_forced_zero [NoZeroDivisors R] [Nontrivial R] (d r N : ℕ) (a : ℕ → List R → R)
    (G : Unit → List R → List R) (x x' : List R)
    (H : ∀ u y, y.length = N → qr r (Fgen d r a y) = G u (qr r y)) (Hd : 2 ≤ d) (Hr : 1 ≤ r)
    (Hx : x.length = N) (Hx' : x'.length = N) (Heq : ∀ k, k < d * r → psum k x = psum k x')
    (Hne : psum (d * r) x ≠ psum (d * r) x') : a d (qr r x) = 0 := by
  by_contra h
  exact closure_refused_at_collision d r N a x x' Hd Hr Hx Hx' Heq Hne h G H

/-- BladeProuhetShift.v `pxdeg`: a bound on the degree of a polynomial expression in each
variable. -/
def pxdeg : pexp R → ℕ
  | .PVar _ => 1
  | .PConst _ => 0
  | .PAdd e1 e2 => max (pxdeg e1) (pxdeg e2)
  | .PMul e1 e2 => pxdeg e1 + pxdeg e2

/-- BladeProuhetShift.v `rupd`. -/
def rupd (rho : ℕ → R) (i : ℕ) (v : R) : ℕ → R := fun l => if l = i then v else rho l

/-- BladeProuhetShift.v `pline`: a polynomial expression as a polynomial in the variable `i`. -/
def pline (i : ℕ) (rho : ℕ → R) : pexp R → List R
  | .PVar j => if j = i then [0, 1] else [rho j]
  | .PConst c => [c]
  | .PAdd e1 e2 => padd (pline i rho e1) (pline i rho e2)
  | .PMul e1 e2 => pmul (pline i rho e1) (pline i rho e2)

/-- BladeProuhetShift.v `peval_pline`. -/
theorem peval_pline (i : ℕ) (rho : ℕ → R) (e : pexp R) (v : R) :
    peval (pline i rho e) v = pev e (rupd rho i v) := by
  induction e with
  | PVar j =>
    rw [pline, pev, rupd]
    split <;> simp [peval]
  | PConst c => simp [pline, pev, peval]
  | PAdd e1 e2 h1 h2 => rw [pline, peval_padd, h1, h2, pev]
  | PMul e1 e2 h1 h2 => rw [pline, peval_pmul, h1, h2, pev]

/-- BladeProuhetShift.v `pmul_cons`. -/
theorem pmul_cons (c : R) (l1 l2 : List R) :
    pmul (c :: l1) l2 = padd (pscale c l2) (0 :: pmul l1 l2) := rfl

/-- BladeProuhetShift.v `pmul_length_le`. -/
theorem pmul_length_le (l1 : List R) : ∀ (l2 : List R) (a b : ℕ), l1.length ≤ a + 1 →
    l2.length ≤ b + 1 → (pmul l1 l2).length ≤ a + b + 1 := by
  induction l1 with
  | nil => intro l2 a b _ _; simp [pmul]
  | cons c l1 ih =>
    intro l2 a b H1 H2
    rw [pmul_cons, padd_length, pscale, List.length_map, List.length_cons]
    rw [List.length_cons] at H1
    cases l1 with
    | nil =>
      rw [pmul, List.length_nil]
      omega
    | cons c' l1' =>
      obtain ⟨a', rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by rw [List.length_cons] at H1; omega⟩
      have := ih l2 a' b (by omega) H2
      omega

/-- BladeProuhetShift.v `pline_length`. -/
theorem pline_length (i : ℕ) (rho : ℕ → R) (e : pexp R) :
    (pline i rho e).length ≤ pxdeg e + 1 := by
  induction e with
  | PVar j =>
    rw [pline, pxdeg]
    split <;> simp
  | PConst c => simp [pline, pxdeg]
  | PAdd e1 e2 h1 h2 =>
    rw [pline, padd_length, pxdeg]
    omega
  | PMul e1 e2 h1 h2 => exact pmul_length_le _ _ _ _ h1 h2

/-- BladeProuhetShift.v `pev_line_vanish`: a polynomial of degree at most `D` that vanishes at
`D + 1` points of a line vanishes on the whole line. -/
theorem pev_line_vanish [NoZeroDivisors R] [CharZero R] (e : pexp R) (rho : ℕ → R) (i D : ℕ)
    (beta delta : R) (HD : pxdeg e ≤ D) (Hd : delta ≠ 0)
    (Hz : ∀ n, n ≤ D → pev e (rupd rho i (beta + (n : R) * delta)) = 0) (v : R) :
    pev e (rupd rho i v) = 0 := by
  rw [← peval_pline]
  refine line_vanish _ D beta delta ((pline_length i rho e).trans (by omega)) Hd (fun n hn => ?_) v
  rw [peval_pline]
  exact Hz n hn

/-- BladeProuhetShift.v `PA`: stage `k + 1` of Prouhet's construction, first array. -/
def PA (k : ℕ) : List R := (pte (k + 1)).1
/-- BladeProuhetShift.v `PB`. -/
def PB (k : ℕ) : List R := (pte (k + 1)).2

/-- BladeProuhetShift.v `rep`. -/
def rep (n : ℕ) (L : List R) : List R :=
  match n with
  | 0 => []
  | n' + 1 => L ++ rep n' L

omit [CommRing R] in
/-- BladeProuhetShift.v `rep_length`. -/
theorem rep_length (n : ℕ) (L : List R) : (rep n L).length = n * L.length := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [rep, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

/-- BladeProuhetShift.v `psum_rep`. -/
theorem psum_rep (j n : ℕ) (L : List R) : psum j (rep n L) = (n : R) * psum j L := by
  induction n with
  | zero => simp [rep, psum]
  | succ n ih =>
    rw [rep, psum_app, ih]
    push_cast
    ring

/-- BladeProuhetShift.v `blocks`: `w_k` copies of `A_k` and `D - w_k` of `B_k`, for `k < K`. -/
def blocks (D : ℕ) (w : ℕ → ℕ) : ℕ → List R
  | 0 => []
  | K' + 1 => blocks D w K' ++ rep (w K') (PA K') ++ rep (D - w K') (PB K')

/-- BladeProuhetShift.v `blocks_length`. -/
theorem blocks_length (D : ℕ) (w : ℕ → ℕ) (K : ℕ) (Hw : ∀ m, w m ≤ D) :
    (blocks D w K : List R).length = D * (2 ^ K - 1) := by
  induction K with
  | zero => simp [blocks]
  | succ K ih =>
    obtain ⟨L1, L2⟩ := pte_length (R := R) K
    have h : w K * 2 ^ K + (D - w K) * 2 ^ K = D * 2 ^ K := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' (Hw K)]
    rw [blocks, List.length_append, List.length_append, rep_length, rep_length, ih, PA, PB, L1, L2,
      Nat.add_assoc, h, ← Nat.mul_add]
    have : 0 < 2 ^ K := by positivity
    congr 1
    rw [pow_succ]
    omega

/-- BladeProuhetShift.v `blocks_ext`. -/
theorem blocks_ext (D : ℕ) (w w' : ℕ → ℕ) (K : ℕ) (H : ∀ m, m < K → w m = w' m) :
    (blocks D w K : List R) = blocks D w' K := by
  induction K with
  | zero => rfl
  | succ K ih => rw [blocks, blocks, ih fun m hm => H m (by omega), H K (by omega)]

/-- BladeProuhetShift.v `nupd`. -/
def nupd (w : ℕ → ℕ) (k n : ℕ) : ℕ → ℕ := fun m => if m = k then n else w m

/-- BladeProuhetShift.v `nupd_same`. -/
theorem nupd_same (w : ℕ → ℕ) (k n : ℕ) : nupd w k n k = n := ite_eq_left rfl

/-- BladeProuhetShift.v `nupd_other`. -/
theorem nupd_other (w : ℕ → ℕ) (k n m : ℕ) (H : m ≠ k) : nupd w k n m = w m := ite_eq_right H

/-- BladeProuhetShift.v `nupd_id`. -/
theorem nupd_id (w : ℕ → ℕ) (k m : ℕ) : nupd w k (w k) m = w m := by
  rw [nupd]
  split
  · rename_i h; rw [h]
  · rfl

/-- BladeProuhetShift.v `psum_blocks_upd`: setting `w_k` to `n` moves every power sum by
`n Dp(A_k, B_k)`. -/
theorem psum_blocks_upd (j D : ℕ) (w : ℕ → ℕ) (k n K : ℕ) (Hk : k < K) (Hn : n ≤ D) :
    psum j (blocks D (nupd w k n) K : List R) =
      psum j (blocks D (nupd w k 0) K) + (n : R) * Dp j (PA k) (PB k) := by
  induction K with
  | zero => omega
  | succ K ih =>
    rw [blocks, blocks, psum_app, psum_app, psum_app, psum_app, psum_rep, psum_rep, psum_rep,
      psum_rep]
    rcases Nat.lt_or_ge k K with h | h
    · rw [ih h, nupd_other w k n K (by omega), nupd_other w k 0 K (by omega)]
      ring
    · obtain rfl : k = K := by omega
      rw [blocks_ext D (nupd w k n) (nupd w k 0) k fun m hm => by
        rw [nupd_other _ _ _ _ (by omega), nupd_other _ _ _ _ (by omega)]]
      rw [nupd_same, nupd_same, Nat.sub_zero, Nat.cast_sub Hn, Dp]
      push_cast
      ring

/-- BladeProuhetShift.v `ptv`: the point read by the descent. Coordinates below `k` are those of an
actual summary, coordinates `k .. r-1` are free. -/
def ptv (r D : ℕ) (X : List R) (k : ℕ) (w : ℕ → ℕ) (t : ℕ → R) : ℕ → R :=
  fun l => if l < r then (if l < k then psum (l + 1) (X ++ blocks D w r) else t l) else 0

/-- BladeProuhetShift.v `lenv_qr`. -/
theorem lenv_qr (r : ℕ) (y : List R) (l : ℕ) :
    lenv (qr r y) l = if l < r then psum (l + 1) y else 0 := by
  rw [lenv]
  split
  · exact qr_nth r (l + 1) y ⟨by omega, by omega⟩
  · exact List.getD_eq_default _ _ (by rw [qr_length]; omega)

/-- BladeProuhetShift.v `descent_step`. -/
theorem descent_step [NoZeroDivisors R] [Nontrivial R] [CharZero R] (A : pexp R) (r D : ℕ)
    (X : List R) (k : ℕ) (HD : pxdeg A ≤ D) (Hk : k < r)
    (Hinv : ∀ (w : ℕ → ℕ) (t : ℕ → R), (∀ m, w m ≤ D) → pev A (ptv r D X (k + 1) w t) = 0)
    (w : ℕ → ℕ) (t : ℕ → R) (Hw : ∀ m, w m ≤ D) : pev A (ptv r D X k w t) = 0 := by
  obtain ⟨Hlow, Htop⟩ := pte_spec (R := R) (k + 1)
  have hline : ∀ v, pev A (rupd (ptv r D X (k + 1) w t) k v) = 0 := by
    refine pev_line_vanish A _ k D (psum (k + 1) (X ++ blocks D (nupd w k 0) r))
      (Dp (k + 1) (PA k) (PB k)) HD Htop fun n hn => ?_
    refine (pev_ext A _ _ fun l => ?_).trans (Hinv (nupd w k n) t fun m => ?_)
    · rw [rupd]
      split
      · rename_i h
        subst h
        rw [ptv, ite_eq_left Hk, ite_eq_left (Nat.lt_succ_self l), psum_app, psum_app,
          psum_blocks_upd (l + 1) D w l n r Hk hn]
        ring
      · rename_i h
        rw [ptv, ptv]
        split
        · split
          · have hz : Dp (l + 1) (PA k : List R) (PB k) = 0 := Hlow (l + 1) (by omega)
            have hw : (blocks D w r : List R) = blocks D (nupd w k (w k)) r :=
              blocks_ext D _ _ r fun m _ => (nupd_id w k m).symm
            rw [psum_app, psum_app, hw, psum_blocks_upd (l + 1) D w k (w k) r Hk (Hw k),
              psum_blocks_upd (l + 1) D w k n r Hk hn, hz, mul_zero, mul_zero]
          · rfl
        · rfl
    · rw [nupd]
      split
      · exact hn
      · exact Hw m
  refine (pev_ext A _ _ fun l => ?_).trans (hline (t k))
  rw [rupd]
  split
  · rename_i h
    subst h
    rw [ptv, ite_eq_left Hk, ite_eq_right (Nat.lt_irrefl l)]
  · rename_i h
    simp only [ptv, show l < k + 1 ↔ l < k by omega]

/-- BladeProuhetShift.v `blocks_vanishing_is_identical`, the descent: a polynomial of degree at
most `D` that vanishes at the summary of `X ++ blocks` for every grid choice `w` in `{0..D}^r`
vanishes at every `r`-vector. -/
theorem blocks_vanishing_is_identical [NoZeroDivisors R] [Nontrivial R] [CharZero R] (A : pexp R)
    (r D : ℕ) (X : List R) (HD : pxdeg A ≤ D)
    (H0 : ∀ w : ℕ → ℕ, (∀ m, w m ≤ D) → pev A (lenv (qr r (X ++ blocks D w r))) = 0) (z : List R)
    (Hz : z.length = r) : pev A (lenv z) = 0 := by
  have hall : ∀ i, i ≤ r → ∀ (w : ℕ → ℕ) (t : ℕ → R), (∀ m, w m ≤ D) →
      pev A (ptv r D X (r - i) w t) = 0 := by
    intro i
    induction i with
    | zero =>
      intro _ w t hw
      refine (pev_ext A _ _ fun l => ?_).trans (H0 w hw)
      rw [lenv_qr, ptv, Nat.sub_zero]
      split <;> rfl
    | succ i ih =>
      intro hi w t hw
      refine descent_step A r D X (r - (i + 1)) HD (by omega) ?_ w t hw
      rw [show r - (i + 1) + 1 = r - i by omega]
      exact ih (by omega)
  refine (pev_ext A _ _ fun l => ?_).trans
    (hall r le_rfl (fun _ => 0) (fun l => z.getD l 0) fun _ => Nat.zero_le D)
  rw [ptv, lenv, Nat.sub_self]
  split
  · rfl
  · exact List.getD_eq_default _ _ (by omega)

/-- BladeProuhetShift.v `closure_refused_polynomial`: P8's refusal as the draft states it. The
leading coefficient is a polynomial in the summary that is not identically zero, the lower ones are
arbitrary functions, against every update function `G`. -/
theorem closure_refused_polynomial [NoZeroDivisors R] [Nontrivial R] [CharZero R] (d r N : ℕ)
    (a : ℕ → List R → R) (A : pexp R) (Hd : 2 ≤ d) (Hr : 1 ≤ r)
    (HN : 2 ^ (d * r - 1) + pxdeg A * (2 ^ r - 1) ≤ N)
    (Ha : ∀ z, z.length = r → a d z = pev A (lenv z))
    (Hex : ∃ z, z.length = r ∧ pev A (lenv z) ≠ 0) (G : Unit → List R → List R) :
    ¬ ∀ u y, y.length = N → qr r (Fgen d r a y) = G u (qr r y) := by
  obtain ⟨z0, hz0, hnz⟩ := Hex
  intro H
  obtain ⟨h1, h2, h3, h4⟩ := pte_x_spec (R := R) (d * r) (N - pxdeg A * (2 ^ r - 1))
    (by nlinarith) (by omega)
  refine hnz (blocks_vanishing_is_identical A r (pxdeg A)
    (pte_x (d * r) (N - pxdeg A * (2 ^ r - 1))) le_rfl
    (fun w hw => ?_) z0 hz0)
  have hB := blocks_length (R := R) (pxdeg A) w r hw
  rw [← Ha _ (qr_length r _)]
  refine lead_forced_zero d r N a G _ (pte_x' (d * r) (N - pxdeg A * (2 ^ r - 1)) ++
    blocks (pxdeg A) w r) H Hd Hr ?_ ?_ (fun k hk => ?_) fun E => ?_
  · rw [List.length_append, h1, hB, Nat.sub_add_cancel ((Nat.le_add_left _ _).trans HN)]
  · rw [List.length_append, h2, hB, Nat.sub_add_cancel ((Nat.le_add_left _ _).trans HN)]
  · rw [psum_app, psum_app, h3 k hk]
  · rw [psum_app, psum_app] at E
    exact h4 (add_right_cancel E)

/-! ## Part C. A smaller seed -/

/-- BladeProuhetShift.v `prouhet_step`: Prouhet's step from any pair, with the exact new
disagreement. -/
theorem prouhet_step (m : ℕ) (A B : List R) (Hlow : ∀ j, j < m → Dp j A B = 0) :
    (∀ j, j < m + 1 → Dp j (A ++ shift1 B) (B ++ shift1 A) = 0) ∧
      Dp (m + 1) (A ++ shift1 B) (B ++ shift1 A) = -(((m + 1 : ℕ) : R) * Dp m A B) :=
  cross_step m A B Hlow

/-- BladeProuhetShift.v `pgen`: Prouhet's recursion from the pair `(A0, B0)`. -/
def pgen (A0 B0 : List R) : ℕ → List R × List R
  | 0 => (A0, B0)
  | k' + 1 => ((pgen A0 B0 k').1 ++ shift1 (pgen A0 B0 k').2,
      (pgen A0 B0 k').2 ++ shift1 (pgen A0 B0 k').1)

/-- The agreement half of `pgen_spec`, over any commutative ring. -/
theorem pgen_low (A0 B0 : List R) (m0 : ℕ) (Hlow : ∀ j, j < m0 → Dp j A0 B0 = 0) (k : ℕ) :
    ∀ j, j < m0 + k → Dp j (pgen A0 B0 k).1 (pgen A0 B0 k).2 = 0 := by
  induction k with
  | zero => exact Hlow
  | succ k ih => exact (prouhet_step (m0 + k) _ _ ih).1

/-- BladeProuhetShift.v `pgen_spec`. -/
theorem pgen_spec [NoZeroDivisors R] [CharZero R] (A0 B0 : List R) (m0 : ℕ)
    (Hlow : ∀ j, j < m0 → Dp j A0 B0 = 0) (Htop : Dp m0 A0 B0 ≠ 0) (k : ℕ) :
    (∀ j, j < m0 + k → Dp j (pgen A0 B0 k).1 (pgen A0 B0 k).2 = 0) ∧
      Dp (m0 + k) (pgen A0 B0 k).1 (pgen A0 B0 k).2 ≠ 0 := by
  refine ⟨pgen_low A0 B0 m0 Hlow k, ?_⟩
  induction k with
  | zero => exact Htop
  | succ k ih =>
    rw [pgen, ← Nat.add_assoc, (prouhet_step (m0 + k) _ _ (pgen_low A0 B0 m0 Hlow k)).2,
      neg_ne_zero]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) ih

/-- BladeProuhetShift.v `pgen_length`. -/
theorem pgen_length (A0 B0 : List R) (n : ℕ) (HA : A0.length = n) (HB : B0.length = n) (k : ℕ) :
    (pgen A0 B0 k).1.length = 2 ^ k * n ∧ (pgen A0 B0 k).2.length = 2 ^ k * n := by
  induction k with
  | zero => simpa [pgen] using ⟨HA, HB⟩
  | succ k ih =>
    rw [pgen]
    simp only [shift1, List.length_append, List.length_map, ih.1, ih.2]
    constructor <;> ring

/-- BladeProuhetShift.v `seedA`. -/
def seedA : List R := [0, ((3 : ℕ) : R), ((3 : ℕ) : R)]
/-- BladeProuhetShift.v `seedB`. -/
def seedB : List R := [1, 1, ((4 : ℕ) : R)]

/-- BladeProuhetShift.v `seed_spec`. -/
theorem seed_spec : (∀ j, j < 3 → Dp j (seedA : List R) seedB = 0) ∧
    Dp 3 (seedA : List R) seedB = -((12 : ℕ) : R) := by
  constructor
  · intro j hj
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals
      simp only [Dp, psum, seedA, seedB, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      push_cast
      ring
  · simp only [Dp, psum, seedA, seedB, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast
    ring

/-- BladeProuhetShift.v `seed_nonzero`. -/
theorem seed_nonzero [CharZero R] : Dp 3 (seedA : List R) seedB ≠ 0 := by
  rw [seed_spec.2, neg_ne_zero]
  exact Nat.cast_ne_zero.2 (by omega)

/-- BladeProuhetShift.v `seed_closed_form`: stage `k` of the seeded construction has its first
disagreement at `p_(3+k)`, and it is `2 (-1)^(3+k) (3+k)!`. -/
theorem seed_closed_form (k : ℕ) :
    Dp (3 + k) (pgen seedA seedB k : List R × List R).1 (pgen seedA seedB k).2 =
      ((2 : ℕ) : R) * (-1) ^ (3 + k) * ((3 + k).factorial : R) := by
  induction k with
  | zero =>
    rw [pgen, Nat.add_zero, seed_spec.2, show Nat.factorial 3 = 6 from rfl]
    push_cast
    ring
  | succ k ih =>
    rw [pgen, ← Nat.add_assoc, (prouhet_step (3 + k) _ _ (pgen_low _ _ 3 seed_spec.1 k)).2, ih,
      Nat.factorial_succ, Nat.cast_mul]
    ring

/-- BladeProuhetShift.v `power_never_closes_seeded`: P8's refusal for `x ↦ x^d` at every extent
from `3 2^(r-2)` on, `r ≥ 2`. -/
theorem power_never_closes_seeded [NoZeroDivisors R] [Nontrivial R] [CharZero R] (d r N : ℕ)
    (Hd : 2 ≤ d) (Hr : 2 ≤ r) (HN : 3 * 2 ^ (r - 2) ≤ N) (G : Unit → List R → List R) :
    ¬ ∀ u y, y.length = N → qr r (y.map fun t => t ^ d) = G u (qr r y) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  rw [Nat.add_sub_cancel] at HN
  obtain ⟨Hlow, Htop⟩ := pgen_spec (seedA : List R) seedB 3 seed_spec.1 seed_nonzero k
  obtain ⟨L1, L2⟩ := pgen_length (seedA : List R) seedB 3 rfl rfl k
  refine power_refused_translated d (k + 2) N (3 + k)
    ((pgen seedA seedB k).1 ++ List.replicate (N - 3 * 2 ^ k) 0)
    ((pgen seedA seedB k).2 ++ List.replicate (N - 3 * 2 ^ k) 0) ?_ ?_ (fun j hj => ?_)
    ⟨by omega, by nlinarith⟩ (fun E => ?_) G
  · rw [List.length_append, List.length_replicate, L1]
    omega
  · rw [List.length_append, List.length_replicate, L2]
    omega
  · rw [psum_app, psum_app, D_zero_eq j _ _ (Hlow j (by omega))]
  · rw [psum_app, psum_app] at E
    exact Htop (sub_eq_zero.2 (add_right_cancel E))

end ProuhetShift

/-! ## Part D. Closed instances over `ℤ` -/

/-- BladeProuhetShift.v `power_never_closes_2r_Z`. -/
theorem power_never_closes_2r_Z (d r N : ℕ) (Hd : 2 ≤ d) (Hr : 1 ≤ r) (HN : 2 ^ r ≤ N)
    (G : Unit → List ℤ → List ℤ) :
    ¬ ∀ u y, y.length = N → qr r (y.map fun t => t ^ d) = G u (qr r y) :=
  power_never_closes_2r d r N Hd Hr HN G

/-- BladeProuhetShift.v `power_never_closes_seeded_Z`. -/
theorem power_never_closes_seeded_Z (d r N : ℕ) (Hd : 2 ≤ d) (Hr : 2 ≤ r)
    (HN : 3 * 2 ^ (r - 2) ≤ N) (G : Unit → List ℤ → List ℤ) :
    ¬ ∀ u y, y.length = N → qr r (y.map fun t => t ^ d) = G u (qr r y) :=
  power_never_closes_seeded d r N Hd Hr HN G

/-- BladeProuhetShift.v `ideal_pair_squared`: same extent, sum and sum of squares (6 and 18);
squared, the sums of squares are 162 and 258. -/
theorem ideal_pair_squared :
    qr 2 [(0 : ℤ), 3, 3] = [6, 18] ∧ qr 2 [(1 : ℤ), 1, 4] = [6, 18] ∧
      qr 2 ([(0 : ℤ), 3, 3].map fun t => t ^ 2) = [18, 162] ∧
      qr 2 ([(1 : ℤ), 1, 4].map fun t => t ^ 2) = [18, 258] := by
  decide

/-- BladeProuhetShift.v `squaring_refused_at_3`: no `G` of `(p_1, p_2)` follows squaring at extent
3, by the translation lemma from the disagreement at `p_3` (54 against 66). -/
theorem squaring_refused_at_3 (G : Unit → List ℤ → List ℤ) :
    ¬ ∀ u y, y.length = 3 → qr 2 (y.map fun t => t ^ 2) = G u (qr 2 y) := by
  refine power_refused_translated 2 2 3 3 [0, 3, 3] [1, 1, 4] rfl rfl (fun k hk => ?_)
    (by decide) (by decide) G
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  all_goals decide

/-- BladeProuhetShift.v `seeded_pair_4`: the seeded construction one step on; extent 6, and
`819 - 771 = 48 = 2 4!`. -/
theorem seeded_pair_4 :
    (pgen seedA seedB 1 : List ℤ × List ℤ) = ([0, 3, 3, 2, 2, 5], [1, 1, 4, 1, 4, 4]) ∧
      psum 4 [(0 : ℤ), 3, 3, 2, 2, 5] = 819 ∧ psum 4 [(1 : ℤ), 1, 4, 1, 4, 4] = 771 := by
  decide

end Blade.ProuhetShift
