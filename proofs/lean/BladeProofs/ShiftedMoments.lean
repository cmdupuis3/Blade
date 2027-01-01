module

public import Mathlib.Tactic.Ring
public import BladeProofs.Binomial
public import BladeProofs.Summary
public import BladeProofs.MomentClosure

@[expose] public section

/-!
# BladeShiftedMoments.v: exact recurrence reduction in shifted coordinates

Shifted power sums `M_k(c) = sum_i (x_i - c)^k` about a tracked shift `c`. Under `x' = a x + b`,
with the shift moved like a particle, the update is a pure rescaling `M_k' = a^k M_k`
(`smom_aff`). They carry the same information as the raw power sums, in both directions
(`raw_from_shifted`, `shifted_from_raw`); the mean stays the mean; the variance numerator and
`rho = M_1^2 / (N M_2)` behave as stated; and the shifted reduction is a certificate for the
original program of `BladeMomentClosure`, with the shift as a ghost beside it.

Encoding: the abstract ring (`ring_theory`) is a Mathlib `CommRing`; `rpow`, `ofnat` and `rsum`
are its power, the cast from `ℕ` and `List.sum`, as in `MomentClosure`; `hd d l` is `l.headD d`.
-/

namespace Blade.ShiftedMoments

open Blade.Binomial Blade.Summary Blade.MomentClosure

/-! ## Part A. Shifted power sums -/

section Shifted

variable {R : Type} [CommRing R]

/-- BladeShiftedMoments.v `smom`. -/
def smom (c : R) (k : ℕ) (xs : List R) : R := psum k (xs.map fun x => x - c)

theorem smom_nil (c : R) (k : ℕ) : smom c k [] = 0 := by simp [smom, psum]

theorem smom_cons (c : R) (k : ℕ) (x : R) (xs : List R) :
    smom c k (x :: xs) = (x - c) ^ k + smom c k xs := by simp [smom, psum]

/-- BladeShiftedMoments.v `smom_aff`, the update: move the shift with the particles and every
shifted sum is only rescaled. No `b`, no `c`, no `N`. -/
theorem smom_aff (a b c : R) (k : ℕ) (xs : List R) :
    smom (aff a b c) k (xs.map (aff a b)) = a ^ k * smom c k xs := by
  unfold smom
  rw [← psum_scale, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply, aff]
  ring

/-- BladeShiftedMoments.v `smom_0`. -/
theorem smom_0 (c : R) (xs : List R) : smom c 0 xs = (xs.length : R) := by
  rw [smom, psum_0, List.length_map]

/-- BladeShiftedMoments.v `smom_1`. -/
theorem smom_1 (c : R) (xs : List R) :
    smom c 1 xs = psum 1 xs - (xs.length : R) * c := by
  induction xs with
  | nil => simp [smom, psum]
  | cons x xs ih =>
    rw [smom_cons, ih, psum_cons, List.length_cons]
    push_cast
    ring

/-- BladeShiftedMoments.v `unshift`. -/
theorem unshift (c : R) (xs : List R) : (xs.map fun x => x - c).map (aff 1 c) = xs := by
  rw [List.map_map]
  refine (List.map_congr_left fun x _ => ?_).trans (List.map_id' xs)
  simp only [Function.comp_apply, aff]
  ring

/-- BladeShiftedMoments.v `raw_from_shifted`. -/
theorem raw_from_shifted (c : R) (k : ℕ) (xs : List R) :
    psum k xs =
      ((List.range' 0 (k + 1)).map fun j => (C k j : R) * c ^ (k - j) * smom c j xs).sum := by
  conv_lhs => rw [← unshift c xs]
  rw [affine_moment_tower_closed]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  rw [one_pow, mul_one, smom]

/-- BladeShiftedMoments.v `shifted_from_raw`. -/
theorem shifted_from_raw (c : R) (k : ℕ) (xs : List R) :
    smom c k xs =
      ((List.range' 0 (k + 1)).map fun j => (C k j : R) * (-c) ^ (k - j) * psum j xs).sum := by
  have h : (xs.map fun x => x - c) = xs.map (aff 1 (-c)) := by
    refine List.map_congr_left fun x _ => ?_
    simp only [aff]
    ring
  rw [smom, h, affine_moment_tower_closed]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  rw [one_pow, mul_one]

/-- BladeShiftedMoments.v `central_preserved`: the mean is the shift with `M_1 = 0`, and the
update keeps it the mean. -/
theorem central_preserved (a b c : R) (xs : List R) (H : smom c 1 xs = 0) :
    smom (aff a b c) 1 (xs.map (aff a b)) = 0 := by
  rw [smom_aff, H, mul_zero]

/-- BladeShiftedMoments.v `mean_tracked`. -/
theorem mean_tracked (a b c : R) (xs : List R) (H : psum 1 xs = (xs.length : R) * c) :
    psum 1 (xs.map (aff a b)) = (xs.length : R) * aff a b c := by
  have h1 : smom c 1 xs = 0 := by rw [smom_1, H, sub_self]
  have h2 := central_preserved a b c xs h1
  rw [smom_1, List.length_map] at h2
  exact sub_eq_zero.1 h2

/-! The variance, exactly. `N M_2 - M_1^2` is `N^2` times the variance: it does not depend on the
shift, and an affine step scales it by `a^2`, as it scales `M_1^2`. -/

/-- BladeShiftedMoments.v `smom_2_expand`. -/
theorem smom_2_expand (c : R) (xs : List R) :
    smom c 2 xs = psum 2 xs - (1 + 1) * c * psum 1 xs + (xs.length : R) * c * c := by
  induction xs with
  | nil => simp [smom, psum]
  | cons x xs ih =>
    rw [smom_cons, ih, psum_cons, psum_cons, List.length_cons]
    push_cast
    ring

/-- BladeShiftedMoments.v `variance_numerator_shift_free`. -/
theorem variance_numerator_shift_free (c : R) (xs : List R) :
    (xs.length : R) * smom c 2 xs - smom c 1 xs * smom c 1 xs =
      (xs.length : R) * psum 2 xs - psum 1 xs * psum 1 xs := by
  rw [smom_2_expand, smom_1]
  ring

/-- BladeShiftedMoments.v `variance_numerator_aff`. -/
theorem variance_numerator_aff (a b c : R) (xs : List R) :
    let xs' := xs.map (aff a b)
    (xs'.length : R) * smom (aff a b c) 2 xs' - smom (aff a b c) 1 xs' * smom (aff a b c) 1 xs' =
      a * a * ((xs.length : R) * smom c 2 xs - smom c 1 xs * smom c 1 xs) := by
  intro xs'
  rw [List.length_map, smom_aff, smom_aff]
  ring

/-- BladeShiftedMoments.v `rho_invariant`, in cross-multiplied form (no division). -/
theorem rho_invariant (a b c : R) (xs : List R) :
    smom (aff a b c) 1 (xs.map (aff a b)) * smom (aff a b c) 1 (xs.map (aff a b)) * smom c 2 xs =
      smom c 1 xs * smom c 1 xs * smom (aff a b c) 2 (xs.map (aff a b)) := by
  rw [smom_aff, smom_aff]
  ring

/-! ## Part B. The certificate

The original program is the moment fragment of `BladeMomentClosure` unchanged: coefficients read
the raw power sums. The shift `c` is a ghost carried beside it, and the reduced state is
`(c, M_1 .. M_r)`. -/

/-- BladeShiftedMoments.v `qs`. -/
def qs (r : ℕ) (st : R × List R) : List R :=
  st.1 :: (List.range' 1 r).map fun k => smom st.1 k st.2

/-- BladeShiftedMoments.v `mz`: raw power sums read back from the reduced state, at extent `N`. -/
def mz (N : ℕ) (z : List R) (j : ℕ) : R :=
  match j with
  | 0 => (N : R)
  | _ + 1 => z.getD j 0

/-- BladeShiftedMoments.v `rawobs`. -/
def rawobs (r N : ℕ) (z : List R) : List R :=
  (List.range' 1 r).map fun k =>
    ((List.range' 0 (k + 1)).map fun j => (C k j : R) * z.headD 0 ^ (k - j) * mz N z j).sum

/-- BladeShiftedMoments.v `nth_qs`. -/
theorem nth_qs (r : ℕ) (c : R) (xs : List R) (j : ℕ) (H1 : 1 ≤ j) (H2 : j ≤ r) :
    (qs r (c, xs)).getD j 0 = smom c j xs := by
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h : j < ((List.range' 1 r).map fun k => smom c k xs).length := by simpa using H2
  rw [qs, List.getD_cons_succ, List.getD_eq_getElem _ _ h, List.getElem_map, List.getElem_range']
  congr 1
  omega

/-- BladeShiftedMoments.v `rawobs_qs`. -/
theorem rawobs_qs (r N : ℕ) (c : R) (xs : List R) (HN : xs.length = N) :
    rawobs r N (qs r (c, xs)) = qr r xs := by
  refine List.map_congr_left fun k hk => ?_
  rw [List.mem_range'_1] at hk
  rw [raw_from_shifted c k xs]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range'_1] at hj
  have hm : mz N (qs r (c, xs)) j = smom c j xs := by
    cases j with
    | zero => rw [mz, smom_0, HN]
    | succ j => exact nth_qs r c xs _ (by omega) (by omega)
  rw [hm]
  rfl

section Certificate

variable {U : Type} (r N : ℕ) (alpha beta : U → List R → R)

/-- BladeShiftedMoments.v `Fs`: the original step, with the ghost shift moved like a particle. -/
def Fs (u : U) (st : R × List R) : R × List R :=
  let p := qr r st.2
  (aff (alpha u p) (beta u p) st.1, Fm r alpha beta u st.2)

/-- BladeShiftedMoments.v `Gs`: the reduced step, `r` multiplications and one affine map. -/
def Gs (u : U) (z : List R) : List R :=
  let p := rawobs r N z
  let a := alpha u p
  aff a (beta u p) (z.headD 0) :: (List.range' 1 r).map fun k => a ^ k * z.getD k 0

/-- BladeShiftedMoments.v `shifted_step`. -/
theorem shifted_step (u : U) (c : R) (xs : List R) (HN : xs.length = N) :
    qs r (Fs r alpha beta u (c, xs)) = Gs r N alpha beta u (qs r (c, xs)) := by
  have hh : (qs r (c, xs)).headD 0 = c := rfl
  simp only [Gs, rawobs_qs r N c xs HN, hh]
  rw [qs, Fs]
  refine congrArg _ (List.map_congr_left fun k hk => ?_)
  rw [List.mem_range'_1] at hk
  rw [nth_qs r c xs k (by omega) (by omega)]
  exact smom_aff _ _ _ _ _

/-- BladeShiftedMoments.v `shifted_certificate`. -/
theorem shifted_certificate {Y : Type} (hb : List R → Y) :
    certificate (Fs r alpha beta) (qs r) (fun st => hb (qr r st.2)) (fun st => st.2.length = N)
      (Gs r N alpha beta) (fun z => hb (rawobs r N z)) where
  cert_adm u st HN := by simpa [Fs, Fm] using HN
  cert_step u st HN := shifted_step r N alpha beta u st.1 st.2 HN
  cert_obs st HN := by rw [rawobs_qs r N st.1 st.2 HN]

/-- BladeShiftedMoments.v `run_Fs_snd`. -/
theorem run_Fs_snd (w : List U) :
    ∀ (c : R) (xs : List R),
      (run (Fs r alpha beta) w (c, xs)).2 = run (Fm r alpha beta) w xs := by
  induction w with
  | nil => intro c xs; rfl
  | cons u w ih => intro c xs; rw [run_cons, run_cons]; exact ih _ _

/-- BladeShiftedMoments.v `trace_Fs`. -/
theorem trace_Fs {Y : Type} (h : List R → Y) (w : List U) :
    ∀ (c : R) (xs : List R),
      trace (Fs r alpha beta) (fun st => h st.2) w (c, xs) = trace (Fm r alpha beta) h w xs := by
  induction w with
  | nil => intro c xs; rfl
  | cons u w ih => intro c xs; rw [trace, trace]; exact congrArg _ (ih _ _)

/-- BladeShiftedMoments.v `shifted_reduction_sound`: P1 for the original program. Whatever shift
the reduced run starts from, every prefix observation of the raw moments agrees. -/
theorem shifted_reduction_sound {Y : Type} (hb : List R → Y) (w : List U) (c : R) (xs : List R)
    (HN : xs.length = N) :
    trace (Fm r alpha beta) (fun xs => hb (qr r xs)) w xs =
      trace (Gs r N alpha beta) (fun z => hb (rawobs r N z)) w (qs r (c, xs)) := by
  rw [← trace_Fs r alpha beta (fun xs => hb (qr r xs)) w c xs]
  exact summary_trace_sound (shifted_certificate r N alpha beta hb) w (c, xs) HN

/-- BladeShiftedMoments.v `shifted_run_is_shifted_sums`: the reduced state after `w` is the
shifted sums of the original array about the ghost shift. -/
theorem shifted_run_is_shifted_sums (w : List U) (c : R) (xs : List R) (HN : xs.length = N) :
    run (Gs r N alpha beta) w (qs r (c, xs)) = qs r (run (Fs r alpha beta) w (c, xs)) :=
  (summary_run_sound (shifted_certificate r N alpha beta fun p => p) w (c, xs) HN).symm

end Certificate

end Shifted

end Blade.ShiftedMoments
