module

public import BladeProofs.Basic

@[expose] public section

/-!
# BladeDMWF.v: layers 0 and 1 of the Blade proof system

L0: the index-type universe (a symmetric index record `(r, l, u)` is `r` nondecreasing indices
in `[l, u)`), with the canonical-tuple denotation.
L1: the double metamorphism with feedback, as a structural unfold whose seed is the residual
index type.

Encoding: Rocq's `seq l n` is `List.range' l n`; `flat_map` is `List.flatMap`; `NoDup` is
`List.Nodup`; `lsum` is `List.sum` on `ℕ`. The list helpers of the Rocq file
(`flat_map_length`, `NoDup_seq`, `NoDup_map_inj`, `NoDup_app_disjoint`, `NoDup_flat_map`) are
Lean core / Mathlib theorems and are not restated.
-/

namespace Blade.DMWF

/-- BladeDMWF.v `lsum`: the sum of a list of naturals. It is `List.sum`. -/
abbrev lsum (l : List ℕ) : ℕ := l.sum

/-- BladeDMWF.v `lsum_const`. -/
theorem lsum_const {A : Type} (k : ℕ) (l : List A) :
    lsum (l.map fun _ => k) = k * l.length := by
  simp [lsum, List.map_const', Nat.mul_comm]

/-- BladeDMWF.v `lsum_zero_len`. -/
theorem lsum_zero_len (c : List ℕ) (h : c.length = 0) : lsum c = 0 := by
  cases c with
  | nil => rfl
  | cons a t => simp at h

/-- BladeDMWF.v `canonical`: the denotation of the record `(r, l, u)`, the tuples of `r`
nondecreasing indices in `[l, u)`. -/
def canonical : ℕ → ℕ → ℕ → List ℕ → Prop
  | 0, _, _, [] => True
  | r + 1, l, u, i :: t => (l ≤ i ∧ i < u) ∧ canonical r i u t
  | _, _, _, _ => False

/-- BladeDMWF.v `enum`: the index metamorphism. The emitted index `i` becomes the lower bound
of the residual record: that is the feedback. -/
def enum : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | r + 1, l, u => (List.range' l (u - l)).flatMap fun i => (enum r i u).map (List.cons i)

/-- BladeDMWF.v `dmwf_equation`: the feedback recursion. -/
theorem dmwf_equation (r l u : ℕ) :
    enum (r + 1) l u =
      (List.range' l (u - l)).flatMap fun i => (enum r i u).map (List.cons i) := rfl

/-- BladeDMWF.v `enum_sound`. -/
theorem enum_sound : ∀ (r l u : ℕ) (t : List ℕ), t ∈ enum r l u → canonical r l u t := by
  intro r
  induction r with
  | zero =>
    intro l u t h
    simp [enum] at h
    subst h
    trivial
  | succ r ih =>
    intro l u t h
    simp only [enum, List.mem_flatMap, List.mem_map, List.mem_range'_1] at h
    obtain ⟨i, hi, t', ht', rfl⟩ := h
    exact ⟨⟨hi.1, by omega⟩, ih i u t' ht'⟩

/-- BladeDMWF.v `enum_complete`. -/
theorem enum_complete : ∀ (r l u : ℕ) (t : List ℕ), canonical r l u t → t ∈ enum r l u := by
  intro r
  induction r with
  | zero =>
    intro l u t h
    cases t with
    | nil => simp [enum]
    | cons i t' => exact absurd h (by simp [canonical])
  | succ r ih =>
    intro l u t h
    cases t with
    | nil => exact absurd h (by simp [canonical])
    | cons i t' =>
      obtain ⟨hb, hc⟩ := h
      simp only [enum, List.mem_flatMap, List.mem_map, List.mem_range'_1]
      exact ⟨i, ⟨hb.1, by omega⟩, t', ih i u t' hc, rfl⟩

/-- BladeDMWF.v `enum_NoDup`. -/
theorem enum_NoDup : ∀ (r l u : ℕ), (enum r l u).Nodup := by
  intro r
  induction r with
  | zero => intro l u; simp [enum]
  | succ r ih =>
    intro l u
    rw [enum, List.nodup_flatMap]
    refine ⟨fun i _ => (ih i u).map (List.cons_injective), ?_⟩
    refine List.Nodup.pairwise_of_forall_ne List.nodup_range' ?_
    intro a _ b _ hab
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro t ⟨ta, _, rfl⟩ ⟨tb, _, h⟩
    exact hab (List.cons.inj h).1.symm

/-- BladeDMWF.v `mscard`: the cardinality, by the same recursion as `enum`. The closed form
`C(u - l + r - 1, r)` is `Blade.Binomial.mscard_binom`. -/
def mscard : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | r + 1, l, u => lsum ((List.range' l (u - l)).map fun i => mscard r i u)

/-- BladeDMWF.v `enum_length`. -/
theorem enum_length : ∀ (r l u : ℕ), (enum r l u).length = mscard r l u := by
  intro r
  induction r with
  | zero => intro l u; rfl
  | succ r ih =>
    intro l u
    simp only [enum, mscard, lsum, List.length_flatMap, List.length_map, ih]

/-- BladeDMWF.v `lj`: canonical tuple to left-justified storage coordinates (successive
differences). -/
def lj : ℕ → List ℕ → List ℕ
  | _, [] => []
  | prev, i :: t => (i - prev) :: lj i t

/-- BladeDMWF.v `unlj`: the inverse of `lj` (cumulative sums). -/
def unlj : ℕ → List ℕ → List ℕ
  | _, [] => []
  | prev, a :: c => (prev + a) :: unlj (prev + a) c

/-- BladeDMWF.v `storageOK`: the left-justified loop domain. -/
def storageOK (r l u : ℕ) (c : List ℕ) : Prop :=
  c.length = r ∧ (r = 0 ∨ l + lsum c < u)

/-- BladeDMWF.v `lj_correct`. -/
theorem lj_correct : ∀ (r l u : ℕ) (t : List ℕ), canonical r l u t →
    storageOK r l u (lj l t) ∧ unlj l (lj l t) = t := by
  intro r
  induction r with
  | zero =>
    intro l u t h
    cases t with
    | nil => simp [storageOK, lj, unlj]
    | cons i t' => exact absurd h (by simp [canonical])
  | succ r ih =>
    intro l u t h
    cases t with
    | nil => exact absurd h (by simp [canonical])
    | cons i t' =>
      obtain ⟨hb, hc⟩ := h
      obtain ⟨⟨hlen, hbd⟩, hrt⟩ := ih i u t' hc
      refine ⟨⟨by simp [lj, hlen], Or.inr ?_⟩, ?_⟩
      · simp only [lj, lsum, List.sum_cons]
        rcases hbd with h0 | hs
        · have : lsum (lj i t') = 0 := lsum_zero_len _ (by omega)
          simp only [lsum] at this
          omega
        · simp only [lsum] at hs
          omega
      · simp only [lj, unlj]
        have : l + (i - l) = i := by omega
        rw [this, hrt]

/-- BladeDMWF.v `unlj_correct`. -/
theorem unlj_correct : ∀ (r l u : ℕ) (c : List ℕ), storageOK r l u c →
    canonical r l u (unlj l c) ∧ lj l (unlj l c) = c := by
  intro r
  induction r with
  | zero =>
    intro l u c h
    obtain ⟨hlen, _⟩ := h
    cases c with
    | nil => simp [canonical, lj, unlj]
    | cons a c' => simp at hlen
  | succ r ih =>
    intro l u c h
    obtain ⟨hlen, hb⟩ := h
    cases c with
    | nil => simp at hlen
    | cons a c' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hb1 : l + (a + c'.sum) < u := by
        rcases hb with h0 | hb
        · omega
        · simpa [lsum] using hb
      have hb' : r = 0 ∨ (l + a) + lsum c' < u := by
        simp only [lsum]
        omega
      obtain ⟨hcan, hlj⟩ := ih (l + a) u c' ⟨hlen, hb'⟩
      refine ⟨⟨⟨by omega, by omega⟩, hcan⟩, ?_⟩
      simp only [unlj, lj]
      have : l + a - l = a := by omega
      rw [this, hlj]

/-- BladeDMWF.v `dmwf`: the data level, a kernel applied at every emitted tuple. -/
def dmwf {V : Type} (kernel : List ℕ → V) (r l u : ℕ) : List (List ℕ × V) :=
  (enum r l u).map fun t => (t, kernel t)

/-- BladeDMWF.v `dmwf_complete`: every canonical cell is computed. -/
theorem dmwf_complete {V : Type} (k : List ℕ → V) (r l u : ℕ) (t : List ℕ)
    (h : canonical r l u t) : (t, k t) ∈ dmwf k r l u :=
  List.mem_map.mpr ⟨t, enum_complete r l u t h, rfl⟩

/-- BladeDMWF.v `dmwf_index_level_kernel_independent`: the index level is the same for every
kernel. -/
theorem dmwf_index_level_kernel_independent {V W : Type} (k1 : List ℕ → V) (k2 : List ℕ → W)
    (r l u : ℕ) : (dmwf k1 r l u).map Prod.fst = (dmwf k2 r l u).map Prod.fst := by
  simp [dmwf, Function.comp_def]

/-- BladeDMWF.v `s_dims`. -/
def s_dims (arr_rank irank : ℕ) : ℕ := arr_rank - irank

/-- BladeDMWF.v `tdim_relationality`: the S/T split of the same arrays varies with the
kernel's input rank, so no function of the arrays alone computes it. -/
theorem tdim_relationality (g : ℕ → ℕ) :
    ¬ ∀ arr_rank irank, irank ≤ arr_rank → g arr_rank = s_dims arr_rank irank := by
  intro h
  have h0 := h 2 0 (by omega)
  have h1 := h 2 1 (by omega)
  simp only [s_dims] at h0 h1
  omega

/-- BladeDMWF.v `mscard1`. -/
theorem mscard1 (l u : ℕ) : mscard 1 l u = u - l := by
  simp [mscard, lsum]

/-- BladeDMWF.v `residual_not_constant`: the residual seed family is not a constant family. -/
theorem residual_not_constant (l u : ℕ) (h : l + 1 < u) :
    mscard 1 l u ≠ mscard 1 (u - 1) u := by
  rw [mscard1, mscard1]
  omega

/-- BladeDMWF.v `IxRec`: an index record `(r, l, u)`. -/
structure IxRec where
  /-- the rank -/
  ix_r : ℕ
  /-- the lower bound -/
  ix_l : ℕ
  /-- the upper bound -/
  ix_u : ℕ
deriving DecidableEq, Repr

/-- BladeDMWF.v `Shape`: a product of records. -/
abbrev Shape := List IxRec

/-- BladeDMWF.v `enumIx`. -/
def enumIx (c : IxRec) : List (List ℕ) := enum c.ix_r c.ix_l c.ix_u

/-- BladeDMWF.v `enumShape`: enumeration of a shape is cartesian concatenation. -/
def enumShape : Shape → List (List ℕ)
  | [] => [[]]
  | c :: s => (enumIx c).flatMap fun t => (enumShape s).map (t ++ ·)

/-- BladeDMWF.v `enumShape_length`: cardinality multiplies. -/
theorem enumShape_length (s : Shape) :
    (enumShape s).length = (s.map fun c => (enumIx c).length).prod := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    simp only [enumShape, List.length_flatMap, List.length_map, List.map_cons, List.prod_cons]
    rw [List.map_const', List.sum_replicate_nat, ih]

end Blade.DMWF
