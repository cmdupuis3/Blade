module

public import Mathlib.Tactic.Ring
public import BladeProofs.DMWF
public import BladeProofs.Arrow

@[expose] public section

/-!
# BladeCauchy.v: the constructive r = 2 Cauchy split

A jointly symmetric rank-(2,2) integer tensor is determined, at every logical index, by two
per-dimension-canonical component stores: the symmetric part `Psym` and the
antisymmetric-antisymmetric part `Qalt`.

Encoding: the section variable `T` and hypothesis `Tjoint` are explicit arguments; `Z` is `ℤ`.
-/

namespace Blade.Cauchy

open Blade.DMWF Blade.Arrow

/-- BladeCauchy.v `Psym`. -/
def Psym (T : ℕ → ℕ → ℕ → ℕ → ℤ) (i1 j1 i2 j2 : ℕ) : ℤ := T i1 j1 i2 j2 + T i1 j2 i2 j1

/-- BladeCauchy.v `Qalt`. -/
def Qalt (T : ℕ → ℕ → ℕ → ℕ → ℤ) (i1 j1 i2 j2 : ℕ) : ℤ := T i1 j1 i2 j2 - T i1 j2 i2 j1

/-- BladeCauchy.v `reconstruction`. -/
theorem reconstruction (T : ℕ → ℕ → ℕ → ℕ → ℤ) (i1 j1 i2 j2 : ℕ) :
    2 * T i1 j1 i2 j2 = Psym T i1 j1 i2 j2 + Qalt T i1 j1 i2 j2 := by
  unfold Psym Qalt
  ring

/-- BladeCauchy.v `Psym_lon`. -/
theorem Psym_lon (T : ℕ → ℕ → ℕ → ℕ → ℤ) (i1 j1 i2 j2 : ℕ) :
    Psym T i1 j2 i2 j1 = Psym T i1 j1 i2 j2 := by
  unfold Psym
  ring

/-- BladeCauchy.v `Psym_lat`. -/
theorem Psym_lat (T : ℕ → ℕ → ℕ → ℕ → ℤ)
    (Tjoint : ∀ i1 j1 i2 j2, T i2 j2 i1 j1 = T i1 j1 i2 j2) (i1 j1 i2 j2 : ℕ) :
    Psym T i2 j1 i1 j2 = Psym T i1 j1 i2 j2 := by
  unfold Psym
  rw [Tjoint i1 j2 i2 j1, Tjoint i1 j1 i2 j2]
  ring

/-- BladeCauchy.v `Psym_both`. -/
theorem Psym_both (T : ℕ → ℕ → ℕ → ℕ → ℤ)
    (Tjoint : ∀ i1 j1 i2 j2, T i2 j2 i1 j1 = T i1 j1 i2 j2) (i1 j1 i2 j2 : ℕ) :
    Psym T i2 j2 i1 j1 = Psym T i1 j1 i2 j2 := by
  unfold Psym
  rw [Tjoint i1 j1 i2 j2, Tjoint i1 j2 i2 j1]

/-- BladeCauchy.v `Qalt_lon`. -/
theorem Qalt_lon (T : ℕ → ℕ → ℕ → ℕ → ℤ) (i1 j1 i2 j2 : ℕ) :
    Qalt T i1 j2 i2 j1 = -Qalt T i1 j1 i2 j2 := by
  unfold Qalt
  ring

/-- BladeCauchy.v `Qalt_lat`. -/
theorem Qalt_lat (T : ℕ → ℕ → ℕ → ℕ → ℤ)
    (Tjoint : ∀ i1 j1 i2 j2, T i2 j2 i1 j1 = T i1 j1 i2 j2) (i1 j1 i2 j2 : ℕ) :
    Qalt T i2 j1 i1 j2 = -Qalt T i1 j1 i2 j2 := by
  unfold Qalt
  rw [Tjoint i1 j2 i2 j1, Tjoint i1 j1 i2 j2]
  ring

/-- BladeCauchy.v `Qalt_both`. -/
theorem Qalt_both (T : ℕ → ℕ → ℕ → ℕ → ℤ)
    (Tjoint : ∀ i1 j1 i2 j2, T i2 j2 i1 j1 = T i1 j1 i2 j2) (i1 j1 i2 j2 : ℕ) :
    Qalt T i2 j2 i1 j1 = Qalt T i1 j1 i2 j2 := by
  unfold Qalt
  rw [Tjoint i1 j1 i2 j2, Tjoint i1 j2 i2 j1]

/-- BladeCauchy.v `Qalt_diag_lat`. -/
theorem Qalt_diag_lat (T : ℕ → ℕ → ℕ → ℕ → ℤ)
    (Tjoint : ∀ i1 j1 i2 j2, T i2 j2 i1 j1 = T i1 j1 i2 j2) (i j1 j2 : ℕ) :
    Qalt T i j1 i j2 = 0 := by
  have h := Qalt_lat T Tjoint i j1 i j2
  omega

/-- BladeCauchy.v `Qalt_diag_lon`. -/
theorem Qalt_diag_lon (T : ℕ → ℕ → ℕ → ℕ → ℤ) (i1 i2 j : ℕ) : Qalt T i1 j i2 j = 0 := by
  have h := Qalt_lon T i1 j i2 j
  omega

/-- BladeCauchy.v `qsign`: the sign of a pair for signed canonical access. -/
def qsign (a b : ℕ) : ℤ := if a < b then 1 else if b < a then -1 else 0

/-- BladeCauchy.v `qsign_lt`. -/
theorem qsign_lt (a b : ℕ) (h : a < b) : qsign a b = 1 := by
  simp [qsign, h]

/-- BladeCauchy.v `qsign_gt`. -/
theorem qsign_gt (a b : ℕ) (h : b < a) : qsign a b = -1 := by
  have h' : ¬ a < b := by omega
  simp [qsign, h, h']

/-- BladeCauchy.v `qsign_eq`. -/
theorem qsign_eq (a : ℕ) : qsign a a = 0 := by
  simp [qsign]

/-- BladeCauchy.v `cauchy_split_access`: the two per-dimension-canonical component stores
determine the joint tensor at every logical index. -/
theorem cauchy_split_access (T : ℕ → ℕ → ℕ → ℕ → ℤ)
    (Tjoint : ∀ i1 j1 i2 j2, T i2 j2 i1 j1 = T i1 j1 i2 j2) (i1 j1 i2 j2 : ℕ) :
    2 * T i1 j1 i2 j2 =
      Psym T (min i1 i2) (min j1 j2) (max i1 i2) (max j1 j2) +
        qsign i1 i2 * qsign j1 j2 * Qalt T (min i1 i2) (min j1 j2) (max i1 i2) (max j1 j2) := by
  rcases Nat.lt_trichotomy i1 i2 with hi | hi | hi <;>
    rcases Nat.lt_trichotomy j1 j2 with hj | hj | hj
  · rw [Nat.min_eq_left hi.le, Nat.max_eq_right hi.le, Nat.min_eq_left hj.le,
      Nat.max_eq_right hj.le, qsign_lt _ _ hi, qsign_lt _ _ hj, reconstruction T]
    ring
  · subst hj
    rw [Nat.min_eq_left hi.le, Nat.max_eq_right hi.le, Nat.min_self, Nat.max_self,
      qsign_lt _ _ hi, qsign_eq, reconstruction T, Qalt_diag_lon T i1 i2 j1]
    ring
  · rw [Nat.min_eq_left hi.le, Nat.max_eq_right hi.le, Nat.min_eq_right hj.le,
      Nat.max_eq_left hj.le, qsign_lt _ _ hi, qsign_gt _ _ hj, Psym_lon T i1 j1 i2 j2,
      Qalt_lon T i1 j1 i2 j2, reconstruction T]
    ring
  · subst hi
    rw [Nat.min_self, Nat.max_self, Nat.min_eq_left hj.le, Nat.max_eq_right hj.le, qsign_eq,
      qsign_lt _ _ hj, reconstruction T, Qalt_diag_lat T Tjoint i1 j1 j2]
    ring
  · subst hi
    subst hj
    rw [Nat.min_self, Nat.max_self, Nat.min_self, Nat.max_self, qsign_eq, qsign_eq,
      reconstruction T, Qalt_diag_lat T Tjoint i1 j1 j1]
    ring
  · subst hi
    rw [Nat.min_self, Nat.max_self, Nat.min_eq_right hj.le, Nat.max_eq_left hj.le, qsign_eq,
      qsign_gt _ _ hj, Psym_lon T i1 j1 i1 j2, reconstruction T,
      Qalt_diag_lat T Tjoint i1 j1 j2]
    ring
  · rw [Nat.min_eq_right hi.le, Nat.max_eq_left hi.le, Nat.min_eq_left hj.le,
      Nat.max_eq_right hj.le, qsign_gt _ _ hi, qsign_lt _ _ hj, Psym_lat T Tjoint i1 j1 i2 j2,
      Qalt_lat T Tjoint i1 j1 i2 j2, reconstruction T]
    ring
  · subst hj
    rw [Nat.min_eq_right hi.le, Nat.max_eq_left hi.le, Nat.min_self, Nat.max_self,
      qsign_gt _ _ hi, qsign_eq, Psym_lat T Tjoint i1 j1 i2 j1, reconstruction T,
      Qalt_diag_lon T i1 i2 j1]
    ring
  · rw [Nat.min_eq_right hi.le, Nat.max_eq_left hi.le, Nat.min_eq_right hj.le,
      Nat.max_eq_left hj.le, qsign_gt _ _ hi, qsign_gt _ _ hj, Psym_both T Tjoint i1 j1 i2 j2,
      Qalt_both T Tjoint i1 j1 i2 j2, reconstruction T]
    ring

/-- BladeCauchy.v `cauchy_cell_count`: cells of the `Psym` product store plus cells of the
`Qalt` product store is the joint multiset count (all sides times 4). -/
theorem cauchy_cell_count (L M : ℕ) :
    L * (L + 1) * (M * (M + 1)) + L * (L - 1) * (M * (M - 1)) = 2 * (L * M * (L * M + 1)) := by
  cases L with
  | zero => simp
  | succ L' =>
    cases M with
    | zero => simp
    | succ M' =>
      simp only [Nat.add_sub_cancel]
      ring

/-- BladeCauchy.v `cauchy_cells_3_3`: the 45 = 36 + 9 instance, with all three counts computed
from the enumerations. -/
theorem cauchy_cells_3_3 :
    (enum 2 0 3).length * (enum 2 0 3).length +
        (enumA (anti_heads 3) anti_step 2 0).length * (enumA (anti_heads 3) anti_step 2 0).length =
      (enum 2 0 9).length := by
  decide

end Blade.Cauchy
