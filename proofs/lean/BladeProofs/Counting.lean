module

public import Mathlib
public import BladeProofs.DMWF
public import BladeProofs.Binomial

@[expose] public section

/-!
# BladeCounting.v: the general counting theorem

For `d ≥ 2` dimensions of extents `n_j ≥ 2` and rank `r ≥ 2`,
`∏ |MS(n_j, r)| < |MS(∏ n_j, r)|`: per-dimension product storage has strictly fewer cells than
the joint space has distinct values.

Encoding: `repeat v k` is `List.replicate k v`, `list_prod` is `List.product`,
`fold_right Nat.mul 1` is `List.prod`, `Forall` is a bounded quantifier over membership.
The pigeonhole step is Mathlib's `List.Nodup.length_le_of_subset`.
-/

namespace Blade.Counting

open Blade.DMWF Blade.Binomial

/-- BladeCounting.v `canonical_repeat`. -/
theorem canonical_repeat : ∀ (k v l u : ℕ), l ≤ v → v < u →
    canonical k l u (List.replicate k v) := by
  intro k
  induction k with
  | zero => intro v l u _ _; trivial
  | succ k ih =>
    intro v l u hl hu
    exact ⟨⟨hl, hu⟩, ih v v u (Nat.le_refl v) hu⟩

/-- BladeCounting.v `enum_nonempty`. -/
theorem enum_nonempty (r n : ℕ) (h : 1 ≤ n) : List.replicate r 0 ∈ enum r 0 n :=
  enum_complete _ _ _ _ (canonical_repeat r 0 0 n (Nat.le_refl 0) h)

/-- BladeCounting.v `MS_pos`. -/
theorem MS_pos (r n : ℕ) (h : 1 ≤ n) : 1 ≤ (enum r 0 n).length :=
  List.length_pos_of_mem (enum_nonempty r n h)

/-- BladeCounting.v `fold_mul_pos`. -/
theorem fold_mul_pos (dims : List ℕ) (h : ∀ m ∈ dims, 1 ≤ m) : 1 ≤ dims.prod := by
  induction dims with
  | nil => simp
  | cons x l ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (h x (by simp)) (ih fun m hm => h m (by simp [hm]))

/-- BladeCounting.v `fold_mul_ge2`. -/
theorem fold_mul_ge2 (n : ℕ) (dims : List ℕ) (hn : 2 ≤ n) (hF : ∀ m ∈ dims, 2 ≤ m) :
    2 ≤ (n :: dims).prod := by
  have hp : 1 ≤ dims.prod := fold_mul_pos dims fun m hm => by have := hF m hm; omega
  rw [List.prod_cons]
  calc 2 = 2 * 1 := rfl
    _ ≤ n * dims.prod := Nat.mul_le_mul hn hp

/-- BladeCounting.v `zipe`: pointwise pairing of tuples under `e(x, y) = x * b + y`. -/
def zipe (b : ℕ) : List ℕ → List ℕ → List ℕ
  | x :: s, y :: t => (x * b + y) :: zipe b s t
  | _, _ => []

/-- BladeCounting.v `zipe_canonical`: canonical tuples pair to a canonical tuple. -/
theorem zipe_canonical (a b : ℕ) : ∀ (r ls lt : ℕ) (s t : List ℕ),
    canonical r ls a s → canonical r lt b t →
      canonical r (ls * b + lt) (a * b) (zipe b s t) := by
  intro r
  induction r with
  | zero =>
    intro ls lt s t hs ht
    cases s with
    | nil =>
      cases t with
      | nil => trivial
      | cons y t' => exact absurd ht (by simp [canonical])
    | cons x s' => exact absurd hs (by simp [canonical])
  | succ r ih =>
    intro ls lt s t hs ht
    cases s with
    | nil => exact absurd hs (by simp [canonical])
    | cons x s' =>
      cases t with
      | nil => exact absurd ht (by simp [canonical])
      | cons y t' =>
        obtain ⟨⟨hlx, hxa⟩, hs'⟩ := hs
        obtain ⟨⟨hly, hyb⟩, ht'⟩ := ht
        refine ⟨⟨Nat.add_le_add (Nat.mul_le_mul_right b hlx) hly, ?_⟩, ih x y s' t' hs' ht'⟩
        have hm : (x + 1) * b ≤ a * b := Nat.mul_le_mul_right b hxa
        rw [Nat.add_mul, Nat.one_mul] at hm
        omega

/-- BladeCounting.v `zipe_inj`: the pairing is injective on canonical pairs (Euclidean
uniqueness). -/
theorem zipe_inj (a b : ℕ) : ∀ (r ls lt ls' lt' : ℕ) (s t s2 t2 : List ℕ),
    canonical r ls a s → canonical r lt b t → canonical r ls' a s2 → canonical r lt' b t2 →
      zipe b s t = zipe b s2 t2 → s = s2 ∧ t = t2 := by
  intro r
  induction r with
  | zero =>
    intro ls lt ls' lt' s t s2 t2 hs ht hs2 ht2 _
    cases s with
    | cons x s' => exact absurd hs (by simp [canonical])
    | nil =>
      cases t with
      | cons y t' => exact absurd ht (by simp [canonical])
      | nil =>
        cases s2 with
        | cons x s' => exact absurd hs2 (by simp [canonical])
        | nil =>
          cases t2 with
          | cons y t' => exact absurd ht2 (by simp [canonical])
          | nil => exact ⟨rfl, rfl⟩
  | succ r ih =>
    intro ls lt ls' lt' s t s2 t2 hs ht hs2 ht2 e
    cases s with
    | nil => exact absurd hs (by simp [canonical])
    | cons x s' =>
      cases t with
      | nil => exact absurd ht (by simp [canonical])
      | cons y t' =>
        cases s2 with
        | nil => exact absurd hs2 (by simp [canonical])
        | cons x2 s2' =>
          cases t2 with
          | nil => exact absurd ht2 (by simp [canonical])
          | cons y2 t2' =>
            obtain ⟨⟨_, _⟩, hs'⟩ := hs
            obtain ⟨⟨_, hyb⟩, ht'⟩ := ht
            obtain ⟨⟨_, _⟩, hs2'⟩ := hs2
            obtain ⟨⟨_, hy2b⟩, ht2'⟩ := ht2
            simp only [zipe, List.cons.injEq] at e
            obtain ⟨e1, e2⟩ := e
            have ex : x = x2 := by
              rcases Nat.lt_trichotomy x x2 with h | h | h
              · have hm : (x + 1) * b ≤ x2 * b := Nat.mul_le_mul_right b h
                rw [Nat.add_mul, Nat.one_mul] at hm
                omega
              · exact h
              · have hm : (x2 + 1) * b ≤ x * b := Nat.mul_le_mul_right b h
                rw [Nat.add_mul, Nat.one_mul] at hm
                omega
            subst ex
            have ey : y = y2 := by omega
            subst ey
            obtain ⟨rfl, rfl⟩ := ih x y x y s' t' s2' t2' hs' ht' hs2' ht2' e2
            exact ⟨rfl, rfl⟩

/-- BladeCounting.v `witness_canonical`: the witness `1 :: b :: b :: ...` is canonical over
`[0, a * b)`. -/
theorem witness_canonical (a b : ℕ) (ha2 : 2 ≤ a) (hb2 : 2 ≤ b) (r'' : ℕ) :
    canonical (r'' + 2) 0 (a * b) (1 :: b :: List.replicate r'' b) := by
  have h1 : 2 * b ≤ a * b := Nat.mul_le_mul_right b ha2
  refine ⟨⟨Nat.zero_le _, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
  exact canonical_repeat r'' b b (a * b) (Nat.le_refl b) (by omega)

/-- BladeCounting.v `witness_not_in_image`: the witness is outside the image of the pairing;
its unique decode has second component beginning `1, 0`, which is not nondecreasing. -/
theorem witness_not_in_image (a b : ℕ) (hb2 : 2 ≤ b) (r'' : ℕ) (s t : List ℕ)
    (hs : canonical (r'' + 2) 0 a s) (ht : canonical (r'' + 2) 0 b t) :
    zipe b s t ≠ 1 :: b :: List.replicate r'' b := by
  intro e
  match s, hs with
  | [], hs => exact absurd hs (by simp [canonical])
  | [_], hs => exact absurd hs.2 (by simp [canonical])
  | x :: x2 :: s3, hs =>
    match t, ht with
    | [], ht => exact absurd ht (by simp [canonical])
    | [_], ht => exact absurd ht.2 (by simp [canonical])
    | y :: y2 :: t3, ht =>
      obtain ⟨⟨_, _⟩, ⟨hxx2, _⟩, _⟩ := hs
      obtain ⟨⟨_, hyb⟩, ⟨hyy2, hy2b⟩, _⟩ := ht
      simp only [zipe, List.cons.injEq] at e
      obtain ⟨e1, e2, _⟩ := e
      have hx0 : x = 0 := by
        rcases Nat.eq_zero_or_pos x with h | h
        · exact h
        · have hge : 1 * b ≤ x * b := Nat.mul_le_mul_right b h
          omega
      subst hx0
      have hy20 : y2 = 0 := by
        rcases Nat.eq_zero_or_pos x2 with h | h
        · subst h
          omega
        · have hge : 1 * b ≤ x2 * b := Nat.mul_le_mul_right b h
          omega
      omega

/-- BladeCounting.v `two_factor`: the two-factor core, by pigeonhole. -/
theorem two_factor (a b : ℕ) (ha2 : 2 ≤ a) (hb2 : 2 ≤ b) (r : ℕ) (hr : 2 ≤ r) :
    (enum r 0 a).length * (enum r 0 b).length < (enum r 0 (a * b)).length := by
  obtain ⟨r'', rfl⟩ : ∃ r'', r = r'' + 2 := ⟨r - 2, by omega⟩
  let w : List ℕ := 1 :: b :: List.replicate r'' b
  let img : List (List ℕ) :=
    (enum (r'' + 2) 0 a ×ˢ enum (r'' + 2) 0 b).map fun p => zipe b p.1 p.2
  have hincl : ∀ z ∈ img, z ∈ enum (r'' + 2) 0 (a * b) := by
    intro z hz
    obtain ⟨⟨s, t⟩, hp, rfl⟩ := List.mem_map.mp hz
    obtain ⟨hsm, htm⟩ := List.mem_product.mp hp
    have := zipe_canonical a b (r'' + 2) 0 0 s t (enum_sound _ _ _ _ hsm) (enum_sound _ _ _ _ htm)
    simp only [Nat.zero_mul, Nat.add_zero] at this
    exact enum_complete _ _ _ _ this
  have hnd : img.Nodup := by
    refine List.Nodup.map_on ?_ (List.Nodup.product (enum_NoDup _ _ _) (enum_NoDup _ _ _))
    rintro ⟨s, t⟩ hp ⟨s2, t2⟩ hq e
    obtain ⟨hs, ht⟩ := List.mem_product.mp hp
    obtain ⟨hs2, ht2⟩ := List.mem_product.mp hq
    obtain ⟨rfl, rfl⟩ := zipe_inj a b (r'' + 2) 0 0 0 0 s t s2 t2 (enum_sound _ _ _ _ hs)
      (enum_sound _ _ _ _ ht) (enum_sound _ _ _ _ hs2) (enum_sound _ _ _ _ ht2) e
    rfl
  have hw_in : w ∈ enum (r'' + 2) 0 (a * b) :=
    enum_complete _ _ _ _ (witness_canonical a b ha2 hb2 r'')
  have hw_out : w ∉ img := by
    intro hin
    obtain ⟨⟨s, t⟩, hp, ez⟩ := List.mem_map.mp hin
    obtain ⟨hsm, htm⟩ := List.mem_product.mp hp
    exact witness_not_in_image a b hb2 r'' s t (enum_sound _ _ _ _ hsm) (enum_sound _ _ _ _ htm) ez
  have hle : (w :: img).length ≤ (enum (r'' + 2) 0 (a * b)).length := by
    refine List.Nodup.length_le_of_subset (List.nodup_cons.mpr ⟨hw_out, hnd⟩) ?_
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hw_in
    · exact hincl z hz
  simp only [img, List.length_cons, List.length_map, List.length_product] at hle
  omega

/-- BladeCounting.v `counting_aux`. -/
theorem counting_aux (r : ℕ) (hr : 2 ≤ r) : ∀ (dims : List ℕ) (n1 : ℕ), 2 ≤ n1 →
    (∀ n ∈ dims, 2 ≤ n) → dims ≠ [] →
      ((n1 :: dims).map fun n => (enum r 0 n).length).prod <
        (enum r 0 (n1 :: dims).prod).length := by
  intro dims
  induction dims with
  | nil => intro n1 _ _ hne; exact absurd rfl hne
  | cons n2 dims ih =>
    intro n1 hn1 hF _
    have hn2 : 2 ≤ n2 := hF n2 (by simp)
    have hF' : ∀ n ∈ dims, 2 ≤ n := fun n hn => hF n (by simp [hn])
    cases dims with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one]
      exact two_factor n1 n2 hn1 hn2 r hr
    | cons n3 dims' =>
      have hb2 : 2 ≤ (n2 :: n3 :: dims').prod := fold_mul_ge2 n2 (n3 :: dims') hn2 hF'
      have step := ih n2 hn2 hF' (by simp)
      calc ((n1 :: n2 :: n3 :: dims').map fun n => (enum r 0 n).length).prod
          = (enum r 0 n1).length *
              ((n2 :: n3 :: dims').map fun n => (enum r 0 n).length).prod := by
            rw [List.map_cons, List.prod_cons]
        _ < (enum r 0 n1).length * (enum r 0 (n2 :: n3 :: dims').prod).length :=
            Nat.mul_lt_mul_of_pos_left step (MS_pos r n1 (by omega))
        _ < (enum r 0 (n1 * (n2 :: n3 :: dims').prod)).length :=
            two_factor n1 _ hn1 hb2 r hr
        _ = (enum r 0 (n1 :: n2 :: n3 :: dims').prod).length := by simp only [List.prod_cons]

/-- BladeCounting.v `counting_general`: the general counting theorem over the enumerations. -/
theorem counting_general (r : ℕ) (dims : List ℕ) (hr : 2 ≤ r) (hlen : 2 ≤ dims.length)
    (hF : ∀ n ∈ dims, 2 ≤ n) :
    (dims.map fun n => (enum r 0 n).length).prod < (enum r 0 dims.prod).length := by
  cases dims with
  | nil => simp at hlen
  | cons n1 dims =>
    refine counting_aux r hr dims n1 (hF n1 (by simp)) (fun n hn => hF n (by simp [hn])) ?_
    rintro rfl
    simp at hlen

/-- BladeCounting.v `counting_general_C`: the binomial form,
`∏ C(n_j + r - 1, r) < C(∏ n_j + r - 1, r)`. -/
theorem counting_general_C (r : ℕ) (dims : List ℕ) (hr : 2 ≤ r) (hlen : 2 ≤ dims.length)
    (hF : ∀ n ∈ dims, 2 ≤ n) :
    (dims.map fun n => C (n + r - 1) r).prod < C (dims.prod + r - 1) r := by
  have h := counting_general r dims hr hlen hF
  simp only [storage_cardinality] at h
  exact h

end Blade.Counting
