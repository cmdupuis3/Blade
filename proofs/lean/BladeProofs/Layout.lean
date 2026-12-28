module

public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Ring
public import BladeProofs.Basic

/-!
# BladeLayout.v: striding parity, the layout group `B_d`, and its four characters

A `d`-axis array has a layout: an assignment of its axes to memory levels with a per-axis
direction. The set of layouts is the hyperoctahedral group `B_d` of signed permutations. This
file has the group as data and its laws by computation (section 1), the `Z_2`-graded licence of
the `H/Stab` framework (2a), the classification of the characters of `B_2` and `B_3` as exactly
four (2b), the forward quotient by the direction flips (2c), direction as free gauge for a
commutative associative reduction (3), axis exchange under a declared symmetry (4), the
canonical schedule as an exact minimum over the licensed space (5), and the composition of
characters along a pipeline (6). As in the Rocq file, the irreducible-representation counts are
cited and only their arithmetic is proved, and nothing here is about cache hardware.

Encoding: `seq a n` is `List.range' a n` (`mmul`, which `BladeRelativeAction` imports, has
`List.range n` for `seq 0 n`); `nth i l d` is `l.getD i d`; `fold_right f a l` is `l.foldr f a`;
`forallb`, `existsb` are `List.all`, `List.any`; `flat_map` is `List.flatMap`; `combine` is
`List.zip`; `repeat x n` is `List.replicate n x`; `concat` is `List.flatten`; `nodup` is
`List.dedup` (both keep the last copy); `xorb` is `^^`; `Nat.odd n` is `n % 2 == 1`. The Rocq
file defines `bsp_dec`, `bb_dec` and `sd_dec` by hand; here they are Lean's `DecidableEq`
instances, and a Boolean test `if dec then true else false` is `decide`. Section variables are
explicit arguments, and a section hypothesis is an argument of the theorems that use it.
Computed pins are kernel computations (`decide +kernel`); the five
sweeps too large for the kernel (`b3_assoc`, the rank-4 closure, characters and non-conjugacy,
and `orbit_rep_is_stable`) are reduced to small ones by lemmas.
-/

@[expose] public section

namespace Blade.Layout

/-! ## 1. The layout group `B_d`, as data

A signed permutation is a pair `(s, e)`: `s.getD j 0` is the image of `j`, and `e.getD j false`
says that axis `j` is traversed in reverse. The law is the signed permutation matrix product. -/

abbrev bsp : Type := List ℕ × List Bool

def bcomp (g h : bsp) : bsp :=
  (h.1.map (fun k => g.1.getD k 0),
   (h.1.zip h.2).map (fun kf => (g.2.getD kf.1 false) ^^ kf.2))

def bid (d : ℕ) : bsp := (List.range' 0 d, List.replicate d false)

abbrev bsp_dec : DecidableEq bsp := inferInstance

def bsp_eqb (g h : bsp) : Bool := decide (g = h)

/-- BladeLayout.v `bsp_eqb_eq`. -/
theorem bsp_eqb_eq (g h : bsp) (H : bsp_eqb g h = true) : g = h := of_decide_eq_true H

/-- BladeLayout.v `in_of_existsb`. -/
theorem in_of_existsb (g : bsp) (l : List bsp) (H : l.any (bsp_eqb g) = true) : g ∈ l := by
  obtain ⟨x, hx, hb⟩ := List.any_eq_true.mp H
  rw [bsp_eqb_eq g x hb]
  exact hx

/-! ### The enumeration -/

def interleave (x : ℕ) : List ℕ → List (List ℕ)
  | [] => [[x]]
  | y :: l' => (x :: y :: l') :: (interleave x l').map (fun z => y :: z)

def permsOf : List ℕ → List (List ℕ)
  | [] => [[]]
  | x :: l' => (permsOf l').flatMap (interleave x)

/-- The Rocq enumeration is Mathlib's `List.permutations'`, in the same order. -/
theorem permsOf_eq_permutations' (l : List ℕ) : permsOf l = l.permutations' := by
  have h : ∀ (x : ℕ) (l : List ℕ), interleave x l = List.permutations'Aux x l := by
    intro x l
    induction l with
    | nil => rfl
    | cons y l ih => simp [interleave, List.permutations'Aux, ih]
  induction l with
  | nil => rfl
  | cons x l ih => simp [permsOf, List.permutations', ih, funext (h x)]

def bvecs : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (bvecs k).flatMap (fun v => [false :: v, true :: v])

def Bd (d : ℕ) : List bsp :=
  (permsOf (List.range' 0 d)).flatMap (fun s => (bvecs d).map (fun v => (s, v)))

/-! ### The orders -/

/-- BladeLayout.v `bd_orders`. -/
theorem bd_orders : [0, 1, 2, 3, 4].map (fun d => (Bd d).length) = [1, 2, 8, 48, 384] := by
  decide +kernel

/-- BladeLayout.v `bd_order_is_two_pow_times_factorial`. -/
theorem bd_order_is_two_pow_times_factorial :
    [0, 1, 2, 3, 4].map (fun d => (Bd d).length) =
      [0, 1, 2, 3, 4].map (fun d => 2 ^ d * Nat.factorial d) := by decide +kernel

/-- BladeLayout.v `bd2_order`. -/
theorem bd2_order : (Bd 2).length = 8 := by decide +kernel

/-- BladeLayout.v `bd3_order`. -/
theorem bd3_order : (Bd 3).length = 48 := by decide +kernel

/-- BladeLayout.v `bd4_order`. -/
theorem bd4_order : (Bd 4).length = 384 := by decide +kernel

/-! The enumerations are duplicate-free, so the lengths above are group orders. -/

/-- BladeLayout.v `bd2_nodup`. -/
theorem bd2_nodup : (Bd 2).dedup.length = 8 := by decide +kernel

/-- BladeLayout.v `bd3_nodup`. -/
theorem bd3_nodup : (Bd 3).dedup.length = 48 := by decide +kernel

/-- BladeLayout.v `bd4_nodup`. -/
theorem bd4_nodup : (Bd 4).dedup.length = 384 := by decide +kernel

/-! ### Well-formedness and the group laws, decidably -/

def is_bsp (d : ℕ) (g : bsp) : Bool :=
  g.1.length == d && g.2.length == d &&
    (List.range' 0 d).all (fun k => g.1.any (fun x => k == x))

/-- BladeLayout.v `bd_elements_are_signed_permutations`. -/
theorem bd_elements_are_signed_permutations :
    (Bd 2).all (is_bsp 2) = true ∧ (Bd 3).all (is_bsp 3) = true ∧
      (Bd 4).all (is_bsp 4) = true := by decide +kernel

def bd_closed (d : ℕ) : Bool :=
  (Bd d).all fun g => (Bd d).all fun h => (Bd d).any (bsp_eqb (bcomp g h))

def bd_has_inverses (d : ℕ) : Bool :=
  (Bd d).all fun g => (Bd d).any fun h => bsp_eqb (bcomp g h) (bid d)

def bd_identity (d : ℕ) : Bool :=
  (Bd d).any (bsp_eqb (bid d)) &&
    (Bd d).all fun g => bsp_eqb (bcomp (bid d) g) g && bsp_eqb (bcomp g (bid d)) g

/-- BladeLayout.v `b2_is_a_group`. -/
theorem b2_is_a_group :
    bd_closed 2 = true ∧ bd_has_inverses 2 = true ∧ bd_identity 2 = true := by decide +kernel

/-- BladeLayout.v `b3_is_a_group`. -/
theorem b3_is_a_group :
    bd_closed 3 = true ∧ bd_has_inverses 3 = true ∧ bd_identity 3 = true := by decide +kernel

def bd_assoc (d : ℕ) : Bool :=
  (Bd d).all fun g => (Bd d).all fun h => (Bd d).all fun k =>
    bsp_eqb (bcomp (bcomp g h) k) (bcomp g (bcomp h k))

/-- BladeLayout.v `b2_assoc`. -/
theorem b2_assoc : bd_assoc 2 = true := by decide +kernel

/-- The signed permutation product is associative wherever the entries of `k` are in range. -/
theorem bcomp_assoc_of (g h k : bsp) (Hlen : h.1.length = h.2.length)
    (Hk : ∀ j ∈ k.1, j < h.1.length) : bcomp (bcomp g h) k = bcomp g (bcomp h k) := by
  obtain ⟨a, b⟩ := k
  unfold bcomp
  refine Prod.ext ?_ ?_
  · simp only [List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have h1 := Hk j hj
    rw [List.getD_eq_getElem _ _ (by simpa using h1)]
    simp only [List.getElem_map, Function.comp_apply]
    rw [List.getD_eq_getElem h.1 _ h1]
  · simp only at Hk ⊢
    induction a generalizing b with
    | nil => rfl
    | cons j a ih =>
      cases b with
      | nil => rfl
      | cons x b =>
        have h1 := Hk j List.mem_cons_self
        have h2 : j < h.2.length := Hlen ▸ h1
        have ih' := ih b fun i hi => Hk i (List.mem_cons_of_mem _ hi)
        simp only [List.zip_cons_cons, List.map_cons, ih']
        rw [List.getD_eq_getElem _ _ (by simp [h1, h2]), List.getElem_map, List.getElem_zip,
          List.getD_eq_getElem h.1 _ h1, List.getD_eq_getElem h.2 _ h2, Bool.xor_assoc]

/-- BladeLayout.v `b3_assoc`, from `bcomp_assoc_of`: the direct sweep over `48^3` triples costs the
kernel gigabytes. -/
theorem b3_assoc : bd_assoc 3 = true := by
  have hw : ∀ g ∈ Bd 3, g.1.length = 3 ∧ g.2.length = 3 ∧ ∀ j ∈ g.1, j < 3 := by decide +kernel
  refine List.all_eq_true.mpr fun g _ => List.all_eq_true.mpr fun h Hh =>
    List.all_eq_true.mpr fun k Hk => ?_
  obtain ⟨h1, h2, _⟩ := hw h Hh
  exact decide_eq_true (bcomp_assoc_of g h k (h1.trans h2.symm)
    fun j hj => h1.symm ▸ (hw k Hk).2.2 j hj)

/-- BladeLayout.v `closed_of_check`. -/
theorem closed_of_check (d : ℕ) (H : bd_closed d = true) (a b : bsp) (Ha : a ∈ Bd d)
    (Hb : b ∈ Bd d) : bcomp a b ∈ Bd d :=
  in_of_existsb _ _ (List.all_eq_true.mp (List.all_eq_true.mp H a Ha) b Hb)

/-- BladeLayout.v `bcomp_closed_2`. -/
theorem bcomp_closed_2 (a b : bsp) (Ha : a ∈ Bd 2) (Hb : b ∈ Bd 2) : bcomp a b ∈ Bd 2 :=
  closed_of_check 2 b2_is_a_group.1 a b Ha Hb

/-- BladeLayout.v `bcomp_closed_3`. -/
theorem bcomp_closed_3 (a b : bsp) (Ha : a ∈ Bd 3) (Hb : b ∈ Bd 3) : bcomp a b ∈ Bd 3 :=
  closed_of_check 3 b3_is_a_group.1 a b Ha Hb

/-- BladeLayout.v `bid_in_2`. -/
theorem bid_in_2 : bid 2 ∈ Bd 2 := by decide +kernel

/-- BladeLayout.v `bid_in_3`. -/
theorem bid_in_3 : bid 3 ∈ Bd 3 := by decide +kernel

/-- BladeLayout.v `bid_idem_2`. -/
theorem bid_idem_2 : bcomp (bid 2) (bid 2) = bid 2 := by decide +kernel

/-- BladeLayout.v `bid_idem_3`. -/
theorem bid_idem_3 : bcomp (bid 3) (bid 3) = bid 3 := by decide +kernel

theorem mem_bvecs (d : ℕ) (v : List Bool) : v ∈ bvecs d ↔ v.length = d := by
  induction d generalizing v with
  | zero => simp [bvecs]
  | succ d ih =>
    simp only [bvecs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨w, hw, rfl | rfl⟩ <;> simp [(ih w).mp hw]
    · intro hv
      cases v with
      | nil => simp at hv
      | cons x v =>
        refine ⟨v, (ih v).mpr (by simpa using hv), ?_⟩
        cases x <;> simp

theorem mem_Bd (d : ℕ) (g : bsp) :
    g ∈ Bd d ↔ g.1 ∈ permsOf (List.range' 0 d) ∧ g.2.length = d := by
  obtain ⟨s, v⟩ := g
  simp [Bd, mem_bvecs]

/-- Closure at `d = 4`, from closure of the 24 permutations. -/
theorem bcomp_closed_4 (g h : bsp) (Hg : g ∈ Bd 4) (Hh : h ∈ Bd 4) : bcomp g h ∈ Bd 4 := by
  have hp : ∀ s ∈ permsOf (List.range' 0 4), ∀ t ∈ permsOf (List.range' 0 4),
      t.length = 4 ∧ t.map (fun k => s.getD k 0) ∈ permsOf (List.range' 0 4) := by
    decide +kernel
  rw [mem_Bd] at Hg Hh ⊢
  obtain ⟨h1, h2⟩ := hp g.1 Hg.1 h.1 Hh.1
  exact ⟨h2, by simp [bcomp, h1, Hh.2]⟩

/-- BladeLayout.v `b4_products_are_signed_permutations`. -/
theorem b4_products_are_signed_permutations :
    ((Bd 4).all fun g => (Bd 4).all fun h => is_bsp 4 (bcomp g h)) = true :=
  List.all_eq_true.mpr fun g Hg => List.all_eq_true.mpr fun h Hh =>
    List.all_eq_true.mp bd_elements_are_signed_permutations.2.2 _ (bcomp_closed_4 g h Hg Hh)

/-! ### The distinguished generators

`adjt d k` exchanges the memory levels `k` and `k + 1`; `flipgen d k` reverses axis `k` alone. -/

def adjt (d k : ℕ) : bsp :=
  ((List.range' 0 d).map (fun i => if i == k then k + 1 else if i == k + 1 then k else i),
   List.replicate d false)

def flipgen (d k : ℕ) : bsp :=
  (List.range' 0 d, (List.range' 0 d).map (fun i => i == k))

/-- BladeLayout.v `generators_are_in_B3`. -/
theorem generators_are_in_B3 :
    [adjt 3 0, adjt 3 1, flipgen 3 0, flipgen 3 1, flipgen 3 2].all
      (fun g => (Bd 3).any (bsp_eqb g)) = true := by decide +kernel

/-- BladeLayout.v `generators_are_in_B2`. -/
theorem generators_are_in_B2 :
    [adjt 2 0, flipgen 2 0, flipgen 2 1].all (fun g => (Bd 2).any (bsp_eqb g)) = true := by
  decide +kernel

/-- BladeLayout.v `generators_have_order_two`. -/
theorem generators_have_order_two :
    bsp_eqb (bcomp (adjt 3 0) (adjt 3 0)) (bid 3) = true ∧
      bsp_eqb (bcomp (flipgen 3 0) (flipgen 3 0)) (bid 3) = true ∧
      bsp_eqb (adjt 3 0) (flipgen 3 0) = false := by decide +kernel

def is_pure_flip (d : ℕ) (g : bsp) : Bool := decide (g.1 = List.range' 0 d)

/-- BladeLayout.v `flips_form_a_normal_subgroup_3`. -/
theorem flips_form_a_normal_subgroup_3 :
    ((Bd 3).all fun g => (Bd 3).all fun gi =>
      if bsp_eqb (bcomp g gi) (bid 3)
      then is_pure_flip 3 (bcomp (bcomp g (flipgen 3 0)) gi)
      else true) = true := by decide +kernel

/-! ## 2a. The `Z_2`-graded `H/Stab` licence

BladeLowering's output symmetry framework, with its two grant forms fused into one graded
predicate. The kernel `f` reads only positions below `r` (`Hext`); `neg` is an involution. -/

section GradedLicense

variable {T U Ix : Type}

def Out (f : (ℕ → T) → U) (B : ℕ → ℕ) (D : ℕ → Ix → T) (ix : ℕ → Ix) : U :=
  f (fun p => D (B p) (ix p))

def stabilizes (r : ℕ) (B : ℕ → ℕ) (s : ℕ → ℕ) : Prop := ∀ p, p < r → B (s p) = B p

def into_range (r : ℕ) (s : ℕ → ℕ) : Prop := ∀ p, p < r → s p < r

/-- The sign action of `Z_2` (written additively as `Bool`) on values. -/
def sgn (neg : U → U) (b : Bool) (x : U) : U := if b then neg x else x

/-- BladeLayout.v `sgn_xor`. -/
theorem sgn_xor (neg : U → U) (neg_involutive : ∀ x, neg (neg x) = x) (b1 b2 : Bool) (x : U) :
    sgn neg b1 (sgn neg b2 x) = sgn neg (b1 ^^ b2) x := by
  cases b1 <;> cases b2 <;> simp [sgn, neg_involutive]

/-- The graded grant: `b = false` is invariance, `b = true` is anti-invariance. -/
def graded_invariant (f : (ℕ → T) → U) (neg : U → U) (b : Bool) (s : ℕ → ℕ) : Prop :=
  ∀ v : ℕ → T, f (fun p => v (s p)) = sgn neg b (f v)

def licensed_with_sign (r : ℕ) (f : (ℕ → T) → U) (B : ℕ → ℕ) (neg : U → U) (b : Bool)
    (s : ℕ → ℕ) : Prop :=
  graded_invariant f neg b s ∧ stabilizes r B s

def invariant_under (f : (ℕ → T) → U) (s : ℕ → ℕ) : Prop :=
  ∀ v : ℕ → T, f (fun p => v (s p)) = f v

def antiinvariant_under (f : (ℕ → T) → U) (neg : U → U) (s : ℕ → ℕ) : Prop :=
  ∀ v : ℕ → T, f (fun p => v (s p)) = neg (f v)

/-- BladeLayout.v `grant_forms_exhausted`. -/
theorem grant_forms_exhausted (f : (ℕ → T) → U) (neg : U → U) (s : ℕ → ℕ) :
    (invariant_under f s ∨ antiinvariant_under f neg s) ↔ ∃ b, graded_invariant f neg b s := by
  constructor
  · rintro (Hi | Ha)
    · exact ⟨false, Hi⟩
    · exact ⟨true, Ha⟩
  · rintro ⟨b, Hb⟩
    cases b
    · exact Or.inl Hb
    · exact Or.inr Hb

/-- BladeLayout.v `graded_output_soundness`. BladeLowering's two soundness theorems are its two
grades. -/
theorem graded_output_soundness (r : ℕ) (f : (ℕ → T) → U)
    (Hext : ∀ v v' : ℕ → T, (∀ p, p < r → v p = v' p) → f v = f v')
    (B : ℕ → ℕ) (D : ℕ → Ix → T) (neg : U → U) (b : Bool) (s : ℕ → ℕ)
    (Hinv : graded_invariant f neg b s) (Hstab : stabilizes r B s) (ix : ℕ → Ix) :
    Out f B D (fun p => ix (s p)) = sgn neg b (Out f B D ix) := by
  unfold Out
  rw [Hext (fun p => D (B p) (ix (s p))) (fun p => D (B (s p)) (ix (s p)))
    (fun p hp => by simp only [Hstab p hp])]
  exact Hinv (fun q => D (B q) (ix q))

/-- BladeLayout.v `graded_output_soundness_invariant`. -/
theorem graded_output_soundness_invariant (r : ℕ) (f : (ℕ → T) → U)
    (Hext : ∀ v v' : ℕ → T, (∀ p, p < r → v p = v' p) → f v = f v')
    (B : ℕ → ℕ) (D : ℕ → Ix → T) (s : ℕ → ℕ)
    (Hi : invariant_under f s) (Hs : stabilizes r B s) (ix : ℕ → Ix) :
    Out f B D (fun p => ix (s p)) = Out f B D ix :=
  graded_output_soundness r f Hext B D id false s Hi Hs ix

/-- BladeLayout.v `graded_output_soundness_anti`. -/
theorem graded_output_soundness_anti (r : ℕ) (f : (ℕ → T) → U)
    (Hext : ∀ v v' : ℕ → T, (∀ p, p < r → v p = v' p) → f v = f v')
    (B : ℕ → ℕ) (D : ℕ → Ix → T) (neg : U → U) (s : ℕ → ℕ)
    (Ha : antiinvariant_under f neg s) (Hs : stabilizes r B s) (ix : ℕ → Ix) :
    Out f B D (fun p => ix (s p)) = neg (Out f B D ix) :=
  graded_output_soundness r f Hext B D neg true s Ha Hs ix

/-- BladeLayout.v `graded_invariant_compose`: signs compose by exclusive or. -/
theorem graded_invariant_compose (f : (ℕ → T) → U) (neg : U → U)
    (neg_involutive : ∀ x, neg (neg x) = x) (b1 b2 : Bool) (s t : ℕ → ℕ)
    (Hs : graded_invariant f neg b1 s) (Ht : graded_invariant f neg b2 t) :
    graded_invariant f neg (b1 ^^ b2) (fun p => t (s p)) := by
  intro v
  rw [Hs (fun q => v (t q)), Ht v]
  exact sgn_xor neg neg_involutive b1 b2 _

/-- BladeLayout.v `stabilizes_compose`. -/
theorem stabilizes_compose (r : ℕ) (B : ℕ → ℕ) (s t : ℕ → ℕ) (Hs : stabilizes r B s)
    (Ht : stabilizes r B t) (Hdom : into_range r s) : stabilizes r B (fun p => t (s p)) :=
  fun p hp => (Ht (s p) (Hdom p hp)).trans (Hs p hp)

/-- BladeLayout.v `graded_invariant_id`. -/
theorem graded_invariant_id (f : (ℕ → T) → U) (neg : U → U) :
    graded_invariant f neg false (fun p => p) := fun _ => rfl

/-- BladeLayout.v `stabilizes_id`. -/
theorem stabilizes_id (r : ℕ) (B : ℕ → ℕ) : stabilizes r B (fun p => p) := fun _ _ => rfl

/-- BladeLayout.v `licensed_id`. -/
theorem licensed_id (r : ℕ) (f : (ℕ → T) → U) (B : ℕ → ℕ) (neg : U → U) :
    licensed_with_sign r f B neg false (fun p => p) :=
  ⟨graded_invariant_id f neg, stabilizes_id r B⟩

/-- BladeLayout.v `licensed_compose`. -/
theorem licensed_compose (r : ℕ) (f : (ℕ → T) → U) (B : ℕ → ℕ) (neg : U → U)
    (neg_involutive : ∀ x, neg (neg x) = x) (b1 b2 : Bool) (s t : ℕ → ℕ)
    (H1 : licensed_with_sign r f B neg b1 s) (H2 : licensed_with_sign r f B neg b2 t)
    (Hdom : into_range r s) : licensed_with_sign r f B neg (b1 ^^ b2) (fun p => t (s p)) :=
  ⟨graded_invariant_compose f neg neg_involutive b1 b2 s t H1.1 H2.1,
    stabilizes_compose r B s t H1.2 H2.2 Hdom⟩

/-- BladeLayout.v `licensed_inv_inv`. -/
theorem licensed_inv_inv (r : ℕ) (f : (ℕ → T) → U) (B : ℕ → ℕ) (neg : U → U)
    (neg_involutive : ∀ x, neg (neg x) = x) (s t : ℕ → ℕ)
    (H1 : licensed_with_sign r f B neg false s) (H2 : licensed_with_sign r f B neg false t)
    (H3 : into_range r s) : licensed_with_sign r f B neg false (fun p => t (s p)) :=
  licensed_compose r f B neg neg_involutive false false s t H1 H2 H3

/-- BladeLayout.v `licensed_anti_anti`: two sign flips cancel. -/
theorem licensed_anti_anti (r : ℕ) (f : (ℕ → T) → U) (B : ℕ → ℕ) (neg : U → U)
    (neg_involutive : ∀ x, neg (neg x) = x) (s t : ℕ → ℕ)
    (H1 : licensed_with_sign r f B neg true s) (H2 : licensed_with_sign r f B neg true t)
    (H3 : into_range r s) : licensed_with_sign r f B neg false (fun p => t (s p)) :=
  licensed_compose r f B neg neg_involutive true true s t H1 H2 H3

/-- BladeLayout.v `licensed_anti_inv`. -/
theorem licensed_anti_inv (r : ℕ) (f : (ℕ → T) → U) (B : ℕ → ℕ) (neg : U → U)
    (neg_involutive : ∀ x, neg (neg x) = x) (s t : ℕ → ℕ)
    (H1 : licensed_with_sign r f B neg true s) (H2 : licensed_with_sign r f B neg false t)
    (H3 : into_range r s) : licensed_with_sign r f B neg true (fun p => t (s p)) :=
  licensed_compose r f B neg neg_involutive true false s t H1 H2 H3

/-- BladeLayout.v `licensed_inv_anti`. -/
theorem licensed_inv_anti (r : ℕ) (f : (ℕ → T) → U) (B : ℕ → ℕ) (neg : U → U)
    (neg_involutive : ∀ x, neg (neg x) = x) (s t : ℕ → ℕ)
    (H1 : licensed_with_sign r f B neg false s) (H2 : licensed_with_sign r f B neg true t)
    (H3 : into_range r s) : licensed_with_sign r f B neg true (fun p => t (s p)) :=
  licensed_compose r f B neg neg_involutive false true s t H1 H2 H3

/-- BladeLayout.v `sign_determined`: one value that `neg` moves makes the grade unique. -/
theorem sign_determined (f : (ℕ → T) → U) (neg : U → U) (b1 b2 : Bool) (s : ℕ → ℕ)
    (H1 : graded_invariant f neg b1 s) (H2 : graded_invariant f neg b2 s)
    (Hne : ∃ v : ℕ → T, f v ≠ neg (f v)) : b1 = b2 := by
  obtain ⟨v, Hv⟩ := Hne
  have h : sgn neg b1 (f v) = sgn neg b2 (f v) := (H1 v).symm.trans (H2 v)
  cases b1 <;> cases b2
  · rfl
  · exact absurd h Hv
  · exact absurd h.symm Hv
  · rfl

/-- BladeLayout.v `grading_vacuous_when_neg_trivial`. -/
theorem grading_vacuous_when_neg_trivial (f : (ℕ → T) → U) (neg : U → U)
    (Hn : ∀ x, neg x = x) (s : ℕ → ℕ) :
    invariant_under f s ↔ antiinvariant_under f neg s := by
  simp only [invariant_under, antiinvariant_under, Hn]

end GradedLicense

/-! ## 2b. How many such characters are there? Exactly four -/

def biff (x y : Bool) : Bool := if x then y else !y

/-- BladeLayout.v `biff_true`. -/
theorem biff_true (x y : Bool) (H : biff x y = true) : x = y := by
  revert H; cases x <;> cases y <;> decide

/-! ### The four candidate characters -/

def upairs (m : ℕ) : List (ℕ × ℕ) :=
  (List.range' 0 m).flatMap
    (fun i => (List.range' (i + 1) (m - (i + 1))).map (fun j => (i, j)))

/-- Inversions of the permutation part: their parity is the sign of the permutation. -/
def inv_count (s : List ℕ) : ℕ :=
  ((upairs s.length).filter (fun ij => decide (s.getD ij.2 0 < s.getD ij.1 0))).length

def chi_triv (_g : bsp) : Bool := false
def chi_perm (g : bsp) : Bool := inv_count g.1 % 2 == 1
def chi_flip (g : bsp) : Bool := g.2.foldr xor false
def chi_both (g : bsp) : Bool := chi_perm g ^^ chi_flip g

def four_chars : List (bsp → Bool) := [chi_triv, chi_perm, chi_flip, chi_both]

def is_character (d : ℕ) (chi : bsp → Bool) : Bool :=
  (Bd d).all fun g => (Bd d).all fun h => biff (chi (bcomp g h)) (chi g ^^ chi h)

/-- BladeLayout.v `chi_perm_on_generators`. -/
theorem chi_perm_on_generators :
    chi_perm (adjt 3 0) = true ∧ chi_perm (adjt 3 1) = true ∧
      chi_perm (bid 3) = false ∧ chi_perm (flipgen 3 0) = false := by decide +kernel

/-- BladeLayout.v `chi_flip_on_generators`. -/
theorem chi_flip_on_generators :
    chi_flip (flipgen 3 0) = true ∧ chi_flip (adjt 3 0) = false ∧
      chi_flip (bid 3) = false := by decide +kernel

/-! ### All four are characters, at `d = 2, 3` (rank 4 is below) -/

/-- BladeLayout.v `chi_triv_is_character_2`. -/
theorem chi_triv_is_character_2 : is_character 2 chi_triv = true := by decide +kernel

/-- BladeLayout.v `chi_perm_is_character_2`. -/
theorem chi_perm_is_character_2 : is_character 2 chi_perm = true := by decide +kernel

/-- BladeLayout.v `chi_flip_is_character_2`. -/
theorem chi_flip_is_character_2 : is_character 2 chi_flip = true := by decide +kernel

/-- BladeLayout.v `chi_both_is_character_2`. -/
theorem chi_both_is_character_2 : is_character 2 chi_both = true := by decide +kernel

/-- BladeLayout.v `chi_triv_is_character_3`. -/
theorem chi_triv_is_character_3 : is_character 3 chi_triv = true := by decide +kernel

/-- BladeLayout.v `chi_perm_is_character_3`. -/
theorem chi_perm_is_character_3 : is_character 3 chi_perm = true := by decide +kernel

/-- BladeLayout.v `chi_flip_is_character_3`. -/
theorem chi_flip_is_character_3 : is_character 3 chi_flip = true := by decide +kernel

/-- BladeLayout.v `chi_both_is_character_3`. -/
theorem chi_both_is_character_3 : is_character 3 chi_both = true := by decide +kernel

/-! ### Pairwise distinct, by their values on one transposition and one flip -/

abbrev bb_dec : DecidableEq (Bool × Bool) := inferInstance

def char_signature (d : ℕ) (chi : bsp → Bool) : Bool × Bool :=
  (chi (adjt d 0), chi (flipgen d 0))

/-- BladeLayout.v `four_characters_signatures_3`. -/
theorem four_characters_signatures_3 :
    four_chars.map (char_signature 3) =
      [(false, false), (true, false), (false, true), (true, true)] := by decide +kernel

/-- BladeLayout.v `four_characters_pairwise_distinct_3`. -/
theorem four_characters_pairwise_distinct_3 :
    (four_chars.map (char_signature 3)).dedup.length = 4 := by decide +kernel

/-- BladeLayout.v `four_characters_pairwise_distinct_2`. -/
theorem four_characters_pairwise_distinct_2 :
    (four_chars.map (char_signature 2)).dedup.length = 4 := by decide +kernel

/-- BladeLayout.v `four_characters_pairwise_distinct_4`. -/
theorem four_characters_pairwise_distinct_4 :
    (four_chars.map (char_signature 4)).dedup.length = 4 := by decide +kernel

/-! ### Generation, with words carried along -/

def wval (d : ℕ) (gens : List bsp) : List ℕ → bsp
  | [] => bid d
  | k :: w' => bcomp (gens.getD k (bid d)) (wval d gens w')

def absorb (acc : List (bsp × List ℕ)) : List (bsp × List ℕ) → List (bsp × List ℕ)
  | [] => acc
  | c :: cs =>
    if acc.any (fun p => bsp_eqb p.1 c.1) then absorb acc cs else absorb (acc ++ [c]) cs

def grow (d : ℕ) (gens : List bsp) (acc : List (bsp × List ℕ)) : List (bsp × List ℕ) :=
  absorb acc
    (acc.flatMap (fun p =>
      (List.range' 0 gens.length).map
        (fun k => (bcomp (gens.getD k (bid d)) p.1, k :: p.2))))

def gclose (d : ℕ) (gens : List bsp) : ℕ → List (bsp × List ℕ)
  | 0 => [(bid d, [])]
  | k + 1 => grow d gens (gclose d gens k)

def wtable_correct (d : ℕ) (gens : List bsp) (n : ℕ) : Bool :=
  (gclose d gens n).all (fun p => bsp_eqb (wval d gens p.2) p.1)

def wtable_covers (d : ℕ) (gens : List bsp) (n : ℕ) : Bool :=
  (Bd d).all (fun g => (gclose d gens n).any (fun p => bsp_eqb p.1 g))

/-! The Coxeter generating sets: all adjacent transpositions and one flip. -/

def gens2 : List bsp := [adjt 2 0, flipgen 2 0]
def gens3 : List bsp := [adjt 3 0, adjt 3 1, flipgen 3 0]

/-- BladeLayout.v `b2_generated_by_coxeter`. -/
theorem b2_generated_by_coxeter :
    wtable_correct 2 gens2 8 = true ∧ wtable_covers 2 gens2 8 = true := by decide +kernel

/-- BladeLayout.v `b3_generated_by_coxeter`. -/
theorem b3_generated_by_coxeter :
    wtable_correct 3 gens3 12 = true ∧ wtable_covers 3 gens3 12 = true := by decide +kernel

/-- BladeLayout.v `coxeter_closures_are_the_whole_group`. -/
theorem coxeter_closures_are_the_whole_group :
    (gclose 2 gens2 8).length = 8 ∧ (gclose 3 gens3 12).length = 48 := by decide +kernel

/-- BladeLayout.v `tau_phi_does_not_generate_b3`: one transposition and one flip are not enough
past `d = 2`. -/
theorem tau_phi_does_not_generate_b3 :
    wtable_covers 3 [adjt 3 0, flipgen 3 0] 12 = false := by decide +kernel

/-- BladeLayout.v `tau_phi_closure_is_eight_of_48`. -/
theorem tau_phi_closure_is_eight_of_48 :
    (gclose 3 [adjt 3 0, flipgen 3 0] 12).length = 8 ∧ (Bd 3).length = 48 := by decide +kernel

/-! ### Conjugacy of the generator classes -/

def conj_check (d : ℕ) (a b : bsp) : Bool :=
  (Bd d).any fun g => (Bd d).any fun gi =>
    bsp_eqb (bcomp g gi) (bid d) && bsp_eqb (bcomp (bcomp g a) gi) b

/-- BladeLayout.v `adjacent_transpositions_conjugate_3`. -/
theorem adjacent_transpositions_conjugate_3 : conj_check 3 (adjt 3 0) (adjt 3 1) = true := by
  decide +kernel

/-- BladeLayout.v `flips_conjugate_3`. -/
theorem flips_conjugate_3 :
    [0, 1, 2].all (fun k => conj_check 3 (flipgen 3 0) (flipgen 3 k)) = true := by
  decide +kernel

/-- BladeLayout.v `transposition_not_conjugate_to_flip_3`. -/
theorem transposition_not_conjugate_to_flip_3 :
    conj_check 3 (adjt 3 0) (flipgen 3 0) = false := by decide +kernel

/-- A witness settles `conj_check` without the search. -/
theorem conj_check_intro (d : ℕ) (a b g gi : bsp)
    (H : g ∈ Bd d ∧ gi ∈ Bd d ∧ bcomp g gi = bid d ∧ bcomp (bcomp g a) gi = b) :
    conj_check d a b = true :=
  List.any_eq_true.mpr ⟨g, H.1, List.any_eq_true.mpr ⟨gi, H.2.1, by simp [bsp_eqb, H.2.2]⟩⟩

/-- BladeLayout.v `adjacent_transpositions_conjugate_4`. -/
theorem adjacent_transpositions_conjugate_4 :
    [0, 1, 2].all (fun k => conj_check 4 (adjt 4 0) (adjt 4 k)) = true := by
  have h0 := conj_check_intro 4 (adjt 4 0) (adjt 4 0) (bid 4) (bid 4) (by decide +kernel)
  have h1 := conj_check_intro 4 (adjt 4 0) (adjt 4 1) ([1, 2, 0, 3], [false, false, false, false])
    ([2, 0, 1, 3], [false, false, false, false]) (by decide +kernel)
  have h2 := conj_check_intro 4 (adjt 4 0) (adjt 4 2) ([2, 3, 0, 1], [false, false, false, false])
    ([2, 3, 0, 1], [false, false, false, false]) (by decide +kernel)
  simp [h0, h1, h2]

/-- BladeLayout.v `flips_conjugate_4`. -/
theorem flips_conjugate_4 :
    [0, 1, 2, 3].all (fun k => conj_check 4 (flipgen 4 0) (flipgen 4 k)) = true := by
  have h0 := conj_check_intro 4 (flipgen 4 0) (flipgen 4 0) (bid 4) (bid 4) (by decide +kernel)
  have h1 := conj_check_intro 4 (flipgen 4 0) (flipgen 4 1)
    ([1, 0, 2, 3], [false, false, false, false])
    ([1, 0, 2, 3], [false, false, false, false]) (by decide +kernel)
  have h2 := conj_check_intro 4 (flipgen 4 0) (flipgen 4 2)
    ([2, 1, 0, 3], [false, false, false, false])
    ([2, 1, 0, 3], [false, false, false, false]) (by decide +kernel)
  have h3 := conj_check_intro 4 (flipgen 4 0) (flipgen 4 3)
    ([3, 1, 2, 0], [false, false, false, false])
    ([3, 1, 2, 0], [false, false, false, false]) (by decide +kernel)
  simp [h0, h1, h2, h3]

/-! ### The completeness argument -/

def is_hom (d : ℕ) (chi : bsp → Bool) : Prop :=
  ∀ a b, a ∈ Bd d → b ∈ Bd d → chi (bcomp a b) = (chi a ^^ chi b)

/-- BladeLayout.v `hom_of_check`. -/
theorem hom_of_check (d : ℕ) (chi : bsp → Bool) (H : is_character d chi = true) :
    is_hom d chi := fun a b Ha Hb =>
  biff_true _ _ (List.all_eq_true.mp (List.all_eq_true.mp H a Ha) b Hb)

/-- Rocq's `nth_in_or_default`. -/
theorem getD_mem_or_default {α : Type} (k : ℕ) (l : List α) (x : α) :
    l.getD k x ∈ l ∨ l.getD k x = x := by
  by_cases h : k < l.length
  · left; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
  · right; exact List.getD_eq_default _ _ (Nat.le_of_not_lt h)

section CharacterCompleteness

variable (d : ℕ)

/-- BladeLayout.v `char_bid`. -/
theorem char_bid (Hbid : bid d ∈ Bd d) (Hidem : bcomp (bid d) (bid d) = bid d)
    (chi : bsp → Bool) (H : is_hom d chi) : chi (bid d) = false := by
  have h := H _ _ Hbid Hbid
  rw [Hidem] at h
  revert h
  cases chi (bid d) <;> decide

/-- BladeLayout.v `conj_same`: a character is constant on conjugacy classes. -/
theorem conj_same (Hcl : ∀ a b, a ∈ Bd d → b ∈ Bd d → bcomp a b ∈ Bd d)
    (Hbid : bid d ∈ Bd d) (Hidem : bcomp (bid d) (bid d) = bid d)
    (chi : bsp → Bool) (g gi h : bsp) (Hh : is_hom d chi) (Hg : g ∈ Bd d) (Hgi : gi ∈ Bd d)
    (Hhh : h ∈ Bd d) (Hinv : bcomp g gi = bid d) :
    chi (bcomp (bcomp g h) gi) = chi h := by
  have hz : (chi g ^^ chi gi) = false := by
    rw [← Hh _ _ Hg Hgi, Hinv]; exact char_bid d Hbid Hidem chi Hh
  rw [Hh _ _ (Hcl _ _ Hg Hhh) Hgi, Hh _ _ Hg Hhh]
  revert hz
  cases chi g <;> cases chi gi <;> cases chi h <;> decide

/-- BladeLayout.v `conj_check_sound`. -/
theorem conj_check_sound (Hcl : ∀ a b, a ∈ Bd d → b ∈ Bd d → bcomp a b ∈ Bd d)
    (Hbid : bid d ∈ Bd d) (Hidem : bcomp (bid d) (bid d) = bid d)
    (chi : bsp → Bool) (a b : bsp) (Hh : is_hom d chi) (Ha : a ∈ Bd d)
    (Hc : conj_check d a b = true) : chi b = chi a := by
  obtain ⟨g, Hg, Hc⟩ := List.any_eq_true.mp Hc
  obtain ⟨gi, Hgi, Hc⟩ := List.any_eq_true.mp Hc
  rw [Bool.and_eq_true] at Hc
  rw [← bsp_eqb_eq _ _ Hc.2]
  exact conj_same d Hcl Hbid Hidem chi g gi a Hh Hg Hgi Ha (bsp_eqb_eq _ _ Hc.1)

/-- BladeLayout.v `wval_in_Bd`. -/
theorem wval_in_Bd (Hcl : ∀ a b, a ∈ Bd d → b ∈ Bd d → bcomp a b ∈ Bd d)
    (Hbid : bid d ∈ Bd d) (gens : List bsp) (w : List ℕ) (Hg : ∀ x, x ∈ gens → x ∈ Bd d) :
    wval d gens w ∈ Bd d := by
  induction w with
  | nil => exact Hbid
  | cons k w ih =>
    refine Hcl _ _ ?_ ih
    rcases getD_mem_or_default k gens (bid d) with h | h
    · exact Hg _ h
    · rw [h]; exact Hbid

/-- BladeLayout.v `hom_word`: a character of a word is the exclusive or of its characters of
the letters. -/
theorem hom_word (Hcl : ∀ a b, a ∈ Bd d → b ∈ Bd d → bcomp a b ∈ Bd d)
    (Hbid : bid d ∈ Bd d) (Hidem : bcomp (bid d) (bid d) = bid d)
    (gens : List bsp) (chi : bsp → Bool) (Hh : is_hom d chi)
    (Hg : ∀ x, x ∈ gens → x ∈ Bd d) (w : List ℕ) :
    chi (wval d gens w) = (w.map (fun k => chi (gens.getD k (bid d)))).foldr xor false := by
  induction w with
  | nil => exact char_bid d Hbid Hidem chi Hh
  | cons k w ih =>
    have hk : gens.getD k (bid d) ∈ Bd d := by
      rcases getD_mem_or_default k gens (bid d) with h | h
      · exact Hg _ h
      · rw [h]; exact Hbid
    rw [List.map_cons, List.foldr_cons, ← ih]
    exact Hh _ _ hk (wval_in_Bd d Hcl Hbid gens w Hg)

/-- BladeLayout.v `generated_by_gens`. -/
theorem generated_by_gens (gens : List bsp) (n : ℕ) (Hc : wtable_correct d gens n = true)
    (Hcov : wtable_covers d gens n = true) (g : bsp) (Hg : g ∈ Bd d) :
    ∃ w, wval d gens w = g := by
  obtain ⟨p, hp, hb⟩ := List.any_eq_true.mp (List.all_eq_true.mp Hcov g Hg)
  exact ⟨p.2, (bsp_eqb_eq _ _ (List.all_eq_true.mp Hc p hp)).trans (bsp_eqb_eq _ _ hb)⟩

/-- BladeLayout.v `char_determined`: two characters that agree on a generating set agree
everywhere. -/
theorem char_determined (Hcl : ∀ a b, a ∈ Bd d → b ∈ Bd d → bcomp a b ∈ Bd d)
    (Hbid : bid d ∈ Bd d) (Hidem : bcomp (bid d) (bid d) = bid d)
    (gens : List bsp) (n : ℕ) (chi1 chi2 : bsp → Bool) (Hh1 : is_hom d chi1)
    (Hh2 : is_hom d chi2) (Hgin : ∀ x, x ∈ gens → x ∈ Bd d)
    (Hagree : ∀ x, x ∈ gens → chi1 x = chi2 x) (Hc : wtable_correct d gens n = true)
    (Hcov : wtable_covers d gens n = true) (g : bsp) (Hg : g ∈ Bd d) : chi1 g = chi2 g := by
  obtain ⟨w, rfl⟩ := generated_by_gens d gens n Hc Hcov g Hg
  rw [hom_word d Hcl Hbid Hidem gens chi1 Hh1 Hgin w,
    hom_word d Hcl Hbid Hidem gens chi2 Hh2 Hgin w]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  rcases getD_mem_or_default k gens (bid d) with h | h
  · exact Hagree _ h
  · rw [h, char_bid d Hbid Hidem chi1 Hh1, char_bid d Hbid Hidem chi2 Hh2]

end CharacterCompleteness

/-! ### The rank-4 checks -/

theorem foldr_xor_zip (e : List Bool) (t : List ℕ) (v : List Bool) (H : t.length = v.length) :
    ((t.zip v).map (fun kf => (e.getD kf.1 false) ^^ kf.2)).foldr xor false =
      ((t.map (fun k => e.getD k false)).foldr xor false ^^ v.foldr xor false) := by
  induction t generalizing v with
  | nil => cases v with
    | nil => rfl
    | cons => simp at H
  | cons k t ih =>
    cases v with
    | nil => simp at H
    | cons x v =>
      simp only [List.zip_cons_cons, List.map_cons, List.foldr_cons, ih v (by simpa using H)]
      generalize e.getD k false = a
      generalize (t.map (fun k => e.getD k false)).foldr xor false = b
      generalize v.foldr xor false = c
      cases x <;> cases a <;> cases b <;> cases c <;> rfl

theorem chi_perm_hom_4 (g h : bsp) (Hg : g ∈ Bd 4) (Hh : h ∈ Bd 4) :
    chi_perm (bcomp g h) = (chi_perm g ^^ chi_perm h) := by
  have hp : ∀ s ∈ permsOf (List.range' 0 4), ∀ t ∈ permsOf (List.range' 0 4),
      chi_perm (t.map (fun k => s.getD k 0), []) = (chi_perm (s, []) ^^ chi_perm (t, [])) := by
    decide +kernel
  exact hp g.1 ((mem_Bd 4 g).mp Hg).1 h.1 ((mem_Bd 4 h).mp Hh).1

theorem chi_flip_hom_4 (g h : bsp) (Hg : g ∈ Bd 4) (Hh : h ∈ Bd 4) :
    chi_flip (bcomp g h) = (chi_flip g ^^ chi_flip h) := by
  have hp : ∀ t ∈ permsOf (List.range' 0 4), t.length = 4 ∧ ∀ e ∈ bvecs 4,
      (t.map (fun k => e.getD k false)).foldr xor false = e.foldr xor false := by
    decide +kernel
  rw [mem_Bd] at Hg Hh
  obtain ⟨h1, h2⟩ := hp h.1 Hh.1
  unfold chi_flip bcomp
  rw [foldr_xor_zip _ _ _ (h1.trans Hh.2.symm), h2 g.2 ((mem_bvecs 4 _).mpr Hg.2)]

/-- The converse of `hom_of_check`. -/
theorem check_of_hom (d : ℕ) (chi : bsp → Bool) (H : is_hom d chi) : is_character d chi = true :=
  List.all_eq_true.mpr fun g Hg => List.all_eq_true.mpr fun h Hh => by
    rw [H g h Hg Hh]
    cases (chi g ^^ chi h) <;> rfl

/-- BladeLayout.v `four_characters_are_characters_4`, from the 24 permutations and the 16 flip
vectors taken separately. -/
theorem four_characters_are_characters_4 :
    four_chars.all (is_character 4) = true := by
  have h1 : is_character 4 chi_perm = true := check_of_hom 4 _ chi_perm_hom_4
  have h2 : is_character 4 chi_flip = true := check_of_hom 4 _ chi_flip_hom_4
  have h3 : is_character 4 chi_both = true := check_of_hom 4 _ fun g h Hg Hh => by
    unfold chi_both
    rw [chi_perm_hom_4 g h Hg Hh, chi_flip_hom_4 g h Hg Hh, Bool.xor_assoc, Bool.xor_assoc,
      Bool.xor_left_comm (chi_perm h)]
  have h0 : is_character 4 chi_triv = true := check_of_hom 4 _ fun _ _ _ _ => rfl
  simp [four_chars, h0, h1, h2, h3]

/-- BladeLayout.v `transposition_not_conjugate_to_flip_4`: the permutation sign separates the two
classes. -/
theorem transposition_not_conjugate_to_flip_4 :
    conj_check 4 (adjt 4 0) (flipgen 4 0) = false := by
  rw [← Bool.not_eq_true]
  intro H
  exact absurd (conj_check_sound 4 bcomp_closed_4 (by decide +kernel) (by decide +kernel) chi_perm
    _ _ chi_perm_hom_4 (by decide +kernel) H) (by decide +kernel)

/-! ### Exactly four, at `d = 2` and `d = 3` -/

/-- BladeLayout.v `gens2_in_Bd`. -/
theorem gens2_in_Bd (x : bsp) (Hx : x ∈ gens2) : x ∈ Bd 2 := by
  have h : ∀ x ∈ gens2, x ∈ Bd 2 := by decide +kernel
  exact h x Hx

/-- BladeLayout.v `gens3_in_Bd`. -/
theorem gens3_in_Bd (x : bsp) (Hx : x ∈ gens3) : x ∈ Bd 3 := by
  have h : ∀ x ∈ gens3, x ∈ Bd 3 := by decide +kernel
  exact h x Hx

/-- BladeLayout.v `adjt30_in_Bd`. -/
theorem adjt30_in_Bd : adjt 3 0 ∈ Bd 3 := by decide +kernel

/-- The character with value `a` on transpositions and `b` on flips. -/
def chi_of (a b : Bool) (g : bsp) : Bool := (a && chi_perm g) ^^ (b && chi_flip g)

/-- BladeLayout.v `chi_of_is_one_of_four`. -/
theorem chi_of_is_one_of_four (a b : Bool) :
    ∃ c, c ∈ four_chars ∧ ∀ g, chi_of a b g = c g := by
  cases a <;> cases b
  · exact ⟨chi_triv, by simp [four_chars], fun g => by simp [chi_of, chi_triv]⟩
  · exact ⟨chi_flip, by simp [four_chars], fun g => by simp [chi_of]⟩
  · exact ⟨chi_perm, by simp [four_chars], fun g => by simp [chi_of]⟩
  · exact ⟨chi_both, by simp [four_chars], fun g => by simp [chi_of, chi_both]⟩

/-- BladeLayout.v `chi_of_is_character_2`. -/
theorem chi_of_is_character_2 (a b : Bool) : is_character 2 (chi_of a b) = true := by
  revert a b; decide +kernel

/-- BladeLayout.v `chi_of_is_character_3`. -/
theorem chi_of_is_character_3 (a b : Bool) : is_character 3 (chi_of a b) = true := by
  revert a b; decide +kernel

/-- BladeLayout.v `chi_of_gen_values_2`. -/
theorem chi_of_gen_values_2 (a b : Bool) :
    chi_of a b (adjt 2 0) = a ∧ chi_of a b (flipgen 2 0) = b := by
  revert a b; decide +kernel

/-- BladeLayout.v `chi_of_gen_values_3`. -/
theorem chi_of_gen_values_3 (a b : Bool) :
    chi_of a b (adjt 3 0) = a ∧ chi_of a b (adjt 3 1) = a ∧ chi_of a b (flipgen 3 0) = b := by
  revert a b; decide +kernel

/-- BladeLayout.v `b2_character_classified`. -/
theorem b2_character_classified (chi : bsp → Bool) (Hc : is_character 2 chi = true) (g : bsp)
    (Hg : g ∈ Bd 2) : chi g = chi_of (chi (adjt 2 0)) (chi (flipgen 2 0)) g := by
  obtain ⟨E1, E2⟩ := chi_of_gen_values_2 (chi (adjt 2 0)) (chi (flipgen 2 0))
  refine char_determined 2 bcomp_closed_2 bid_in_2 bid_idem_2 gens2 8 chi _
    (hom_of_check 2 _ Hc) (hom_of_check 2 _ (chi_of_is_character_2 _ _)) gens2_in_Bd ?_
    b2_generated_by_coxeter.1 b2_generated_by_coxeter.2 g Hg
  intro x Hx
  simp only [gens2, List.mem_cons, List.not_mem_nil, or_false] at Hx
  rcases Hx with rfl | rfl
  · exact E1.symm
  · exact E2.symm

/-- BladeLayout.v `b3_character_classified`: conjugacy pins the second adjacent transposition,
so two bits suffice. -/
theorem b3_character_classified (chi : bsp → Bool) (Hc : is_character 3 chi = true) (g : bsp)
    (Hg : g ∈ Bd 3) : chi g = chi_of (chi (adjt 3 0)) (chi (flipgen 3 0)) g := by
  have Hh := hom_of_check 3 _ Hc
  have Hcj : chi (adjt 3 1) = chi (adjt 3 0) :=
    conj_check_sound 3 bcomp_closed_3 bid_in_3 bid_idem_3 chi _ _ Hh adjt30_in_Bd
      adjacent_transpositions_conjugate_3
  obtain ⟨E1, E2, E3⟩ := chi_of_gen_values_3 (chi (adjt 3 0)) (chi (flipgen 3 0))
  refine char_determined 3 bcomp_closed_3 bid_in_3 bid_idem_3 gens3 12 chi _
    Hh (hom_of_check 3 _ (chi_of_is_character_3 _ _)) gens3_in_Bd ?_
    b3_generated_by_coxeter.1 b3_generated_by_coxeter.2 g Hg
  intro x Hx
  simp only [gens3, List.mem_cons, List.not_mem_nil, or_false] at Hx
  rcases Hx with rfl | rfl | rfl
  · exact E1.symm
  · exact Hcj.trans E2.symm
  · exact E3.symm

/-- BladeLayout.v `b2_character_is_one_of_four`. -/
theorem b2_character_is_one_of_four (chi : bsp → Bool) (Hc : is_character 2 chi = true) :
    ∃ c, c ∈ four_chars ∧ ∀ g, g ∈ Bd 2 → chi g = c g := by
  obtain ⟨c, Hin, He⟩ := chi_of_is_one_of_four (chi (adjt 2 0)) (chi (flipgen 2 0))
  exact ⟨c, Hin, fun g Hg => (b2_character_classified chi Hc g Hg).trans (He g)⟩

/-- BladeLayout.v `b3_character_is_one_of_four`. -/
theorem b3_character_is_one_of_four (chi : bsp → Bool) (Hc : is_character 3 chi = true) :
    ∃ c, c ∈ four_chars ∧ ∀ g, g ∈ Bd 3 → chi g = c g := by
  obtain ⟨c, Hin, He⟩ := chi_of_is_one_of_four (chi (adjt 3 0)) (chi (flipgen 3 0))
  exact ⟨c, Hin, fun g Hg => (b3_character_classified chi Hc g Hg).trans (He g)⟩

/-! ## 2c. The forward quotient `B_d / Z_2^d`, and which characters survive

The pure-flip subgroup is always licensed, so canonical form fixes every direction to forward.
The quotient has `d!` cosets, and exactly the two characters that are trivial on the flips
descend to it: the trivial character and the permutation sign, Blade's `SymIdx` and
`AntisymIdx`. -/

def lic_group (d : ℕ) (GS : List (List ℕ)) : List bsp :=
  GS.flatMap (fun s => (bvecs d).map (fun v => (s, v)))

def zflips (d : ℕ) : List bsp := lic_group d [List.range' 0 d]

/-- BladeLayout.v `zflips_orders`. -/
theorem zflips_orders : [2, 3, 4].map (fun d => (zflips d).length) = [4, 8, 16] := by
  decide +kernel

/-- BladeLayout.v `zflips_is_a_subgroup_3`. -/
theorem zflips_is_a_subgroup_3 :
    ((zflips 3).all fun z => (Bd 3).any (bsp_eqb z)) = true ∧
      ((zflips 3).all fun z => (zflips 3).all fun w =>
        (zflips 3).any (bsp_eqb (bcomp z w))) = true := by decide +kernel

/-- BladeLayout.v `zflips_normal_2`. -/
theorem zflips_normal_2 :
    ((Bd 2).all fun g => (Bd 2).all fun gi =>
      if bsp_eqb (bcomp g gi) (bid 2)
      then (zflips 2).all fun z => is_pure_flip 2 (bcomp (bcomp g z) gi)
      else true) = true := by decide +kernel

/-- BladeLayout.v `zflips_normal_3`. -/
theorem zflips_normal_3 :
    ((Bd 3).all fun g => (Bd 3).all fun gi =>
      if bsp_eqb (bcomp g gi) (bid 3)
      then (zflips 3).all fun z => is_pure_flip 3 (bcomp (bcomp g z) gi)
      else true) = true := by decide +kernel

/-! ### Orbits of a licensed subgroup, named by their lexicographically least element -/

def lex_le_nat : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: a', y :: b' =>
    if x < y then true else if x == y then lex_le_nat a' b' else false

def bkey (g : bsp) : List ℕ := g.1 ++ g.2.map (fun b => if b then 1 else 0)

def bmin (g h : bsp) : bsp := if lex_le_nat (bkey g) (bkey h) then g else h

def orbit_rep (H : List bsp) (g : bsp) : bsp := (H.map (fun h => bcomp h g)).foldr bmin g

def num_orbits (d : ℕ) (H : List bsp) : ℕ := ((Bd d).map (orbit_rep H)).dedup.length

/-- The representative is constant on orbits, so `num_orbits` counts orbits. -/
def orbit_rep_stable (d : ℕ) (H : List bsp) : Bool :=
  (Bd d).all fun g => H.all fun h => bsp_eqb (orbit_rep H (bcomp h g)) (orbit_rep H g)

/-- A closed form `c` of the representative reduces stability to `c`. -/
theorem orbit_rep_stable_of (d : ℕ) (H : List bsp) (c : bsp → bsp)
    (Hcl : ∀ g h, g ∈ Bd d → h ∈ Bd d → bcomp g h ∈ Bd d) (HH : ∀ h ∈ H, h ∈ Bd d)
    (Hc : ∀ g ∈ Bd d, orbit_rep H g = c g)
    (Hs : ∀ g ∈ Bd d, ∀ h ∈ H, c (bcomp h g) = c g) : orbit_rep_stable d H = true :=
  List.all_eq_true.mpr fun g Hg => List.all_eq_true.mpr fun h Hh => decide_eq_true (by
    rw [Hc _ (Hcl h g (HH h Hh) Hg), Hc g Hg, Hs g Hg h Hh])

/-- BladeLayout.v `orbit_rep_is_stable`. -/
theorem orbit_rep_is_stable :
    orbit_rep_stable 2 (zflips 2) = true ∧
      orbit_rep_stable 3 (zflips 3) = true ∧
      orbit_rep_stable 4 (zflips 4) = true ∧
      orbit_rep_stable 2 (lic_group 2 (permsOf (List.range' 0 2))) = true ∧
      orbit_rep_stable 3 (lic_group 3 (permsOf (List.range' 0 3))) = true ∧
      orbit_rep_stable 3 (lic_group 3 [[0, 1, 2], [1, 0, 2]]) = true :=
  ⟨by decide +kernel, by decide +kernel,
    orbit_rep_stable_of 4 _ (fun g => (g.1, List.replicate 4 false)) bcomp_closed_4
      (by decide +kernel) (by decide +kernel) (by decide +kernel),
    by decide +kernel,
    orbit_rep_stable_of 3 _ (fun _ => bid 3) bcomp_closed_3 (by decide +kernel)
      (by decide +kernel) (fun _ _ _ _ => rfl),
    orbit_rep_stable_of 3 _ (fun g =>
        let t := g.1.map (fun k => [1, 0, 2].getD k 0)
        (if lex_le_nat g.1 t then g.1 else t, List.replicate 3 false)) bcomp_closed_3
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- BladeLayout.v `quotient_coset_count`: `d!` cosets at `d = 2, 3, 4`. -/
theorem quotient_coset_count :
    num_orbits 2 (zflips 2) = 2 ∧ num_orbits 3 (zflips 3) = 6 ∧ num_orbits 4 (zflips 4) = 24 := by
  decide +kernel

/-- BladeLayout.v `ruleout_no_declaration`: direction alone cuts the search space by `2^d`. -/
theorem ruleout_no_declaration :
    ((Bd 2).length = 8 ∧ num_orbits 2 (zflips 2) = 2) ∧
      ((Bd 3).length = 48 ∧ num_orbits 3 (zflips 3) = 6) ∧
      ((Bd 4).length = 384 ∧ num_orbits 4 (zflips 4) = 24) :=
  ⟨⟨bd2_order, quotient_coset_count.1⟩, ⟨bd3_order, quotient_coset_count.2.1⟩,
    ⟨bd4_order, quotient_coset_count.2.2⟩⟩

/-- BladeLayout.v `ruleout_full_symmetry`. -/
theorem ruleout_full_symmetry :
    num_orbits 2 (lic_group 2 (permsOf (List.range' 0 2))) = 1 ∧
      num_orbits 3 (lic_group 3 (permsOf (List.range' 0 3))) = 1 := by decide +kernel

/-- BladeLayout.v `ruleout_partial_symmetry_3`. -/
theorem ruleout_partial_symmetry_3 :
    num_orbits 3 (lic_group 3 [[0, 1, 2], [1, 0, 2]]) = 3 := by decide +kernel

/-! ### Which characters descend to the forward quotient -/

def descends (d : ℕ) (chi : bsp → Bool) : Bool := (zflips d).all (fun z => !(chi z))

/-- BladeLayout.v `which_characters_descend`. -/
theorem which_characters_descend :
    four_chars.map (descends 2) = [true, true, false, false] ∧
      four_chars.map (descends 3) = [true, true, false, false] := by decide +kernel

/-- BladeLayout.v `exactly_two_characters_descend`. -/
theorem exactly_two_characters_descend :
    (four_chars.filter (descends 2)).length = 2 ∧
      (four_chars.filter (descends 3)).length = 2 := by decide +kernel

/-- BladeLayout.v `survivors_are_sym_and_antisym`. -/
theorem survivors_are_sym_and_antisym :
    descends 3 chi_triv = true ∧ descends 3 chi_perm = true ∧
      chi_triv (adjt 3 0) = false ∧ chi_perm (adjt 3 0) = true := by decide +kernel

/-- BladeLayout.v `non_survivors_are_flip_signs`. -/
theorem non_survivors_are_flip_signs :
    (zflips 3).any chi_flip = true ∧ (zflips 3).any chi_both = true := by decide +kernel

/-! ### The counting contrast -/

def partsF : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => []
  | fu + 1, m, k =>
    match m with
    | 0 => [[]]
    | m' + 1 =>
      (List.range' 1 k).flatMap
        (fun j => if j ≤ min (m' + 1) k then (partsF fu (m' + 1 - j) j).map (List.cons j) else [])

def pcount (m : ℕ) : ℕ := (partsF (m + 1) m m).length

def bipart (d : ℕ) : ℕ :=
  ((List.range' 0 (d + 1)).map (fun k => pcount k * pcount (d - k))).foldr (· + ·) 0

/-- BladeLayout.v `partition_numbers`. -/
theorem partition_numbers :
    [0, 1, 2, 3, 4, 5, 6].map pcount = [1, 1, 2, 3, 5, 7, 11] := by decide +kernel

/-- BladeLayout.v `partition_counts`: the number of irreducible representations of `S_d`. -/
theorem partition_counts :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map pcount = [1, 2, 3, 5, 7, 11, 15, 22, 30, 42] := by
  decide +kernel

/-- BladeLayout.v `irrep_count_of_Sd_exceeds_character_count`. -/
theorem irrep_count_of_Sd_exceeds_character_count :
    [3, 4, 5, 6, 7, 8, 9, 10].all (fun d => decide (2 < pcount d)) = true := by decide +kernel

/-- BladeLayout.v `bipartition_counts`: the number of irreducible representations of `B_d`. -/
theorem bipartition_counts :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map bipart =
      [2, 5, 10, 20, 36, 65, 110, 185, 300, 481] := by decide +kernel

/-- BladeLayout.v `irrep_count_of_Bd_exceeds_character_count`. -/
theorem irrep_count_of_Bd_exceeds_character_count :
    [2, 3, 4, 5, 6, 7, 8, 9, 10].all (fun d => decide (4 < bipart d)) = true := by
  decide +kernel

/-- BladeLayout.v `d1_degeneracy`: at `d = 1` there is no transposition and two of the four
characters collapse. -/
theorem d1_degeneracy :
    (Bd 1).length = 2 ∧
      (Bd 1).all (fun g => biff (chi_perm g) (chi_triv g)) = true ∧
      (Bd 1).all (fun g => biff (chi_both g) (chi_flip g)) = true ∧
      bipart 1 = 2 ∧ pcount 1 = 1 := by decide +kernel

/-! ## 3. Direction is free gauge, and exactly when it is -/

section ReversalLicense

variable {A : Type} (op : A → A → A)

/-- BladeLayout.v `op_left_swap`. -/
theorem op_left_swap (op_comm : ∀ x y, op x y = op y x)
    (op_assoc : ∀ x y z, op x (op y z) = op (op x y) z) (x y z : A) :
    op y (op x z) = op x (op y z) := by
  rw [op_assoc, op_comm y x, ← op_assoc]

/-- BladeLayout.v `fold_pull`. -/
theorem fold_pull (op_comm : ∀ x y, op x y = op y x)
    (op_assoc : ∀ x y z, op x (op y z) = op (op x y) z) (x a : A) (m : List A) :
    m.foldr op (op x a) = op x (m.foldr op a) := by
  induction m with
  | nil => rfl
  | cons y m ih => rw [List.foldr_cons, ih, List.foldr_cons, op_left_swap op op_comm op_assoc]

/-- BladeLayout.v `fold_right_rev`, from Mathlib's `List.Perm.foldr_eq`. -/
theorem fold_right_rev (op_comm : ∀ x y, op x y = op y x)
    (op_assoc : ∀ x y z, op x (op y z) = op (op x y) z) (a : A) (l : List A) :
    l.reverse.foldr op a = l.foldr op a :=
  have : LeftCommutative op := ⟨fun x y z => op_left_swap op op_comm op_assoc y x z⟩
  l.reverse_perm.foldr_eq a

end ReversalLicense

def reduce_fwd (op : ℕ → ℕ → ℕ) (a n : ℕ) (g : ℕ → ℕ) : ℕ :=
  ((List.range' 0 n).map g).foldr op a

def reduce_bwd (op : ℕ → ℕ → ℕ) (a n : ℕ) (g : ℕ → ℕ) : ℕ :=
  ((List.range' 0 n).reverse.map g).foldr op a

/-- BladeLayout.v `direction_is_free_gauge`. -/
theorem direction_is_free_gauge (op : ℕ → ℕ → ℕ) (a n : ℕ) (g : ℕ → ℕ)
    (Hc : ∀ x y, op x y = op y x) (Ha : ∀ x y z, op x (op y z) = op (op x y) z) :
    reduce_bwd op a n g = reduce_fwd op a n g := by
  unfold reduce_bwd reduce_fwd
  rw [List.map_reverse]
  exact fold_right_rev op Hc Ha a _

/-- Associative but not commutative. -/
def takefst (x _y : ℕ) : ℕ := x

/-- BladeLayout.v `takefst_assoc`. -/
theorem takefst_assoc (x y z : ℕ) : takefst x (takefst y z) = takefst (takefst x y) z := rfl

/-- BladeLayout.v `assoc_alone_does_not_free_direction`. -/
theorem assoc_alone_does_not_free_direction :
    reduce_bwd takefst 0 3 Nat.succ ≠ reduce_fwd takefst 0 3 Nat.succ := by decide

/-- Commutative but not associative. -/
def mulinc (x y : ℕ) : ℕ := x * y + 1

/-- BladeLayout.v `mulinc_comm`. -/
theorem mulinc_comm (x y : ℕ) : mulinc x y = mulinc y x := by
  unfold mulinc; rw [Nat.mul_comm]

/-- BladeLayout.v `comm_alone_does_not_free_direction`. -/
theorem comm_alone_does_not_free_direction :
    reduce_bwd mulinc 0 3 Nat.succ ≠ reduce_fwd mulinc 0 3 Nat.succ := by decide

/-- BladeLayout.v `subtraction_pins_direction`. -/
theorem subtraction_pins_direction :
    [1, 2, 3].foldr Nat.sub 0 ≠ [1, 2, 3].reverse.foldr Nat.sub 0 := by decide

/-! ## 4. Axis exchange is a semantic move, gated by declared symmetry -/

def zsum (l : List ℤ) : ℤ := l.foldr (· + ·) 0

def mmul (n : ℕ) (A B : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  zsum ((List.range n).map (fun k => A i k * B k j))

def mtr (A : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ := A j i

def zsgn (b : Bool) (x : ℤ) : ℤ := if b then -x else x

/-- BladeLayout.v `zsum_ext`. -/
theorem zsum_ext (f g : ℕ → ℤ) (l : List ℕ) (H : ∀ k, f k = g k) :
    zsum (l.map f) = zsum (l.map g) := by
  rw [show f = g from funext H]

/-- BladeLayout.v `zsum_opp`. -/
theorem zsum_opp (f : ℕ → ℤ) (l : List ℕ) :
    zsum (l.map (fun k => -(f k))) = -(zsum (l.map f)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, zsum, List.foldr_cons] at ih ⊢
    rw [ih]; ring

/-- BladeLayout.v `transpose_preserves_when_symmetric`. -/
theorem transpose_preserves_when_symmetric (A : ℕ → ℕ → ℤ) (H : ∀ i j, A j i = A i j)
    (i j : ℕ) : mtr A i j = A i j := H i j

/-- BladeLayout.v `transpose_negates_when_antisymmetric`. -/
theorem transpose_negates_when_antisymmetric (A : ℕ → ℕ → ℤ) (H : ∀ i j, A j i = -(A i j))
    (i j : ℕ) : mtr A i j = -(A i j) := H i j

def ztab (rows : List (List ℤ)) (i j : ℕ) : ℤ := (rows.getD i []).getD j 0

def Agen : ℕ → ℕ → ℤ := ztab [[1, 2], [3, 4]]

/-- BladeLayout.v `transpose_changes_value_without_declaration`. -/
theorem transpose_changes_value_without_declaration :
    mtr Agen 0 1 ≠ Agen 0 1 ∧ mtr Agen 0 1 ≠ -(Agen 0 1) := by decide +kernel

/-! ### The licensed index group acting on a reference's axis order -/

def apply_perm (p c : List ℕ) : List ℕ := p.map (fun k => c.getD k 0)

def lst_eqb (a b : List ℕ) : Bool := decide (a = b)

def ref_orbit (G : List (List ℕ)) (r : List ℕ) : List (List ℕ) :=
  (G.map (fun g => apply_perm g r)).dedup

def trivG (d : ℕ) : List (List ℕ) := [List.range' 0 d]
def symG2 : List (List ℕ) := [[0, 1], [1, 0]]
def symG3_01 : List (List ℕ) := [[0, 1, 2], [1, 0, 2]]

/-- BladeLayout.v `orbit_computations`. -/
theorem orbit_computations :
    ref_orbit (trivG 2) [0, 1] = [[0, 1]] ∧
      ref_orbit symG2 [0, 1] = [[0, 1], [1, 0]] ∧
      ref_orbit symG3_01 [0, 1, 2] = [[0, 1, 2], [1, 0, 2]] ∧
      ref_orbit (permsOf (List.range' 0 3)) [0, 1, 2] =
        [[0, 1, 2], [1, 0, 2], [1, 2, 0], [0, 2, 1], [2, 0, 1], [2, 1, 0]] := by decide +kernel

/-! ## 5. Canonical form: the guarantee

A reference is a list of loop names in memory-axis order; a schedule is a loop order. The cost of
a reference is the number of inversions between the two (Kendall tau), and the total cost is the
sum over references. The licensed space is every combination of licensed moves, one per
reference, crossed with every loop order. It is enumerated exhaustively, so the minimum is
exact. -/

def posn (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: l' => if x == y then 0 else posn x l' + 1

def kendall (r lo : List ℕ) : ℕ :=
  ((upairs r.length).filter
    (fun ij => decide (posn (r.getD ij.2 0) lo < posn (r.getD ij.1 0) lo))).length

def total_cost (refs : List (List ℕ)) (lo : List ℕ) : ℕ :=
  (refs.map (fun r => kendall r lo)).foldr (· + ·) 0

/-- BladeLayout.v `upairs_spec`. -/
theorem upairs_spec (m i j : ℕ) (H : (i, j) ∈ upairs m) : i < j ∧ j < m := by
  simp only [upairs, List.mem_flatMap, List.mem_map, List.mem_range'_1, Prod.mk.injEq] at H
  obtain ⟨a, ha, b, hb, rfl, rfl⟩ := H
  omega

/-- BladeLayout.v `posn_nth`. -/
theorem posn_nth (l : List ℕ) (q : ℕ) (Hnd : l.Nodup) (Hq : q < l.length) :
    posn (l.getD q 0) l = q := by
  induction l generalizing q with
  | nil => simp at Hq
  | cons x l ih =>
    obtain ⟨Hx, Hnd'⟩ := List.nodup_cons.mp Hnd
    cases q with
    | zero => simp [posn]
    | succ q =>
      have hq : q < l.length := by simpa using Hq
      have hne : l.getD q 0 ≠ x := by
        intro e
        apply Hx
        rw [← e, List.getD_eq_getElem _ _ hq]
        exact List.getElem_mem hq
      rw [List.getD_cons_succ, posn, ih q Hnd' hq, beq_eq_false_iff_ne.mpr hne]
      rfl

/-- BladeLayout.v `kendall_self_is_zero`: a reference read in its own memory order costs
nothing. -/
theorem kendall_self_is_zero (r : List ℕ) (Hnd : r.Nodup) : kendall r r = 0 := by
  unfold kendall
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  rintro ⟨i, j⟩ hij
  obtain ⟨hlt, hj⟩ := upairs_spec _ _ _ hij
  rw [posn_nth r j Hnd hj, posn_nth r i Hnd (hlt.trans hj)]
  simp only [decide_eq_true_eq]
  omega

/-- BladeLayout.v `uniform_refs_reach_zero`. -/
theorem uniform_refs_reach_zero (r : List ℕ) (k : ℕ) (Hnd : r.Nodup) :
    total_cost (List.replicate k r) r = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold total_cost at ih ⊢
    rw [List.replicate_succ, List.map_cons, List.foldr_cons, ih, kendall_self_is_zero r Hnd]

/-! ### The exhaustive licensed search space -/

def choices (G : List (List ℕ)) : List (List ℕ) → List (List (List ℕ))
  | [] => [[]]
  | r :: rs => G.flatMap (fun g => (choices G rs).map (fun c => apply_perm g r :: c))

abbrev sched : Type := List (List ℕ) × List ℕ

def sched_cost (s : sched) : ℕ := total_cost s.1 s.2
def sched_key (s : sched) : List ℕ := s.1.flatten ++ s.2

def sched_space (d : ℕ) (G refs : List (List ℕ)) : List sched :=
  (choices G refs).flatMap (fun rs => (permsOf (List.range' 0 d)).map (fun lo => (rs, lo)))

def min_from (c : ℕ) (cs : List ℕ) : ℕ := cs.foldr min c

/-- The least cost in the licensed space, seeded by the first candidate. The empty space
reports 0 by convention. -/
def best_cost (d : ℕ) (G refs : List (List ℕ)) : ℕ :=
  match (sched_space d G refs).map sched_cost with
  | [] => 0
  | c :: cs => min_from c cs

/-- BladeLayout.v `min_from_le`. -/
theorem min_from_le (cs : List ℕ) (c x : ℕ) (Hx : x ∈ c :: cs) : min_from c cs ≤ x := by
  unfold min_from
  induction cs with
  | nil => exact le_of_eq (List.mem_singleton.mp Hx).symm
  | cons y cs ih =>
    rw [List.foldr_cons]
    simp only [List.mem_cons] at Hx ih
    rcases Hx with h | h | h
    · exact (min_le_right _ _).trans (ih (Or.inl h))
    · exact h ▸ min_le_left _ _
    · exact (min_le_right _ _).trans (ih (Or.inr h))

/-- BladeLayout.v `min_from_in`. -/
theorem min_from_in (cs : List ℕ) (c : ℕ) : min_from c cs ∈ c :: cs := by
  unfold min_from
  induction cs with
  | nil => exact List.mem_singleton.mpr rfl
  | cons y cs ih =>
    rw [List.foldr_cons]
    simp only [List.mem_cons] at ih ⊢
    rcases min_choice y (cs.foldr min c) with h | h <;> rw [h]
    · exact Or.inr (Or.inl rfl)
    · exact ih.imp_right Or.inr

/-- BladeLayout.v `best_cost_le`. -/
theorem best_cost_le (d : ℕ) (G refs : List (List ℕ)) (s : sched)
    (Hs : s ∈ sched_space d G refs) : best_cost d G refs ≤ sched_cost s := by
  have Hm : sched_cost s ∈ (sched_space d G refs).map sched_cost := List.mem_map_of_mem Hs
  unfold best_cost
  split
  · next h => rw [h] at Hm; simp at Hm
  · next c cs h => rw [h] at Hm; exact min_from_le cs c _ Hm

/-- BladeLayout.v `best_cost_attained`. -/
theorem best_cost_attained (d : ℕ) (G refs : List (List ℕ)) (Hne : sched_space d G refs ≠ []) :
    ∃ s, s ∈ sched_space d G refs ∧ sched_cost s = best_cost d G refs := by
  have Hm : best_cost d G refs ∈ (sched_space d G refs).map sched_cost := by
    unfold best_cost
    split
    · next h => exact absurd (List.map_eq_nil_iff.mp h) Hne
    · next c cs h => rw [h]; exact min_from_in cs c
  exact List.mem_map.mp Hm

/-! ### Minimum with a lexicographic tie-break, in general -/

section MinPick

variable {S : Type} (cost : S → ℕ) (key : S → List ℕ)

def better (s t : S) : Bool :=
  decide (cost s < cost t) || (cost s == cost t && lex_le_nat (key s) (key t))

def pick (s t : S) : S := if better cost key s t then s else t

/-- BladeLayout.v `pick_is_one_of`. -/
theorem pick_is_one_of (s t : S) : pick cost key s t = s ∨ pick cost key s t = t := by
  unfold pick; split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- BladeLayout.v `pick_le_l`. -/
theorem pick_le_l (s t : S) : cost (pick cost key s t) ≤ cost s := by
  unfold pick better
  split
  · exact le_rfl
  · next h =>
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h
    exact h.1

/-- BladeLayout.v `pick_le_r`. -/
theorem pick_le_r (s t : S) : cost (pick cost key s t) ≤ cost t := by
  unfold pick better
  split
  · next h =>
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact h.le
    · exact h.1.le
  · exact le_rfl

def foldpick (s : S) : List S → S
  | [] => s
  | t :: l' => pick cost key t (foldpick s l')

/-- BladeLayout.v `foldpick_in`. -/
theorem foldpick_in (l : List S) (s : S) : foldpick cost key s l ∈ s :: l := by
  induction l with
  | nil => exact List.mem_singleton.mpr rfl
  | cons t l ih =>
    rw [foldpick]
    simp only [List.mem_cons] at ih ⊢
    rcases pick_is_one_of cost key t (foldpick cost key s l) with h | h <;> rw [h]
    · exact Or.inr (Or.inl rfl)
    · exact ih.imp_right Or.inr

/-- BladeLayout.v `foldpick_min`. -/
theorem foldpick_min (l : List S) (s t : S) (Ht : t ∈ s :: l) :
    cost (foldpick cost key s l) ≤ cost t := by
  induction l with
  | nil => rw [List.mem_singleton.mp Ht]; exact le_rfl
  | cons u l ih =>
    rw [foldpick]
    simp only [List.mem_cons] at Ht ih
    rcases Ht with h | h | h
    · exact (pick_le_r cost key _ _).trans (ih (Or.inl h))
    · exact h ▸ pick_le_l cost key _ _
    · exact (pick_le_r cost key _ _).trans (ih (Or.inr h))

end MinPick

def canon_sched (d : ℕ) (G refs : List (List ℕ)) : sched :=
  match sched_space d G refs with
  | [] => ([], [])
  | s :: rest => foldpick sched_cost sched_key s rest

/-- BladeLayout.v `canonical_is_in_space`. -/
theorem canonical_is_in_space (d : ℕ) (G refs : List (List ℕ))
    (Hne : sched_space d G refs ≠ []) : canon_sched d G refs ∈ sched_space d G refs := by
  unfold canon_sched
  split
  · next h => exact absurd h Hne
  · next s rest h => rw [h]; exact foldpick_in sched_cost sched_key rest s

/-- BladeLayout.v `canonical_is_cost_minimal`: the guarantee, at any `d`, any licensed group and
any reference set. -/
theorem canonical_is_cost_minimal (d : ℕ) (G refs : List (List ℕ)) (s : sched)
    (Hs : s ∈ sched_space d G refs) : sched_cost (canon_sched d G refs) ≤ sched_cost s := by
  unfold canon_sched
  split
  · next h => rw [h] at Hs; simp at Hs
  · next s0 rest h => rw [h] at Hs; exact foldpick_min sched_cost sched_key rest s0 s Hs

/-- BladeLayout.v `best_cost_agrees_canon`. -/
theorem best_cost_agrees_canon (d : ℕ) (G refs : List (List ℕ))
    (Hne : sched_space d G refs ≠ []) :
    best_cost d G refs = sched_cost (canon_sched d G refs) := by
  obtain ⟨s, Hs, Hc⟩ := best_cost_attained d G refs Hne
  exact le_antisymm (best_cost_le d G refs _ (canonical_is_in_space d G refs Hne))
    (Hc ▸ canonical_is_cost_minimal d G refs s Hs)

/-- BladeLayout.v `choices_nonempty`. -/
theorem choices_nonempty (G refs : List (List ℕ)) (HG : G ≠ []) : choices G refs ≠ [] := by
  induction refs with
  | nil => simp [choices]
  | cons r rs ih =>
    intro h
    obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil G HG
    rw [choices, List.flatMap_eq_nil_iff] at h
    exact ih (List.map_eq_nil_iff.mp (h g hg))

/-- BladeLayout.v `permsOf_nonempty`. -/
theorem permsOf_nonempty (l : List ℕ) : permsOf l ≠ [] := by
  induction l with
  | nil => simp [permsOf]
  | cons x l ih =>
    intro h
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ ih
    rw [permsOf, List.flatMap_eq_nil_iff] at h
    have hp' := h p hp
    cases p <;> simp [interleave] at hp'

/-- BladeLayout.v `sched_space_nonempty`. -/
theorem sched_space_nonempty (d : ℕ) (G refs : List (List ℕ)) (HG : G ≠ []) :
    sched_space d G refs ≠ [] := by
  intro h
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (choices_nonempty G refs HG)
  rw [sched_space, List.flatMap_eq_nil_iff] at h
  exact permsOf_nonempty _ (List.map_eq_nil_iff.mp (h c hc))

/-- BladeLayout.v `best_cost_is_canon_cost`. -/
theorem best_cost_is_canon_cost (d : ℕ) (G refs : List (List ℕ)) (HG : G ≠ []) :
    best_cost d G refs = sched_cost (canon_sched d G refs) :=
  best_cost_agrees_canon d G refs (sched_space_nonempty d G refs HG)

/-! ### No sentinel cap

100 copies of the transpose pair: every loop order pays 1 per copy, so the minimum is 100. A fold
seeded with 99 reported 99. -/

def tp_refs_100 : List (List ℕ) := (List.replicate 100 [[0, 1], [1, 0]]).flatten

/-- BladeLayout.v `best_cost_no_sentinel_cap`. -/
theorem best_cost_no_sentinel_cap :
    best_cost 2 (trivG 2) tp_refs_100 = 100 ∧
      sched_cost (canon_sched 2 (trivG 2) tp_refs_100) = 100 := by decide +kernel

abbrev sd_dec : DecidableEq sched := inferInstance

/-- Is this schedule the representative of its licensed orbit? -/
def is_canonical (d : ℕ) (G refs : List (List ℕ)) (s : sched) : Bool :=
  decide (s = canon_sched d G refs)

/-! ### The worked case: `C[i,j] = A[i,j] * A[j,i]` -/

def tp_refs : List (List ℕ) := [[0, 1], [1, 0]]

/-- BladeLayout.v `tpair_no_loop_order_reaches_zero`. -/
theorem tpair_no_loop_order_reaches_zero : best_cost 2 (trivG 2) tp_refs = 1 := by
  decide +kernel

/-- BladeLayout.v `tpair_zero_unreachable_without_declaration`. -/
theorem tpair_zero_unreachable_without_declaration :
    (sched_space 2 (trivG 2) tp_refs).any (fun s => sched_cost s == 0) = false := by
  decide +kernel

/-- BladeLayout.v `tpair_symmetry_reaches_zero`. -/
theorem tpair_symmetry_reaches_zero : best_cost 2 symG2 tp_refs = 0 := by decide +kernel

/-- BladeLayout.v `tpair_canonical_has_zero_cost`. -/
theorem tpair_canonical_has_zero_cost : sched_cost (canon_sched 2 symG2 tp_refs) = 0 := by
  decide +kernel

/-- BladeLayout.v `canonical_is_unique_tpair_sym`. -/
theorem canonical_is_unique_tpair_sym :
    ((sched_space 2 symG2 tp_refs).filter (is_canonical 2 symG2 tp_refs)).length = 1 := by
  decide +kernel

/-- BladeLayout.v `canonical_is_unique_tpair_triv`. -/
theorem canonical_is_unique_tpair_triv :
    ((sched_space 2 (trivG 2) tp_refs).filter (is_canonical 2 (trivG 2) tp_refs)).length = 1 := by
  decide +kernel

/-! ### The contrast: matrix square needs no declaration -/

def msq_refs : List (List ℕ) := [[0, 2], [2, 1]]

/-- BladeLayout.v `msq_loop_reordering_suffices`. -/
theorem msq_loop_reordering_suffices : best_cost 3 (trivG 2) msq_refs = 0 := by decide +kernel

/-- BladeLayout.v `msq_zero_cost_order`. -/
theorem msq_zero_cost_order : total_cost msq_refs [0, 2, 1] = 0 := by decide +kernel

/-- BladeLayout.v `msq_ijk_order_is_worse`. -/
theorem msq_ijk_order_is_worse : total_cost msq_refs [0, 1, 2] = 1 := by decide +kernel

/-- BladeLayout.v `canonical_is_unique_msq`. -/
theorem canonical_is_unique_msq :
    ((sched_space 3 (trivG 2) msq_refs).filter (is_canonical 3 (trivG 2) msq_refs)).length = 1 := by
  decide +kernel

/-! ### Canonicalization preserves values up to the character -/

def tpair (A : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ := A i j * A j i

def tpair_rw (A : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ := A i j * A i j

/-- BladeLayout.v `canonicalization_preserves_value_up_to_character`. -/
theorem canonicalization_preserves_value_up_to_character (A : ℕ → ℕ → ℤ) (b : Bool)
    (H : ∀ i j, A j i = zsgn b (A i j)) (i j : ℕ) : tpair A i j = zsgn b (tpair_rw A i j) := by
  unfold tpair tpair_rw
  rw [H i j]
  cases b <;> simp [zsgn]

/-- BladeLayout.v `canonicalization_invalid_without_declaration`. -/
theorem canonicalization_invalid_without_declaration :
    tpair Agen 0 1 ≠ tpair_rw Agen 0 1 ∧ tpair Agen 0 1 ≠ -(tpair_rw Agen 0 1) := by
  decide +kernel

/-! ## 6. Propagation: characters compose by exclusive or through a pipeline -/

/-- BladeLayout.v `character_composes`. -/
theorem character_composes {V W X : Type} (aV : V → V) (aW : W → W) (aX : X → X) (nW : W → W)
    (nX : X → X) (F : V → W) (G : W → X) (b1 b2 : Bool)
    (HF : ∀ v, F (aV v) = if b1 then nW (aW (F v)) else aW (F v))
    (HG : ∀ w, G (aW w) = if b2 then nX (aX (G w)) else aX (G w))
    (HGn : ∀ w, G (nW w) = nX (G w)) (HnX : ∀ x, nX (nX x) = x) (v : V) :
    G (F (aV v)) = if b1 ^^ b2 then nX (aX (G (F v))) else aX (G (F v)) := by
  rw [HF]
  cases b1 <;> cases b2 <;> simp [HGn, HG, HnX]

/-! ### The transpose bridge, at general `n` -/

/-- BladeLayout.v `transpose_of_product`. -/
theorem transpose_of_product (n : ℕ) (A B : ℕ → ℕ → ℤ) (i j : ℕ) :
    mtr (mmul n A B) i j = mmul n (mtr B) (mtr A) i j :=
  zsum_ext _ _ _ fun _ => Int.mul_comm _ _

/-- BladeLayout.v `transpose_product_sym_sym`. -/
theorem transpose_product_sym_sym (n : ℕ) (A B : ℕ → ℕ → ℤ) (HA : ∀ i j, A j i = A i j)
    (HB : ∀ i j, B j i = B i j) (i j : ℕ) : mtr (mmul n A B) i j = mmul n B A i j := by
  unfold mtr mmul
  refine zsum_ext _ _ _ fun k => ?_
  rw [HA k j, HB i k]; ring

/-- BladeLayout.v `transpose_product_sym_anti`. -/
theorem transpose_product_sym_anti (n : ℕ) (A B : ℕ → ℕ → ℤ) (HA : ∀ i j, A j i = A i j)
    (HB : ∀ i j, B j i = -(B i j)) (i j : ℕ) : mtr (mmul n A B) i j = -(mmul n B A i j) := by
  unfold mtr mmul
  rw [← zsum_opp]
  refine zsum_ext _ _ _ fun k => ?_
  rw [HA k j, HB i k]; ring

/-- BladeLayout.v `transpose_product_anti_sym`. -/
theorem transpose_product_anti_sym (n : ℕ) (A B : ℕ → ℕ → ℤ) (HA : ∀ i j, A j i = -(A i j))
    (HB : ∀ i j, B j i = B i j) (i j : ℕ) : mtr (mmul n A B) i j = -(mmul n B A i j) := by
  unfold mtr mmul
  rw [← zsum_opp]
  refine zsum_ext _ _ _ fun k => ?_
  rw [HA k j, HB i k]; ring

/-- BladeLayout.v `transpose_product_anti_anti`. -/
theorem transpose_product_anti_anti (n : ℕ) (A B : ℕ → ℕ → ℤ) (HA : ∀ i j, A j i = -(A i j))
    (HB : ∀ i j, B j i = -(B i j)) (i j : ℕ) : mtr (mmul n A B) i j = mmul n B A i j := by
  unfold mtr mmul
  refine zsum_ext _ _ _ fun k => ?_
  rw [HA k j, HB i k]; ring

/-- BladeLayout.v `transpose_product_signed`: all four cases in one statement. -/
theorem transpose_product_signed (n : ℕ) (A B : ℕ → ℕ → ℤ) (ea eb : Bool)
    (HA : ∀ i j, A j i = zsgn ea (A i j)) (HB : ∀ i j, B j i = zsgn eb (B i j)) (i j : ℕ) :
    mtr (mmul n A B) i j = zsgn (ea ^^ eb) (mmul n B A i j) := by
  cases ea <;> cases eb
  · exact transpose_product_sym_sym n A B HA HB i j
  · exact transpose_product_sym_anti n A B HA HB i j
  · exact transpose_product_anti_sym n A B HA HB i j
  · exact transpose_product_anti_anti n A B HA HB i j

/-! ### Pins at 3 by 3 over the integers -/

def zsymtab (rows : List (List ℤ)) (i j : ℕ) : ℤ := (rows.getD (min i j) []).getD (max i j) 0

/-- BladeLayout.v `zsymtab_sym`. -/
theorem zsymtab_sym (rows : List (List ℤ)) (i j : ℕ) : zsymtab rows j i = zsymtab rows i j := by
  unfold zsymtab; rw [min_comm, max_comm]

def zantitab (rows : List (List ℤ)) (i j : ℕ) : ℤ :=
  if i < j then (rows.getD i []).getD j 0
  else if j < i then -((rows.getD j []).getD i 0)
  else 0

/-- BladeLayout.v `zantitab_anti`. -/
theorem zantitab_anti (rows : List (List ℤ)) (i j : ℕ) :
    zantitab rows j i = -(zantitab rows i j) := by
  unfold zantitab
  rcases lt_trichotomy i j with h | h | h
  · rw [ite_eq_right h.not_gt, ite_eq_left h, ite_eq_left h]
  · subst h; simp
  · rw [ite_eq_left h, ite_eq_right h.not_gt, ite_eq_left h, neg_neg]

def S1 : ℕ → ℕ → ℤ := zsymtab [[1, 2, 3], [2, 4, 5], [3, 5, 6]]
def S2 : ℕ → ℕ → ℤ := zsymtab [[7, 1, 2], [1, 8, 3], [2, 3, 9]]
def A1 : ℕ → ℕ → ℤ := zantitab [[0, 2, 3], [0, 0, 5], [0, 0, 0]]
def A2 : ℕ → ℕ → ℤ := zantitab [[0, 1, 4], [0, 0, 6], [0, 0, 0]]

/-- BladeLayout.v `sign_case_sym_sym`. -/
theorem sign_case_sym_sym : mtr (mmul 3 S1 S2) 0 1 = mmul 3 S2 S1 0 1 := by decide +kernel

/-- BladeLayout.v `sign_case_sym_anti`. -/
theorem sign_case_sym_anti : mtr (mmul 3 S1 A2) 0 1 = -(mmul 3 A2 S1 0 1) := by decide +kernel

/-- BladeLayout.v `sign_case_anti_sym`. -/
theorem sign_case_anti_sym : mtr (mmul 3 A1 S2) 0 1 = -(mmul 3 S2 A1 0 1) := by decide +kernel

/-- BladeLayout.v `sign_case_anti_anti`. -/
theorem sign_case_anti_anti : mtr (mmul 3 A1 A2) 0 1 = mmul 3 A2 A1 0 1 := by decide +kernel

/-- BladeLayout.v `sign_cases_nondegenerate`. -/
theorem sign_cases_nondegenerate :
    mmul 3 S2 S1 0 1 ≠ 0 ∧ mmul 3 A2 S1 0 1 ≠ 0 ∧ mmul 3 S2 A1 0 1 ≠ 0 ∧
      mmul 3 A2 A1 0 1 ≠ 0 := by decide +kernel

end Blade.Layout
