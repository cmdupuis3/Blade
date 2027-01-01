module

public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import BladeProofs.IndexedAction
public import BladeProofs.Materialization
public import BladeProofs.DMWF
public import BladeProofs.Compute
public import BladeProofs.Safety

/-!
# BladeOrbitEmission.v

A certificate for a finite forward representative stream. A path is a word in certified
generators. Actions may vary at every step. A traversal visits the representatives once in packed
slot order.

`slot_readback`, which the Rocq file derives from `enumeration_agrees` and `rank_agrees`, is
proved here directly from the definition of `triangle`; the two agreements with `DMWF.enum` and
`Safety.roff` are proved beside it.

Encoding: `nth_error` is `l[k]?`; `nth k l d` is `l.getD k d`; `seq s n` is `List.range' s n`
and `seq 0 n` is `List.range n`; `NoDup` is `List.Nodup`; `<=?` is the decidable `≤`; section
hypotheses are explicit arguments.
-/

@[expose] public section

namespace Blade.OrbitEmission

open Blade.IndexedAction

section Orbits

variable {I V G : Type} (move : G → I → I) (act : G → I → V → V) (cell : I → V)

def destination (i : I) (gs : List G) : I :=
  match gs with
  | [] => i
  | g :: tail => destination (move g i) tail

def carry (i : I) (gs : List G) (v : V) : V :=
  match gs with
  | [] => v
  | g :: tail => carry (move g i) tail (act g i v)

/-- BladeOrbitEmission.v `path_sound`. -/
theorem path_sound (generator_law : ∀ g i, cell (move g i) = act g i (cell i)) (gs : List G)
    (i : I) : carry move act i gs (cell i) = cell (destination move i gs) := by
  induction gs generalizing i with
  | nil => rfl
  | cons g tail ih =>
    simp only [carry, destination]
    rw [← generator_law]
    exact ih (move g i)

/-- BladeOrbitEmission.v `paths_agree`. -/
theorem paths_agree (generator_law : ∀ g i, cell (move g i) = act g i (cell i))
    (xs ys : List G) (i j : I) (H : destination move i xs = destination move j ys) :
    carry move act i xs (cell i) = carry move act j ys (cell j) := by
  rw [path_sound move act cell generator_law, path_sound move act cell generator_law, H]

/-- BladeOrbitEmission.v `stabilizer_fixed`. -/
theorem stabilizer_fixed (generator_law : ∀ g i, cell (move g i) = act g i (cell i))
    (gs : List G) (i : I) (H : destination move i gs = i) :
    carry move act i gs (cell i) = cell i := by
  rw [path_sound move act cell generator_law, H]

variable (reps : List I) (zero : V)

/-- A checked route names a packed slot, its representative, and a generator path. Omission is
restricted to certified zero cells. -/
inductive route (i : I) : Type where
  | Omit (z : cell i = zero)
  | Slot (k : ℕ) (r : I) (gs : List G) (at_slot : reps[k]? = some r)
      (arrives : destination move r gs = i)

variable (locate : ∀ i, route move cell reps zero i)

def lookup (i : I) : Option (ℕ × (V → V)) :=
  match locate i with
  | .Omit _ => none
  | .Slot k r gs _ _ => some (k, carry move act r gs)

def descriptor : Materialization.descriptor I V :=
  ⟨reps.length, lookup move act cell reps zero locate, by
    intro i k f H
    unfold lookup at H
    cases hl : locate i with
    | Omit z => simp [hl] at H
    | Slot k' r gs e p =>
      simp only [hl, Option.some.injEq, Prod.mk.injEq] at H
      obtain ⟨rfl, _⟩ := H
      obtain ⟨h, _⟩ := List.getElem?_eq_some_iff.mp e
      exact h⟩

/-- The executable emission trace includes the destination address. -/
def emit (start : ℕ) (rs : List I) : List (ℕ × V) :=
  match rs with
  | [] => []
  | i :: tail => (start, cell i) :: emit (start + 1) tail

/-- BladeOrbitEmission.v `forward_contiguous`. -/
theorem forward_contiguous (rs : List I) (start : ℕ) :
    (emit cell start rs).map Prod.fst = List.range' start rs.length ∧
      (emit cell start rs).map Prod.snd = rs.map cell := by
  induction rs generalizing start with
  | nil => simp [emit]
  | cons i tail ih =>
    obtain ⟨A, B⟩ := ih (start + 1)
    simp [emit, A, B, List.range'_succ]

/-- BladeOrbitEmission.v `emitted_read`. -/
theorem emitted_read (generator_law : ∀ g i, cell (move g i) = act g i (cell i)) (i : I) :
    Materialization.reconstruct zero (descriptor move act cell reps zero locate)
      (fun k => ((emit cell 0 reps).map Prod.snd).getD k zero) i = cell i := by
  rw [(forward_contiguous cell reps 0).2]
  simp only [Materialization.reconstruct, descriptor, lookup]
  cases hl : locate i with
  | Omit z => exact z.symm
  | Slot k r gs e p =>
    have T : (reps.map cell).getD k zero = cell r := by
      simp [List.getD_eq_getElem?_getD, e]
    simp only [T]
    rw [path_sound move act cell generator_law, p]

/-- No two slots in an irredundant table lie in the same orbit. This is a separate certificate
from readback. -/
def separated : Prop :=
  ∀ (a b : ℕ) (i j : I), reps[a]? = some i → reps[b]? = some j →
    ∀ u v, destination move i u = destination move j v → a = b

/-- BladeOrbitEmission.v `unique_slot`. -/
theorem unique_slot (H : separated move reps) (i : I) (k : ℕ) (r : I) (gs : List G)
    (e : reps[k]? = some r) (p : destination move r gs = i)
    (_ : locate i = route.Slot k r gs e p) (n : ℕ) (s : I) (hs : List G)
    (N : reps[n]? = some s) (A : destination move s hs = i) : k = n :=
  H k n r s e N gs hs (p.trans A.symm)

/-- BladeOrbitEmission.v `strict_fold`. A strict consumer keeps every logical visit, including
duplicates, fixed points and order. No associativity or commutativity is used. -/
theorem strict_fold (generator_law : ∀ g i, cell (move g i) = act g i (cell i)) (B : Type)
    (f : B → V → B) (visits : List I) (init : B) :
    let pool := (emit cell 0 reps).map Prod.snd
    visits.foldl (fun a i => f a (Materialization.reconstruct zero
      (descriptor move act cell reps zero locate) (fun k => pool.getD k zero) i)) init =
      visits.foldl (fun a i => f a (cell i)) init := by
  show visits.foldl (fun a i => f a (Materialization.reconstruct zero
      (descriptor move act cell reps zero locate)
      (fun k => ((emit cell 0 reps).map Prod.snd).getD k zero) i)) init = _
  simp only [emitted_read move act cell reps zero locate generator_law]

end Orbits

/-! Concrete shifted outer sum. A diagonal reflection in the common frame can become an
anti-diagonal reflection in logical coordinates. -/

def reversal3 (i : ℕ) : ℕ := 2 - i
def twist3 (ij : ℕ × ℕ) : ℕ × ℕ := (reversal3 ij.2, reversal3 ij.1)
def row3 (q o : ℕ → ℤ) (ij : ℕ × ℕ) : ℤ :=
  q ij.1 + shift o (reversal3 ij.2) (q (reversal3 ij.2))
def mirror3 (o : ℕ → ℤ) (ij : ℕ × ℕ) : ℤ → ℤ := adjust o ij.1 (reversal3 ij.2)

/-- BladeOrbitEmission.v `shifted_reversal`. -/
theorem shifted_reversal (q o : ℕ → ℤ) (i j : ℕ) (h : i < 3) :
    row3 q o (twist3 (i, j)) = mirror3 o (i, j) (row3 q o (i, j)) := by
  have hr : reversal3 (reversal3 i) = i := by unfold reversal3; omega
  simp only [row3, twist3, mirror3, hr]
  exact shifted_outer o i (reversal3 j) (q i) (q (reversal3 j))

def axis_indices (n : ℕ) : List ℕ := List.range n
def triangle (n : ℕ) : List (ℕ × ℕ) :=
  (axis_indices n).flatMap (fun i => (List.range' i (n - i)).map (fun j => (i, j)))

/-- BladeOrbitEmission.v `triangle_covers`. -/
theorem triangle_covers (n i j : ℕ) : (i, j) ∈ triangle n ↔ i ≤ j ∧ j < n := by
  unfold triangle axis_indices
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_range'_1, Prod.mk.injEq]
  constructor
  · rintro ⟨x, hx, y, ⟨h1, h2⟩, rfl, rfl⟩
    omega
  · rintro ⟨L, H⟩
    exact ⟨i, by omega, j, ⟨L, by omega⟩, rfl, rfl⟩

/-- BladeOrbitEmission.v `triangle_once`. -/
theorem triangle_once (n : ℕ) : (triangle n).Nodup := by
  unfold triangle axis_indices
  rw [List.nodup_flatMap]
  constructor
  · intro i _
    exact List.Nodup.map (fun a b h => (Prod.mk.inj h).2) (List.nodup_range' 1)
  · refine List.Pairwise.imp ?_ List.pairwise_lt_range
    intro a b hab
    have hab' : a < b := hab
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro x ⟨y, _, rfl⟩ ⟨z, _, h⟩
    have h1 := (Prod.mk.inj h).1
    omega

abbrev point := ℕ × ℕ
def as_point (xs : List ℕ) : point := (xs.getD 0 0, xs.getD 1 0)

/-- BladeOrbitEmission.v `enumeration_agrees`. -/
theorem enumeration_agrees (n : ℕ) : triangle n = (DMWF.enum 2 0 n).map as_point := by
  unfold triangle axis_indices
  rw [show DMWF.enum 2 0 n =
    (List.range' 0 (n - 0)).flatMap fun i => (DMWF.enum 1 i n).map (List.cons i) from rfl,
    Nat.sub_zero, List.range_eq_range']
  generalize List.range' 0 n = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_append, Compute.enum1_singletons, List.map_map] at ih ⊢
    rw [ih]
    congr 1

def rank (n : ℕ) (ij : point) : ℕ :=
  let i := ij.1
  i * (2 * n - i + 1) / 2 + (ij.2 - i)

/-- BladeOrbitEmission.v `rank_agrees`. -/
theorem rank_agrees (n i j : ℕ) (L : i ≤ j) (H : j < n) :
    rank n (i, j) = Safety.roff n 0 i + (j - i) := by
  have E := Safety.roff_closed i 0 n (by omega)
  simp only [Nat.sub_zero] at E
  unfold rank
  simp only
  rw [← E, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

/-- Helper (not a Rocq result): the packed offset of row `i`. -/
private def tri_base (n i : ℕ) : ℕ := i * (2 * n - i + 1) / 2

private theorem tri_base_succ (n k : ℕ) (h : k < n) :
    tri_base n (k + 1) = tri_base n k + (n - k) := by
  unfold tri_base
  have e : (k + 1) * (2 * n - (k + 1) + 1) = k * (2 * n - k + 1) + 2 * (n - k) := by
    have h1 : 2 * n - (k + 1) + 1 = 2 * n - k := by omega
    rw [h1]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h.le
    have h2 : 2 * (k + d) - k = k + 2 * d := by omega
    have h3 : k + d - k = d := by omega
    rw [h2, h3]
    ring
  rw [e, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

private theorem tri_base_mono (n a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) :
    tri_base n a ≤ tri_base n b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    rw [tri_base_succ n b (by omega)]
    have h := ih (by omega)
    omega

private theorem tri_get {V : Type} (f : ℕ × ℕ → V) (n i j : ℕ) (L : i ≤ j) (H : j < n) :
    ∀ (m start k : ℕ), start + m = n → start ≤ i →
      k + tri_base n start = tri_base n i + (j - i) →
      (((List.range' start m).flatMap
        (fun a => (List.range' a (n - a)).map (fun b => (a, b)))).map f)[k]? =
        some (f (i, j)) := by
  intro m
  induction m with
  | zero => intro start k h1 h2 _; omega
  | succ m ih =>
    intro start k h1 h2 h3
    rw [List.range'_succ, List.flatMap_cons, List.map_append]
    by_cases hi : i = start
    · subst hi
      have hk : k = j - i := by omega
      subst hk
      rw [List.getElem?_append_left (by simp; omega)]
      have hj : i + (j - i) = j := by omega
      have hlt : j - i < n - i := by omega
      simp [hlt, hj]
    · have hs := tri_base_succ n start (by omega)
      have hm := tri_base_mono n (start + 1) i (by omega) (by omega)
      rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range']
      exact ih (start + 1) (k - (n - start)) (by omega) (by omega) (by omega)

/-- BladeOrbitEmission.v `slot_readback`. Proved from the definition of `triangle`; the Rocq
proof goes through `enumeration_agrees` and `rank_agrees`. -/
theorem slot_readback (V : Type) (f : point → V) (n i j : ℕ) (z : V) (L : i ≤ j) (H : j < n) :
    ((triangle n).map f).getD (rank n (i, j)) z = f (i, j) := by
  have h := tri_get f n i j L H n 0 (rank n (i, j)) (by omega) (by omega)
    (by simp [tri_base, rank])
  unfold triangle axis_indices
  rw [List.getD_eq_getElem?_getD, List.range_eq_range', h]
  rfl

def upper (f : frame) (u : ℕ → ℤ) (ij : point) : ℤ :=
  u ij.1 + u ij.2 + f.bias (f.axes.push ij.2)

def generate (n : ℕ) (f : frame) (u : ℕ → ℤ) : List (ℕ × ℤ) := emit (upper f u) 0 (triangle n)

def access (n : ℕ) (f : frame) (buffer : List (ℕ × ℤ)) (i j : ℕ) : ℤ :=
  let k := f.axes.pull j
  let fetch := fun (ij : point) => (buffer.map Prod.snd).getD (rank n ij) 0
  if i ≤ k then fetch (i, k) else fetch (k, i) + f.bias j - f.bias (f.axes.push i)

/-- BladeOrbitEmission.v `stream_length`. -/
theorem stream_length (n : ℕ) : 2 * (triangle n).length = n * (n + 1) := by
  have E : ∀ m start, start + m = n →
      2 * ((List.range' start m).flatMap
        (fun i => (List.range' i (n - i)).map (fun j => (i, j)))).length = m * (m + 1) := by
    intro m
    induction m with
    | zero => intro start _; simp
    | succ m ih =>
      intro start h
      rw [List.range'_succ, List.flatMap_cons, List.length_append, List.length_map,
        List.length_range', Nat.mul_add, ih (start + 1) (by omega)]
      have hn : n - start = m + 1 := by omega
      rw [hn]
      ring
  unfold triangle axis_indices
  rw [List.range_eq_range']
  exact E n 0 (by omega)

/-- BladeOrbitEmission.v `generated_forward`. -/
theorem generated_forward (n : ℕ) (f : frame) (u : ℕ → ℤ) :
    (generate n f u).map Prod.fst = List.range (n * (n + 1) / 2) := by
  unfold generate
  rw [(forward_contiguous _ _ 0).1, ← List.range_eq_range', ← stream_length n,
    Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

private theorem generated_exact_aux (n : ℕ) (l r : List operation) (q : ℕ → ℤ) (i j : ℕ)
    (T : translated_on n (delta l r) = true) (I : i < n) (J : j < n)
    (P : (delta l r).axes.pull j < n) :
    access n (delta l r) (generate n (delta l r) (execute l q)) i j =
      execute l q i + execute r q j := by
  have B : (delta l r).phase j = false := by
    unfold translated_on at T
    rw [List.all_eq_true] at T
    simpa using T j (List.mem_range.mpr J)
  unfold access generate
  rw [(forward_contiguous _ _ 0).2, ← delta_sound l r q j]
  simp only [apply_frame, apply_at, B, signed, Bool.false_eq_true, ↓reduceIte]
  split_ifs with E
  · rw [slot_readback _ _ n i _ 0 E P]
    simp only [upper, (delta l r).axes.push_pull]
    ring
  · rw [slot_readback _ _ n _ i 0 (by omega) I]
    simp only [upper]
    ring

/-- BladeOrbitEmission.v `generated_exact`. -/
theorem generated_exact (n : ℕ) (l r : List operation) (q : ℕ → ℤ) (i j : ℕ) :
    let f := delta l r
    translated_on n f = true → i < n → j < n → f.axes.pull j < n →
      access n f (generate n f (execute l q)) i j = execute l q i + execute r q j :=
  generated_exact_aux n l r q i j

/-- BladeOrbitEmission.v `shifted_exchange_stream`. -/
theorem shifted_exchange_stream :
    let u : ℕ → ℤ := fun n => (n : ℤ)
    let f := delta [] [Offset (fun n => (n : ℤ)), Reindex exchange01]
    let cells := generate 3 f u
    cells.map Prod.snd = [0, 2, 4, 3, 5, 6] ∧
      access 3 f cells 2 0 = 4 ∧ access 3 f cells 1 2 = 5 := by
  decide

end Blade.OrbitEmission
