module

public import BladeRep.Polynomial
public import BladeRep.Storage
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Counts per packed cell. The law quantifies over every additive commutative
monoid so it covers counts, reductions and whole histograms. A missing cell is
a logical zero, which can contribute to a nonlinear reduction. -/

namespace BladeRep

structure Multiplicity where
  pos : ℕ
  neg : ℕ
  deriving Repr, DecidableEq

namespace Multiplicity

def total (a : Multiplicity) := a.pos + a.neg

/-- Independent exchange signs multiply. -/
def mul (a b : Multiplicity) : Multiplicity :=
  ⟨a.pos * b.pos + a.neg * b.neg, a.pos * b.neg + a.neg * b.pos⟩

theorem total_mul (a b : Multiplicity) : (a.mul b).total = a.total * b.total := by
  simp only [mul, total, Nat.add_mul, Nat.mul_add]
  ac_rfl

def eval {A : Type} [AddCommMonoid A] (a : Multiplicity) (f : Bool → A) :=
  a.pos • f false + a.neg • f true

theorem eval_mul {A : Type} [AddCommMonoid A] (a b : Multiplicity) (f : Bool → A) :
    (a.mul b).eval f = a.eval fun x => b.eval fun y => f (x ^^ y) := by
  simp only [eval, mul, add_smul, mul_smul, smul_add]
  change _ = (a.pos • b.pos • f false + a.pos • b.neg • f true) +
    (a.neg • b.pos • f true + a.neg • b.neg • f false)
  ac_rfl

end Multiplicity

/-- false is the stored orientation, true its negative, none a structural zero. -/
structure Census (D I : Type) where
  locate : D → Option (I × Bool)
  count : I → Multiplicity
  zeros : ℕ

namespace Census
variable {D E I J A : Type}

def read (p : Census D I) (f : I → Bool → A) (z : A) (d : D) : A :=
  match p.locate d with
  | none => z
  | some (i,b) => f i b

variable [Fintype D] [Fintype E] [Fintype I] [Fintype J]

def packed [AddCommMonoid A] (p : Census D I) (f : I → Bool → A) (z : A) :=
  p.zeros • z + ∑ i, (p.count i).eval (f i)

def Valid (p : Census D I) : Prop :=
  ∀ {M : Type} [AddCommMonoid M] (f : I → Bool → M) (z : M),
    ∑ d, p.read f z d = p.packed f z

def prod (p : Census D I) (q : Census E J) : Census (D × E) (I × J) where
  locate de := do
    let (i,x) ← p.locate de.1
    let (j,y) ← q.locate de.2
    return ((i,j), x ^^ y)
  count ij := (p.count ij.1).mul (q.count ij.2)
  zeros := p.zeros * Fintype.card E + (∑ i, (p.count i).total) * q.zeros

theorem Valid.cover {p : Census D I} (hp : p.Valid) :
    Fintype.card D = p.zeros + ∑ i, (p.count i).total := by
  have h := hp (fun _ _ => (1 : ℕ)) 1
  have h1 (d : D) : p.read (fun _ _ => (1 : ℕ)) 1 d = 1 := by
    unfold read
    split <;> rfl
  simpa [h1, packed, Multiplicity.eval, Multiplicity.total] using h

theorem Valid.prod {p : Census D I} {q : Census E J} (hp : p.Valid) (hq : q.Valid) :
    (p.prod q).Valid := by
  intro M _ f z
  let g := fun i x j y => f (i,j) (x ^^ y)
  have inner (d : D) : ∑ e, (p.prod q).read f z (d,e) =
      p.read (fun i x => q.packed (g i x) z) (Fintype.card E • z) d := by
    cases h : p.locate d with
    | none => simp [read, Census.prod, h]
    | some ix =>
      obtain ⟨i,x⟩ := ix
      simp only [read, Census.prod, h]
      rw [← hq]
      refine Finset.sum_congr rfl fun e _ => ?_
      unfold read
      cases q.locate e <;> rfl
  rw [Fintype.sum_prod_type]
  simp_rw [inner]
  rw [hp]
  simp only [packed, Census.prod, Fintype.sum_prod_type, Multiplicity.eval_mul, g]
  simp only [Multiplicity.eval, Multiplicity.total, add_smul, mul_smul, smul_add, Finset.smul_sum,
    Finset.sum_add_distrib, Finset.sum_smul]
  ac_rfl

/-- Every sign-insensitive kernel reduces to a single weighted sum. -/
theorem Valid.unsigned [AddCommMonoid A] {p : Census D I} (hp : p.Valid) (f : I → A) (z : A) :
    ∑ d, p.read (fun i _ => f i) z d =
      p.zeros • z + ∑ i, (p.count i).total • f i := by
  rw [hp]
  simp only [packed, Multiplicity.eval, Multiplicity.total, add_smul]

theorem Valid.dot {R : Type} [CommRing R] {p : Census D I} (hp : p.Valid) (x y : I → R) :
    ∑ d, p.read (fun i b => if b then -x i else x i) 0 d *
         p.read (fun i b => if b then -y i else y i) 0 d =
      ∑ i, ((p.count i).total : R) * (x i * y i) := by
  have h := hp.unsigned (fun i => x i * y i) 0
  simp only [smul_zero, zero_add, nsmul_eq_mul] at h
  rw [← h]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold read
  cases p.locate d with
  | none => exact zero_mul _
  | some a => rcases a with ⟨i, _ | _⟩ <;> simp

end Census

variable {n k : ℕ}

def symCensus (n k : ℕ) : Census (Word n k) (SIdx n k) where
  locate f := some (orbit f, false)
  count s := ⟨orbitSize s, 0⟩
  zeros := 0

theorem sym_valid (n k : ℕ) : (symCensus n k).Valid := by
  intro M _ f z
  simp only [Census.read, Census.packed, symCensus, Multiplicity.eval, zero_smul,
    zero_add, add_zero, orbitSize_correct]
  rw [← Finset.sum_fiberwise Finset.univ orbit]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [weight, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [(Finset.mem_filter.mp hg).2]

/-- A count column in exactly the order used by packedRow. -/
def symWeights (n k : ℕ) : List ℕ := (states n k).map orbitSize

theorem symWeights_total (n k : ℕ) : (symWeights n k).sum = n^k := by
  rw [symWeights, states_sum]
  simpa [symCensus, Multiplicity.total, Word, Fintype.card_fun] using
    (Census.Valid.cover (p := symCensus n k) (sym_valid n k)).symm

end BladeRep
