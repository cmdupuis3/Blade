module

public import BladeRep.Polynomial

@[expose] public section

/-! A partial symmetric reduction. Each output fixes one distinguished
coordinate. All the remaining slots are summed with no restrictions. -/

namespace BladeRep
variable {n k : ℕ}

/-- For a packed cell, how many reads reach the output labelled a? -/
def sliceWeight (s : SIdx n k) (a : Fin n) : ℕ :=
  orbitSize s * powers s a / k

/-- Double-count incidences of a in the orbit. A slot swap bijects any
two choices of the distinguished position. -/
theorem sliceWeight_mul (s : SIdx n k) (a : Fin n) (i : Fin k) :
    orbitSize s * powers s a =
      k * (((Finset.univ.filter fun f : Word n k => orbit f = s).filter
        fun f => f i = a).card) := by
  let W := Finset.univ.filter fun f : Word n k => orbit f = s
  let count (j : Fin k) := ∑ f ∈ W, if f j = a then 1 else 0
  have same (j : Fin k) : count j = count i := by
    let e := Equiv.swap i j
    have mem (f : Word n k) (hf : f ∈ W) : f ∘ e ∈ W := by
      simpa only [W, Finset.mem_filter, Finset.mem_univ, orbit_perm] using hf
    have inv (f : Word n k) (_ : f ∈ W) : (f ∘ e) ∘ e = f := by
      funext t
      simp [e]
    refine Finset.sum_bij' (fun f _ => f ∘ e) (fun f _ => f ∘ e) mem mem inv inv ?_
    intro f _
    simp [e]
  have occurrences (f : Word n k) (hf : f ∈ W) :
      powers s a = ∑ j, if f j = a then 1 else 0 := by
    rw [← (Finset.mem_filter.mp hf).2, powers_orbit]
    refine (map_sum (FunLike.evalAddMonoidHom (Fin n →₀ ℕ) a)
      (fun j : Fin k => Finsupp.single (f j) (1 : ℕ)) Finset.univ).trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    change (Finsupp.single (f j) (1 : ℕ)) a = _
    simp only [Finsupp.single_apply, eq_comm (a := a)]
  rw [orbitSize_correct, weight, ← smul_eq_mul, ← Finset.sum_const]
  change (∑ _f ∈ W, powers s a) = k * (W.filter fun f => f i = a).card
  rw [Finset.sum_congr rfl occurrences, Finset.sum_comm]
  change (∑ j, count j) = _
  rw [Finset.sum_congr rfl (fun j _ => same j)]
  simp [count]

theorem sliceWeight_correct (s : SIdx n k) (a : Fin n) (i : Fin k) :
    sliceWeight s a =
      ((Finset.univ.filter fun f : Word n k => orbit f = s).filter fun f => f i = a).card := by
  rw [sliceWeight, sliceWeight_mul s a i, Nat.mul_div_cancel_left _ (Fin.pos i)]

theorem slice_sum {R : Type} [AddCommMonoid R] (i : Fin k) (a : Fin n)
    (g : SIdx n k → R) :
    (∑ f : Word n k, if f i = a then g (orbit f) else 0) =
      ∑ s, sliceWeight s a • g s := by
  rw [← Finset.sum_fiberwise Finset.univ orbit]
  refine Finset.sum_congr rfl fun s _ => ?_
  conv_rhs => rw [sliceWeight_correct s a i, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [(Finset.mem_filter.mp hf).2]

end BladeRep
