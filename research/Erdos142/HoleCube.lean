import Mathlib.Combinatorics.Nullstellensatz

/-! The Boolean-cube degree bound of Alon and Füredi (1993), at the all-ones vertex. -/

namespace GapCompression
open Finset MvPolynomial

/-- A polynomial supported at just the all-ones vertex of the Boolean cube
has total degree at least the dimension of the cube. -/
theorem cube_degree {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℤ)
    (hone : eval (fun _ => 1) P ≠ 0)
    (hvanish : ∀ x : ι → ℤ, (∀ i, x i = 0 ∨ x i = 1) → (∃ i, x i = 0) → eval x P = 0) :
    Fintype.card ι ≤ P.totalDegree := by
  classical
  by_contra! hdeg
  let t : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => 1)
  have ht (i : ι) : t i = 1 := by simp [t]
  have htdeg : t.degree = Fintype.card ι := by simp [Finsupp.degree_eq_sum, ht]
  have degree_bound (Q : MvPolynomial ι ℤ) (hn : Q.coeff t ≠ 0) : t.degree ≤ Q.totalDegree :=
    le_totalDegree (mem_support_iff.mpr hn)
  have hzero : P.coeff t = 0 := by
    by_contra hn
    have := degree_bound P hn
    omega
  let c := eval (fun _ => 1) P
  let Q := P - monomial t c
  have hc : c ≠ 0 := hone
  have hcoef : Q.coeff t ≠ 0 := by simp [Q, coeff_sub, coeff_monomial, hzero, hc]
  have hQ : Q.totalDegree = t.degree := by
    apply le_antisymm _ (degree_bound Q hcoef)
    apply (totalDegree_sub _ _).trans
    apply max_le (by omega)
    exact totalDegree_monomial_le t c
  obtain ⟨x,hx,hne⟩ := combinatorial_nullstellensatz_exists_eval_nonzero Q t hcoef hQ
    (fun _ => ({0,1} : Finset ℤ)) (by intro i; simp [ht])
  have bits (i : ι) : x i = 0 ∨ x i = 1 := by simpa using hx i
  have mon : eval x (monomial t c) = c * ∏ i, x i := by
    rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [ht]
  apply hne
  rw [show Q = P - monomial t c from rfl, map_sub, mon]
  by_cases hz : ∃ i, x i = 0
  · obtain ⟨i,hi⟩ := hz
    rw [hvanish x bits ⟨i,hi⟩, Finset.prod_eq_zero (mem_univ i) hi, mul_zero, sub_zero]
  · have all : x = fun _ => 1 := funext fun i => (bits i).resolve_left (fun h => hz ⟨i,h⟩)
    simp [all, c]

end GapCompression
#print axioms GapCompression.cube_degree
