import HoleCube
import Mathlib

/-! Keep all selected integer affine forms nonzero using few coordinates of a Boolean cube. -/

namespace GapCompression
open Finset MvPolynomial

/-- Given m affine forms nonzero when every available coordinate is retained,
at most m coordinates suffice to keep all m forms nonzero. -/
theorem sparse_affine {ι J : Type*} (U : Finset ι) (F : Finset J)
    (b : J → ℤ) (c : J → ι → ℤ) (h : ∀ j ∈ F, b j + ∑ x ∈ U, c j x ≠ 0) :
    ∃ K ⊆ U, K.card ≤ F.card ∧ ∀ j ∈ F, b j + ∑ x ∈ K, c j x ≠ 0 := by
  classical
  let good (K : Finset ι) := ∀ j ∈ F, b j + ∑ x ∈ K, c j x ≠ 0
  let admissible := U.powerset.filter good
  have hU : U ∈ admissible := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl U), h⟩
  obtain ⟨K,hK,hmin⟩ := exists_min_image admissible Finset.card ⟨U,hU⟩
  obtain ⟨hsub,hgood⟩ := mem_filter.mp hK
  have hKU := mem_powerset.mp hsub
  let L (j : J) : MvPolynomial K ℤ := C (b j) + ∑ x : K, C (c j x) * X x
  let P := ∏ j ∈ F, L j
  have ev (v : K → ℤ) (j : J) : eval v (L j) = b j + ∑ x : K, c j x * v x := by simp [L]
  have hone : eval (fun _ => 1) P ≠ 0 := by
    rw [show P = ∏ j ∈ F, L j from rfl, map_prod, prod_ne_zero_iff]
    intro j hj
    rw [ev]
    simpa only [mul_one, Finset.sum_coe_sort K (c j)] using hgood j hj
  have vanishes (v : K → ℤ) (hv : ∀ i, v i = 0 ∨ v i = 1) (hz : ∃ i, v i = 0) : eval v P = 0 := by
    let keep := (univ : Finset K).filter (fun i => v i = 1)
    let A := keep.image Subtype.val
    have hAK : A ⊆ K := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact i.property
    obtain ⟨i,hi⟩ := hz
    have missing : (i : ι) ∉ A := by
      rintro hm
      obtain ⟨j,hj,he⟩ := mem_image.mp hm
      have heq : j = i := Subtype.ext he
      have := (mem_filter.mp hj).2
      simp_all
    have fail : ¬good A := by
      intro okay
      have lower := hmin A (mem_filter.mpr ⟨mem_powerset.mpr (hAK.trans hKU),okay⟩)
      exact (not_lt_of_ge lower) (card_lt_card ((ssubset_iff_of_subset hAK).mpr ⟨i,i.property,missing⟩))
    change ¬ ∀ j ∈ F, b j + ∑ x ∈ A, c j x ≠ 0 at fail
    push Not at fail
    obtain ⟨j,hj,zero⟩ := fail
    rw [show P = ∏ j ∈ F, L j from rfl, map_prod]
    apply prod_eq_zero hj
    rw [ev]
    convert zero using 2
    change ∑ x : K, c j x * v x = ∑ x ∈ keep.image Subtype.val, c j x
    rw [sum_image (by intro x _ y _ e; exact Subtype.ext e)]
    change _ = ∑ x ∈ univ.filter (fun i : K => v i = 1), c j x
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    rcases hv x with e | e <;> simp [e]
  have deg (j : J) : (L j).totalDegree ≤ 1 := by
    apply (totalDegree_add _ _).trans
    apply max_le (by rw [totalDegree_C]; decide)
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  refine ⟨K,hKU,?_,hgood⟩
  calc
    K.card = Fintype.card K := (Fintype.card_coe K).symm
    _ ≤ P.totalDegree := cube_degree P hone vanishes
    _ ≤ ∑ j ∈ F, (L j).totalDegree := totalDegree_finsetProd F _
    _ ≤ ∑ _ ∈ F, 1 := sum_le_sum fun j _ => deg j
    _ = _ := by simp

end GapCompression
#print axioms GapCompression.sparse_affine
