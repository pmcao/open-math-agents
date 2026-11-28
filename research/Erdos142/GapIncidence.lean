import Erdos142Gap

/-! Incidence bounds for all positions of a fixed-width deletion in a minimal-span extremizer. -/

namespace GapCompression
open Finset Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R2 (card_le_maxCard no_positive_step)
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1 (free_of_noAP)

/-- The start, common step and index of the enlarged gap determine a lifted progression. -/
def witnesses (S : Finset ℕ) (M t : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (S ×ˢ Icc 1 M ×ˢ range 3).filter fun (a,d,j) =>
    ∀ i ∈ range 4, a+i*d+(if i ≤ j then 0 else t) ∈ S

/-- A witness permits at most d starting positions for the deletion. -/
def cuts (p : ℕ × ℕ × ℕ) : Finset ℕ :=
  Ioc (p.1+p.2.2*p.2.1) (p.1+(p.2.2+1)*p.2.1)

theorem cuts_card (p : ℕ × ℕ × ℕ) : (cuts p).card = p.2.1 := by
  simp only [cuts, Nat.card_Ioc, Nat.add_mul, one_mul]
  omega

/-- At fixed width, every admissible window either hits S or uncovers a progression. -/
theorem window_cover {M t : ℕ} {S : Finset ℕ} (ht : 0 < t)
    (hS : S ⊆ Icc 1 M) (hfree : (S : Set ℕ).IsAPOfLengthFree 4)
    (hmin : r 4 (M-1) < S.card) :
    Icc 1 (M+1-t) ⊆ (S.biUnion fun x => Ioc (x-t) x) ∪ ((witnesses S M t).biUnion cuts) := by
  intro z hz
  obtain ⟨hz1,hzM⟩ := mem_Icc.mp hz
  by_cases meet : ∃ x ∈ S, z ≤ x ∧ x < z+t
  · obtain ⟨x,hx,hlo,hhi⟩ := meet
    exact mem_union_left _ (mem_biUnion.mpr ⟨x,hx,mem_Ioc.mpr ⟨by omega, hlo⟩⟩)
  have hgap (x : ℕ) (hx : x ∈ S) : x < z ∨ z+t ≤ x := by
    by_contra! h
    exact meet ⟨x,hx,h.1,h.2⟩
  have hforced : Forced M S.card := by
    intro T hT hcard
    by_contra hn
    have bound := card_le_maxCard hT (free_of_noAP (by decide : 1 < 4) hn)
    exact (not_lt_of_ge (hcard ▸ bound)) hmin
  obtain ⟨a,d,hd,hl,hr,hterms⟩ := crossing hS (no_positive_step (by decide : 1 < 4) hfree)
    hforced hz1 (by omega : z+t ≤ M+1) hgap (mem_Icc.mpr ⟨ht, le_rfl⟩)
  have ha := hterms 0 (by decide)
  simp only [zero_mul, add_zero, if_pos hl] at ha
  have hend := hterms 3 (by decide)
  rw [if_neg (by omega)] at hend
  have hdM := (mem_Icc.mp (hS hend)).2
  obtain ⟨j,hj,hleft,hright⟩ : ∃ j < 3, a+j*d < z ∧ z ≤ a+(j+1)*d := by
    by_cases h1 : z ≤ a+d
    · exact ⟨0, by decide, by simpa, by simpa⟩
    by_cases h2 : z ≤ a+2*d
    · exact ⟨1, by decide, by simpa using Nat.lt_of_not_ge h1, h2⟩
    exact ⟨2, by decide, Nat.lt_of_not_ge h2, hr⟩
  apply mem_union_right
  refine mem_biUnion.mpr ⟨(a,d,j), mem_filter.mpr ⟨?_, ?_⟩, mem_Ioc.mpr ⟨hleft,hright⟩⟩
  · exact mem_product.mpr ⟨ha, mem_product.mpr ⟨mem_Icc.mpr ⟨hd,show d ≤ M by omega⟩,mem_range.mpr hj⟩⟩
  · intro i hi
    have h := hterms i (mem_range.mp hi)
    by_cases hij : i ≤ j
    · have below := Nat.mul_le_mul_right d hij
      simpa [hij, if_pos (show a+i*d < z by omega)] using h
    · have above := Nat.mul_le_mul_right d (show j+1 ≤ i by omega)
      simpa [hij, if_neg (show ¬a+i*d < z by omega)] using h

/-- The sum of the common steps bounds the number of width-t windows
remaining after charging at most t windows to each occupied point. -/
theorem incidence {M t : ℕ} {S : Finset ℕ} (ht : 0 < t)
    (hS : S ⊆ Icc 1 M) (hfree : (S : Set ℕ).IsAPOfLengthFree 4)
    (hmin : r 4 (M-1) < S.card) :
    M+1-t ≤ S.card*t + ∑ p ∈ witnesses S M t, p.2.1 := by
  have hh := card_le_card (window_cover ht hS hfree hmin)
  calc
    M+1-t = (Icc 1 (M+1-t)).card := by simp
    _ ≤ _ := hh
    _ ≤ _ := card_union_le ..
    _ ≤ S.card*t + ∑ p ∈ witnesses S M t, p.2.1 := by
      apply Nat.add_le_add
      · apply card_biUnion_le_card_mul
        intro x _
        simp only [Nat.card_Ioc]
        omega
      · simpa only [cuts_card] using (card_biUnion_le (s := witnesses S M t) (t := cuts))

/-- Summing the inequality over the deletion widths retains their individual charges. -/
theorem cumulative_incidence {M : ℕ} {S : Finset ℕ} (k : ℕ) (hk : k ≤ M+1)
    (hS : S ⊆ Icc 1 M) (hfree : (S : Set ℕ).IsAPOfLengthFree 4)
    (hmin : r 4 (M-1) < S.card) :
    k*(M+1) ≤ (S.card+1)*(k+1).choose 2 +
      ∑ t ∈ Icc 1 k, ∑ p ∈ witnesses S M t, p.2.1 := by
  have single (t : ℕ) (ht : t ∈ Icc 1 k) :
      M+1 ≤ (S.card+1)*t + ∑ p ∈ witnesses S M t, p.2.1 := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp ht
    have := incidence h1 hS hfree hmin
    rw [Nat.add_mul, one_mul]
    omega
  have h := Finset.sum_le_sum single
  rw [Finset.sum_add_distrib (f := fun t => (S.card+1)*t) (g := fun t => ∑ p ∈ witnesses S M t, p.2.1), ← Finset.mul_sum] at h
  have triangular : ∑ t ∈ Icc 1 k, t = (k+1).choose 2 := by
    clear h hk single
    induction k with
    | zero => simp
    | succ k ih =>
      have split : Icc 1 (k+1) = insert (k+1) (Icc 1 k) := by
        ext x
        simp only [mem_Icc, mem_insert]
        omega
      rw [split, sum_insert (by simp), ih,
        Nat.choose_succ_succ (k+1) 1, Nat.choose_one_right]
  simpa [triangular, Nat.mul_comm k (M+1)] using h

end GapCompression

#print axioms GapCompression.incidence
#print axioms GapCompression.cumulative_incidence
