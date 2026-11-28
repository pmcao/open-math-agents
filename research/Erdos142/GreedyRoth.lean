import Mathlib

namespace GreedyRoth
open Finset
open scoped Sym2

def extendPair : Sym2 ℕ → ℕ := Sym2.lift ⟨fun x y => 2*max x y-min x y,
  fun x y => by simp only [max_comm x y, min_comm x y]⟩

theorem extract (S : Finset ℕ) : ∃ B ⊆ S, ThreeAPFree (B : Set ℕ) ∧
    S ⊆ B.sym2.image extendPair := by
  classical
  induction S using Finset.induction_on_max with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | insert x S hmax ih =>
    obtain ⟨B,hB,hfree,hcover⟩ := ih
    by_cases hx : x ∈ B.sym2.image extendPair
    · exact ⟨B,hB.trans (subset_insert _ _),hfree,insert_subset hx hcover⟩
    refine ⟨insert x B, insert_subset_insert _ hB, ?_, ?_⟩
    · have small {y} (hy : y ∈ B) : y < x := hmax _ (hB hy)
      have block {a b : ℕ} (ha : a ∈ B) (hb : b ∈ B) (he : a+x=b+b) : False := by
        apply hx
        refine mem_image.mpr ⟨s(a,b),mk_mem_sym2_iff.mpr ⟨ha,hb⟩,?_⟩
        have hab : a ≤ b := by have := small hb; omega
        dsimp [extendPair]
        rw [max_eq_right hab,min_eq_left hab]
        omega
      intro a ha b hb c hc e
      simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb hc
      rcases ha with rfl|ha <;> rcases hb with rfl|hb <;> rcases hc with rfl|hc
      · rfl
      · rfl
      · omega
      · exact (block hc hb (by omega)).elim
      · omega
      · have := small ha
        have := small hc
        omega
      · exact (block ha hb e).elim
      · exact hfree ha hb hc e
    · apply insert_subset
      · exact mem_image.mpr ⟨s(x,x),mk_mem_sym2_iff.mpr ⟨mem_insert_self ..,mem_insert_self ..⟩,
          by simp [extendPair]; omega⟩
      · exact hcover.trans (image_subset_image (Finset.sym2_mono (subset_insert ..)))

theorem triangular (S : Finset ℕ) : ∃ B ⊆ S, ThreeAPFree (B : Set ℕ) ∧
    S.card ≤ (B.card+1).choose 2 := by
  obtain ⟨B,hsub,hfree,hcover⟩ := extract S
  exact ⟨B,hsub,hfree,(card_le_card hcover).trans (card_image_le.trans_eq (card_sym2 B))⟩

end GreedyRoth
#print axioms GreedyRoth.triangular
