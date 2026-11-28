import GapSubsets

/-! A seven-point example distinguishes arbitrary deletion from deleting a vacant interval. -/

namespace GapCompression.Example
open Finset
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1 (free_of_noAP)

def points : Finset ℕ := {1,2,4,5,8,10,12}

private def containsFour (S : Finset ℕ) :=
  ∃ a ∈ S, ∃ d ∈ Icc 1 12, a+d ∈ S ∧ a+2*d ∈ S ∧ a+3*d ∈ S

private instance (S : Finset ℕ) : Decidable (containsFour S) := by
  unfold containsFour
  infer_instance

private theorem free {S : Finset ℕ} (hs : S ⊆ Icc 1 12) (hn : ¬ containsFour S) :
    (S : Set ℕ).IsAPOfLengthFree 4 := by
  apply free_of_noAP (by decide : 1 < 4)
  rintro ⟨a,d,hd,h⟩
  apply hn
  have last := h 3 (by decide)
  have hend := (mem_Icc.mp (hs last)).2
  exact ⟨a, by simpa using h 0 (by decide), d, mem_Icc.mpr ⟨hd, by omega⟩,
    by simpa using h 1 (by decide), h 2 (by decide), last⟩

theorem points_free : (points : Set ℕ).IsAPOfLengthFree 4 := free (by decide) (by decide)

/-- Every nonempty vacant interval in [1,12] creates a four-term progression on deletion. -/
theorem every_interval_blocked (a b : ℕ) (h1 : 1 ≤ a) (hab : a ≤ b) (hend : b ≤ 12)
    (vacant : Disjoint points (Icc a b)) :
    ∃ x d : ℕ, 0 < d ∧ ∀ i < 4, x+i*d ∈ points.image (packed (Icc a b)) := by
  have check : ∀ a ∈ Icc 1 12, ∀ b ∈ Icc a 12, Disjoint points (Icc a b) →
      containsFour (points.image (packed (Icc a b))) := by decide
  obtain ⟨x,hx,d,hd,h₁,h₂,h₃⟩ := check a (mem_Icc.mpr ⟨h1,by omega⟩)
    b (mem_Icc.mpr ⟨hab,hend⟩) vacant
  refine ⟨x,d,(mem_Icc.mp hd).1, fun i hi => ?_⟩
  interval_cases i <;> simp_all

/-- Deleting the separated holes 9 and 11 preserves all seven points and avoids every 4-AP. -/
theorem separated_deletion :
    let D : Finset ℕ := {9,11}
    Disjoint points D ∧ points.image (packed D) = {1,2,4,5,8,9,10} ∧
      (points.image (packed D)).card = points.card ∧
      ((points.image (packed D) : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4 := by
  refine ⟨by decide, by decide, by decide, free (by decide) (by decide)⟩

/-- This set blocks every nonempty hole deletion, yet a different five-point
four-free set fits in [1,6]. Blocking deletions alone cannot certify minimum span. -/
theorem deletion_blocking_is_insufficient :
    let A : Finset ℕ := {1,3,4,5,8}
    let B : Finset ℕ := {1,2,3,5,6}
    (A : Set ℕ).IsAPOfLengthFree 4 ∧ (B : Set ℕ).IsAPOfLengthFree 4 ∧
      B ⊆ Icc 1 6 ∧ B.card = A.card ∧
      (∀ D ∈ (Icc 1 8 \ A).powerset, D.Nonempty →
        ∃ x d : ℕ, 0 < d ∧ ∀ i < 4, x+i*d ∈ A.image (packed D)) := by
  let A : Finset ℕ := {1,3,4,5,8}
  refine ⟨free (by decide) (by decide), free (by decide) (by decide), by decide, by decide, ?_⟩
  have check : ∀ D ∈ (Icc 1 8 \ A).powerset, D.Nonempty → containsFour (A.image (packed D)) := by decide
  intro D hD hne
  obtain ⟨x,hx,d,hd,h₁,h₂,h₃⟩ := check D hD hne
  refine ⟨x,d,(mem_Icc.mp hd).1, fun i hi => ?_⟩
  change x+i*d ∈ A.image (packed D)
  interval_cases i <;> simp_all

end GapCompression.Example

#print axioms GapCompression.Example.every_interval_blocked
#print axioms GapCompression.Example.separated_deletion
#print axioms GapCompression.Example.deletion_blocking_is_insufficient
