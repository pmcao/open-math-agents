import GapExample

/-! A kernel-checked gap-minimal thirteen-point set and a shorter thirteen-point competitor. -/

namespace GapCompression.Frontier
open Finset
open OMA.R_Erdos142_erdos_142_variants_lower_R2 (no_positive_step)
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1 (free_of_noAP)

def extend (P : Finset ℕ) (last : ℕ) : List ℕ → Finset ℕ
  | [] => P
  | d::ds => extend (insert (last+d) P) (last+d) ds

private theorem prefix_mem (P : Finset ℕ) (last : ℕ) (ds : List ℕ) :
    P ⊆ extend P last ds := by
  induction ds generalizing P last with
  | nil => exact Subset.rfl
  | cons d ds ih => exact (subset_insert ..).trans (ih _ _)

/-- The new last point completes a progression whose other three points are retained. -/
def blocked (P : Finset ℕ) (x : ℕ) :=
  ∃ h ∈ Icc 1 (x/3), x-h ∈ P ∧ x-2*h ∈ P ∧ x-3*h ∈ P

instance (P : Finset ℕ) (x : ℕ) : Decidable (blocked P x) := by unfold blocked; infer_instance

/-- Enumerate positive gaps bounded coordinatewise by the input, pruning a prefix
as soon as its newest point completes a four-term progression. -/
def enumerate (P : Finset ℕ) (last : ℕ) : List ℕ → Finset (List ℕ)
  | [] => {[]}
  | b::bs => ((Icc 1 b).filter fun d => ¬blocked P (last+d)).biUnion fun d =>
      (enumerate (insert (last+d) P) (last+d) bs).image (List.cons d)

theorem complete {ds bs : List ℕ} (fits : List.Forall₂ (fun d b => d ∈ Icc 1 b) ds bs)
    (P : Finset ℕ) (last : ℕ) (hf : (extend P last ds : Set ℕ).IsAPOfLengthFree 4) :
    ds ∈ enumerate P last bs := by
  induction fits generalizing P last with
  | nil => simp [enumerate]
  | @cons d b ds bs hd _ ih =>
    let x := last+d
    have seen := prefix_mem (insert x P) x ds
    have fresh : ¬blocked P x := by
      rintro ⟨h,hh,h1,h2,h3⟩
      obtain ⟨pos,hmax⟩ := mem_Icc.mp hh
      apply no_positive_step (by decide : 1 < 4) hf
      refine ⟨x-3*h,h,pos,fun i hi => ?_⟩
      change x-3*h+i*h ∈ extend (insert x P) x ds
      apply seen
      interval_cases i
      · exact mem_insert_of_mem (by simpa using h3)
      · rw [show x-3*h+1*h = x-2*h by omega]
        exact mem_insert_of_mem h2
      · rw [show x-3*h+2*h = x-h by omega]
        exact mem_insert_of_mem h1
      · rw [show x-3*h+3*h = x by omega]
        exact mem_insert_self ..
    exact mem_biUnion.mpr ⟨d, mem_filter.mpr ⟨hd,fresh⟩, mem_image.mpr ⟨ds,ih _ _ hf,rfl⟩⟩

def longGaps : List ℕ := [1,9,1,4,2,2,1,2,2,3,2,8]
def shortGaps : List ℕ := [1,1,2,1,2,1,1,6,1,1,2,1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem enumeration : enumerate {1} 1 longGaps = {longGaps} := by decide

private theorem only_survivor {ds bs : List ℕ} (P : Finset ℕ) (last : ℕ)
    (h : enumerate P last bs = {bs}) (fits : List.Forall₂ (fun d b => d ∈ Icc 1 b) ds bs)
    (hf : (extend P last ds : Set ℕ).IsAPOfLengthFree 4) : ds = bs := by
  have cert : ds ∈ enumerate P last bs := complete fits P last hf
  rwa [h, mem_singleton] at cert

/-- Any four-free compression of the span-38 gap vector must retain every gap. -/
theorem irreducible {ds : List ℕ} (fits : List.Forall₂ (fun d b => d ∈ Icc 1 b) ds longGaps)
    (hf : (extend {1} 1 ds : Set ℕ).IsAPOfLengthFree 4) : ds = longGaps := by
  exact only_survivor {1} 1 enumeration fits hf

private theorem free_bounded {P : Finset ℕ} (hP : P ⊆ Icc 1 38)
    (hn : ∀ a ∈ P, ∀ d ∈ Icc 1 38, ¬(a+d ∈ P ∧ a+2*d ∈ P ∧ a+3*d ∈ P)) :
    (P : Set ℕ).IsAPOfLengthFree 4 := by
  apply free_of_noAP (by decide : 1 < 4)
  rintro ⟨a,d,hd,h⟩
  have ha : a ∈ P := by simpa using h 0 (by decide)
  have hend := h 3 (by decide)
  have bound := (mem_Icc.mp (hP hend)).2
  exact hn a ha d (mem_Icc.mpr ⟨hd,by omega⟩) ⟨by simpa using h 1 (by decide),h 2 (by decide),hend⟩

theorem verified_spans :
    let A := extend {1} 1 longGaps
    let B := extend {1} 1 shortGaps
    A.card = 13 ∧ A ⊆ Icc 1 38 ∧ 38 ∈ A ∧ (A : Set ℕ).IsAPOfLengthFree 4 ∧
    B.card = 13 ∧ B ⊆ Icc 1 21 ∧ 21 ∈ B ∧ (B : Set ℕ).IsAPOfLengthFree 4 := by
  exact ⟨by decide,by decide,by decide,free_bounded (by decide) (by decide),
    by decide,by decide,by decide,free_bounded (by decide) (by decide)⟩

end GapCompression.Frontier

#print axioms GapCompression.Frontier.irreducible
#print axioms GapCompression.Frontier.verified_spans
