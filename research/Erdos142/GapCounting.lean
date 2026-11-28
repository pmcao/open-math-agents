import GapSubsets

/-! A binomial counting inequality for arbitrary eligible holes and a prescribed number of deletions. -/

namespace GapCompression
open Finset Erdos142

abbrev Quad := Fin 4 → ℕ

def quads (S : Finset ℕ) : Finset Quad := by
  classical
  exact (Fintype.piFinset fun _ => S).filter StrictMono

def segment (f : Quad) (i : Fin 3) := Ioc (f i.castSucc) (f i.succ)
def gap (f : Quad) (i : Fin 3) := f i.succ - f i.castSucc

def steps (k : ℕ) (f : Quad) : Finset ℕ :=
  (Icc 1 (gap f 0)).filter fun d => (∀ i, d ≤ gap f i) ∧ f 3 - f 0 - 3*d ≤ k

/-- Out of k deletions, the three inner intervals absorb exactly span−3d. -/
def outsideCount (k : ℕ) (f : Quad) (d : ℕ) := k - (f 3 - f 0 - 3*d)

/-- Upper bound on k-deletion choices realizing a given quadruple and compressed step.
The four factors count the choices outside and inside its three successive gaps. -/
def multiplicity (U : Finset ℕ) (k : ℕ) (f : Quad) (d : ℕ) : ℕ :=
  ((U \ Ioc (f 0) (f 3)).card.choose (outsideCount k f d)) *
    ∏ i, ((segment f i ∩ U).card.choose (gap f i-d))

private def assemblies (U : Finset ℕ) (k : ℕ) (f : Quad) (d : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (((U \ Ioc (f 0) (f 3)).powersetCard (outsideCount k f d)) ×ˢ
    (Fintype.piFinset fun i => (segment f i ∩ U).powersetCard (gap f i-d))).image
    fun p => p.1 ∪ univ.biUnion p.2

private theorem assemblies_bound (U : Finset ℕ) (k : ℕ) (f : Quad) (d : ℕ) :
    (assemblies U k f d).card ≤ multiplicity U k f d := by
  classical
  unfold assemblies multiplicity
  exact card_image_le.trans_eq (by simp [card_product, Fintype.card_piFinset, card_powersetCard])

private theorem reconstruct {D : Finset ℕ} (f : Quad) :
    (D \ Ioc (f 0) (f 3)) ∪ univ.biUnion (fun i => segment f i ∩ D) = D := by
  ext x
  simp only [mem_union, mem_sdiff, mem_biUnion, mem_univ, true_and, mem_inter, segment, mem_Ioc]
  constructor
  · rintro (h | ⟨_,_,hx⟩)
    · exact h.1
    · exact hx
  · intro hx
    by_cases inside : f 0 < x ∧ x ≤ f 3
    · right
      by_cases h1 : x ≤ f 1
      · exact ⟨0, ⟨inside.1, h1⟩, hx⟩
      by_cases h2 : x ≤ f 2
      · exact ⟨1, ⟨Nat.lt_of_not_ge h1, h2⟩, hx⟩
      exact ⟨2, ⟨Nat.lt_of_not_ge h2, inside.2⟩, hx⟩
    · exact Or.inl ⟨hx,inside⟩

private theorem pattern_member {U S D : Finset ℕ} {k : ℕ} (hmem : D ∈ U.powersetCard k)
    (hap : ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a+i*d ∈ S.image (packed D)) :
    D ∈ (quads S).biUnion (fun f => (steps k f).biUnion (assemblies U k f)) := by
  classical
  obtain ⟨hDU,hkD⟩ := mem_powersetCard.mp hmem
  obtain ⟨f,d,hd,hmono,hf,hspan,hg⟩ := lift_packed_progression hap
  have hgap (i : Fin 3) : gap f i = d + (segment f i ∩ D).card := hg i
  have hstep (i : Fin 3) : d ≤ gap f i := by rw [hgap]; omega
  have hends := packed_gap (D := D) (hmono (by decide : (0 : Fin 4) < 3)).le
  have hcards := card_sdiff_add_card_inter D (Ioc (f 0) (f 3))
  rw [inter_comm D, hkD] at hcards
  refine mem_biUnion.mpr ⟨f, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hf, hmono⟩, ?_⟩
  refine mem_biUnion.mpr ⟨d, mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,hstep 0⟩,hstep,by omega⟩, ?_⟩
  refine mem_image.mpr ⟨(D \ Ioc (f 0) (f 3), fun i => segment f i ∩ D), mem_product.mpr ⟨?_, ?_⟩,
    reconstruct f⟩
  · apply mem_powersetCard.mpr
    refine ⟨sdiff_subset_sdiff_left _ hDU, ?_⟩
    change (D \ Ioc (f 0) (f 3)).card = k - (f 3 - f 0 - 3*d)
    omega
  · apply Fintype.mem_piFinset.mpr
    intro i
    change segment f i ∩ D ∈ (segment f i ∩ U).powersetCard (gap f i-d)
    exact mem_powersetCard.mpr ⟨inter_subset_inter_left hDU, by rw [hgap]; omega⟩

private theorem covering_count {U S : Finset ℕ} {k : ℕ}
    (cover : U.powersetCard k ⊆ (quads S).biUnion (fun f => (steps k f).biUnion (assemblies U k f))) :
    U.card.choose k ≤ ∑ f ∈ quads S, ∑ d ∈ steps k f, multiplicity U k f d := by
  classical
  calc
    U.card.choose k = (U.powersetCard k).card := (card_powersetCard k U).symm
    _ ≤ _ := card_le_card cover
    _ ≤ _ := card_biUnion_le
    _ ≤ _ := sum_le_sum fun f _ =>
      card_biUnion_le.trans (sum_le_sum fun d _ => assemblies_bound U k f d)

/-- A strict deficit in the binomial sum certifies a choice of k deletions
whose compressed image is four-free. -/
theorem find_good_deletion {U S : Finset ℕ} {k : ℕ}
    (h : (∑ f ∈ quads S, ∑ d ∈ steps k f, multiplicity U k f d) < U.card.choose k) :
    ∃ D ∈ U.powersetCard k, ((S.image (packed D) : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4 := by
  classical
  by_contra! hall
  apply h.not_ge
  apply covering_count
  intro D hD
  apply pattern_member hD
  by_contra hn
  exact hall D hD (OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide : 1 < 4) hn)

/-- If every shorter interval fails to hold a four-free set of size |S|, then
every k-subset of any set of holes U must be counted by a lifted quadruple. -/
theorem binomial_obstruction {U S : Finset ℕ} {M k : ℕ} (hk : 0 < k)
    (hS : S ⊆ Icc 1 M) (hmin : r 4 (M-1) < S.card) (hU : U ⊆ Icc 1 M \ S) :
    U.card.choose k ≤ ∑ f ∈ quads S, ∑ d ∈ steps k f, multiplicity U k f d := by
  apply covering_count
  intro D hD
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hD
  exact pattern_member hD (packed_AP_of_jump hS hmin (hsub.trans hU) (card_pos.mp (hcard ▸ hk)))

end GapCompression

#print axioms GapCompression.binomial_obstruction
#print axioms GapCompression.find_good_deletion
