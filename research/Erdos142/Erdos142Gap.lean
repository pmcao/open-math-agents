import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1
import GapCompression

/-! Finite restrictions on vacant intervals in minimal-span extremizers for Erdős 142. -/

namespace GapCompression
open Finset Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R2 (card_le_maxCard no_positive_step)
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1 (free_of_noAP)

/-- A strict jump in the four-term extremal number forces a progression
after every shortening that preserves the size of the set. -/
private theorem forced_of_jump {M n : ℕ} (hmin : r 4 (M-1) < n) : Forced M n := by
  intro T hT hcard
  by_contra hn
  have bound := card_le_maxCard hT (free_of_noAP (by decide : 1 < 4) hn)
  exact (not_lt_of_ge (hcard ▸ bound)) hmin

/-- Every width up to the length of a vacant interval is the defect of a
crossing triple in a minimal-span four-progression-free set. -/
theorem extremal_gap_defects {M z g : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 M)
    (hfree : (S : Set ℕ).IsAPOfLengthFree 4) (hmin : r 4 (M-1) < S.card)
    (hz : 1 ≤ z) (hend : z+g ≤ M+1) (hgap : Disjoint S (Ico z (z+g))) :
    Icc 1 g ⊆ (crossingTriples S z).image defect := by
  apply defect_interval hS (no_positive_step (by decide : 1 < 4) hfree) (forced_of_jump hmin) hz hend
  intro x hx
  by_contra! inside
  exact disjoint_left.mp hgap hx (mem_Ico.mpr ⟨inside.1, inside.2⟩)

/-- If l and r points lie on the two sides, a vacant run has length
at most choose(l,2)*r + l*choose(r,2). -/
theorem extremal_gap_bound {M z g : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 M)
    (hfree : (S : Set ℕ).IsAPOfLengthFree 4) (hmin : r 4 (M-1) < S.card)
    (hz : 1 ≤ z) (hend : z+g ≤ M+1) (hgap : Disjoint S (Ico z (z+g))) :
    let l := (S.filter (· < z)).card
    let r := (S.filter (z ≤ ·)).card
    g ≤ l.choose 2 * r + l * r.choose 2 := by
  have h := card_le_card (extremal_gap_defects hS hfree hmin hz hend hgap)
  calc
    g = (Icc 1 g).card := (Nat.card_Icc 1 g).symm
    _ ≤ _ := h
    _ ≤ _ := Finset.card_image_le
    _ ≤ _ := crossing_triple_bound S z

/-- A gap spanning half a residue period forces every nonzero residue to
occur, up to sign, as x+w-2y among the residues of S. -/
theorem extremal_gap_residues {M z g m : ℕ} [NeZero m] {S : Finset ℕ}
    (hS : S ⊆ Icc 1 M) (hfree : (S : Set ℕ).IsAPOfLengthFree 4)
    (hmin : r 4 (M-1) < S.card) (hz : 1 ≤ z) (hend : z+g ≤ M+1)
    (hgap : Disjoint S (Ico z (z+g))) (hlong : m/2 ≤ g)
    (u : ZMod m) (hu : u ≠ 0) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ w ∈ S, x < y ∧ y < w ∧ x < z ∧ z ≤ w ∧
      ((x : ZMod m) + w - 2*y = u ∨ (x : ZMod m) + w - 2*y = -u) := by
  have hv : 0 < u.val := Nat.pos_of_ne_zero (fun h => hu (u.val_eq_zero.mp h))
  have hvlt := u.val_lt
  obtain ⟨t, ht, hsign⟩ : ∃ t ∈ Icc 1 g, (t : ZMod m) = u ∨ (t : ZMod m) = -u := by
    by_cases h : u.val ≤ g
    · exact ⟨u.val, mem_Icc.mpr ⟨hv,h⟩, Or.inl u.natCast_zmod_val⟩
    · refine ⟨m-u.val, mem_Icc.mpr ⟨by omega, by omega⟩, Or.inr ?_⟩
      rw [Nat.cast_sub hvlt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
  obtain ⟨⟨x,y,w⟩, hp, he⟩ := mem_image.mp (extremal_gap_defects hS hfree hmin hz hend hgap ht)
  obtain ⟨hmem,hxy,hyw,hxz,hzw⟩ := mem_filter.mp hp
  obtain ⟨hx, hywS⟩ := mem_product.mp hmem
  obtain ⟨hy, hw⟩ := mem_product.mp hywS
  refine ⟨x, hx, y, hy, w, hw, hxy, hyw, hxz, hzw, ?_⟩
  change Nat.dist (y-x) (w-y) = t at he
  unfold Nat.dist at he
  have alternatives : x+w = 2*y+t ∨ x+w+t = 2*y := by omega
  have signed : (x : ZMod m)+w-2*y = t ∨ (x : ZMod m)+w-2*y = -(t : ZMod m) := by
    rcases alternatives with pos | neg
    · left
      have lifted := congrArg (fun n : ℕ => (n : ZMod m)) pos
      push_cast at lifted
      linear_combination lifted
    · right
      have lifted := congrArg (fun n : ℕ => (n : ZMod m)) neg
      push_cast at lifted
      linear_combination lifted
  rcases hsign with heq | heq <;> simpa [heq, or_comm] using signed

end GapCompression

#print axioms GapCompression.extremal_gap_defects
#print axioms GapCompression.extremal_gap_bound
#print axioms GapCompression.extremal_gap_residues
