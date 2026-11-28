import Erdos142Gap

/-! Compress arbitrary subsets of the unoccupied sites and measure the three lifted gaps. -/

namespace GapCompression
open Finset Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R2 (card_le_maxCard no_positive_step)
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1 (free_of_noAP)

/-- Position after deleting D, using one-based indexing. -/
def packed (D : Finset ℕ) (x : ℕ) := ((Ioc 0 x) \ D).card

theorem packed_mono (D : Finset ℕ) : Monotone (packed D) :=
  fun _ _ h => card_le_card (Finset.sdiff_subset_sdiff_left D (Ioc_subset_Ioc_right h))

theorem packed_gap {D : Finset ℕ} {x y : ℕ} (hxy : x ≤ y) :
    packed D y + (Ioc x y ∩ D).card = packed D x + (y-x) := by
  have split : (Ioc 0 y \ D) = (Ioc 0 x \ D) ∪ (Ioc x y \ D) := by
    ext z
    simp only [mem_union, mem_sdiff, mem_Ioc]
    by_cases hz : z ∈ D <;> simp [hz]; omega
  have apart : Disjoint (Ioc 0 x \ D) (Ioc x y \ D) := by
    apply disjoint_left.mpr
    intro z ha hb
    have left := (mem_Ioc.mp (mem_sdiff.mp ha).1).2
    have right := (mem_Ioc.mp (mem_sdiff.mp hb).1).1
    omega
  rw [packed, split, card_union_of_disjoint apart, add_assoc, card_sdiff_add_card_inter, Nat.card_Ioc]
  rfl

private theorem strict_packed {D : Finset ℕ} {x y : ℕ} (h : x < y) (hy : y ∉ D) :
    packed D x < packed D y := by
  apply card_lt_card
  apply (ssubset_iff_of_subset (Finset.sdiff_subset_sdiff_left D (Ioc_subset_Ioc_right h.le))).mpr
  exact ⟨y, mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨by omega, le_rfl⟩, hy⟩,
    fun hm => h.not_ge (mem_Ioc.mp (mem_sdiff.mp hm).1).2⟩

/-- Lift a progression through the increasing map on retained sites. -/
theorem lift_packed_progression {S D : Finset ℕ}
    (existsAP : ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a+i*d ∈ S.image (packed D)) :
    ∃ (f : Fin 4 → ℕ) (d : ℕ), 0 < d ∧ StrictMono f ∧ (∀ i, f i ∈ S) ∧
      packed D (f 3) = packed D (f 0) + 3*d ∧
      ∀ i : Fin 3, f i.succ - f i.castSucc = d + (Ioc (f i.castSucc) (f i.succ) ∩ D).card := by
  obtain ⟨a,d,hd,hap⟩ := existsAP
  choose f hf hval using fun i : Fin 4 => mem_image.mp (hap i i.isLt)
  have increasing : StrictMono f := by
    intro i j hij
    by_contra! h
    have bad := packed_mono D h
    rw [hval, hval] at bad
    have := Nat.mul_lt_mul_of_pos_right (show (i : ℕ) < j from hij) hd
    omega
  refine ⟨f, d, hd, increasing, hf, by simp [hval], fun i => ?_⟩
  have pair := packed_gap (D := D) (increasing (Fin.castSucc_lt_succ (i := i))).le
  rw [hval, hval] at pair
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.add_mul, one_mul] at pair
  omega

/-- Minimal span forces an actual progression after arbitrary nonempty hole deletion. -/
theorem packed_AP_of_jump {M : ℕ} {S D : Finset ℕ} (hS : S ⊆ Icc 1 M)
    (hmin : r 4 (M-1) < S.card) (hD : D ⊆ (Icc 1 M) \ S) (hne : D.Nonempty) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a+i*d ∈ S.image (packed D) := by
  have outside {x : ℕ} (hx : x ∈ S) : x ∉ D := fun h => (mem_sdiff.mp (hD h)).2 hx
  have inject : Set.InjOn (packed D) (S : Set ℕ) := by
    intro x hx y hy he
    rcases lt_trichotomy x y with h | h | h
    · exact ((strict_packed h (outside hy)).ne he).elim
    · exact h
    · exact ((strict_packed h (outside hx)).ne he.symm).elim
  have htop : packed D M < M := by
    have sub : D ⊆ Ioc 0 M := by
      intro u hu
      exact mem_Ioc.mpr (mem_Icc.mp (mem_sdiff.mp (hD hu)).1)
    have card := card_sdiff_add_card_eq_card sub
    rw [Nat.card_Ioc, Nat.sub_zero] at card
    have := card_pos.mpr hne
    unfold packed
    omega
  have interval : S.image (packed D) ⊆ Icc 1 (M-1) := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨hx1,hxM⟩ := mem_Icc.mp (hS hx)
    have bot := strict_packed (show 0 < x by omega) (outside hx)
    have top := packed_mono D hxM
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have existsAP : ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a+i*d ∈ S.image (packed D) := by
    by_contra hn
    have bound := card_le_maxCard interval (free_of_noAP (by decide : 1 < 4) hn)
    rw [card_image_of_injOn inject] at bound
    exact (not_lt_of_ge bound) hmin
  exact existsAP

/-- Each nonempty choice of holes forces an original quadruple for which
the three gaps, after subtracting deletions in each gap, have equal positive size. -/
theorem subset_obstruction {M : ℕ} {S D : Finset ℕ} (hS : S ⊆ Icc 1 M)
    (hmin : r 4 (M-1) < S.card) (hD : D ⊆ (Icc 1 M) \ S) (hne : D.Nonempty) :
    ∃ (f : Fin 4 → ℕ) (d : ℕ), 0 < d ∧ StrictMono f ∧ (∀ i, f i ∈ S) ∧
      packed D (f 3) = packed D (f 0) + 3*d ∧
      ∀ i : Fin 3, f i.succ - f i.castSucc = d + (Ioc (f i.castSucc) (f i.succ) ∩ D).card := by
  exact lift_packed_progression (packed_AP_of_jump hS hmin hD hne)

end GapCompression

#print axioms GapCompression.subset_obstruction
