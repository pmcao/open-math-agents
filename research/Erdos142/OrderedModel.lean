import HoleMatching
import SparseAffine

/-! A one-dimensional order-preserving compression which introduces no new three-term progressions. -/

namespace GapCompression
open Finset

def rankIn (R : Finset ℕ) (x : ℕ) := (R.filter (· ≤ x)).card
def position (S K : Finset ℕ) (x : ℕ) := rankIn S x + rankIn K x

private theorem rank_mono (R : Finset ℕ) : Monotone (rankIn R) := by
  intro x y h
  apply card_le_card
  intro z hz
  exact mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.trans h⟩

private theorem rank_strict {R : Finset ℕ} {x y : ℕ} (hy : y ∈ R) (hxy : x < y) :
    rankIn R x < rankIn R y := by
  apply card_lt_card
  have sub : R.filter (· ≤ x) ⊆ R.filter (· ≤ y) := by
    intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.trans hxy.le⟩
  apply (ssubset_iff_of_subset sub).mpr
  exact ⟨y,mem_filter.mpr ⟨hy,le_rfl⟩,fun h => hxy.not_ge (mem_filter.mp h).2⟩

private theorem rank_partition {M : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 M) {x : ℕ} (hx : x ≤ M) :
    position S (Icc 1 M \ S) x = x := by
  let J := Icc 1 M
  have eq : ((J \ S).filter (· ≤ x)) = (J.filter (· ≤ x)) \ (S.filter (· ≤ x)) := by
    ext u
    simp [and_assoc, and_comm]
    tauto
  have sub : S.filter (· ≤ x) ⊆ J.filter (· ≤ x) := filter_subset_filter _ hS
  have whole : J.filter (· ≤ x) = Icc 1 x := by
    ext u
    simp only [J, mem_filter,mem_Icc]
    omega
  have card := card_sdiff_add_card_eq_card sub
  unfold position rankIn
  change (S.filter (· ≤ x)).card + ((J \ S).filter (· ≤ x)).card = x
  rw [eq]
  rw [whole, Nat.card_Icc] at card
  rw [whole]
  omega

private theorem rank_gap (R : Finset ℕ) {x y : ℕ} (h : x ≤ y) :
    rankIn R y = rankIn R x + (Ioc x y ∩ R).card := by
  have split : R.filter (· ≤ y) = R.filter (· ≤ x) ∪ (Ioc x y ∩ R) := by
    ext t
    simp only [mem_filter, mem_union, mem_inter, mem_Ioc]
    by_cases ht : t ∈ R <;> simp [ht]; omega
  have disj : Disjoint (R.filter (· ≤ x)) (Ioc x y ∩ R) := by
    apply disjoint_left.mpr
    intro t hl hr
    exact (mem_Ioc.mp (mem_inter.mp hr).1).1.not_ge (mem_filter.mp hl).2
  exact (congrArg Finset.card split).trans (card_union_of_disjoint disj)

theorem position_gap_le {S K : Finset ℕ} (hd : Disjoint S K) {x y : ℕ} (h : x ≤ y) :
    position S K y - position S K x ≤ y-x := by
  let J := Ioc x y
  have dj : Disjoint (J ∩ S) (J ∩ K) := hd.mono inter_subset_right inter_subset_right
  have sub : (J ∩ S) ∪ (J ∩ K) ⊆ J := union_subset inter_subset_left inter_subset_left
  have size := card_le_card sub
  rw [card_union_of_disjoint dj] at size
  have hj : J.card = y-x := Nat.card_Ioc _ _
  have a := rank_gap S h
  have b := rank_gap K h
  change rankIn S y = rankIn S x + (J ∩ S).card at a
  change rankIn K y = rankIn K x + (J ∩ K).card at b
  unfold position
  omega

private def bit (u x : ℕ) : ℤ := if u ≤ x then 1 else 0
private def base (S : Finset ℕ) (p : Triple) : ℤ :=
  (rankIn S p.1 : ℤ) + rankIn S p.2.2 - 2 * rankIn S p.2.1
private def coeff (p : Triple) (u : ℕ) := bit u p.1 + bit u p.2.2 - 2*bit u p.2.1

private theorem affine_eq (S K : Finset ℕ) (p : Triple) :
    base S p + ∑ u ∈ K, coeff p u =
    (position S K p.1 : ℤ) + position S K p.2.2 - 2 * position S K p.2.1 := by
  have digitSum (x : ℕ) : ∑ u ∈ K, bit u x = (rankIn K x : ℤ) := by simp [bit,rankIn]
  simp only [coeff, sum_sub_distrib, sum_add_distrib, ← mul_sum, digitSum, base, position, Nat.cast_add]
  ring

/-- If S lies in [1,M], it has a strictly order-preserving image in [1,n+binom(n,3)]
whose three-term progressions all lift to progressions in S. The construction
retains at most one hole per originally unequal-gap triple. -/
theorem ordered_model {M : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 M) :
    ∃ K ⊆ Icc 1 M \ S, K.card ≤ (nonMidpoints S).card ∧
      ∃ e : ℕ → ℕ, e = position S K ∧ (∀ x y, x ≤ y → e y - e x ≤ y-x) ∧
        StrictMonoOn e (S : Set ℕ) ∧
        (∀ x ∈ S, e x ∈ Icc 1 (S.card + S.card.choose 3)) ∧
        (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z →
          e x + e z = e y + e y → x+z = y+y) := by
  classical
  let H := Icc 1 M \ S
  have good (p : Triple) (hp : p ∈ nonMidpoints S) : base S p + ∑ u ∈ H, coeff p u ≠ 0 := by
    obtain ⟨pts,ha,hb,hne⟩ := mem_filter.mp hp
    obtain ⟨hx, hrest⟩ := mem_product.mp pts
    obtain ⟨hy, hz⟩ := mem_product.mp hrest
    simp only [affine_eq, H, rank_partition hS (mem_Icc.mp (hS hx)).2,
      rank_partition hS (mem_Icc.mp (hS hy)).2, rank_partition hS (mem_Icc.mp (hS hz)).2]
    unfold imbalance at hne
    omega
  obtain ⟨K,hK,hcard,hall⟩ := sparse_affine H (nonMidpoints S) (base S) coeff good
  have dj : Disjoint S K := disjoint_left.mpr fun x hx hmem => (mem_sdiff.mp (hK hmem)).2 hx
  refine ⟨K,hK,hcard,position S K,rfl,fun _ _ h => position_gap_le dj h, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    exact Nat.add_lt_add_of_lt_of_le (rank_strict hy hxy) (rank_mono K hxy.le)
  · intro x hx
    have hpos : 0 < rankIn S x := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,le_rfl⟩⟩
    have hs : rankIn S x ≤ S.card := card_filter_le ..
    have hk : rankIn K x ≤ K.card := card_filter_le ..
    have := nonMidpoints_card S
    exact mem_Icc.mpr ⟨by unfold position; omega, by unfold position; omega⟩
  · intro x hx y hy z hz hxy hyz he
    by_contra hn
    have neq : imbalance (x,y,z) ≠ 0 := by dsimp [imbalance]; omega
    have hm : (x,y,z) ∈ nonMidpoints S := mem_filter.mpr
      ⟨mem_product.mpr ⟨hx,mem_product.mpr ⟨hy,hz⟩⟩,hxy,hyz,neq⟩
    have invalid := hall (x,y,z) hm
    rw [affine_eq] at invalid
    dsimp only at invalid
    omega

/-- A four-term progression in the image would lift to two consecutive
midpoint equations with a common gap, hence to a four-term progression in S. -/
theorem four_free_image {S : Finset ℕ} {e : ℕ → ℕ} (hinj : StrictMonoOn e (S : Set ℕ))
    (href : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z →
      e x + e z = e y + e y → x+z = y+y)
    (hfree : (S : Set ℕ).IsAPOfLengthFree 4) : ((S.image e : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4 := by
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide : 1 < 4)
  rintro ⟨a,d,hd,ap⟩
  choose f hf he using fun i : Fin 4 => mem_image.mp (ap i i.isLt)
  have mono : StrictMono f := by
    intro i j hij
    by_contra! rev
    have h := hinj.monotoneOn (hf j) (hf i) rev
    rw [he,he] at h
    have := Nat.mul_lt_mul_of_pos_right (show (i : ℕ) < j from hij) hd
    omega
  have h01 := mono (by decide : (0 : Fin 4) < 1)
  have h12 := mono (by decide : (1 : Fin 4) < 2)
  have h23 := mono (by decide : (2 : Fin 4) < 3)
  have m1 := href _ (hf 0) _ (hf 1) _ (hf 2) h01 h12 (by simp [he]; omega)
  have m2 := href _ (hf 1) _ (hf 2) _ (hf 3) h12 h23 (by simp [he]; omega)
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2.no_positive_step (by decide : 1 < 4) hfree
  refine ⟨f 0, f 1-f 0, by omega, fun i hi => ?_⟩
  change f 0 + i*(f 1-f 0) ∈ S
  interval_cases i
  · simpa using hf 0
  · simpa only [show f 0+1*(f 1-f 0) = f 1 by omega] using hf 1
  · simpa only [show f 0+2*(f 1-f 0) = f 2 by omega] using hf 2
  · simpa only [show f 0+3*(f 1-f 0) = f 3 by omega] using hf 3

/-- A gapwise nonexpanding model preserves four-freeness and cardinality. -/
theorem four_free_model {M : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 M)
    (hfree : (S : Set ℕ).IsAPOfLengthFree 4) :
    ∃ e : ℕ → ℕ, StrictMonoOn e (S : Set ℕ) ∧
      (∀ x y, x ≤ y → e y - e x ≤ y-x) ∧
      S.image e ⊆ Icc 1 (S.card + S.card.choose 3) ∧
      (S.image e).card = S.card ∧ ((S.image e : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4 := by
  obtain ⟨_,_,_,e,_,hle,hs,hr,href⟩ := ordered_model hS
  exact ⟨e,hs,hle,image_subset_iff.mpr hr,card_image_of_injOn hs.injOn,four_free_image hs href hfree⟩

end GapCompression
#print axioms GapCompression.ordered_model
#print axioms GapCompression.four_free_model
