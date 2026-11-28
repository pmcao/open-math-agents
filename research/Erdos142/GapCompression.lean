import Mathlib

/-! This extends the single-site compression in @pmcao's note 180692,
which credits @connoranderson's three-term compression idea. -/

namespace GapCompression
open Finset

/-- No four-free set of this cardinality fits in the shorter interval. -/
def Forced (M n : ℕ) : Prop :=
  ∀ T : Finset ℕ, T ⊆ Icc 1 (M-1) → T.card = n →
    ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a+i*d ∈ T

/-- Deleting any positive width of a vacant run creates a crossing progression.
Its lift has exactly one enlarged gap, of size d+t. -/
theorem crossing {M z g : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 M)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a+i*d ∈ S)
    (hmin : Forced M S.card) (hz : 1 ≤ z) (hend : z+g ≤ M+1)
    (hgap : ∀ x ∈ S, x < z ∨ z+g ≤ x) {t : ℕ} (ht : t ∈ Icc 1 g) :
    ∃ a d : ℕ, 0 < d ∧ a < z ∧ z ≤ a+3*d ∧
      ∀ i < 4, (if a+i*d < z then a+i*d else a+i*d+t) ∈ S := by
  obtain ⟨ht1, htg⟩ := mem_Icc.mp ht
  let pack (x : ℕ) := if x < z then x else x-t
  have back {x : ℕ} (hx : x ∈ S) : (if pack x < z then pack x else pack x+t) = x := by
    have := hgap x hx
    dsimp [pack]
    split_ifs <;> omega
  have hcard : (S.image pack).card = S.card := by
    apply card_image_of_injOn
    intro x hx y hy e
    rw [← back hx, ← back hy, e]
  have hsub : S.image pack ⊆ Icc 1 (M-1) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have := mem_Icc.mp (hS hx)
    have := hgap x hx
    apply mem_Icc.mpr
    dsimp [pack]
    split_ifs <;> omega
  obtain ⟨a, d, hd, hap⟩ := hmin _ hsub hcard
  have liftTerm (i : ℕ) (hi : i < 4) :
      (if a+i*d < z then a+i*d else a+i*d+t) ∈ S := by
    obtain ⟨x, hx, e⟩ := mem_image.mp (hap i hi)
    rw [← e, back hx]
    exact hx
  have left : a < z := by
    by_contra! hn
    apply hfree
    refine ⟨a+t, d, hd, fun i hi => ?_⟩
    have mem := liftTerm i hi
    rw [if_neg (by omega)] at mem
    simpa only [show a+t+i*d = a+i*d+t by omega] using mem
  have right : z ≤ a+3*d := by
    by_contra! hn
    apply hfree
    refine ⟨a, d, hd, fun i hi => ?_⟩
    have mem := liftTerm i hi
    have := Nat.mul_le_mul_right d (show i ≤ 3 by omega)
    rwa [if_pos (by omega)] at mem
  exact ⟨a, d, hd, left, right, liftTerm⟩

/-- A triple crossing the cut records the compression width as the absolute
difference of its successive gaps. -/
theorem triple_of_crossing {S : Finset ℕ} {a d z t : ℕ} (hd : 0 < d)
    (hl : a < z) (hr : z ≤ a+3*d)
    (hap : ∀ i < 4, (if a+i*d < z then a+i*d else a+i*d+t) ∈ S) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ w ∈ S, x < y ∧ y < w ∧ x < z ∧ z ≤ w ∧
      Nat.dist (y-x) (w-y) = t := by
  have h0 := hap 0 (by decide)
  have h1 := hap 1 (by decide)
  have h2 := hap 2 (by decide)
  have h3 := hap 3 (by decide)
  simp only [zero_mul, add_zero, if_pos hl] at h0
  simp only [one_mul] at h1
  rw [if_neg (by omega)] at h3
  by_cases hfirst : a+d < z
  · rw [if_pos hfirst] at h1
    by_cases hsecond : a+2*d < z
    · rw [if_pos hsecond] at h2
      exact ⟨_, h1, _, h2, _, h3, by omega, by omega, hfirst, by omega, by unfold Nat.dist; omega⟩
    · rw [if_neg hsecond] at h2
      exact ⟨_, h0, _, h1, _, h2, by omega, by omega, hl, by omega, by unfold Nat.dist; omega⟩
  · rw [if_neg hfirst] at h1
    rw [if_neg (by omega)] at h2
    exact ⟨_, h0, _, h1, _, h2, by omega, by omega, hl, by omega, by unfold Nat.dist; omega⟩

/-- The ordered triples of S with first and last terms on opposite sides of z. -/
def crossingTriples (S : Finset ℕ) (z : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (S ×ˢ S ×ˢ S).filter fun (x, y, w) => x < y ∧ y < w ∧ x < z ∧ z ≤ w

def defect (p : ℕ × ℕ × ℕ) : ℕ := Nat.dist (p.2.1-p.1) (p.2.2-p.2.1)

/-- Every deletion width is represented. In particular a run of g holes
needs at least g distinct crossing triples in the original extremizer. -/
theorem defect_interval {M z g : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 M)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a+i*d ∈ S)
    (hmin : Forced M S.card) (hz : 1 ≤ z) (hend : z+g ≤ M+1)
    (hgap : ∀ x ∈ S, x < z ∨ z+g ≤ x) :
    Icc 1 g ⊆ (crossingTriples S z).image defect := by
  intro t ht
  obtain ⟨a, d, hd, hl, hr, hap⟩ := crossing hS hfree hmin hz hend hgap ht
  obtain ⟨x, hx, y, hy, w, hw, hxy, hyw, hxz, hzw, he⟩ := triple_of_crossing hd hl hr hap
  exact mem_image.mpr ⟨(x,y,w), mem_filter.mpr ⟨mem_product.mpr ⟨hx, mem_product.mpr ⟨hy,hw⟩⟩,
    hxy, hyw, hxz, hzw⟩, he⟩

private theorem pair_mem {U : Finset ℕ} {x y : ℕ} (hx : x ∈ U) (hy : y ∈ U) (hlt : x < y) :
    ({x,y} : Finset ℕ) ∈ U.powersetCard 2 := by
  exact mem_powersetCard.mpr ⟨insert_subset hx (singleton_subset_iff.mpr hy), by simp [hlt.ne]⟩

private theorem ordered_pair {x y u v : ℕ} (hxy : x < y) (huv : u < v)
    (he : ({x,y} : Finset ℕ) = {u,v}) : x = u ∧ y = v := by
  have e : ({x,y} : Set ℕ) = {u,v} := by simpa using congrArg ((↑) : Finset ℕ → Set ℕ) he
  rcases Set.pair_eq_pair_iff.mp e with h | h <;> omega

/-- Count the choices for a triple by choosing two unordered points on one
side of the cut and one point on the other side. -/
theorem crossing_triple_bound (S : Finset ℕ) (z : ℕ) :
    let l := (S.filter (· < z)).card
    let r := (S.filter (z ≤ ·)).card
    (crossingTriples S z).card ≤ l.choose 2 * r + l * r.choose 2 := by
  classical
  let L := S.filter (· < z)
  let R := S.filter (z ≤ ·)
  let target := ((L.powersetCard 2) ×ˢ R).disjSum (L ×ˢ R.powersetCard 2)
  let encode (p : ℕ × ℕ × ℕ) : (Finset ℕ × ℕ) ⊕ (ℕ × Finset ℕ) :=
    if p.2.1 < z then Sum.inl ({p.1,p.2.1}, p.2.2) else Sum.inr (p.1, {p.2.1,p.2.2})
  suffices hb : (crossingTriples S z).card ≤ target.card by
    simpa [target, L, R, card_disjSum, card_product, card_powersetCard] using hb
  apply card_le_card_of_injOn encode
  · rintro ⟨x,y,w⟩ hp
    obtain ⟨hm,hxy,hyw,hxz,hzw⟩ := mem_filter.mp hp
    obtain ⟨hx, hywS⟩ := mem_product.mp hm
    obtain ⟨hy, hw⟩ := mem_product.mp hywS
    have hxL : x ∈ L := mem_filter.mpr ⟨hx,hxz⟩
    have hwR : w ∈ R := mem_filter.mpr ⟨hw,hzw⟩
    by_cases h : y < z
    · exact (show encode (x,y,w) ∈ target from by
        simpa [encode, h, target] using And.intro (pair_mem hxL (mem_filter.mpr ⟨hy,h⟩) hxy) hwR)
    · have hyR : y ∈ R := mem_filter.mpr ⟨hy, Nat.le_of_not_gt h⟩
      simpa [encode, h, target] using And.intro hxL (pair_mem hyR hwR hyw)
  · rintro ⟨x,y,w⟩ hp ⟨u,v,b⟩ hq he
    obtain ⟨_,hxy,hyw,_,_⟩ := mem_filter.mp hp
    obtain ⟨_,huv,hvb,_,_⟩ := mem_filter.mp hq
    by_cases hy : y < z <;> by_cases hv : v < z <;> simp [encode, hy, hv] at he
    · obtain ⟨hpairs, rfl⟩ := he
      obtain ⟨rfl,rfl⟩ := ordered_pair hxy huv hpairs
      rfl
    · obtain ⟨rfl, hpairs⟩ := he
      obtain ⟨rfl,rfl⟩ := ordered_pair hyw hvb hpairs
      rfl

end GapCompression
