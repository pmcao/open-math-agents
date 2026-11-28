import GapCounting
import HoleCube

/-! Apply the Alon–Füredi Boolean-cube bound to hole deletions in a shortest-span extremizer. -/

namespace GapCompression
open Finset MvPolynomial Erdos142

abbrev Triple := ℕ × ℕ × ℕ

def leftInterval (p : Triple) := Ioc p.1 p.2.1
def rightInterval (p : Triple) := Ioc p.2.1 p.2.2
def imbalance (p : Triple) : ℤ := ((p.2.1-p.1 : ℕ) : ℤ) - ((p.2.2-p.2.1 : ℕ) : ℤ)

/-- An admissible collection of triples intercepts one of the two consecutive
triples of every quadruple of S. Each member has unequal gaps in S. -/
def Hits (T : Finset Triple) (S : Finset ℕ) :=
  (∀ p ∈ T, imbalance p ≠ 0) ∧ ∀ f ∈ quads S,
    (f 0,f 1,f 2) ∈ T ∨ (f 1,f 2,f 3) ∈ T

def active (U : Finset ℕ) (p : Triple) : Prop :=
  ¬Disjoint U (leftInterval p ∪ rightInterval p)

instance (U : Finset ℕ) (p : Triple) : Decidable (active U p) := by
  unfold active
  infer_instance

private noncomputable def erasedCount (U J : Finset ℕ) : MvPolynomial U ℤ := by
  classical
  exact ∑ i ∈ univ.filter (fun i : U => (i : ℕ) ∈ J), (1-X i)

private noncomputable def factor (U : Finset ℕ) (p : Triple) : MvPolynomial U ℤ :=
  C (imbalance p) - erasedCount U (leftInterval p) + erasedCount U (rightInterval p)

private def deleted (U : Finset ℕ) (v : U → ℤ) : Finset ℕ :=
  ((univ : Finset U).filter (fun i => v i = 0)).image Subtype.val

private theorem eval_count (U J : Finset ℕ) (v : U → ℤ) (hv : ∀ i, v i = 0 ∨ v i = 1) :
    eval v (erasedCount U J) = ((J ∩ deleted U v).card : ℤ) := by
  classical
  let A := univ.filter (fun i : U => (i : ℕ) ∈ J)
  have heq : J ∩ deleted U v = (A.filter (fun i => v i = 0)).image Subtype.val := by
    ext n
    simp only [deleted, A, mem_inter, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hn,i,hi,rfl⟩
      exact ⟨i,⟨hn,hi⟩,rfl⟩
    · rintro ⟨i,⟨hn,hi⟩,rfl⟩
      exact ⟨hn,i,hi,rfl⟩
  rw [heq, card_image_of_injective _ Subtype.val_injective]
  simp only [erasedCount, map_sum, map_sub, map_one, eval_X]
  change ∑ i ∈ A, (1-v i) = _
  rw [← Finset.sum_boole]
  apply sum_congr rfl
  intro i _
  rcases hv i with h | h <;> simp [h]

private theorem degree_factor (U : Finset ℕ) (p : Triple) : (factor U p).totalDegree ≤ 1 := by
  have deg (J : Finset ℕ) : (erasedCount U J).totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_sub _ _).trans (by simp)
  exact (totalDegree_add _ _).trans (max_le
    ((totalDegree_sub _ _).trans (max_le (by rw [totalDegree_C]; decide) (deg _))) (deg _))

private theorem eval_at_one (U : Finset ℕ) (p : Triple) :
    eval (fun _ => 1) (factor U p) = imbalance p := by
  classical
  simp [factor, erasedCount]

private theorem inactive_constant {U : Finset ℕ} {p : Triple} (hn : ¬active U p) :
    factor U p = C (imbalance p) := by
  classical
  have hd : Disjoint U (leftInterval p ∪ rightInterval p) := not_not.mp hn
  have empty (J : Finset ℕ) (hj : J ⊆ leftInterval p ∪ rightInterval p) :
      (univ.filter (fun i : U => (i : ℕ) ∈ J)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact disjoint_left.mp hd i.property (hj (mem_filter.mp hi).2)
  unfold factor erasedCount
  rw [empty _ subset_union_left, empty _ subset_union_right]
  simp

/-- Every eligible set U of holes has at least |U| distinct active triples in
any family hitting all quadruples. This is the local inequality in Hall's theorem. -/
theorem local_hole_bound {M : ℕ} {S U : Finset ℕ} {F : Finset Triple}
    (hS : S ⊆ Icc 1 M) (hmin : r 4 (M-1) < S.card) (hU : U ⊆ Icc 1 M \ S)
    (hit : Hits F S) :
    U.card ≤ (F.filter (active U)).card := by
  classical
  let A := F.filter (active U)
  let P := ∏ p ∈ A, factor U p
  have hone : eval (fun _ => 1) P ≠ 0 := by
    simp only [P, map_prod, eval_at_one, Finset.prod_ne_zero_iff]
    intro p hp
    exact hit.1 p (mem_filter.mp hp).1
  have hzero (v : U → ℤ) (hv : ∀ i, v i = 0 ∨ v i = 1) (hn : ∃ i, v i = 0) : eval v P = 0 := by
    let D := deleted U v
    have subset : D ⊆ U := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact i.property
    obtain ⟨i,hi⟩ := hn
    have ne : D.Nonempty := ⟨i, mem_image.mpr ⟨i, by simp [hi], rfl⟩⟩
    obtain ⟨f,d,_,hm,hf,_,hg⟩ := subset_obstruction hS hmin (subset.trans hU) ne
    have zero_of {p : Triple} (hp : p ∈ F) (hval : eval v (factor U p) = 0) : eval v P = 0 := by
      have hact : active U p := by
        by_contra no
        rw [inactive_constant no, eval_C] at hval
        exact hit.1 _ hp hval
      rw [show P = ∏ p ∈ A, factor U p from rfl, map_prod]
      exact Finset.prod_eq_zero (mem_filter.mpr ⟨hp,hact⟩) hval
    have val (p : Triple) : eval v (factor U p) =
        imbalance p - ((leftInterval p ∩ D).card : ℤ) + (rightInterval p ∩ D).card := by
      simp only [factor,map_add,map_sub,eval_C,eval_count U _ v hv,D]
    rcases hit.2 f (mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hf, hm⟩) with left | right
    · apply zero_of left
      rw [val]
      have e₀ := hg 0
      have e₁ := hg 1
      change f 1-f 0 = d + (Ioc (f 0) (f 1) ∩ D).card at e₀
      change f 2-f 1 = d + (Ioc (f 1) (f 2) ∩ D).card at e₁
      dsimp [imbalance, leftInterval, rightInterval]
      omega
    · apply zero_of right
      rw [val]
      have e₁ := hg 1
      have e₂ := hg 2
      change f 2-f 1 = d + (Ioc (f 1) (f 2) ∩ D).card at e₁
      change f 3-f 2 = d + (Ioc (f 2) (f 3) ∩ D).card at e₂
      dsimp [imbalance, leftInterval, rightInterval]
      omega
  calc
    U.card = Fintype.card U := (Fintype.card_coe U).symm
    _ ≤ P.totalDegree := cube_degree P hone hzero
    _ ≤ ∑ p ∈ A, (factor U p).totalDegree := totalDegree_finsetProd A _
    _ ≤ ∑ _ ∈ A, 1 := sum_le_sum fun p _ => degree_factor U p
    _ = _ := by simp [A]

/-- The holes admit distinct representatives among intercepting triples,
and each assigned triple crosses its assigned hole. -/
theorem matching_of_hits {M : ℕ} {S : Finset ℕ} {F : Finset Triple}
    (hS : S ⊆ Icc 1 M) (hmin : r 4 (M-1) < S.card) (hit : Hits F S) :
    ∃ pick : (Icc 1 M \ S : Finset ℕ) → Triple, Function.Injective pick ∧
      ∀ z, pick z ∈ F ∧ (z : ℕ) ∈ leftInterval (pick z) ∪ rightInterval (pick z) := by
  classical
  let H := Icc 1 M \ S
  let adj (z : H) := F.filter fun p => (z : ℕ) ∈ leftInterval p ∪ rightInterval p
  obtain ⟨pick, hi, hp⟩ := (all_card_le_biUnion_card_iff_exists_injective adj).mp (by
    intro B
    let U := B.image Subtype.val
    have hU : U ⊆ H := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact i.property
    have covers : F.filter (active U) ⊆ B.biUnion adj := by
      intro p hp
      obtain ⟨hpF,hactive⟩ := mem_filter.mp hp
      obtain ⟨x,hx,hmem⟩ := not_disjoint_iff.mp hactive
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      exact mem_biUnion.mpr ⟨z,hz, mem_filter.mpr ⟨hpF,hmem⟩⟩
    calc
      B.card = U.card := (card_image_of_injective B Subtype.val_injective).symm
      _ ≤ _ := local_hole_bound hS hmin hU hit
      _ ≤ _ := card_le_card covers)
  exact ⟨pick, hi, fun z => mem_filter.mp (hp z)⟩

/-- The increasing triples of S whose gaps are unequal. -/
def nonMidpoints (S : Finset ℕ) : Finset Triple :=
  (S ×ˢ S ×ˢ S).filter fun p => p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧ imbalance p ≠ 0

private theorem hits_nonMidpoints {S : Finset ℕ} (hfree : (S : Set ℕ).IsAPOfLengthFree 4) :
    Hits (nonMidpoints S) S := by
  classical
  refine ⟨fun p hp => (mem_filter.mp hp).2.2.2, ?_⟩
  intro f hf
  obtain ⟨hpoints, hmono⟩ := mem_filter.mp hf
  have hm := Fintype.mem_piFinset.mp hpoints
  have h01 := hmono (by decide : (0 : Fin 4) < 1)
  have h12 := hmono (by decide : (1 : Fin 4) < 2)
  have h23 := hmono (by decide : (2 : Fin 4) < 3)
  by_cases h : imbalance (f 0,f 1,f 2) = 0
  · right
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hm 1,mem_product.mpr ⟨hm 2,hm 3⟩⟩,h12,h23,?_⟩
    intro e
    dsimp [imbalance] at h e
    apply OMA.R_Erdos142_erdos_142_variants_lower_R2.no_positive_step (by decide : 1 < 4) hfree
    refine ⟨f 0, f 1-f 0, by omega, ?_⟩
    intro i hi
    change f 0 + i*(f 1-f 0) ∈ S
    interval_cases i
    · simpa using hm 0
    · simpa only [show f 0+1*(f 1-f 0) = f 1 by omega] using hm 1
    · simpa only [show f 0+2*(f 1-f 0) = f 2 by omega] using hm 2
    · simpa only [show f 0+3*(f 1-f 0) = f 3 by omega] using hm 3
  · left
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hm 0,mem_product.mpr ⟨hm 1,hm 2⟩⟩,h01,h12,h⟩

theorem nonMidpoints_card (S : Finset ℕ) : (nonMidpoints S).card ≤ S.card.choose 3 := by
  rw [← card_powersetCard]
  apply card_le_card_of_injOn (fun p : Triple => ({p.1,p.2.1,p.2.2} : Finset ℕ))
  · rintro ⟨x,y,w⟩ hp
    obtain ⟨hmem,hxy,hyw,_⟩ := mem_filter.mp hp
    obtain ⟨hx,hrest⟩ := mem_product.mp hmem
    obtain ⟨hy,hw⟩ := mem_product.mp hrest
    exact mem_powersetCard.mpr ⟨insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hw)),
      by simp [hxy.ne, hyw.ne, (hxy.trans hyw).ne]⟩
  · rintro ⟨x,y,w⟩ hp ⟨a,b,c⟩ hq he
    obtain ⟨_,hxy,hyw,_⟩ := mem_filter.mp hp
    obtain ⟨_,hab,hbc,_⟩ := mem_filter.mp hq
    change ({x,y,w} : Finset ℕ) = {a,b,c} at he
    have eqmem (n : ℕ) : (n = x ∨ n = y ∨ n = w) ↔ (n = a ∨ n = b ∨ n = c) := by
      simpa using (show n ∈ ({x,y,w} : Finset ℕ) ↔ n ∈ ({a,b,c} : Finset ℕ) by rw [he])
    have eq1 := eqmem x
    have eq2 := eqmem y
    have eq3 := eqmem w
    have eq4 := eqmem a
    have eq5 := eqmem c
    change x < y at hxy
    change y < w at hyw
    change a < b at hab
    change b < c at hbc
    have : x = a := by omega
    have : y = b := by omega
    have : w = c := by omega
    simp_all

/-- Choose distinct nonarithmetic triples of the extremizer for all its holes. -/
theorem hole_matching {M : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 M)
    (hmin : r 4 (M-1) < S.card) (hfree : (S : Set ℕ).IsAPOfLengthFree 4) :
    ∃ pick : (Icc 1 M \ S : Finset ℕ) → Triple, Function.Injective pick ∧
      ∀ z, pick z ∈ nonMidpoints S ∧ (z : ℕ) ∈ leftInterval (pick z) ∪ rightInterval (pick z) :=
  matching_of_hits hS hmin (hits_nonMidpoints hfree)

/-- The total hole count itself is bounded by the number of unequal-gap triples.
In particular every shortest-span extremizer of size n has span at most n+choose(n,3). -/
theorem extremal_span_bound {M : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 M)
    (hmin : r 4 (M-1) < S.card) (hfree : (S : Set ℕ).IsAPOfLengthFree 4) :
    M ≤ S.card + (nonMidpoints S).card ∧ M ≤ S.card + S.card.choose 3 := by
  have bound := local_hole_bound hS hmin (Finset.Subset.refl (Icc 1 M \ S)) (hits_nonMidpoints hfree)
  have count := bound.trans (card_filter_le ..)
  have sz := card_sdiff_add_card_eq_card hS
  rw [Nat.card_Icc] at sz
  have h := nonMidpoints_card S
  omega

end GapCompression
#print axioms GapCompression.local_hole_bound
#print axioms GapCompression.matching_of_hits
#print axioms GapCompression.hole_matching
#print axioms GapCompression.extremal_span_bound
