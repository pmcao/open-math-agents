import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1
import Mathlib
open Finset
open scoped Classical
namespace FixedSample
theorem contains_le {U Y : Finset ℕ} (hY : Y ⊆ U) (s : ℕ) :
    ((U.powersetCard s).filter (fun S => Y ⊆ S)).card ≤
      (U.card-Y.card).choose (s-Y.card) := by
  have h := card_le_card_of_injOn (s := (U.powersetCard s).filter (fun S => Y ⊆ S))
    (t := (U \ Y).powersetCard (s-Y.card)) (fun S => S \ Y) (by
      intro S hS
      obtain ⟨hs, hy⟩ := mem_filter.mp hS
      obtain ⟨hu, he⟩ := mem_powersetCard.mp hs
      exact mem_powersetCard.mpr ⟨fun x hx => mem_sdiff.mpr
        ⟨hu (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩, by rw [card_sdiff_of_subset hy,he]⟩)
    (by
      intro A hA B hB he
      have ha := (mem_filter.mp hA).2
      have hb := (mem_filter.mp hB).2
      simpa [sdiff_union_of_subset ha, sdiff_union_of_subset hb] using congrArg (fun T => T ∪ Y) he)
  simpa [card_powersetCard, card_sdiff_of_subset hY] using h

noncomputable def bad (U C : Finset ℕ) (s t : ℕ) :=
  (C.powersetCard t).biUnion (fun Y => (U.powersetCard s).filter (fun S => Y ⊆ S))

theorem bad_card {U C : Finset ℕ} (hC : C ⊆ U) (s t : ℕ) :
    (bad U C s t).card ≤ C.card.choose t * (U.card-t).choose (s-t) := by
  unfold bad
  rw [← card_powersetCard t C]
  apply card_biUnion_le_card_mul
  intro Y hY
  obtain ⟨hy,ht⟩ := mem_powersetCard.mp hY
  simpa [ht] using contains_le (hy.trans hC) s

theorem mem_bad {U C S : Finset ℕ} {s t : ℕ} (hS : S ∈ U.powersetCard s)
    (h : t ≤ (S ∩ C).card) : S ∈ bad U C s t := by
  obtain ⟨Y,hy,ht⟩ := exists_subset_card_eq h
  exact mem_biUnion.mpr ⟨Y, mem_powersetCard.mpr ⟨hy.trans inter_subset_right,ht⟩,
    mem_filter.mpr ⟨hS,hy.trans inter_subset_left⟩⟩

theorem deletion {S : Finset ℕ} (E : Finset (Finset ℕ)) {b : ℕ}
    (hE : ∀ e ∈ E, e.Nonempty) (hs : (E.filter (fun e => e ⊆ S)).card < b) :
    ∃ A ⊆ S, S.card < A.card+b ∧ ∀ e ∈ E, ¬ e ⊆ A := by
  classical
  let G := E.filter (fun e => e ⊆ S)
  let f : Finset ℕ → ℕ := fun e => if h : e.Nonempty then e.min' h else 0
  have hf : ∀ e ∈ E, f e ∈ e := by
    intro e he
    simp [f, hE e he, min'_mem]
  let D := G.image f
  have hD : D ⊆ S := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    obtain ⟨hee,hes⟩ := mem_filter.mp he
    exact hes (hf e hee)
  refine ⟨S \ D,sdiff_subset,?_,?_⟩
  · have hcard : D.card ≤ G.card := card_image_le
    have hs' : G.card < b := hs
    have hd := card_le_card hD
    rw [card_sdiff_of_subset hD]
    omega
  · intro e he hsub
    have heG : e ∈ G := mem_filter.mpr ⟨he,hsub.trans sdiff_subset⟩
    exact (mem_sdiff.mp (hsub (hf e he))).2 (mem_image_of_mem f heG)


theorem sample_delete (U : Finset ℕ) (F E : Finset (Finset ℕ)) (s t b j : ℕ)
    (hF : ∀ C ∈ F, C ⊆ U) (hj : 0 < j)
    (hE : ∀ e ∈ E, e ⊆ U ∧ e.card = j)
    (budget : b * (∑ C ∈ F, C.card.choose t * (U.card-t).choose (s-t)) +
      E.card * (U.card-j).choose (s-j) < b * U.card.choose s) :
    ∃ A ⊆ U, s < A.card+b ∧ (∀ e ∈ E, ¬ e ⊆ A) ∧
      ∀ C ∈ F, (A ∩ C).card < t := by
  classical
  let P := U.powersetCard s
  let B := F.biUnion (fun C => bad U C s t)
  let G := P \ B
  have hc : B.card ≤ ∑ C ∈ F, C.card.choose t * (U.card-t).choose (s-t) :=
    le_trans card_biUnion_le (sum_le_sum fun C hC => bad_card (hF C hC) s t)
  obtain ⟨S, hS, heS⟩ : ∃ S ∈ G, (E.filter (fun e => e ⊆ S)).card < b := by
    by_contra! h
    have hd := card_nsmul_le_card_nsmul (R := ℕ) (s := G) (t := E)
      (r := fun S e => e ⊆ S) (m := b) (n := (U.card-j).choose (s-j)) h (by
        intro e he
        calc
          _ ≤ ((U.powersetCard s).filter (fun S => e ⊆ S)).card := by
            apply card_le_card
            intro S hS
            obtain ⟨hg,hes⟩ := mem_filter.mp hS
            exact mem_filter.mpr ⟨(mem_sdiff.mp hg).1,hes⟩
          _ ≤ _ := by simpa [(hE e he).2] using contains_le (hE e he).1 s)
    have hd' : b * G.card ≤ E.card * (U.card-j).choose (s-j) := by
      simpa [nsmul_eq_mul, Nat.mul_comm] using hd
    have hp : P.card ≤ G.card+B.card := card_le_card_sdiff_add_card
    have hP : P.card = U.card.choose s := card_powersetCard _ _
    have hu := Nat.mul_le_mul_left b hp
    rw [Nat.mul_add,hP] at hu
    have hv := Nat.mul_le_mul_left b hc
    omega
  obtain ⟨hSP,hSB⟩ := mem_sdiff.mp hS
  obtain ⟨hSU,hs⟩ := mem_powersetCard.mp hSP
  obtain ⟨A,hAS,hsize,hAE⟩ := deletion E (fun e he =>
    card_pos.mp (by rw [(hE e he).2]; exact hj)) heS
  refine ⟨A,hAS.trans hSU,hs ▸ hsize,hAE,?_⟩
  intro C hC
  by_contra! h
  apply hSB
  exact mem_biUnion.mpr ⟨C,hC,mem_bad hSP (h.trans (card_le_card
    (fun x hx => mem_inter.mpr ⟨hAS (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩)))⟩


open OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1 (apFree_iff)
def block (p : ℕ × ℕ) : Finset ℕ := {p.1,p.1+p.2,p.1+2*p.2,p.1+3*p.2}
def pairs (n : ℕ) := ((Icc 1 n) ×ˢ (Icc 1 (n/3))).filter fun p => p.1+3*p.2 ≤ n
def edges (n : ℕ) := (pairs n).image block

theorem edges_card (n : ℕ) : (edges n).card ≤ n * (n/3) := by
  calc _ ≤ (pairs n).card := card_image_le
       _ ≤ ((Icc 1 n) ×ˢ (Icc 1 (n/3))).card := card_filter_le _ _
       _ = _ := by simp

theorem uniform {n : ℕ} {e : Finset ℕ} (he : e ∈ edges n) :
    e ⊆ Icc 1 n ∧ e.card = 4 := by
  obtain ⟨⟨a,d⟩,hp,rfl⟩ := mem_image.mp he
  obtain ⟨hp,hl⟩ := mem_filter.mp hp
  obtain ⟨ha,hd⟩ := mem_product.mp hp
  have ha' := mem_Icc.mp ha
  have hd' := mem_Icc.mp hd
  change a+3*d ≤ n at hl
  change 1 ≤ a ∧ a ≤ n at ha'
  change 1 ≤ d ∧ d ≤ n/3 at hd'
  constructor
  · intro x hx
    simp [block] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> apply mem_Icc.mpr <;> omega
  · change Finset.card (insert a (insert (a+d) (insert (a+2*d) {a+3*d}))) = 4
    rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,card_singleton] <;>
      simp only [mem_insert,mem_singleton] <;> omega

theorem independent {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n)
    (hE : ∀ e ∈ edges n, ¬ e ⊆ A) : (A : Set ℕ).IsAPOfLengthFree 4 := by
  apply (apFree_iff (by norm_num)).mpr
  rintro ⟨a,d,hd,hp⟩
  have h0 : a ∈ A := by simpa using hp 0 (by decide)
  have h1 : a+d ∈ A := by simpa using hp 1 (by decide)
  have h2 : a+2*d ∈ A := hp 2 (by decide)
  have h3 : a+3*d ∈ A := hp 3 (by decide)
  have ha := mem_Icc.mp (hA h0)
  have hl := (mem_Icc.mp (hA h3)).2
  apply hE (block (a,d)) (mem_image_of_mem _ (mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_Icc.mpr ha,mem_Icc.mpr ⟨hd,by omega⟩⟩,hl⟩))
  intro x hx
  simp only [block,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> assumption

theorem folkman {n s t b : ℕ} (F : Finset (Finset ℕ))
    (hF : ∀ C ∈ F, C ⊆ Icc 1 n)
    (cover : ∀ Y ⊆ Icc 1 n, (Y : Set ℕ).IsAPOfLengthFree 3 → ∃ C ∈ F, Y ⊆ C)
    (budget : b * (∑ C ∈ F, C.card.choose t * (n-t).choose (s-t)) +
      n * (n/3) * (n-4).choose (s-4) < b * n.choose s) :
    ∃ A ⊆ Icc 1 n, s < A.card+b ∧ (A : Set ℕ).IsAPOfLengthFree 4 ∧
      ∀ Y ⊆ A, (Y : Set ℕ).IsAPOfLengthFree 3 → Y.card < t := by
  obtain ⟨A,hA,hs,he,hsmall⟩ := sample_delete (Icc 1 n) F (edges n) s t b 4
    hF (by decide) (fun _ h => uniform h) (by
      simp only [Nat.card_Icc, Nat.add_sub_cancel] 
      exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ (edges_card n)) _) budget)
  refine ⟨A,hA,hs,independent hA he,?_⟩
  intro Y hY h3
  obtain ⟨C,hC,hyc⟩ := cover Y (hY.trans hA) h3
  exact lt_of_le_of_lt (card_le_card (subset_inter hY hyc)) (hsmall C hC)

#print axioms folkman
end FixedSample

