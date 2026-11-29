import DenseCoverRefutation
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1

open Finset
open scoped Classical
namespace FivePad

def point (n b i : ℕ) := 10*n+5*b+i
def pad (n : ℕ) (B : Finset ℕ) :=
  (B ×ˢ range 3).image (fun bi => point n bi.1 bi.2)
def triple (n b : ℕ) : Finset ℕ := {point n b 0,point n b 1,point n b 2}

theorem mem_pad {n x : ℕ} {B : Finset ℕ} :
    x ∈ pad n B ↔ ∃ b∈B, ∃ i<3, point n b i=x := by
  simp [pad,mem_image,Prod.exists, and_assoc]

theorem pad_card (n : ℕ) (B : Finset ℕ) : (pad n B).card = 3*B.card := by
  unfold pad
  rw [card_image_of_injOn,card_product,card_range,Nat.mul_comm]
  intro ⟨b,i⟩ h ⟨c,j⟩ h' he
  simp only [mem_coe,mem_product,mem_range] at h h'
  simp only [point] at he
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

theorem pad_sep {n : ℕ} (hn : 2≤n) {B : Finset ℕ} (hB : B ⊆ Icc 1 n)
    {x : ℕ} (hx : x∈pad n B) : 10*n ≤ x ∧ x ≤ 16*n := by
  obtain ⟨b,hb,i,hi,rfl⟩ := mem_pad.mp hx
  have := mem_Icc.mp (hB hb)
  dsimp [point]
  omega

theorem pad_four_free {n : ℕ} {B : Finset ℕ}
    (hf : ∀ a d : ℕ, 0<d → a∈B → a+d∈B → a+2*d∈B → False)
    {a d : ℕ} (hd : 0<d) (h0 : a∈pad n B) (h1 : a+d∈pad n B)
    (h2 : a+2*d∈pad n B) (h3 : a+3*d∈pad n B) : False := by
  obtain ⟨b,hb,i,hi,e0⟩ := mem_pad.mp h0
  obtain ⟨c,hc,j,hj,e1⟩ := mem_pad.mp h1
  obtain ⟨f,hf',k,hk,e2⟩ := mem_pad.mp h2
  obtain ⟨g,hg,l,hl,e3⟩ := mem_pad.mp h3
  dsimp [point] at e0 e1 e2 e3
  have hbc : b≤c := by omega
  have hbf : b+f=2*c := by omega
  have hcg : c+g=2*f := by omega
  by_cases h : b=c
  · omega
  · apply hf b (c-b) (by omega) hb
    · simpa [show b+(c-b)=c by omega] using hc
    · simpa [show b+2*(c-b)=f by omega] using hf'

theorem union_four_free {n : ℕ} (hn : 2≤n) {A B : Finset ℕ}
    (hA : A ⊆ Icc 1 n) (hB : B ⊆ Icc 1 n)
    (ha : ∀ a d : ℕ, 0<d → a∈A → a+d∈A → a+2*d∈A → a+3*d∈A → False)
    (hb : ∀ a d : ℕ, 0<d → a∈B → a+d∈B → a+2*d∈B → False)
    {a d : ℕ} (hd : 0<d) (h0 : a∈A∪pad n B) (h1 : a+d∈A∪pad n B)
    (h2 : a+2*d∈A∪pad n B) (h3 : a+3*d∈A∪pad n B) : False := by
  have bounds {x : ℕ} (h : x∈A∪pad n B) : x≤16*n := by
    rcases mem_union.mp h with h|h
    · have := (mem_Icc.mp (hA h)).2; omega
    · exact (pad_sep hn hB h).2
  have hd' := bounds h3
  have hop {x y : ℕ} (he : x∈A) (hy : y∈A∪pad n B) (diff : y≤x+d) : y∈A := by
    rcases mem_union.mp hy with he'|he'
    · exact he'
    · have := (mem_Icc.mp (hA he)).2
      have := (pad_sep hn hB he').1
      omega
  rcases mem_union.mp h0 with he|he
  · have p1 := hop he h1 (by omega)
    have p2 := hop p1 h2 (by omega)
    exact ha a d hd he p1 p2 (hop p2 h3 (by omega))
  · have high := (pad_sep hn hB he).1
    have lift {x : ℕ} (hx : x∈A∪pad n B) (hax : a≤x) : x∈pad n B := by
      rcases mem_union.mp hx with h|h
      · have := (mem_Icc.mp (hA h)).2; omega
      · exact h
    exact pad_four_free hb hd he (lift h1 (by omega)) (lift h2 (by omega)) (lift h3 (by omega))

theorem many_triples (n : ℕ) (A B : Finset ℕ) :
    B.card ≤ (((A∪pad n B).powersetCard 3).filter (fun H =>
      ∃ a d : ℕ, 0 < d ∧ H = {a,a+d,a+2*d})).card := by
  classical
  apply card_le_card_of_injOn (triple n)
  · intro b hb
    simp only [mem_coe,mem_filter,mem_powersetCard]
    have hins (i : ℕ) (hi : i<3) : point n b i ∈ A ∪ pad n B :=
      mem_union_right _ (mem_pad.mpr ⟨b,hb,i,hi,rfl⟩)
    refine ⟨⟨?_,?_⟩,point n b 0,1,by decide,?_⟩
    · intro x hx
      simp only [triple,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> apply hins <;> decide
    · apply card_eq_three.mpr
      exact ⟨_,_,_,(by dsimp [point]; omega),(by dsimp [point]; omega),(by dsimp [point]; omega),rfl⟩
    · rfl
  · intro b hb c hc he
    have hm : point n b 0 ∈ triple n c := he ▸ (show point n b 0 ∈ triple n b by simp [triple])
    simp only [triple,mem_insert,mem_singleton,point] at hm
    omega

end FivePad
#print axioms FivePad.union_four_free
#print axioms FivePad.many_triples

open Filter
open OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1 (apFree_iff)
namespace FivePad
theorem necessary_cover
    (h : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2.H2) :
    ∃ D : ℝ, 2≤D ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : Finset ℕ,
      A⊆Icc 1 n → B⊆Icc 1 n → (A : Set ℕ).IsAPOfLengthFree 4 →
      (B : Set ℕ).IsAPOfLengthFree 3 → (16*n)^2 < 9*B.card^3 →
      ∃ (q : ℕ) (F : Fin q → Finset ℕ), A⊆univ.biUnion F ∧
        (∀ i, F i ⊆ A ∧ (F i : Set ℕ).IsAPOfLengthFree 3) ∧
        (q : ℝ)^2*(3*B.card) ≤ D^3*(16*n) := by
  classical
  obtain ⟨D,hD,h⟩ := h
  obtain ⟨n₀,ht⟩ := eventually_atTop.mp h
  refine ⟨D,hD,eventually_atTop.mpr ⟨max 2 n₀,?_⟩⟩
  intro n hn A B ha hb h4 h3 hnum
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  let S := A ∪ pad n B
  have hS : S⊆Icc 1 (16*n) := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · have hx' := mem_Icc.mp (ha hx)
      exact mem_Icc.mpr ⟨hx'.1,by omega⟩
    · have hx' := pad_sep hn2 hb hx
      exact mem_Icc.mpr ⟨by omega,hx'.2⟩
  have freeS : (S : Set ℕ).IsAPOfLengthFree 4 := by
    apply (apFree_iff (by norm_num)).mpr
    rintro ⟨a,d,hd,hp⟩
    have ha' (a d : ℕ) (hd : 0<d) (h0 : a∈A) (h1 : a+d∈A) (h2 : a+2*d∈A) (h3 : a+3*d∈A) : False := by
      apply (apFree_iff (by norm_num)).mp h4 ⟨a,d,hd,?_⟩
      intro i hi
      interval_cases i <;> simp only [zero_mul,one_mul,add_zero,mem_coe] <;> assumption
    have hb' (a d : ℕ) (hd : 0<d) (h0 : a∈B) (h1 : a+d∈B) (h2 : a+2*d∈B) : False := by
      apply (apFree_iff (by norm_num)).mp h3 ⟨a,d,hd,?_⟩
      intro i hi
      interval_cases i <;> simp only [zero_mul,one_mul,add_zero,mem_coe] <;> assumption
    apply union_four_free (a:=a) hn2 ha hb ha' hb' hd
    · simpa only [zero_mul,add_zero,mem_coe] using hp 0 (by decide)
    · simpa only [one_mul,mem_coe] using hp 1 (by decide)
    · exact hp 2 (by decide)
    · exact hp 3 (by decide)
  have hcount : 3*B.card ≤ S.card := by
    rw [←pad_card n B]
    exact card_le_card (by intro x hx; exact mem_union_right _ hx)
  have bs : B.card ≤ n := by simpa using card_le_card hb
  have hnpos : 0<16*n := by omega
  have hsquare : 9*B.card^3 ≤ (9*B.card^2)*(16*n) := by
    calc 9*B.card^3 = (9*B.card^2)*B.card := by ring
         _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have hdense : 16*n<S.card^2 := by
    have hh : (16*n)*(16*n) < (9*B.card^2)*(16*n) := by simpa [pow_two] using hnum.trans_le hsquare
    have h' := Nat.lt_of_mul_lt_mul_right hh
    have hpow := Nat.pow_le_pow_left hcount 2
    nlinarith only [h',hpow]
  have hmany := many_triples n A B
  have htriple : (16*n)^2 < (((S.powersetCard 3).filter (fun H =>
      ∃ a d : ℕ, 0 < d ∧ H = {a,a+d,a+2*d})).card)*S.card^2 := by
    calc (16*n)^2 < 9*B.card^3 := hnum
         _ = B.card*(3*B.card)^2 := by ring
         _ ≤ _ := Nat.mul_le_mul hmany (Nat.pow_le_pow_left hcount 2)
  obtain ⟨q,F,hcover,hF,hcost⟩ := ht (16*n) (by omega) S hS freeS hdense htriple
  refine ⟨q,fun i => A ∩ F i,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,hx'⟩ := mem_biUnion.mp (hcover (mem_union_left _ hx))
    exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨hx,hx'⟩⟩
  · intro i
    exact ⟨inter_subset_left,fun u hu => (hF i).2 u (fun x hx => (mem_inter.mp (hu hx)).2)⟩
  · have hs : (3:ℝ)*B.card ≤ S.card := by exact_mod_cast hcount
    exact (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans (by simpa using hcost)
end FivePad
#print axioms FivePad.necessary_cover



open Filter Real Finset
namespace FivePad
theorem roth_cube_large : ∀ᶠ n : ℕ in atTop, (16*n)^2 < 9*(rothNumberNat n)^3 := by
  have ht : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 1024,eventually_ge_atTop 1] with n hlog hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0<n by omega)
  let w := sqrt (log (n : ℝ))
  have hw : w^2 = log (n : ℝ) := Real.sq_sqrt (by linarith)
  have h32 : 32≤w := by nlinarith [Real.sqrt_nonneg (log (n : ℝ))]
  have hx : log (256:ℝ) < log (n : ℝ)-12*w := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<256)
    nlinarith [sq_nonneg (w-32)]
  have hlarge := Real.exp_lt_exp.mpr hx
  rw [Real.exp_log (by norm_num),Real.exp_sub,Real.exp_log hn'] at hlarge
  have hb : (256:ℝ) < (n : ℝ)*(exp (-4*w))^3 := by
    rw [← Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    rw [show (3:ℝ)*(-4*w) = -(12*w) by ring,Real.exp_neg,←div_eq_mul_inv]
    exact hlarge
  have hbe := @Behrend.roth_lower_bound n
  change (n:ℝ)*exp (-4*w) ≤ _ at hbe
  have hc : (16*(n:ℝ))^2 < 9*(rothNumberNat n : ℝ)^3 := by
    have h₁ := mul_lt_mul_of_pos_right hb (sq_pos_of_pos hn')
    have h₂ := pow_le_pow_left₀ (mul_nonneg hn'.le (exp_pos _).le) hbe 3
    have h₃ : (0:ℝ) ≤ (rothNumberNat n : ℝ)^3 := by positivity
    nlinarith only [h₁,h₂,h₃]
  exact_mod_cast hc
end FivePad

open Filter Finset Real
namespace FivePad
theorem triple_cover_refuted :
    ¬ OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2.H2 := by
  intro h
  obtain ⟨D,hD,hcover⟩ := necessary_cover h
  apply DenseObstruction.uniform_impossible (K:=16*D^3) (by positivity)
  filter_upwards [hcover,roth_cube_large] with n hc hnum
  intro A hA hf
  obtain ⟨B,hB,he,h3⟩ := roth_extremizer n
  obtain ⟨q,F,hcov,hF,hcost⟩ := hc A B hA hB hf h3 (by simpa [he] using hnum)
  refine ⟨q,⟨F,hcov,fun i => (hF i).2⟩,?_⟩
  rw [he] at hcost
  have hz : 0 ≤ (q:ℝ)^2 * (rothNumberNat n : ℝ) := by positivity
  nlinarith only [hcost,hz]
#print axioms triple_cover_refuted
end FivePad

