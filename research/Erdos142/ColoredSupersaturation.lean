import DyadicPacking

/-! Counting the monochromatic progressions that survive an arbitrary coloring. -/

namespace ColoredSupersaturation
open Finset DyadicPacking Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R2 (card_le_maxCard)
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1 (free_of_noAP)

variable {α : Type*} [DecidableEq α]

/-- Each increasing nonconstant monochromatic triple is indexed by its first
point and its common difference. -/
def triples (S : Finset ℕ) (color : ℕ → α) := ((S ×ˢ range (S.sup id+1)).filter fun p =>
  0 < p.2 ∧ vertices p ⊆ S ∧ color p.1 = color (p.1+p.2) ∧ color p.1 = color (p.1+2*p.2))

/-- All increasing three-term progressions, before a coloring is applied. -/
def allTriples (S : Finset ℕ) := triples S (fun _ => true)

theorem mem_of_triple {S : Finset ℕ} {c : ℕ → α} {a d : ℕ}
    (hd : 0 < d) (ha : a ∈ S) (hb : a+d ∈ S) (hc : a+2*d ∈ S)
    (h1 : c a = c (a+d)) (h2 : c a = c (a+2*d)) : (a,d) ∈ triples S c := by
  have top : a+2*d ≤ S.sup id := le_sup (f := id) hc
  exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_range.mpr (by omega)⟩,hd,
    insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc)),h1,h2⟩

private theorem sample_bound {N : ℕ} {S U : Finset ℕ} (c : ℕ → α)
    (inside : S ⊆ Icc 1 N) (sub : U ⊆ S) :
    U.card ≤ (S.image c).card * r 3 N + ((triples S c).filter (fun p => vertices p ⊆ U)).card := by
  classical
  let E := (triples S c).filter fun p => vertices p ⊆ U
  let R := U \ E.image Prod.fst
  let cell (v : α) := R.filter fun x => c x = v
  have cover : R ⊆ (S.image c).biUnion cell := by
    intro x hx
    exact mem_biUnion.mpr ⟨c x,mem_image_of_mem _ (sub (sdiff_subset hx)),mem_filter.mpr ⟨hx,rfl⟩⟩
  have small (v : α) : (cell v).card ≤ r 3 N := by
    apply card_le_maxCard ((filter_subset ..).trans (sdiff_subset.trans (sub.trans inside)))
    apply free_of_noAP (by decide : 1 < 3)
    rintro ⟨a,d,hd,terms⟩
    have h0 : a ∈ cell v := by simpa only [Nat.zero_mul,Nat.add_zero] using terms 0 (by decide)
    have h1 : a+d ∈ cell v := by simpa only [Nat.one_mul] using terms 1 (by decide)
    have h2 : a+2*d ∈ cell v := terms 2 (by decide)
    obtain ⟨ha,ca⟩ := mem_filter.mp h0
    obtain ⟨hb,cb⟩ := mem_filter.mp h1
    obtain ⟨hc,cc⟩ := mem_filter.mp h2
    have vsub : vertices (a,d) ⊆ U := insert_subset (sdiff_subset ha)
      (insert_subset (sdiff_subset hb) (singleton_subset_iff.mpr (sdiff_subset hc)))
    have p := mem_of_triple hd (sub (sdiff_subset ha)) (sub (sdiff_subset hb)) (sub (sdiff_subset hc))
      (ca.trans cb.symm) (ca.trans cc.symm)
    exact (mem_sdiff.mp ha).2 (mem_image.mpr ⟨(a,d),mem_filter.mpr ⟨p,vsub⟩,rfl⟩)
  have rem := (card_le_card cover).trans (card_biUnion_le_card_mul _ _ _ (fun v _ => small v))
  have cut := card_sdiff_add_card_inter U (E.image Prod.fst)
  have deleted := (card_le_card (inter_subset_right (s₁ := U) (s₂ := E.image Prod.fst))).trans card_image_le
  change R.card + _ = _ at cut
  change _ ≤ _ + E.card
  omega

/-- Exact supersaturation after coloring, obtained by counting incidences between
m-point samples and the monochromatic triples that each sample contains. -/
theorem monochromatic_bound {N m : ℕ} (S : Finset ℕ) (color : ℕ → α)
    (inside : S ⊆ Icc 1 N) (hm : 3 ≤ m) (mn : m ≤ S.card) :
    (m - (S.image color).card * r 3 N) * S.card.choose 3 ≤
      (triples S color).card * m.choose 3 := by
  classical
  let E := triples S color
  let A := (S.image color).card * r 3 N
  let samples := S.powersetCard m
  have hit (U) (hU : U ∈ samples) : m-A ≤ (E.filter (fun p => vertices p ⊆ U)).card := by
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hU
    have h := sample_bound color inside sub
    change U.card ≤ A + (E.filter (fun p => vertices p ⊆ U)).card at h
    omega
  have times (p) (hp : p ∈ E) :
      (samples.filter (vertices p ⊆ ·)).card = (S.card-3).choose (m-3) := by
    obtain ⟨_,hd,hsub,_,_⟩ := mem_filter.mp hp
    have size : (vertices p).card = 3 := by
      simp [vertices,hd.ne']
    simpa [samples,size] using card_filter_powersetCard_subset (vertices p) S m hsub (size ▸ hm)
  have count : (m-A)*S.card.choose m ≤ E.card*(S.card-3).choose (m-3) := calc
    _ = ∑ U ∈ samples, (m-A) := by simp [samples,card_powersetCard,Nat.mul_comm]
    _ ≤ ∑ U ∈ samples, (E.filter (fun p => vertices p ⊆ U)).card := sum_le_sum hit
    _ = ∑ U ∈ samples, ∑ p ∈ E, if vertices p ⊆ U then 1 else 0 := by simp
    _ = ∑ p ∈ E, ∑ U ∈ samples, if vertices p ⊆ U then 1 else 0 := sum_comm
    _ = ∑ p ∈ E, (S.card-3).choose (m-3) := by
      apply sum_congr rfl
      intro p hp
      simpa using times p hp
    _ = _ := by simp
  have h := Nat.mul_le_mul_right (m.choose 3) count
  have fact := Nat.choose_mul (n := S.card) hm
  rw [Nat.mul_assoc, fact, ← Nat.mul_assoc] at h
  have positive : 0 < (S.card-3).choose (m-3) := Nat.choose_pos (by omega)
  exact Nat.le_of_mul_le_mul_right (by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h) positive

private theorem falling_three (n : ℕ) :
    6*n.choose 3 = (n-2)*(n-1)*n := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  simpa [Nat.descFactorial_succ,Nat.factorial_succ,Nat.mul_assoc] using h.symm

private theorem sample_ratio {m n : ℕ} (hm : 3 ≤ m) (hn : m ≤ n) :
    n^3 * m.choose 3 ≤ m^3 * n.choose 3 := by
  have linear (i : ℕ) (hi : i ≤ m) : n*(m-i) ≤ m*(n-i) := by
    have a := Nat.sub_add_cancel hi
    have b := Nat.sub_add_cancel (hi.trans hn)
    have c := Nat.mul_le_mul_right i hn
    nlinarith only [congrArg (n * ·) a, congrArg (m * ·) b,c]
  have h := Nat.mul_le_mul (linear 1 (by omega)) (linear 2 (by omega))
  have h' := Nat.mul_le_mul_right (n*m) h
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 6)
  nlinarith only [h',congrArg (n^3 * ·) (falling_three m),congrArg (m^3 * ·) (falling_three n)]

/-- A coloring with few monochromatic triples gives a cubic density bound at
the cost of the square of the number of colors. -/
theorem cubic {N : ℕ} (S : Finset ℕ) (color : ℕ → α) (inside : S ⊆ Icc 1 N) :
    let A := (S.image color).card * r 3 N
    S.card^3 ≤ 8*A^2 * max N (triples S color).card := by
  classical
  let A := (S.image color).card * r 3 N
  let T := (triples S color).card
  change S.card^3 ≤ 8*A^2 * max N T
  have nN : S.card ≤ N := (card_le_card inside).trans (by simp)
  have small (hn : S.card ≤ 2*A) : S.card^3 ≤ 8*A^2 * max N T := by
    have h := Nat.mul_le_mul (Nat.pow_le_pow_left hn 2) (nN.trans (Nat.le_max_left N T))
    nlinarith only [h,Nat.zero_le (A^2 * max N T)]
  by_cases hn : S.card ≤ 2*A
  · exact small hn
  have pos : 0 < S.card := by omega
  have one : 0 < A := by
    have oneR : 1 ≤ r 3 N := by
      have sub : ({1} : Finset ℕ) ⊆ Icc 1 N := singleton_subset_iff.mpr (mem_Icc.mpr ⟨by decide,by omega⟩)
      apply le_trans (by decide : 1 ≤ ({1} : Finset ℕ).card)
      apply card_le_maxCard sub
      apply free_of_noAP (by decide : 1<3)
      rintro ⟨a,d,hd,h⟩
      have e := h 0 (by decide)
      have f := h 1 (by decide)
      simp at e f
      omega
    exact Nat.mul_pos (card_pos.mpr ((card_pos.mp pos).image color)) oneR
  by_cases tiny : A = 1
  · have n3 : 3 ≤ S.card := by omega
    have twoR : 2 ≤ r 3 N := by
      have sub : ({1,2} : Finset ℕ) ⊆ Icc 1 N := by intro x hx; simp at hx; rcases hx with rfl|rfl <;> simp <;> omega
      apply le_trans (by decide : 2 ≤ ({1,2} : Finset ℕ).card)
      apply card_le_maxCard sub
      apply free_of_noAP (by decide : 1<3)
      rintro ⟨a,d,hd,h⟩
      have e := h 0 (by decide)
      have f := h 2 (by decide)
      simp at e f
      omega
    have nc := card_pos.mpr ((card_pos.mp pos).image color)
    have h := Nat.mul_le_mul (show 1 ≤ (S.image color).card from nc) twoR
    change (S.image color).card * r 3 N = 1 at tiny
    omega
  · have m3 : 3 ≤ 2*A := by omega
    have b := monochromatic_bound S color inside m3 (by omega)
    change (2*A-A)*S.card.choose 3 ≤ T*(2*A).choose 3 at b
    rw [show 2*A-A=A by omega] at b
    have ratio := sample_ratio m3 (show 2*A ≤ S.card by omega)
    have cancel : 0 < (2*A).choose 3 := Nat.choose_pos m3
    have hh := (Nat.mul_le_mul_left A ratio).trans (by
      calc
        A*((2*A)^3*S.card.choose 3) = (2*A)^3*(A*S.card.choose 3) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ b)
    have z : (A*S.card^3)*(2*A).choose 3 ≤ ((2*A)^3*T)*(2*A).choose 3 := by
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh
    have y := Nat.le_of_mul_le_mul_right z cancel
    have w : A*S.card^3 ≤ A*(8*A^2*T) := by convert y using 1; ring
    exact (Nat.le_of_mul_le_mul_left w one).trans (Nat.mul_le_mul_left _ (Nat.le_max_right N T))

/-- A uniform bound on the cost of coloring an extremizer implies the assignment's
density comparison with exponent 2/3. The colors and the set can vary with N. -/
theorem density_of_colorings (K : ℕ)
    (cert : ∀ᶠ N : ℕ in Filter.atTop, ∃ (S : Finset ℕ) (c : ℕ → ℕ),
      S ⊆ Icc 1 N ∧ S.card = r 4 N ∧
      (S.image c).card^2 * max N (triples S c).card ≤ K*N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      (r 4 N : ℝ) ≤ C * N * ((r 3 N : ℝ)/N) ^ (2/3 : ℝ) := by
  let C : ℝ := 8*(K:ℝ)+1
  have cpos : 0 < C := by dsimp [C]; positivity
  have c3 : 8*(K:ℝ) ≤ C^3 := by dsimp [C]; nlinarith [sq_nonneg (K:ℝ), pow_nonneg (Nat.cast_nonneg K : (0:ℝ) ≤ K) 3]
  refine ⟨C,cpos,?_⟩
  filter_upwards [cert, Filter.eventually_ge_atTop (1:ℕ)] with N h hN
  obtain ⟨S,c,sub,size,cost⟩ := h
  have cubed := cubic S c sub
  dsimp only at cubed
  have int_bound : (r 4 N)^3 ≤ 8*K*N*(r 3 N)^2 := calc
    _ = S.card^3 := by rw [size]
    _ ≤ _ := cubed
    _ = 8*((S.image c).card^2 * max N (triples S c).card)*(r 3 N)^2 := by ring
    _ ≤ 8*K*N*(r 3 N)^2 := by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right ((r 3 N)^2) (Nat.mul_le_mul_left 8 cost)
  have bound : (r 4 N : ℝ)^3 ≤ 8*(K:ℝ)*N*(r 3 N : ℝ)^2 := by exact_mod_cast int_bound
  have npos : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  let v : ℝ := (r 3 N : ℝ)/N
  have vpos : 0 ≤ v := by dsimp [v]; positivity
  have root : (v^(2/3:ℝ))^3 = v^2 := by
    rw [← Real.rpow_mul_natCast vpos]
    norm_num
  have target : (r 4 N : ℝ)^3 ≤ (C*N*v^(2/3:ℝ))^3 := calc
    _ ≤ _ := bound
    _ ≤ C^3*N*(r 3 N : ℝ)^2 := by gcongr
    _ = _ := by rw [mul_pow,mul_pow,root]; dsimp [v]; field_simp
  exact le_of_not_gt (fun gt => (not_lt_of_ge target) (pow_lt_pow_left₀ gt (by positivity) (by decide)))

end ColoredSupersaturation
#print axioms ColoredSupersaturation.monochromatic_bound
#print axioms ColoredSupersaturation.cubic
#print axioms ColoredSupersaturation.density_of_colorings
