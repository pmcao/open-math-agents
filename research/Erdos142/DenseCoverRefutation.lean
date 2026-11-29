import DyadicHallRefutation
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R3
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1

/-! A separated copy of an extremal set preserves all the original points.
Iterating two copies in intervals of triple length supplies the dense cutoff.
Credit: @kaleidoKurt. -/

namespace OMA.Erdos142Amplification

open Filter Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R2 OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1

/-- Two four-free sets can be placed in separate intervals without introducing a
four-term progression. This lets the set that forces many colors differ from
the set that realizes the maximum density. -/
theorem separated_four_free {N b : ℕ} {X Y : Finset ℕ} (gap : 2*N ≤ b)
    (hX : X ⊆ Finset.Icc 1 N) (hY : Y ⊆ Finset.Icc 1 N)
    (fX : (X : Set ℕ).IsAPOfLengthFree 4) (fY : (Y : Set ℕ).IsAPOfLengthFree 4) :
    ((X ∪ Y.image (fun y => b+y) : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4 := by
  apply free_of_noAP (k := 4) (by decide)
  rintro ⟨a, d, hd, h⟩
  have lanes (i : ℕ) (hi : i < 4) :
      a+i*d ≤ N ∨ (b < a+i*d ∧ a+i*d ≤ b+N) := by
    rcases Finset.mem_union.mp (h i hi) with hx | hy
    · exact Or.inl (Finset.mem_Icc.mp (hX hx)).2
    · obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hy
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hY hy)
      exact Or.inr ⟨by omega, by omega⟩
  have same : a+3*d ≤ N ∨ b < a := by
    have h0 := lanes 0 (by decide)
    have h1 := lanes 1 (by decide)
    have h2 := lanes 2 (by decide)
    have h3 := lanes 3 (by decide)
    omega
  rcases same with hlow | hhigh
  · apply no_positive_step
        (k := 4) (by decide) fX ⟨a, d, hd, ?_⟩
    intro i hi
    rcases Finset.mem_union.mp (h i hi) with hx | hy
    · exact hx
    · obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hy
      have hypos := (Finset.mem_Icc.mp (hY hy)).1
      have hid := Nat.mul_le_mul_right d (show i ≤ 3 by omega)
      omega
  · apply no_positive_step
        (k := 4) (by decide) fY ⟨a-b, d, hd, ?_⟩
    intro i hi
    rcases Finset.mem_union.mp (h i hi) with hx | hy
    · have hu := (Finset.mem_Icc.mp (hX hx)).2
      omega
    · obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hy
      have heq : a-b+i*d = y := by omega
      exact heq ▸ hy

/-- One construction controls the containing interval, cardinality and absence of four-term progressions. -/
private theorem pack {L b : ℕ} {X Y : Finset ℕ} (gap : 2*L ≤ b)
    (hX : X ⊆ Finset.Icc 1 L) (hY : Y ⊆ Finset.Icc 1 L)
    (fX : (X : Set ℕ).IsAPOfLengthFree 4) (fY : (Y : Set ℕ).IsAPOfLengthFree 4) :
    ∃ Z : Finset ℕ, X ⊆ Z ∧ Z ⊆ Finset.Icc 1 (b+L) ∧
      (Z : Set ℕ).IsAPOfLengthFree 4 ∧ Z.card = X.card + Y.card := by
  classical
  let T := Y.image (fun y => b+y)
  have shifted {x : ℕ} (hx : x ∈ T) : b < x ∧ x ≤ b+L := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_Icc.mp (hY hy)
    omega
  have disj : Disjoint X T := Finset.disjoint_left.mpr (by
    intro x hx ht
    have := Finset.mem_Icc.mp (hX hx)
    have := shifted ht
    omega)
  refine ⟨X ∪ T, Finset.subset_union_left, ?_, separated_four_free gap hX hY fX fY, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · have := Finset.mem_Icc.mp (hX h)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · have := shifted h
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [Finset.card_union_of_disjoint disj]
    exact congrArg (X.card + ·) (Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h))

private theorem extremal_threefold (N : ℕ) : 2*r 4 N ≤ r 4 (3*N) := by
  obtain ⟨Y, hY, fY, hc⟩ := extremizer (k := 4) (by decide) N
  obtain ⟨Z, _, sub, free, card⟩ := pack (b := 2*N) le_rfl hY hY fY fY
  rw [show 2*N+N=3*N by omega] at sub
  have bound : Z.card ≤ r 4 (3*N) := card_le_maxCard sub free
  omega

theorem ternary_extremal (j : ℕ) : 2^j ≤ r 4 (3^j) := by
  induction j with
  | zero =>
    have free : (({1} : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4 := by
      apply free_of_noAP (k := 4) (by decide)
      rintro ⟨a, d, hd, h⟩
      have h₀ := h 0 (by decide)
      have h₁ := h 1 (by decide)
      simp at h₀ h₁
      omega
    simpa using card_le_maxCard
      (N := 1) (by simp : ({1} : Finset ℕ) ⊆ Finset.Icc 1 1) free
  | succ j ih =>
    simpa [pow_succ, Nat.mul_comm] using
      (Nat.mul_le_mul_left 2 ih).trans (extremal_threefold (3^j))

/-- Every interval beyond a fixed finite size has a four-free set with square
larger than four times the length. -/
theorem eventually_large_extremal : ∀ᶠ N : ℕ in atTop, 4*N < (r 4 N)^2 := by
  have scale (j : ℕ) (hj : 9 ≤ j) : 12*3^j < 4^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [pow_succ, pow_succ]
      omega
  filter_upwards [Filter.eventually_ge_atTop (3^9 : ℕ)] with N hN
  let j := Nat.log 3 N
  have hj : 9 ≤ j := Nat.le_log_of_pow_le (by decide) hN
  have hlow : 3^j ≤ N := Nat.pow_log_le_self 3 (by omega)
  have hhigh : N < 3^j*3 := by
    simpa [j, pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 3) N
  have bound : 2^j ≤ r 4 N := (ternary_extremal j).trans
    (maxCard_monotone 4 hlow)
  have squared := Nat.pow_le_pow_left bound 2
  have hpow : (2^j : ℕ)^2 = 4^j := by
    rw [← Nat.pow_mul, Nat.mul_comm j 2, Nat.pow_mul]
  calc
    4*N < 12*3^j := by omega
    _ < 4^j := scale j hj
    _ = (2^j)^2 := hpow.symm
    _ ≤ (r 4 N)^2 := squared

/-- An extremal set in the second interval supplies the density. -/
theorem establish_amplification : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1.H1 := by
  filter_upwards [eventually_large_extremal] with L hlarge
  intro X hX fX
  obtain ⟨Y, hY, fY, hc⟩ := extremizer (k := 4) (by decide) L
  obtain ⟨Z, inc, sub, free, card⟩ := pack (b := 3*L) (by omega) hX hY fX fY
  rw [show 3*L+L=4*L by omega] at sub
  exact ⟨Z, inc, sub, free, by omega, hlarge.trans_le (Nat.pow_le_pow_left (by omega : r 4 L ≤ Z.card) 2)⟩

end OMA.Erdos142Amplification



namespace DenseObstruction
open Filter Real Finset Erdos142 HallObstruction SparseCore
open OMA.R_Erdos142_erdos_142_variants_lower_R2 (card_le_maxCard)
theorem roth_le_four_same (n : ℕ) : rothNumberNat n ≤ r 4 n := by
  obtain ⟨B,hB,hc,hf⟩ := FivePad.roth_extremizer n
  rw [←hc]
  apply card_le_maxCard hB
  apply (OMA142Hall.apFree_iff (k:=4) (by decide)).mpr
  rintro ⟨a,d,hd,hp⟩
  exact (OMA142Hall.apFree_iff (k:=3) (by decide)).mp hf
    ⟨a,d,hd,fun i hi => hp i (hi.trans (by decide : (3:ℕ)<4))⟩

theorem dense_threshold : ∀ᶠ n : ℕ in atTop,
    (4*(n:ℝ))*exp (-5*sqrt (log (4*(n:ℝ)))) < rothNumberNat n := by
  have ht : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 16,eventually_ge_atTop 1] with n hlog hn
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hu : (4:ℝ) ≤ sqrt (log (n:ℝ)) := by
    have := Real.sqrt_le_sqrt hlog
    norm_num at this
    exact this
  have hu' := Real.sqrt_le_sqrt (Real.log_le_log hn' (show (n:ℝ) ≤ 4*n by linarith))
  have hfour := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  have expBound := Real.exp_lt_exp.mpr (show Real.log 4+(-5*sqrt (log (4*(n:ℝ)))) <
      -4*sqrt (log (n:ℝ)) by linarith)
  rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<4)] at expBound
  calc _ = (n:ℝ)*(4*exp (-5*sqrt (log (4*(n:ℝ))))) := by ring
       _ < _ := mul_lt_mul_of_pos_left expBound hn'
       _ ≤ _ := @Behrend.roth_lower_bound n

theorem uniform_impossible {K : ℝ} (hK : 0 ≤ K) :
    ¬ (∀ᶠ n : ℕ in atTop, ∀ A ⊆ Icc 1 n, (A:Set ℕ).IsAPOfLengthFree 4 →
      ∃ q : ℕ, Paint q A ∧ (q:ℝ)^2*rothNumberNat n ≤ K*n) := by
  intro h
  let B := (K+1)*8000^2
  have hB : 1 ≤ B := by dsimp [B]; linarith
  apply power_fluct hB
  have hnlim : Tendsto (fun a : ℕ => a^168) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [SparseCore.roth_window,eventually_ge_atTop 4000,hnlim.eventually h] with a hw ha hU
  obtain ⟨A,hA,hsize,hfree,hthin⟩ := SparseCore.from_parameters ha hw.1 hw.2
  obtain ⟨q,hpaint,hupper⟩ := hU A hA hfree
  have ha0 : 0<a := by omega
  have lower : a^48 < q*(8000*rothNumberNat (a^48)) :=
    lt_of_not_ge (fun hh => HallObstruction.no_paint ha0 hsize hthin q hh hpaint)
  let M := a^48
  let n := a^168
  have hm : (0:ℝ)<M := by dsimp [M]; positivity
  have hn : (0:ℝ)<n := by dsimp [n]; positivity
  have huge : (1:ℝ) ≤ 8000*rothDensity M*q := by
    unfold rothDensity
    rw [show 8000*((rothNumberNat M:ℝ)/M)*q = ((q:ℝ)*(8000*rothNumberNat M))/M by ring]
    apply (le_div_iff₀ hm).mpr
    rw [one_mul]; exact_mod_cast lower.le
  have small : (q:ℝ)^2*rothDensity n ≤ K := by
    unfold rothDensity
    rw [←mul_div_assoc]
    exact (div_le_iff₀ hn).mpr hupper
  have pos : 0≤rothDensity n := by unfold rothDensity; positivity
  apply not_lt.mpr
  calc rothDensity n = 1^2*rothDensity n := by ring
       _ ≤ (8000*rothDensity M*q)^2*rothDensity n :=
         mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one huge 2) pos
       _ = (8000*rothDensity M)^2*((q:ℝ)^2*rothDensity n) := by ring
       _ ≤ (8000*rothDensity M)^2*K := mul_le_mul_of_nonneg_left small (sq_nonneg _)
       _ ≤ B*(rothDensity M)^2 := by dsimp [B]; nlinarith only [sq_nonneg (rothDensity M)]

theorem refuted : ¬ OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R3.H2 := by
  intro h
  obtain ⟨D,hD,all⟩ := h 5 (by norm_num)
  apply uniform_impossible (K:=4*D^3) (by positivity)
  have ht : Tendsto (fun n : ℕ => 4*n) atTop atTop := tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
  filter_upwards [ht.eventually all,OMA.Erdos142Amplification.establish_amplification,dense_threshold] with n hn damp hth
  intro A hA hf
  obtain ⟨Z,hAZ,hZ,hZf,hc,hzsq⟩ := damp A hA hf
  have hh : rothNumberNat n ≤ Z.card := (roth_le_four_same n).trans ((Nat.le_add_right _ _).trans hc)
  have hd : ((4*n:ℕ):ℝ)*exp (-5*sqrt (log ((4*n:ℕ):ℝ))) < Z.card := by
    push_cast; exact hth.trans_le (by exact_mod_cast hh)
  obtain ⟨q,F,hcov,hF,cost⟩ := hn Z hZ hZf hzsq hd
  refine ⟨q,⟨F,hAZ.trans hcov,fun i => (hF i).2⟩,?_⟩
  calc (q:ℝ)^2*rothNumberNat n ≤ (q:ℝ)^2*Z.card :=
         mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (sq_nonneg _)
       _ ≤ D^3*(4*n:ℕ) := cost
       _ = _ := by push_cast; ring
#print axioms refuted
end DenseObstruction

