import ColoredSupersaturation

/-! A translated periodic two-coloring gives an exact step-weighted count. -/

namespace PeriodicColoring
open Finset DyadicPacking ColoredSupersaturation Erdos142

/-- A block of b successive residues in each of the two colors, after a dilation. -/
def shade (b u t x : ℕ) : Bool := decide ((u*x+t)%(2*b)<b)

def mono {α : Type*} (c : ℕ → α) (p : ℕ × ℕ) : Prop :=
  c p.1 = c (p.1+p.2) ∧ c p.1 = c (p.1+2*p.2)

instance {α : Type*} [DecidableEq α] (c : ℕ → α) (p) : Decidable (mono c p) := by unfold mono; infer_instance

/-- For a uniform phase, the probability that a progression of step d survives
is weight b d / b. Natural subtraction makes the weight zero on the middle arc. -/
def weight (b d : ℕ) : ℕ :=
  let r := d % (2*b)
  b - 2 * min r (2*b-r)

private def advance (P x r : ℕ) := if x+r<P then x+r else x+r-P
private theorem advance_eq {P x r : ℕ} (hx : x<P) (hr : r<P) :
    (x+r)%P = advance P x r := by
  unfold advance
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private def agree (b x r : ℕ) : Prop :=
  let y := advance (2*b) x r
  let z := advance (2*b) y r
  (x<b ↔ y<b) ∧ (x<b ↔ z<b)
private instance (b x r : ℕ) : Decidable (agree b x r) := by unfold agree; infer_instance

private theorem phases {b r : ℕ} (hr : r<2*b) :
    ((range (2*b)).filter (fun x => agree b x r)).card = 2*(b-2*min r (2*b-r)) := by
  by_cases h : r ≤ b
  · let w := b-2*r
    have eqn : ((range (2*b)).filter (fun x => agree b x r)) = Ico 0 w ∪ Ico b (b+w) := by
      ext x
      rw [mem_filter]
      simp only [mem_range,mem_union,mem_Ico,agree,advance,w]
      split_ifs <;> omega
    rw [eqn,card_union_of_disjoint (by
      apply disjoint_left.mpr
      intro x hx hy
      have := (mem_Ico.mp hx).2
      have := (mem_Ico.mp hy).1
      dsimp [w] at *
      omega), Nat.card_Ico,Nat.card_Ico,min_eq_left (by omega)]
    dsimp [w]; omega
  · let z := min b (2*(2*b-r))
    have eqn : ((range (2*b)).filter (fun x => agree b x r)) = Ico z b ∪ Ico (b+z) (2*b) := by
      ext x
      rw [mem_filter]
      simp only [mem_range,mem_union,mem_Ico,agree,advance,z]
      split_ifs <;> omega
    rw [eqn,card_union_of_disjoint (by
      apply disjoint_left.mpr
      intro x hx hy
      have := (mem_Ico.mp hx).2
      have := (mem_Ico.mp hy).1
      omega), Nat.card_Ico,Nat.card_Ico,min_eq_right (by omega)]
    dsimp [z]; omega

private theorem rotate (P : ℕ) (f : ℕ → ℕ) (period : ∀ x, f (x+P)=f x) (a : ℕ) :
    ∑ t ∈ range P, f (t+a) = ∑ t ∈ range P, f t := by
  induction a with
  | zero => simp
  | succ a ih =>
    have eqn := (sum_range_succ' (fun t => f (t+a)) P).symm.trans (sum_range_succ _ P)
    simp only [Nat.zero_add, Nat.add_right_comm _ 1 a, Nat.add_comm P a,period] at eqn
    rw [← ih]
    simpa only [Nat.add_succ] using Nat.add_right_cancel eqn

/-- Count all phases for one triple; the result depends only on its step. -/
theorem phase_count {b : ℕ} (hb : 0<b) (u : ℕ) (p : ℕ × ℕ) :
    ((range (2*b)).filter (fun t => mono (shade b u t) p)).card = 2*weight b (u*p.2) := by
  let P := 2*b
  let r := (u*p.2)%P
  have positive : 0<P := by dsimp [P]; omega
  have hr : r<P := Nat.mod_lt _ positive
  let f (y : ℕ) := if agree b (y%P) r then 1 else 0
  have shows (t : ℕ) : mono (shade b u t) p ↔ agree b ((t+u*p.1)%P) r := by
    let x := (t+u*p.1)%P
    have hx : x<P := Nat.mod_lt _ positive
    have ha : (u*p.1+t)%P=x := by rw [Nat.add_comm]
    have hy : (u*(p.1+p.2)+t)%P = advance P x r := by
      rw [show u*(p.1+p.2)+t = (t+u*p.1)+u*p.2 by ring,Nat.add_mod]
      exact advance_eq hx hr
    have hz : (u*(p.1+2*p.2)+t)%P = advance P (advance P x r) r := by
      rw [show u*(p.1+2*p.2)+t = (u*(p.1+p.2)+t)+u*p.2 by ring,Nat.add_mod]
      have hlt := Nat.mod_lt (u*(p.1+p.2)+t) positive
      rw [hy] at hlt ⊢
      exact advance_eq hlt hr
    change (decide ((u*p.1+t)%P<b) = decide ((u*(p.1+p.2)+t)%P<b) ∧
      decide ((u*p.1+t)%P<b) = decide ((u*(p.1+2*p.2)+t)%P<b)) ↔ _
    rw [ha,hy,hz]; simp [agree,x,P]
  calc
    _ = ∑ t ∈ range P, f (t+u*p.1) := by simp [f,← shows,P]
    _ = ∑ t ∈ range P, f t := rotate P f (fun y => by simp [f]) _
    _ = ((range P).filter (fun x => agree b x r)).card := by
      calc
        _ = ∑ x ∈ range P, if agree b x r then 1 else 0 := by
          apply sum_congr rfl
          intro x hx
          simp only [f,Nat.mod_eq_of_lt (mem_range.mp hx)]
        _ = _ := by simp
    _ = _ := phases hr

/-- Arbitrary nonnegative integer weights can be carried into another round of
coloring. A single phase achieves at most the exact average over phases. -/
theorem choose_phase {b : ℕ} (hb : 0<b) (u : ℕ) (E : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℕ) :
    ∃ t < 2*b, b*(∑ p ∈ E, if mono (shade b u t) p then w p else 0) ≤
      ∑ p ∈ E, weight b (u*p.2)*w p := by
  let total (t : ℕ) := ∑ p ∈ E, if mono (shade b u t) p then w p else 0
  let W := ∑ p ∈ E, weight b (u*p.2)*w p
  have exact_sum : ∑ t ∈ range (2*b), total t = 2*W := by
    unfold total W
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro p hp
    have sum := (sum_filter (s := range (2*b)) (fun t => mono (shade b u t) p) (fun _ => w p)).symm
    simpa [phase_count hb,Nat.mul_assoc] using sum
  by_contra! fail
  have gt : ∑ t ∈ range (2*b), W < ∑ t ∈ range (2*b), b*total t := by
    apply sum_lt_sum_of_nonempty
    · exact nonempty_range_iff.mpr (by omega)
    · intro t ht
      exact fail t (mem_range.mp ht)
  rw [← mul_sum,exact_sum] at gt
  simp [Nat.mul_assoc,Nat.mul_comm] at gt

/-- A pass is a pair (half-period, dilation). Its phase is chosen during rounding. -/
def denom (L : List (ℕ × ℕ)) : ℕ := (L.map Prod.fst).prod
def score (L : List (ℕ × ℕ)) (d : ℕ) := (L.map fun p => weight p.1 (p.2*d)).prod

private theorem combine_eq (n m : ℕ) (v w : Bool) :
    (2*n+v.toNat = 2*m+w.toNat) ↔ n=m ∧ v=w := by
  cases v <;> cases w <;> simp <;> omega

/-- Multiple independent periodic color bits give a product bound for the
surviving triples. Only the step frequencies enter the right hand side. -/
theorem multi_phase (L : List (ℕ × ℕ)) (valid : ∀ p ∈ L, 0<p.1) (E : Finset (ℕ × ℕ)) :
    ∃ c : ℕ → ℕ, (∀ x, c x < 2^L.length) ∧
      denom L * (E.filter (mono c)).card ≤ ∑ p ∈ E, score L p.2 := by
  induction L generalizing E with
  | nil =>
    refine ⟨fun _ => 0,by simp,?_⟩
    simpa [denom,score] using (card_filter_le E (mono (fun _ : ℕ => (0:ℕ))))
  | cons param L ih =>
    obtain ⟨b,u⟩ := param
    have hb : 0<b := valid (b,u) (by simp)
    obtain ⟨t,_,best⟩ := choose_phase hb u E (fun p => score L p.2)
    let s := shade b u t
    let F := E.filter (mono s)
    obtain ⟨c,small,bound⟩ := ih (fun p hp => valid p (by simp [hp])) F
    let C (x : ℕ) := 2*c x + (s x).toNat
    have both (p : ℕ × ℕ) : mono C p ↔ mono s p ∧ mono c p := by
      simp only [mono,C,combine_eq]
      tauto
    have eqn : E.filter (mono C) = F.filter (mono c) := by
      ext p
      simp [F,both,and_assoc]
    refine ⟨C,?_,?_⟩
    · intro x
      have h := small x
      simp only [List.length_cons,pow_succ]
      dsimp [C]
      cases s x <;> simp <;> omega
    · rw [eqn]
      have sumF : ∑ p ∈ F, score L p.2 = ∑ p ∈ E, if mono s p then score L p.2 else 0 := sum_filter ..
      rw [← sumF] at best
      simpa [denom,score,Nat.mul_assoc] using (Nat.mul_le_mul_left b bound).trans best

private theorem filter_triples (S : Finset ℕ) (c : ℕ → ℕ) :
    (allTriples S).filter (mono c) = triples S c := by
  ext p
  simp [allTriples,triples,mono,and_assoc]

/-- A certificate expressed entirely through common differences. If the score
is at most K*N times its denominator, the resulting coloring has at most K*N
monochromatic progressions. -/
theorem coloring_certificate {N K : ℕ} (S : Finset ℕ) (L : List (ℕ × ℕ))
    (valid : ∀ p ∈ L, 0<p.1)
    (cost : (∑ p ∈ allTriples S, score L p.2) ≤ denom L * (K*N)) :
    ∃ c : ℕ → ℕ, (S.image c).card ≤ 2^L.length ∧ (triples S c).card ≤ K*N := by
  obtain ⟨c,small,best⟩ := multi_phase L valid (allTriples S)
  have hp : 0<denom L := by
    apply List.prod_pos
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact valid p hp
  rw [filter_triples] at best
  refine ⟨c,?_,Nat.le_of_mul_le_mul_left (best.trans cost) hp⟩
  have sub : S.image c ⊆ range (2^L.length) := image_subset_iff.mpr fun x _ => mem_range.mpr (small x)
  simpa using card_le_card sub

/-- A bounded number of passes and a linear step-score bound suffice for the
2/3 exponent. Periods and dilations may change at every N. -/
theorem density_of_step_scores (k K : ℕ)
    (cert : ∀ᶠ N : ℕ in Filter.atTop, ∃ (S : Finset ℕ) (L : List (ℕ × ℕ)),
      S ⊆ Icc 1 N ∧ S.card = r 4 N ∧ L.length ≤ k ∧
      (∀ p ∈ L, 0<p.1) ∧ (∑ p ∈ allTriples S, score L p.2) ≤ denom L*(K*N)) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      (r 4 N : ℝ) ≤ C*N*((r 3 N : ℝ)/N)^(2/3 : ℝ) := by
  apply density_of_colorings ((2^k)^2*(K+1))
  filter_upwards [cert] with N h
  obtain ⟨S,L,sub,sz,len,valid,bound⟩ := h
  obtain ⟨c,colors,count⟩ := coloring_certificate S L valid bound
  refine ⟨S,c,sub,sz,?_⟩
  have q := colors.trans (Nat.pow_le_pow_right (by decide : 0<2) len)
  have hmax : max N (triples S c).card ≤ (K+1)*N := by rw [Nat.add_mul,one_mul]; omega
  simpa [Nat.mul_assoc] using Nat.mul_le_mul (Nat.pow_le_pow_left q 2) hmax

end PeriodicColoring
#print axioms PeriodicColoring.phase_count
#print axioms PeriodicColoring.multi_phase
#print axioms PeriodicColoring.density_of_step_scores
