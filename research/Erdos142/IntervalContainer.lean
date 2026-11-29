import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1
import Mathlib

open Finset
open scoped Classical
namespace Fingerprint
variable {σ : Type*} (ask : σ → Option ℕ) (step : σ → Bool → σ)
def trace : ℕ → σ → Finset ℕ → Finset ℕ × σ
  | 0, st, _ => (∅,st)
  | k+1, st, I =>
    match ask st with
    | none => (∅,st)
    | some x =>
      if x ∈ I then
        let p := trace k (step st true) I
        (insert x p.1,p.2)
      else trace k (step st false) I

theorem contained (k : ℕ) (st : σ) (I : Finset ℕ) :
    (trace ask step k st I).1 ⊆ I := by
  induction k generalizing st with
  | zero => simp [trace]
  | succ k ih =>
    cases h : ask st with
    | none => simp [trace,h]
    | some x =>
      by_cases hx : x ∈ I
      · simpa [trace,h,hx] using insert_subset hx (ih (step st true))
      · simpa [trace,h,hx] using ih (step st false)

theorem replay (k : ℕ) (st : σ) {I J : Finset ℕ}
    (lo : (trace ask step k st I).1 ⊆ J) (hi : J ⊆ I) :
    trace ask step k st J = trace ask step k st I := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih =>
    cases h : ask st with
    | none => simp [trace,h]
    | some x =>
      by_cases hx : x ∈ I
      · have lhs : insert x (trace ask step k (step st true) I).1 ⊆ J := by
          simpa [trace,h,hx] using lo
        have hxj := lhs (mem_insert_self _ _)
        have htail := ih (step st true) (fun y hy => lhs (mem_insert_of_mem hy))
        simp [trace,h,hx,hxj,htail]
      · have hxj : x ∉ J := fun hj => hx (hi hj)
        have lhs : (trace ask step k (step st false) I).1 ⊆ J := by simpa [trace,h,hx] using lo
        simpa [trace,h,hx,hxj] using ih (step st false) lhs

theorem small_subsets (U : Finset ℕ) (f : ℕ) (hu : 0<U.card) :
    (U.powerset.filter (fun T => T.card ≤ f)).card ≤ (f+1)*U.card^f := by
  let K := range (f+1)
  calc
    _ ≤ (K.biUnion (fun i => U.powersetCard i)).card := by
      apply card_le_card
      intro T hT
      obtain ⟨hsub,hc⟩ := mem_filter.mp hT
      exact mem_biUnion.mpr ⟨T.card,mem_range.mpr (by omega),
        mem_powersetCard.mpr ⟨mem_powerset.mp hsub,rfl⟩⟩
    _ ≤ K.card*U.card^f := by
      apply card_biUnion_le_card_mul
      intro i hi
      rw [card_powersetCard]
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right hu (by
        have := mem_range.mp hi; omega))
    _ = _ := by simp [K]

theorem family (k : ℕ) (st : σ) (U : Finset ℕ) (remaining : σ → Finset ℕ)
    (IsInd : Finset ℕ → Prop) (f m : ℕ) (hu : 0<U.card)
    (cert : ∀ I ⊆ U, IsInd I → let p := trace ask step k st I
      I ⊆ p.1 ∪ remaining p.2 ∧ p.1.card ≤ f ∧ (remaining p.2).card ≤ m) :
    ∃ F : Finset (Finset ℕ), F.card ≤ (f+1)*U.card^f ∧
      (∀ C ∈ F, C ⊆ U ∧ C.card ≤ f+m) ∧
      ∀ I ⊆ U, IsInd I → ∃ C ∈ F, I ⊆ C := by
  classical
  let D := (U.powerset.filter (fun T => T.card ≤ f))
  let dec := fun T : Finset ℕ => U ∩ (T ∪ remaining (trace ask step k st T).2)
  let F := (D.image dec).filter (fun C => C.card ≤ f+m)
  refine ⟨F,(card_filter_le _ _).trans (card_image_le.trans (small_subsets _ _ hu)),?_,?_⟩
  · intro C hC
    obtain ⟨hd,hc⟩ := mem_filter.mp hC
    obtain ⟨T,_,rfl⟩ := mem_image.mp hd
    exact ⟨inter_subset_left,hc⟩
  · intro I hIU hI
    let p := trace ask step k st I
    obtain ⟨hs,hf,hm⟩ := cert I hIU hI
    have hpI : p.1 ⊆ I := contained ask step k st I
    have hrep : trace ask step k st p.1 = p := replay ask step k st (by rfl) hpI
    have hd : p.1 ∈ D := mem_filter.mpr ⟨mem_powerset.mpr (hpI.trans hIU),hf⟩
    refine ⟨dec p.1,mem_filter.mpr ⟨mem_image_of_mem dec hd,?_⟩,?_⟩
    · dsimp only [dec]
      rw [hrep]
      exact (card_le_card inter_subset_right).trans ((card_union_le _ _).trans (Nat.add_le_add hf hm))
    · dsimp only [dec]
      rw [hrep]
      exact subset_inter hIU hs

theorem charge {I : Finset ℕ} (remaining : σ → Finset ℕ) (valid : σ → Prop)
    (pot : σ → ℕ) (L K m : ℕ)
    (terminal : ∀ st, valid st → ask st = none → (remaining st).card ≤ m)
    (cap : ∀ st, valid st → pot st ≤ K*(remaining st).card)
    (descend : ∀ st x, valid st → ask st = some x →
      let st' := step st (decide (x∈I))
      valid st' ∧ (remaining st').card < (remaining st).card ∧
      I ∩ remaining st ⊆ (if x∈I then {x} else ∅) ∪ remaining st' ∧
      (if x∈I then L else 0) + pot st ≤ pot st' + K*((remaining st).card-(remaining st').card))
    (k : ℕ) (st : σ) (hs : valid st) (hsize : (remaining st).card ≤ k) :
    let p := trace ask step k st I
    I ∩ remaining st ⊆ p.1 ∪ remaining p.2 ∧ (remaining p.2).card ≤ m ∧
      p.1.card*L + pot st ≤ K*(remaining st).card := by
  induction k generalizing st with
  | zero =>
    have hn : ask st = none := by
      cases h : ask st with
      | none => rfl
      | some x => have hh := (descend st x hs h).2.1; omega
    exact ⟨by simp [trace],terminal st hs hn,by simpa [trace] using cap st hs⟩
  | succ k ih =>
    cases h : ask st with
    | none => exact ⟨by simp [trace,h],by simpa [trace,h] using terminal st hs h,
        by simpa [trace,h] using cap st hs⟩
    | some x =>
      have hh := descend st x hs h
      by_cases hx : x∈I
      · simp only [hx,decide_true,if_true] at hh
        obtain ⟨hv,hlt,hcover,hcost⟩ := hh
        obtain ⟨cover',small',paid⟩ := ih (step st true) hv (by omega)
        simp only [trace,h,hx,if_true]
        refine ⟨?_,small',?_⟩
        · intro y hy
          rcases mem_union.mp (hcover hy) with he|he
          · exact mem_union_left _ (mem_insert.mpr (Or.inl (mem_singleton.mp he)))
          · rcases mem_union.mp (cover' (mem_inter.mpr ⟨(mem_inter.mp hy).1,he⟩)) with hy'|hy'
            · exact mem_union_left _ (mem_insert_of_mem hy')
            · exact mem_union_right _ hy'
        · let T := (trace ask step k (step st true) I).1
          have hc : (insert x T).card ≤ T.card+1 := card_insert_le _ _
          have hm := Nat.mul_le_mul_right L hc
          change (insert x T).card*L+pot st ≤ _
          change T.card*L+_ ≤ _ at paid
          have he := Nat.mul_sub_left_distrib K (remaining st).card (remaining (step st true)).card
          have hm' := Nat.mul_le_mul_left K hlt.le
          rw [Nat.add_mul,Nat.one_mul] at hm
          omega
      · simp only [hx,decide_false,if_false,empty_union,zero_add] at hh
        obtain ⟨hv,hlt,hcover,hcost⟩ := hh
        obtain ⟨cover',small',paid⟩ := ih (step st false) hv (by omega)
        simp only [trace,h,hx,if_false]
        refine ⟨fun y hy => cover' (mem_inter.mpr ⟨(mem_inter.mp hy).1,hcover hy⟩), small',?_⟩
        have he := Nat.mul_sub_left_distrib K (remaining st).card (remaining (step st false)).card
        have hm' := Nat.mul_le_mul_left K hlt.le
        omega
end Fingerprint

open Finset
open scoped Classical BigOperators
namespace TripleContainer
variable (R : ℕ → ℕ → ℕ → Prop)
noncomputable def wt (W : Finset ℕ) (x y : ℕ) := (W.filter (fun w => R w x y)).card
noncomputable def nb (W V : Finset ℕ) (x : ℕ) := V.filter fun y => ∃ w ∈ W, R w x y
noncomputable def rect (W X Y : Finset ℕ) := ∑ x ∈ X, ∑ y ∈ Y, wt R W x y
noncomputable def degree (w : ℕ) (V : Finset ℕ) := ∑ x ∈ V, ∑ y ∈ V, if R w x y then 1 else 0
theorem row_bound {a : ℕ} (cap : ∀ W x y, wt R W x y ≤ a)
    (W V : Finset ℕ) (x : ℕ) : (∑ y ∈ V, wt R W x y) ≤ (nb R W V x).card*a := by
  classical
  calc
    _ = ∑ y ∈ nb R W V x, wt R W x y := by
      symm
      apply sum_subset (filter_subset _ _)
      intro y hy h
      have hn : ¬∃ w ∈ W, R w x y := fun h' => h (mem_filter.mpr ⟨hy,h'⟩)
      simp [wt, filter_eq_empty_iff.mpr (fun w hw hw' => hn ⟨w,hw,hw'⟩)]
    _ ≤ ∑ _y ∈ nb R W V x, a := sum_le_sum fun y _ => cap _ _ _
    _ = _ := by simp
theorem rect_bound {a d : ℕ} (cap : ∀ W x y, wt R W x y ≤ a)
    {W V X Y : Finset ℕ} (hX : X⊆V) (hY : Y⊆V)
    (hi : ∀ x ∈ V, (nb R W V x).card ≤ d) :
    rect R W X Y ≤ X.card*(d*a) := by
  unfold rect
  calc
    _ ≤ ∑ _x ∈ X, d*a := sum_le_sum fun x hx =>
      (sum_le_sum_of_subset_of_nonneg hY (fun _ _ _ => Nat.zero_le _)).trans
        ((row_bound R cap W V x).trans (Nat.mul_le_mul_right a (hi x (hX hx))))
    _ = _ := by simp
theorem rect_swap (sym : ∀ w x y, R w x y ↔ R w y x) (W X Y : Finset ℕ) :
    rect R W X Y = rect R W Y X := by
  unfold rect
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  apply sum_congr rfl
  intro x hx
  simp only [wt]
  congr 1
  ext w
  simp [sym _ x y]
theorem rect_loss {a d : ℕ} (sym : ∀ w x y, R w x y ↔ R w y x)
    (cap : ∀ W x y, wt R W x y ≤ a) {W V A : Finset ℕ} (h : A ⊆ V)
    (hd : ∀ x ∈ V, (nb R W V x).card ≤ d) :
    rect R W V V ≤ rect R W A A + (V.card-A.card)*(2*(d*a)) := by
  let E := V \ A
  have he : E ∪ A = V := sdiff_union_of_subset h
  have dis : Disjoint E A := sdiff_disjoint
  have sub : E ⊆ V := sdiff_subset
  have l1 : rect R W V V = rect R W E V + rect R W A V := by
    unfold rect
    nth_rw 1 [←he]
    rw [sum_union dis]
  have l2 : rect R W A V = rect R W A E + rect R W A A := by
    rw [rect_swap R sym W A V, rect_swap R sym W A E]
    unfold rect
    nth_rw 1 [←he]
    rw [sum_union dis]
  have e1 := rect_bound R cap sub (show V ⊆ V from Subset.rfl) hd
  have e2 := rect_bound R cap sub h hd
  rw [l1,l2,rect_swap R sym W A E]
  have Ec : E.card = V.card-A.card := card_sdiff_of_subset h
  rw [← Ec]
  have heq : E.card*(2*(d*a))=2*(E.card*(d*a)) := by ring
  omega
theorem rect_gain {W V : Finset ℕ} {w : ℕ} (hw : w ∉ W) :
    rect R (insert w W) V V = rect R W V V + degree R w V := by
  classical
  unfold rect degree
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro y hy
  by_cases hr : R w x y <;> simp [wt, Finset.filter_insert, hw, hr, card_insert_of_notMem]

theorem nb_mono {W W' V V' : Finset ℕ} (hw : W ⊆ W') (hv : V ⊆ V') (x : ℕ) :
    nb R W V x ⊆ nb R W' V' x := by
  intro y hy
  obtain ⟨hy,w,hw',hr⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hv hy,w,hw hw',hr⟩

theorem nb_insert {a : ℕ} (cap : ∀ w x (V : Finset ℕ), (V.filter (fun y => R w x y)).card ≤ a)
    (w x : ℕ) (W V : Finset ℕ) :
    (nb R (insert w W) V x).card ≤ (nb R W V x).card+a := by
  have hs : nb R (insert w W) V x ⊆ nb R W V x ∪ V.filter (fun y => R w x y) := by
    intro y hy
    obtain ⟨hv,u,hu,hR⟩ := mem_filter.mp hy
    rcases mem_insert.mp hu with rfl|h
    · exact mem_union_right _ (mem_filter.mpr ⟨hv,hR⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hv,u,h,hR⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left (cap _ _ _) _))


abbrev St := Finset ℕ × Finset ℕ
def valid (U I : Finset ℕ) (D a : ℕ) (st : St) : Prop :=
  st.1 ⊆ U ∧ st.2 ⊆ I ∧ Disjoint st.1 st.2 ∧ ∀ x ∈ st.1, (nb R st.2 st.1 x).card ≤ D+a
noncomputable def choice (D m : ℕ) (st : St) : Option (ℕ × Bool) :=
  if st.1.card ≤ m then none
  else if hg : ∃ x ∈ st.1, D ≤ (nb R st.2 st.1 x).card then some (hg.choose,true)
  else if hh : ∃ x ∈ st.1, D^2 ≤ degree R x st.1 then some (hh.choose,false)
  else none
noncomputable def ask (D m : ℕ) (st : St) := (choice R D m st).map Prod.fst
noncomputable def step (D m : ℕ) (st : St) (yes : Bool) : St :=
  match choice R D m st with
  | none => st
  | some (x,isGraph) =>
    if yes then
      if isGraph then ((st.1.erase x) \ nb R st.2 st.1 x,st.2)
      else (st.1.erase x,insert x st.2)
    else (st.1.erase x,st.2)

theorem choice_spec {D m x : ℕ} {g : Bool} {st : St} (h : choice R D m st = some (x,g)) :
    x ∈ st.1 ∧ (if g then D ≤ (nb R st.2 st.1 x).card
      else D^2 ≤ degree R x st.1 ∧ ∀ v ∈ st.1, (nb R st.2 st.1 v).card < D) := by
  unfold choice at h
  split at h
  · contradiction
  · split at h
    next hg =>
      cases h
      exact ⟨hg.choose_spec.1,hg.choose_spec.2⟩
    next hg =>
      split at h
      next hh =>
        cases h
        exact ⟨hh.choose_spec.1,hh.choose_spec.2,fun v hv => lt_of_not_ge (fun h => hg ⟨v,hv,h⟩)⟩
      next => contradiction

theorem stops {U I : Finset ℕ} {D a m : ℕ}
    (super : ∀ V ⊆ U, m<V.card → ∃ x ∈ V, D^2 ≤ degree R x V)
    (st : St) (h : valid R U I D a st) (done : ask R D m st = none) : st.1.card ≤ m := by
  by_contra! hlarge
  have hs := super _ h.1 hlarge
  unfold ask choice at done
  simp only [not_le.mpr hlarge,if_false] at done
  split at done
  · contradiction
  · simp [hs] at done

theorem cap_energy {U I : Finset ℕ} {D a : ℕ}
    (cap : ∀ W x y, wt R W x y ≤ a) (st : St) (h : valid R U I D a st) :
    rect R st.2 st.1 st.1 ≤ (2*((D+a)*a)+D)*st.1.card := by
  have hh := rect_bound R cap (show st.1 ⊆ st.1 from Subset.rfl)
    (show st.1 ⊆ st.1 from Subset.rfl) h.2.2.2
  calc _ ≤ st.1.card*((D+a)*a) := hh
       _ ≤ st.1.card*(2*((D+a)*a)+D) := Nat.mul_le_mul_left _ (by omega)
       _ = _ := Nat.mul_comm _ _


theorem shrink {U I V W A : Finset ℕ} {D a : ℕ} (v : valid R U I D a (V,W)) (hA : A⊆V) :
    valid R U I D a (A,W) := by
  obtain ⟨hU,hI,hd,hdeg⟩ := v
  exact ⟨hA.trans hU,hI,hd.mono_left hA,fun x hx =>
    (card_le_card (nb_mono R (show W⊆W from Subset.rfl) hA x)).trans (hdeg x (hA hx))⟩

theorem move {U I : Finset ℕ} {D a m : ℕ}
    (sym : ∀ w x y, R w x y ↔ R w y x)
    (cap : ∀ W x y, wt R W x y ≤ a)
    (linkcap : ∀ w x (V : Finset ℕ), (V.filter (fun y => R w x y)).card ≤ a)
    (ind : ∀ w ∈ I, ∀ x ∈ I, ∀ y ∈ I, ¬ R w x y)
    (st : St) (x : ℕ) (v : valid R U I D a st) (hx : ask R D m st = some x) :
    let st' := step R D m st (decide (x∈I))
    valid R U I D a st' ∧ st'.1.card < st.1.card ∧
    I ∩ st.1 ⊆ (if x∈I then {x} else ∅) ∪ st'.1 ∧
    (if x∈I then D^2 else 0) + rect R st.2 st.1 st.1 ≤
      rect R st'.2 st'.1 st'.1 + (2*((D+a)*a)+D)*(st.1.card-st'.1.card) := by
  classical
  obtain ⟨V,W⟩ := st
  change (choice R D m (V,W)).map Prod.fst = some x at hx
  obtain ⟨⟨x',g⟩,hc,hx'⟩ := Option.map_eq_some_iff.mp hx
  change x'=x at hx'
  subst x'
  obtain ⟨hxV,hkind⟩ := choice_spec R hc
  change x ∈ V at hxV
  have hl := card_erase_lt_of_mem hxV
  have he : V.erase x ⊆ V := erase_subset _ _
  have degV : ∀ z ∈ V, (nb R W V z).card ≤ D+a := v.2.2.2
  by_cases hxI : x∈I
  · cases g with
    | false =>
      change D^2 ≤ degree R x V ∧ ∀ z ∈ V, (nb R W V z).card < D at hkind
      simp only [hxI,decide_true,if_true,step,hc,Bool.false_eq_true,if_false]
      have hnew : ∀ z ∈ V, (nb R (insert x W) V z).card ≤ D+a := fun z hz =>
        (nb_insert R linkcap x z W V).trans (Nat.add_le_add_right (hkind.2 z hz).le a)
      have hxW : x ∉ W := disjoint_left.mp v.2.2.1 hxV
      refine ⟨⟨he.trans v.1,insert_subset hxI v.2.1,?_,fun z hz =>
        (card_le_card (nb_mono R (show insert x W⊆insert x W from Subset.rfl) he z)).trans
          (hnew z (he hz))⟩,hl,?_,?_⟩
      · apply disjoint_left.mpr
        intro y hy hy'
        obtain ⟨hne,hyV⟩ := mem_erase.mp hy
        rcases mem_insert.mp hy' with heq|hw
        · exact hne heq
        · exact disjoint_left.mp v.2.2.1 hyV hw
      · intro y hy
        by_cases h : y=x
        · exact mem_union_left _ (mem_singleton.mpr h)
        · exact mem_union_right _ (mem_erase.mpr ⟨h,(mem_inter.mp hy).2⟩)
      · have gain := rect_gain R (V:=V) hxW
        have loss := rect_loss R sym cap he hnew
        have extra : (V.card-(V.erase x).card)*(2*((D+a)*a)) ≤
            (2*((D+a)*a)+D)*(V.card-(V.erase x).card) := by
          rw [Nat.mul_comm (2*((D+a)*a)+D)]
          exact Nat.mul_le_mul_left _ (by omega)
        omega
    | true =>
      change D ≤ (nb R W V x).card at hkind
      simp only [hxI,decide_true,if_true,step,hc]
      let A := (V.erase x) \ nb R W V x
      have ha : A ⊆ V := sdiff_subset.trans he
      have hlt : A.card < V.card := (card_le_card (show A⊆V.erase x from sdiff_subset)).trans_lt hl
      refine ⟨shrink R v ha,hlt,?_,?_⟩
      · intro y hy
        obtain ⟨hyI,hyV⟩ := mem_inter.mp hy
        by_cases h : y=x
        · exact mem_union_left _ (mem_singleton.mpr h)
        · apply mem_union_right
          refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨h,hyV⟩,?_⟩
          intro hh
          obtain ⟨_,w,hw,hr⟩ := mem_filter.mp hh
          exact ind w (v.2.1 hw) x hxI y hyI hr
      · have hsub : nb R W V x ⊆ V \ A := by
          intro y hy
          exact mem_sdiff.mpr ⟨(mem_filter.mp hy).1,fun h => (mem_sdiff.mp h).2 hy⟩
        have hnum := hkind.trans (card_le_card hsub)
        rw [card_sdiff_of_subset ha] at hnum
        have loss := rect_loss R sym cap ha degV
        have hpay := Nat.mul_le_mul_left D hnum
        change D^2 + _ ≤ rect R W A A + (2*((D+a)*a)+D)*(V.card-A.card)
        rw [Nat.add_mul,pow_two]
        rw [Nat.mul_comm (2*((D+a)*a))] 
        omega
  · simp only [hxI,decide_false,if_false,step,hc,Bool.false_eq_true,empty_union,zero_add]
    refine ⟨shrink R v he,hl,fun y hy => mem_erase.mpr
      ⟨fun hy' => hxI (hy' ▸ (mem_inter.mp hy).1),(mem_inter.mp hy).2⟩,?_⟩
    have loss := rect_loss R sym cap he degV
    change _ ≤ _ + (2*((D+a)*a)+D)*(V.card-(V.erase x).card)
    rw [Nat.add_mul,Nat.mul_comm (2*((D+a)*a))]
    omega


theorem containers {U : Finset ℕ} {D a m f : ℕ} (hU : 0<U.card) (hD : 0<D)
    (sym : ∀ w x y, R w x y ↔ R w y x)
    (cap : ∀ W x y, wt R W x y ≤ a)
    (linkcap : ∀ w x (V : Finset ℕ), (V.filter (fun y => R w x y)).card ≤ a)
    (super : ∀ V ⊆ U, m<V.card → ∃ x ∈ V, D^2 ≤ degree R x V)
    (cost : (2*((D+a)*a)+D)*U.card < (f+1)*D^2) :
    ∃ F : Finset (Finset ℕ), F.card ≤ (f+1)*U.card^f ∧
      (∀ C ∈ F, C ⊆ U ∧ C.card ≤ f+m) ∧
      ∀ I ⊆ U, (∀ w ∈ I, ∀ x ∈ I, ∀ y ∈ I, ¬ R w x y) → ∃ C ∈ F, I ⊆ C := by
  let init : St := (U,∅)
  apply Fingerprint.family (ask R D m) (step R D m) U.card init U Prod.fst _ f m hU
  intro I hi ind
  have v : valid R U I D a init := by
    refine ⟨Subset.rfl,empty_subset _,by simp [init],?_⟩
    intro x hx
    simp [init,nb]
  have H := Fingerprint.charge (ask R D m) (step R D m) (I:=I) Prod.fst (valid R U I D a)
    (fun s => rect R s.2 s.1 s.1) (D^2) (2*((D+a)*a)+D) m (stops R super)
    (cap_energy R cap) (move R sym cap linkcap ind) U.card init v (by rfl)
  let p := Fingerprint.trace (ask R D m) (step R D m) U.card init I
  change I ∩ U ⊆ p.1 ∪ p.2.1 ∧ p.2.1.card ≤ m ∧
    p.1.card*D^2+rect R ∅ U U ≤ (2*((D+a)*a)+D)*U.card at H
  rw [inter_eq_left.mpr hi] at H
  refine ⟨H.1,?_,H.2.1⟩
  have hp : p.1.card*D^2 < (f+1)*D^2 := (Nat.le_add_right _ _).trans_lt (H.2.2.trans_lt cost)
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right hp)

#print axioms containers
end TripleContainer



open Finset
open scoped Classical

noncomputable def markedStarts (S : Finset ℕ) := S.filter fun a => ∃ d : ℕ, 0<d ∧ a+d∈S ∧ a+2*d∈S

theorem count_marked (M : ℕ) (S : Finset ℕ) (hS : S⊆range M) :
    S.card ≤ rothNumberNat M+(markedStarts S).card := by
  let T := S \ markedStarts S
  have hT : ThreeAPFree (T : Set ℕ) := by
    intro a ha b hb c hc eq
    have hma := mem_sdiff.mp ha
    have hmb := mem_sdiff.mp hb
    have hmc := mem_sdiff.mp hc
    by_contra hne
    rcases lt_or_gt_of_ne hne with h|h
    · exact hma.2 (mem_filter.mpr ⟨hma.1,b-a,by omega,by simpa [show a+(b-a)=b by omega] using hmb.1,
        by simpa [show a+2*(b-a)=c by omega] using hmc.1⟩)
    · exact hmc.2 (mem_filter.mpr ⟨hmc.1,b-c,by omega,by simpa [show c+(b-c)=b by omega] using hmb.1,
        by simpa [show c+2*(b-c)=a by omega] using hma.1⟩)
  have hc := hT.le_rothNumberNat T (fun x hx => mem_range.mp (hS (mem_sdiff.mp hx).1)) rfl
  have hh : T.card+(markedStarts S).card=S.card := card_sdiff_add_card_eq_card (filter_subset _ S)
  rw [←hh]
  exact Nat.add_le_add_right hc _

theorem roth_cyclic_supersaturation (M p : ℕ) [Fact p.Prime] (hm : M < p) (A : Finset (ZMod p)) :
    (p-1)*(M*A.card) ≤ p*(p-1)*rothNumberNat M + M^2*
      ((univ : Finset (ZMod p × ZMod p)).filter (fun u => u.2 ≠ 0 ∧ u.1∈A ∧
        u.1+u.2∈A ∧ u.1+2*u.2∈A)).card := by
  classical
  let C := (univ : Finset (ZMod p)) ×ˢ (univ.erase (0 : ZMod p))
  let F (u : ZMod p × ZMod p) := (range M).filter (fun i : ℕ => u.1+(i : ZMod p)*u.2∈A)
  let I := C.sigma fun u => markedStarts (F u)
  let P := (univ : Finset (ZMod p × ZMod p)).filter fun u =>
    u.2 ≠ 0 ∧ u.1∈A ∧ u.1+u.2∈A ∧ u.1+2*u.2∈A
  have shift (c : ZMod p) : (∑ x : ZMod p, if x+c∈A then 1 else 0) = A.card := by
    rw [Fintype.sum_equiv (Equiv.addRight c) (fun x => if x+c∈A then 1 else 0)
      (fun x => if x∈A then 1 else 0) (fun _ => rfl),sum_boole]
    simp
  have mass : ∑ u ∈ C, (F u).card = (p-1)*(M*A.card) := by
    simp only [C,F,card_filter,sum_product]
    rw [sum_comm]
    calc _ = ∑ _y ∈ (univ : Finset (ZMod p)).erase 0, M*A.card := by
           apply sum_congr rfl
           intro y _
           rw [sum_comm]
           simp [shift]
         _ = _ := by simp [card_erase_of_mem,ZMod.card]
  have hI : (p-1)*(M*A.card) ≤ p*(p-1)*rothNumberNat M + I.card := by
    have h := sum_le_sum (s:=C) (fun u _ => count_marked M (F u) (filter_subset _ _))
    simpa [sum_add_distrib,mass,I,C,card_erase_of_mem,ZMod.card,card_sigma,smul_eq_mul] using h
  have data (w : ↥I) : ∃ d : ℕ, 0<d ∧ w.val.2+d∈F w.val.1 ∧ w.val.2+2*d∈F w.val.1 :=
    (mem_filter.mp (mem_sigma.mp w.property).2).2
  choose d hd hmid hend using data
  let E (w : ↥I) := ((w.val.1.1+(w.val.2 : ZMod p)*w.val.1.2,(d w : ZMod p)*w.val.1.2),w.val.2,d w)
  have hi (w : ↥I) : w.val.2 ∈ F w.val.1 := (mem_filter.mp (mem_sigma.mp w.property).2).1
  have hdM (w : ↥I) : d w < M := by
    have := mem_range.mp (mem_filter.mp (hmid w)).1
    omega
  have nz (w : ↥I) : (d w : ZMod p) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (hd w) ((hdM w).trans hm)
  have into (w : ↥I) : E w ∈ P ×ˢ (range M ×ˢ range M) := by
    have hu := (mem_erase.mp (mem_product.mp (mem_sigma.mp w.property).1).2).1
    have h0 := mem_filter.mp (hi w)
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,mul_ne_zero (nz w) hu,h0.2,?_,?_⟩,
      mem_product.mpr ⟨h0.1,mem_range.mpr (hdM w)⟩⟩
    · convert (mem_filter.mp (hmid w)).2 using 1 <;> push_cast <;> ring
    · convert (mem_filter.mp (hend w)).2 using 1 <;> push_cast <;> ring
  have inj : Function.Injective E := by
    intro w v he
    simp only [E,Prod.mk.injEq] at he
    obtain ⟨⟨hx,hy⟩,ha,hd'⟩ := he
    rw [←hd'] at hy
    have hy' := mul_left_cancel₀ (nz w) hy
    rw [ha,hy'] at hx
    have hu := Prod.ext (add_right_cancel hx) hy'
    apply Subtype.ext
    exact Sigma.ext hu (heq_of_eq ha)
  have size := card_le_card_of_injOn (s:=univ) (t:=P ×ˢ (range M ×ˢ range M)) E (fun w _ => into w) inj.injOn
  have hh : I.card ≤ M^2*P.card := by simpa [pow_two,mul_comm,mul_left_comm,mul_assoc] using size
  exact hI.trans (Nat.add_le_add_left hh _)

#print axioms roth_cyclic_supersaturation

theorem integer_roth_supersaturation (M n p : ℕ) [Fact p.Prime] (hM : M<p) (hp : 2*n<p)
    (X : Finset ℕ) (hX : X⊆range n) :
    (p-1)*(M*X.card) ≤ p*(p-1)*rothNumberNat M + 2*M^2*
      ((X ×ˢ Icc 1 n).filter (fun w => w.1+w.2∈X ∧ w.1+2*w.2∈X)).card := by
  classical
  let A := X.image (fun i : ℕ => (i : ZMod p))
  let P := (univ : Finset (ZMod p × ZMod p)).filter fun u => u.2≠0 ∧ u.1∈A ∧ u.1+u.2∈A ∧ u.1+2*u.2∈A
  let T := (X ×ˢ Icc 1 n).filter fun w => w.1+w.2∈X ∧ w.1+2*w.2∈X
  have valX (x : ℕ) (hx : x∈X) : (x : ZMod p).val = x := ZMod.val_natCast_of_lt ((mem_range.mp (hX hx)).trans (by omega))
  have hAc : A.card = X.card := by
    apply card_image_of_injOn
    intro x hx y hy e
    simpa only [valX _ hx,valX _ hy] using congrArg ZMod.val e
  have vA {a : ZMod p} (ha : a∈A) : a.val∈X := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    simpa only [valX _ hx] using hx
  have data (u : ↥P) : ∃ (a d : ℕ) (b : Bool), (a,d)∈T ∧
      u.val = if b then ((a : ZMod p),(d : ZMod p)) else (((a+2*d : ℕ) : ZMod p),-(d : ZMod p)) := by
    obtain ⟨_,hu,hx,hy,hz⟩ := mem_filter.mp u.property
    let x := u.val.1.val
    let y := (u.val.1+u.val.2).val
    let z := (u.val.1+2*u.val.2).val
    have ax : x∈X := vA hx
    have ay : y∈X := vA hy
    have az : z∈X := vA hz
    have hxn := mem_range.mp (hX ax)
    have hyn := mem_range.mp (hX ay)
    have hzn := mem_range.mp (hX az)
    have cx : (x : ZMod p)=u.val.1 := ZMod.natCast_zmod_val _
    have cy : (y : ZMod p)=u.val.1+u.val.2 := ZMod.natCast_zmod_val _
    have cz : (z : ZMod p)=u.val.1+2*u.val.2 := ZMod.natCast_zmod_val _
    have heq : x+z=y+y := by
      have eq : ((x+z : ℕ) : ZMod p) = ((y+y : ℕ) : ZMod p) := by push_cast; rw [cx,cy,cz]; ring
      simpa only [ZMod.val_natCast_of_lt (show x+z<p by omega),ZMod.val_natCast_of_lt (show y+y<p by omega)] using congrArg ZMod.val eq
    have hne : x≠y := by
      intro h
      have hh : u.val.1 = u.val.1+u.val.2 := cx.symm.trans ((congrArg (fun i : ℕ => (i : ZMod p)) h).trans cy)
      exact hu (by linear_combination -hh)
    rcases lt_or_gt_of_ne hne with h|h
    · let d := y-x
      have ed : x+d=y := by dsimp [d]; omega
      have ez : x+2*d=z := by dsimp [d]; omega
      have eq : (x : ZMod p)+d = (y : ZMod p) := by rw [←Nat.cast_add,ed]
      refine ⟨x,d,true,mem_filter.mpr ⟨mem_product.mpr ⟨ax,mem_Icc.mpr ⟨by dsimp [d]; omega,by dsimp [d]; omega⟩⟩,by simpa only [ed,ez] using And.intro ay az⟩,?_⟩
      exact Prod.ext cx.symm (by dsimp; linear_combination cx - cy - eq)
    · let d := y-z
      have ed : z+d=y := by dsimp [d]; omega
      have ez : z+2*d=x := by dsimp [d]; omega
      have eq : (z : ZMod p)+d = (y : ZMod p) := by rw [←Nat.cast_add,ed]
      refine ⟨z,d,false,mem_filter.mpr ⟨mem_product.mpr ⟨az,mem_Icc.mpr ⟨by dsimp [d]; omega,by dsimp [d]; omega⟩⟩,by simpa only [ed,ez] using And.intro ay ax⟩,?_⟩
      exact Prod.ext (by simpa only [Bool.false_eq_true,ite_false,ez] using cx.symm) (by dsimp; linear_combination eq + cy - cz)
  choose a d b hi he using data
  let g (u : ↥P) := ((a u,d u),b u)
  have inj : Function.Injective g := by
    intro u v h
    simp only [g,Prod.mk.injEq] at h
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h
    exact Subtype.ext (by rw [he u,he v,h₁,h₂,h₃])
  have h := card_le_card_of_injOn (s:=univ) (t:=T ×ˢ (univ : Finset Bool)) g (fun u _ => mem_product.mpr ⟨hi u,mem_univ _⟩) inj.injOn
  have hc : P.card ≤ T.card*2 := by simpa using h
  have H := roth_cyclic_supersaturation M p hM A
  rw [hAc] at H
  calc _ ≤ _ := H
       _ ≤ p*(p-1)*rothNumberNat M + M^2*(T.card*2) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _
       _ = _ := by dsimp [T]; ring

#print axioms integer_roth_supersaturation


namespace ArithContainer
open TripleContainer
def AP (w x y : ℕ) := w ≠ x ∧ w ≠ y ∧ x ≠ y ∧
  (w+x=2*y ∨ w+y=2*x ∨ x+y=2*w)

theorem swap (w x y : ℕ) : AP w x y ↔ AP w y x := by unfold AP; omega
theorem cycle (w x y : ℕ) : AP w x y ↔ AP x y w := by unfold AP; omega

theorem codegree (w x : ℕ) (V : Finset ℕ) :
    (V.filter (fun y => AP w x y)).card ≤ 3 := by
  let C : Finset ℕ := {(w+x)/2, 2*x-w, 2*w-x}
  have hs : V.filter (fun y => AP w x y) ⊆ C := by
    intro y hy
    obtain ⟨_,_,_,_,h⟩ := mem_filter.mp hy
    simp only [C,mem_insert,mem_singleton]
    omega
  have hc : C.card ≤ 3 := by
    calc C.card ≤ ({2*x-w,2*w-x} : Finset ℕ).card+1 := card_insert_le _ _
         _ ≤ _ := by have hh := card_insert_le (2*x-w) ({2*w-x} : Finset ℕ); simp at hh; omega
  exact (card_le_card hs).trans hc

theorem wt_bound (W : Finset ℕ) (x y : ℕ) : wt AP W x y ≤ 3 := by
  simpa only [wt,cycle _ x y] using (codegree x y W)

theorem count_degrees (n : ℕ) (V : Finset ℕ) :
    ((V ×ˢ Icc 1 n).filter (fun w => w.1+w.2∈V ∧ w.1+2*w.2∈V)).card ≤
      ∑ w ∈ V, degree AP w V := by
  classical
  let T := (V ×ˢ (V ×ˢ V)).filter (fun p => AP p.1 p.2.1 p.2.2)
  have h := card_le_card_of_injOn (t:=T)
    (s := (V ×ˢ Icc 1 n).filter (fun w => w.1+w.2∈V ∧ w.1+2*w.2∈V))
    (fun p => (p.1,p.1+p.2,p.1+2*p.2)) (by
      rintro ⟨a,d⟩ hh
      obtain ⟨had,hb,hc⟩ := mem_filter.mp hh
      obtain ⟨ha,hd⟩ := mem_product.mp had
      have pos := (mem_Icc.mp hd).1
      change 1 ≤ d at pos
      exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_product.mpr ⟨hb,hc⟩⟩,by dsimp [AP]; omega⟩)
    (by
      rintro ⟨a,d⟩ _ ⟨b,e⟩ _ he
      simp only [Prod.mk.injEq] at he
      exact Prod.ext he.1 (by dsimp; omega))
  have hc : T.card = ∑ w ∈ V, degree AP w V := by
    simp only [T,Finset.card_filter,Finset.sum_product,degree]
  exact h.trans_eq hc

theorem rich {M n p D : ℕ} [Fact p.Prime] (hm : 0<M) (hM : M<p) (hN : 2*n<p)
    (hD : 4*M*D^2 ≤ p-1) (V : Finset ℕ) (hv : V ⊆ range n)
    (hV : 2*p*rothNumberNat M < M*V.card) : ∃ x ∈ V, D^2 ≤ degree AP x V := by
  by_contra! hn
  have hvpos : 0<V.card := by
    by_contra! hv'
    have e : V.card=0 := by omega
    rw [e,Nat.mul_zero] at hV
    omega
  have H := integer_roth_supersaturation M n p hM hN V hv
  have hT := count_degrees n V
  have hsum : (∑ x ∈ V, degree AP x V) < V.card*D^2 := by
    calc _ < ∑ _x ∈ V, D^2 := sum_lt_sum_of_nonempty (card_pos.mp hvpos) hn
         _ = _ := by simp
  have left := Nat.mul_le_mul_left (p-1) hV.le
  have right := Nat.mul_le_mul_right V.card hD
  have hsmall := Nat.mul_lt_mul_of_pos_left (hT.trans_lt hsum) (show 0<2*M^2 by positivity)
  nlinarith only [H,left,show (4*M*D^2)*V.card*M ≤ (p-1)*V.card*M from Nat.mul_le_mul_right M right,hsmall]

open OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1 (apFree_iff)
theorem independent {I : Finset ℕ} (h : (I : Set ℕ).IsAPOfLengthFree 3) :
    ∀ w ∈ I, ∀ x ∈ I, ∀ y ∈ I, ¬ AP w x y := by
  have hfree := (apFree_iff (by decide)).mp h
  have increasing {u v w : ℕ} (hu : u∈I) (hv : v∈I) (hw : w∈I)
      (ho : u<w) (hm : u+w=2*v) : False := by
    apply hfree ⟨u,v-u,by omega,?_⟩
    intro i hi
    interval_cases i <;> simp only [zero_mul,one_mul,add_zero,mem_coe]
    · exact hu
    · simpa [show u+(v-u)=v by omega] using hv
    · simpa [show u+2*(v-u)=w by omega] using hw
  have forb {u v w : ℕ} (hu : u∈I) (hv : v∈I) (hw : w∈I)
      (hne : u≠w) (hm : u+w=2*v) : False := by
    rcases lt_or_gt_of_ne hne with ha|ha
    · exact increasing hu hv hw ha hm
    · exact increasing hw hv hu ha (by omega)
  rintro w hw x hx y hy ⟨hwx,hwy,hxy,he|he|he⟩
  · exact forb hw hy hx hwx he
  · exact forb hw hx hy hwy he
  · exact forb hx hw hy hxy he

theorem interval_family {M n p D f : ℕ} [Fact p.Prime] (hm : 0<M) (hM : M<p)
    (hn : 0<n) (hp : 2*(n+1)<p) (hD : 0<D) (hscale : 4*M*D^2 ≤ p-1)
    (charge : (2*((D+3)*3)+D)*n < (f+1)*D^2) :
    ∃ F : Finset (Finset ℕ), F.card ≤ (f+1)*n^f ∧
      (∀ C ∈ F, C ⊆ Icc 1 n ∧ C.card ≤ f+2*p*rothNumberNat M/M) ∧
      ∀ I ⊆ Icc 1 n, (I : Set ℕ).IsAPOfLengthFree 3 → ∃ C ∈ F, I ⊆ C := by
  have hn' : (Icc 1 n).card=n := by simp
  obtain ⟨F,hcount,hsize,hcov⟩ := containers AP (U := Icc 1 n) (D:=D) (a:=3)
    (m:=2*p*rothNumberNat M/M) (f:=f) (by simpa using hn) hD swap wt_bound codegree (by
      intro V hv hbig
      apply rich hm hM hp hscale V (fun z hz => mem_range.mpr (by
        have hh := (mem_Icc.mp (hv hz)).2
        omega))
      exact (Nat.div_lt_iff_lt_mul hm).mp hbig |> fun h => by simpa [Nat.mul_comm] using h)
    (by simpa using charge)
  exact ⟨F,by simpa using hcount,hsize,fun I hI h => hcov I hI (independent h)⟩

#print axioms interval_family
end ArithContainer

