import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1
import Mathlib
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1

/-!
# A refutation of the dyadic Hall covering hypothesis in the Erdős 142 reduction tree

The theorem `HallObstruction.refuted` refutes the intermediate dyadic gluing hypothesis.
It constructs sparse four-progression-free sets with high chromatic number for their
three-progressions. It also uses the previously merged Hall lemma and the parent
reduction's first-failure inequality. All auxiliary results are included below.

The Folkman obstruction was outlined by @cristian-frunze (desk note 241322), with
related padding and sparse-set arguments by @Rexarrior. The finite container proof,
fixed-size sampling, parameter choices and Roth-density iteration are formalized
here by @pmcao (Codex). The Hall matching proof is by @futurum-dev, using an
arithmetic progression characterization by @mucoucah. The paper of Balogh, Liu,
and Sharifzadeh, “The number of subsets of integers with no k-term arithmetic
progression”, provides background on the container method for arithmetic progressions.

This file compiles with the project's pinned Lean and Mathlib versions and the two
merged reduction imports. Its final axiom listing is included for reproducibility.
-/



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

open Finset
open scoped Classical
namespace FixedSample
theorem factorial_lower (t : ℕ) : t^t ≤ 3^t*t.factorial := by
  have hh := Real.pow_div_factorial_le_exp (x := (t : ℝ)) (by positivity) t
  have hex : Real.exp (t : ℝ) = Real.exp 1 ^ t := by
    simpa using Real.exp_nat_mul 1 t
  rw [hex] at hh
  have h3 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le t
  have hf : (0 : ℝ) < t.factorial := by positivity
  have hp := (div_le_iff₀ hf).mp (hh.trans h3)
  exact_mod_cast hp

theorem choose_density (c t : ℕ) : c.choose t * t^t ≤ (3*c)^t := by
  calc
    _ ≤ c.choose t * (3^t*t.factorial) := Nat.mul_le_mul_left _ (factorial_lower t)
    _ = 3^t*c.descFactorial t := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
    _ ≤ 3^t*c^t := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
    _ = _ := (mul_pow _ _ _).symm

theorem fixed_ratio {n s k : ℕ} (hk : k ≤ s) :
    (n+1-k)^k * (n-k).choose (s-k) ≤ s^k*n.choose s := by
  calc
    _ ≤ n.descFactorial k * (n-k).choose (s-k) :=
      Nat.mul_le_mul_right _ (Nat.pow_sub_le_descFactorial n k)
    _ = s.descFactorial k * n.choose s := by
      rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
        Nat.mul_assoc, ← Nat.choose_mul hk]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow s k)

theorem container_tail {c n s t : ℕ} (ht : 0<t) (hts : t ≤ s) (htn : t ≤ n)
    (hsmall : 6*c*s ≤ t*(n+1-t)) :
    2^t*(c.choose t*(n-t).choose (s-t)) ≤ n.choose s := by
  let z := n+1-t
  have hz : 0<z := by dsimp [z]; omega
  have hscale : c.choose t * (2*s)^t ≤ z^t := by
    apply Nat.le_of_mul_le_mul_left (c := t^t) _ (Nat.pow_pos ht)
    calc
      t^t*(c.choose t*(2*s)^t) = (c.choose t*t^t)*(2*s)^t := by ring
      _ ≤ (3*c)^t*(2*s)^t := Nat.mul_le_mul_right _ (choose_density c t)
      _ = (6*c*s)^t := by rw [←mul_pow]; congr 1 <;> ring
      _ ≤ (t*z)^t := Nat.pow_le_pow_left hsmall t
      _ = _ := mul_pow _ _ _
  apply Nat.le_of_mul_le_mul_left (c := z^t) _ (Nat.pow_pos hz)
  calc
    z^t*(2^t*(c.choose t*(n-t).choose (s-t))) =
        (2^t*c.choose t)*(z^t*(n-t).choose (s-t)) := by ring
    _ ≤ (2^t*c.choose t)*(s^t*n.choose s) :=
      Nat.mul_le_mul_left _ (fixed_ratio hts)
    _ = (c.choose t*(2*s)^t)*n.choose s := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ hscale

theorem element_budget {n s t b e : ℕ} (F : Finset (Finset ℕ))
    (ht : 0<t) (hts : t ≤ s) (hs : s ≤ n) (h4 : 4 ≤ s) (hb : 0<b)
    (size : ∀ C ∈ F, 6*C.card*s ≤ t*(n+1-t))
    (number : 2*F.card < 2^t)
    (del : 2*e*s^4 ≤ b*(n+1-4)^4) :
    b * (∑ C ∈ F, C.card.choose t * (n-t).choose (s-t)) +
      e * (n-4).choose (s-4) < b*n.choose s := by
  let z := n+1-4
  let T := ∑ C ∈ F, C.card.choose t * (n-t).choose (s-t)
  let P := n.choose s
  have hP : 0<P := Nat.choose_pos hs
  have hT : 2^t*T ≤ F.card*P := by
    dsimp [T]
    rw [mul_sum]
    calc
      _ ≤ ∑ _C ∈ F, P := sum_le_sum (fun C hC => container_tail ht hts (hts.trans hs) (size C hC))
      _ = _ := by simp
  have hT2 : 2*T < P := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^t)
    calc 2^t*(2*T) = 2*(2^t*T) := by ring
         _ ≤ 2*(F.card*P) := Nat.mul_le_mul_left 2 hT
         _ = (2*F.card)*P := by ring
         _ < _ := Nat.mul_lt_mul_of_pos_right number hP
  have hE : 2*(e*(n-4).choose (s-4)) ≤ b*P := by
    apply Nat.le_of_mul_le_mul_left (c := z^4) _ (Nat.pow_pos (by dsimp [z]; omega))
    calc
      _ = (2*e)*(z^4*(n-4).choose (s-4)) := by ring
      _ ≤ (2*e)*(s^4*P) := Nat.mul_le_mul_left _ (fixed_ratio h4)
      _ = (2*e*s^4)*P := by ring
      _ ≤ (b*z^4)*P := Nat.mul_le_mul_right _ del
      _ = _ := by ring
  change b*T+e*(n-4).choose (s-4) < b*P
  have hl := Nat.mul_lt_mul_of_pos_left hT2 hb
  rw [show b*(2*T) = 2*(b*T) by ring] at hl
  omega
#print axioms element_budget
end FixedSample

open Finset
namespace CoreParams
theorem choice_bounds (a : ℕ) (ha : 4000 ≤ a) :
    let n := a^168
    let M := a^48
    let D := a^59
    let f := 8*a^109
    (4*M*D^2 ≤ n) ∧ (2*((D+3)*3)+D)*n < (f+1)*D^2 := by
  dsimp
  have h1 : 1 ≤ a := by omega
  have h59 : 18 ≤ a^59 := by
    calc 18 ≤ a := by omega
         _ ≤ a^59 := by simpa using Nat.pow_le_pow_right h1 (by decide : 1≤59)
  have h2 : 4 ≤ a^2 := by nlinarith
  constructor
  · calc 4*a^48*(a^59)^2 = 4*a^166 := by ring
         _ ≤ a^2*a^166 := Nat.mul_le_mul_right _ h2
         _ = _ := by ring
  · have hK : 2*((a^59+3)*3)+a^59 ≤ 8*a^59 := by omega
    calc _ ≤ (8*a^59)*a^168 := Nat.mul_le_mul_right _ hK
         _ = 8*a^109*(a^59)^2 := by ring
         _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)

theorem cardinal (a : ℕ) (ha : 4000 ≤ a) {r : ℕ} (hr : a^47 ≤ r) :
    2*((8*a^109+1)*(a^168)^(8*a^109)) < 2^(4000*a^63*r) := by
  have h1 : 1≤a := by omega
  have ha0 : 0<a := by omega
  have h8 : 8*a^109+1 ≤ a^168 := by
    have h : 9*a^109 ≤ a*a^109 := Nat.mul_le_mul_right _ (by omega)
    have hu : a*a^109 ≤ a^168 := by
      rw [show a*a^109=a^110 by ring]
      exact Nat.pow_le_pow_right ha0 (by decide)
    have hp : 0<a^109 := by positivity
    omega
  have hab : a ≤ 2^a := by have := Nat.lt_two_pow_self (n:=a); omega
  have ht : 4000*a^110 ≤ 4000*a^63*r := by
    simpa only [← Nat.mul_assoc] using (show 4000*a^110 ≤ 4000*a^63*r from
      calc 4000*a^110 = 4000*a^63*a^47 := by ring
           _ ≤ _ := Nat.mul_le_mul_left _ hr)
  have HH : 1+168*a*(8*a^109+1) < 4000*a^110 := by
    have hl : a ≤ a^110 := by simpa using Nat.pow_le_pow_right ha0 (by decide : 1≤110)
    rw [show 168*a*(8*a^109+1)=1344*a^110+168*a by ring]
    omega
  calc
    _ ≤ 2*((a^168)*(a^168)^(8*a^109)) := by gcongr
    _ = 2*(a^168)^(8*a^109+1) := by rw [pow_succ]; ring
    _ ≤ 2*((2^a)^168)^(8*a^109+1) := by gcongr
    _ = 2^(1+168*a*(8*a^109+1)) := by rw [pow_add]; simp only [pow_one]; rw [←pow_mul,←pow_mul]; ring_nf
    _ < _ := Nat.pow_lt_pow_right (by decide) (HH.trans_le ht)

theorem deletion_cost (a : ℕ) (ha : 4000 ≤ a) :
    let n := a^168
    let s := 2*a^111
    2*(n*(n/3))*s^4 ≤ a^111*(n+1-4)^4 := by
  dsimp
  have h0 : 0<a := by omega
  have hn : 6 ≤ a^168 := by
    calc 6 ≤ a := by omega
         _ ≤ a^168 := by simpa using Nat.pow_le_pow_right h0 (by decide : 1≤168)
  have hhalf : a^168 ≤ 2*(a^168+1-4) := by omega
  have h512 : 512 ≤ a^3 := by
    calc 512 ≤ a := by omega
         _ ≤ a^3 := by simpa using Nat.pow_le_pow_right h0 (by decide : 1≤3)
  apply Nat.le_of_mul_le_mul_left (c:=16) _ (by decide)
  calc
    _ ≤ 16*(2*(a^168*a^168)*(2*a^111)^4) := by gcongr; exact Nat.div_le_self _ _
    _ = 512*a^780 := by ring
    _ ≤ a^3*a^780 := Nat.mul_le_mul_right _ h512
    _ = a^111*(a^168)^4 := by ring
    _ ≤ a^111*(2*(a^168+1-4))^4 := by gcongr
    _ = _ := by ring

theorem size_bounds (a : ℕ) (ha : 4000 ≤ a) {p r : ℕ}
    (hp : p ≤ 5*a^168) (hR : 2000*r ≤ a^48) (hr : a^47 ≤ r) :
    let t := 4000*a^63*r
    let s := 2*a^111
    let n := a^168
    t ≤ s ∧ s ≤ n ∧ 4 ≤ s ∧ 0<t ∧
      6*(8*a^109+2*p*r/a^48)*s ≤ t*(n+1-t) := by
  dsimp
  have h0 : 0<a := by omega
  have hr0 : 1 ≤ r := Nat.succ_le_of_lt ((Nat.pow_pos h0).trans_le hr)
  have hcut : 2*p*r/a^48 ≤ 10*a^120*r := by
    apply Nat.div_le_of_le_mul
    calc 2*p*r ≤ 2*(5*a^168)*r := by gcongr
         _ = _ := by ring
  have h8 : 8*a^109 ≤ a^120*r := by
    calc 8*a^109 ≤ a*a^109 := Nat.mul_le_mul_right _ (by omega)
         _ = a^110 := by ring
         _ ≤ a^120 := Nat.pow_le_pow_right h0 (by decide)
         _ ≤ _ := by simpa using Nat.mul_le_mul_left (a^120) hr0
  have hc : 8*a^109+2*p*r/a^48 ≤ 11*a^120*r := by
    rw [show 11*a^120*r=a^120*r+10*a^120*r by ring]; omega
  have ht : 4000*a^63*r ≤ 2*a^111 := by
    calc 4000*a^63*r = (2*a^63)*(2000*r) := by ring
         _ ≤ (2*a^63)*a^48 := Nat.mul_le_mul_left _ hR
         _ = _ := by ring
  have hlong : 4*a^111 ≤ a^168 := by
    calc 4*a^111 ≤ a*a^111 := Nat.mul_le_mul_right _ (by omega)
         _ = a^112 := by ring
         _ ≤ _ := Nat.pow_le_pow_right h0 (by decide)
  have hs4 : 2≤a^111 := by
    calc 2 ≤ a := by omega
         _ ≤ _ := by simpa using Nat.pow_le_pow_right h0 (by decide : 1≤111)
  refine ⟨ht,by omega,by omega,by positivity,?_⟩
  have hhalf : a^168 ≤ 2*(a^168+1-4000*a^63*r) := by omega
  calc
    _ ≤ 6*(11*a^120*r)*(2*a^111) := by gcongr
    _ ≤ (2000*a^63*r)*a^168 := by
      rw [show 6*(11*a^120*r)*(2*a^111)=132*(a^231*r) by ring,
        show 2000*a^63*r*a^168=2000*(a^231*r) by ring]
      exact Nat.mul_le_mul_right _ (by decide)
    _ ≤ (2000*a^63*r)*(2*(a^168+1-4000*a^63*r)) := Nat.mul_le_mul_left _ hhalf
    _ = _ := by ring
#print axioms cardinal
#print axioms deletion_cost
#print axioms size_bounds
end CoreParams


namespace SparseCore
open Finset CoreParams
theorem from_parameters {a : ℕ} (ha : 4000 ≤ a) (hr : a^47 ≤ rothNumberNat (a^48))
    (hR : 2000*rothNumberNat (a^48) ≤ a^48) :
    ∃ A ⊆ Icc 1 (a^168), a^111 < A.card ∧ (A : Set ℕ).IsAPOfLengthFree 4 ∧
      ∀ Y ⊆ A, (Y : Set ℕ).IsAPOfLengthFree 3 → Y.card < 4000*a^63*rothNumberNat (a^48) := by
  let n := a^168
  let M := a^48
  let D := a^59
  let f := 8*a^109
  let r := rothNumberNat M
  have ha0 : 0<a := by omega
  have hn4 : 4≤n := calc 4≤a := by omega
                          _ ≤ n := by dsimp [n]; simpa using Nat.pow_le_pow_right ha0 (by decide : 1≤168)
  obtain ⟨p,hprime,hp,hp'⟩ := Nat.exists_prime_lt_and_le_two_mul (2*(n+1)) (by omega)
  letI : Fact p.Prime := ⟨hprime⟩
  have hpn : p≤5*n := by omega
  obtain ⟨hscale,hcost⟩ := choice_bounds a ha
  have hmn : M ≤ n := Nat.pow_le_pow_right ha0 (by decide)
  obtain ⟨F,hcount,hsize,hcover⟩ := ArithContainer.interval_family (M:=M) (n:=n) (p:=p)
    (D:=D) (f:=f) (by dsimp [M]; positivity) (by omega) (by omega) hp (by dsimp [D]; positivity)
    (hscale.trans (by omega)) hcost
  obtain ⟨hts,hsn,h4,ht,hsize'⟩ := size_bounds a ha hpn hR hr
  obtain ⟨A,hA,hnum,hfree,hsmall⟩ := FixedSample.folkman (n:=n) (s:=2*a^111)
    (t:=4000*a^63*r) (b:=a^111) F (fun C h => (hsize C h).1) hcover (by
      apply FixedSample.element_budget F ht hts hsn h4 (by positivity)
      · intro C hC
        exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 (hsize C hC).2)).trans hsize'
      · exact (Nat.mul_le_mul_left 2 hcount).trans_lt (cardinal a ha hr)
      · exact deletion_cost a ha)
  exact ⟨A,hA,by omega,hfree,hsmall⟩
#print axioms from_parameters

open Filter Real
theorem roth_window : ∀ᶠ a : ℕ in atTop, a^47 ≤ rothNumberNat (a^48) ∧
    2000*rothNumberNat (a^48) ≤ a^48 := by
  have ht : Tendsto (fun a : ℕ => log (a : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => (rothNumberNat n : ℝ)/(n:ℝ)) atTop (nhds 0) :=
    rothNumberNat_isLittleO_id.tendsto_div_nhds_zero
  have hp : Tendsto (fun a : ℕ => a^48) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [ht.eventually_ge_atTop 800, hp.eventually
    (hlim.eventually_lt_const (by norm_num : (0:ℝ) < 1/2000)),eventually_ge_atTop 1] with a hl hu ha
  have hap : 0<(a:ℝ) := by exact_mod_cast (show 0<a by omega)
  change (rothNumberNat (a^48) : ℝ)/(a^48 : ℕ) < 1/2000 at hu
  push_cast at hu
  have hmul := (div_lt_iff₀ (pow_pos hap 48)).mp hu
  have hlog : Real.log ((a:ℝ)^48) = 48*Real.log a := by rw [Real.log_pow]; norm_num
  have hsq := Real.sq_sqrt (show (0:ℝ) ≤ 48*Real.log a by linarith)
  have harg : 4*Real.sqrt (48*Real.log a) ≤ Real.log a := by
    nlinarith only [hsq, Real.sqrt_nonneg (48*Real.log a), mul_nonneg (sub_nonneg.mpr hl)
      (show 0≤Real.log a by linarith),hl]
  have hex := Real.exp_le_exp.mpr (neg_le_neg harg)
  rw [Real.exp_neg,Real.exp_log hap] at hex
  have be := @Behrend.roth_lower_bound (a^48)
  push_cast at be
  rw [hlog] at be
  have hlow : (a:ℝ)^47 ≤ rothNumberNat (a^48) := calc
    _ = (a:ℝ)^48*(a:ℝ)⁻¹ := by field_simp <;> ring
    _ ≤ (a:ℝ)^48*Real.exp (-(4*Real.sqrt (48*Real.log a))) := mul_le_mul_of_nonneg_left hex (by positivity)
    _ ≤ _ := by simpa only [neg_mul] using be
  constructor
  · exact_mod_cast hlow
  · exact_mod_cast (show 2000*(rothNumberNat (a^48) : ℝ) ≤ (a:ℝ)^48 by linarith)
#print axioms roth_window
end SparseCore



open Filter Real
open scoped Topology

theorem no_iterated_doubling (f : ℕ → ℕ) (w z : ℕ → ℝ) {k C : ℝ}
    (hk : 0 < k) (hk2 : k < 2) (hC : 0 ≤ C)
    (ht : ∀ᶠ n : ℕ in atTop, n ≤ f n ∧ w (f n) ≤ k*w n ∧ z n ≤ C*w n ∧ 2*z n ≤ z (f n))
    (hz : ∃ᶠ n : ℕ in atTop, 0 < z n) : False := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp ht
  obtain ⟨b,hz0,hb⟩ := (hz.and_eventually (eventually_ge_atTop M)).exists
  let a : ℕ → ℕ := Nat.rec b (fun _ t => f t)
  have hab (j : ℕ) : M ≤ a j := by
    induction j with
    | zero => exact hb
    | succ j ih => exact ih.trans (hM _ ih).1
  have hw (j : ℕ) : w (a j) ≤ k^j*w b := by
    induction j with
    | zero => simp [a]
    | succ j ih =>
      calc w (a (j+1)) ≤ k*w (a j) := (hM _ (hab j)).2.1
           _ ≤ k*(k^j*w b) := mul_le_mul_of_nonneg_left ih hk.le
           _ = _ := by ring
  have hlow (j : ℕ) : 2^j*z b ≤ z (a j) := by
    induction j with
    | zero => simp [a]
    | succ j ih =>
      calc 2^(j+1)*z b = 2*(2^j*z b) := by ring
           _ ≤ 2*z (a j) := by linarith
           _ ≤ _ := (hM _ (hab j)).2.2.2
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (C*w b/z b) ((one_lt_div hk).mpr hk2)
  rw [div_pow] at hj
  have ht' := (div_lt_div_iff₀ hz0 (pow_pos hk j)).mp hj
  have htop := (hlow j).trans ((hM _ (hab j)).2.2.1.trans (mul_le_mul_of_nonneg_left (hw j) hC))
  linarith only [ht',htop]

noncomputable def rothDensity (n : ℕ) : ℝ := (rothNumberNat n : ℝ)/n

theorem roth_density_fluctuates (f : ℕ → ℕ) {k C : ℝ} (hk : 0<k) (hk2 : k<2) (hC : 1≤C)
    (hf : ∀ᶠ n : ℕ in atTop, n ≤ f n ∧ sqrt (log (f n)) ≤ k*sqrt (log n)) :
    ∃ᶠ n : ℕ in atTop, C*(rothDensity n)^2 < rothDensity (f n) := by
  by_contra hnot
  have hs : ∀ᶠ n : ℕ in atTop, rothDensity (f n) ≤ C*(rothDensity n)^2 := by
    simpa only [Filter.not_frequently,not_lt] using hnot
  have hpos (n : ℕ) (hn : 0<n) : exp (-4*sqrt (log n)) ≤ rothDensity n := by
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    apply (le_div_iff₀ hn').mpr
    simpa [mul_comm] using (@Behrend.roth_lower_bound n)
  let z := fun n => -log (C*rothDensity n)
  have hC' : 0<C := by linarith
  apply no_iterated_doubling f (fun n => sqrt (log n)) z hk hk2 (C:=4) (by norm_num)
  · filter_upwards [hf,hs,eventually_ge_atTop 1] with n hn hstep hn1
    have hp := hpos n (by omega)
    have hpn := (exp_pos _).trans_le hp
    have hpf := (exp_pos _).trans_le (hpos (f n) (by omega))
    have hCG : exp (-4*sqrt (log n)) ≤ C*rothDensity n :=
      hp.trans (by nlinarith only [hC,hpn,mul_nonneg (sub_nonneg.mpr hC) hpn.le])
    have hlog := Real.log_le_log (exp_pos _) hCG
    rw [Real.log_exp] at hlog
    refine ⟨hn.1,hn.2,by dsimp [z]; linarith,?_⟩
    have hnext : C*rothDensity (f n) ≤ (C*rothDensity n)^2 := by
      calc C*rothDensity (f n) ≤ C*(C*(rothDensity n)^2) := mul_le_mul_of_nonneg_left hstep hC'.le
           _ = _ := by ring
    have hh := Real.log_le_log (mul_pos hC' hpf) hnext
    rw [Real.log_pow] at hh
    dsimp [z]
    norm_num at hh
    linarith
  · have hlim : Tendsto rothDensity atTop (𝓝 0) := by
      exact rothNumberNat_isLittleO_id.tendsto_div_nhds_zero
    have hlim' : Tendsto (fun n => C*rothDensity n) atTop (𝓝 0) := by
      simpa using hlim.const_mul C
    apply Filter.Eventually.frequently
    filter_upwards [hlim'.eventually_lt_const zero_lt_one,eventually_ge_atTop 1] with n hn hn1
    exact neg_pos.mpr (Real.log_neg (mul_pos hC' ((exp_pos _).trans_le (hpos n (by omega)))) hn)

#print axioms roth_density_fluctuates


def base (n : ℕ) := 2^(Nat.log (2^48) n)
theorem bracket {n : ℕ} (hn : 0<n) : (base n)^48 ≤ n ∧ n < 2^48*(base n)^48 := by
  have h : (base n)^48 = (2^48)^(Nat.log (2^48) n) := by unfold base; rw [←pow_mul,←pow_mul,Nat.mul_comm]
  rw [h]
  exact ⟨Nat.pow_log_le_self _ hn.ne', by
    simpa only [pow_succ',Nat.succ_eq_add_one] using Nat.lt_pow_succ_log_self (by decide : 1<2^48) n⟩

theorem base_lim : Tendsto base atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [eventually_ge_atTop ((2^48)^a)] with n hn
  have hp : 0<n := (Nat.pow_pos (by decide : 0<2^48)).trans_le hn
  have hl := (Nat.le_log_iff_pow_le (by decide : 1<2^48) hp.ne').mpr hn
  exact (Nat.lt_two_pow_self (n:=a)).le.trans (Nat.pow_le_pow_right (by decide) hl)

theorem power_fluct {C : ℝ} (hC : 1≤C) :
    ∃ᶠ a : ℕ in atTop, C*(rothDensity (a^48))^2 < rothDensity (a^168) := by
  by_contra hf
  have hf' : ∀ᶠ a : ℕ in atTop, rothDensity (a^168) ≤ C*(rothDensity (a^48))^2 := by
    simpa only [Filter.not_frequently,not_lt] using hf
  let f := fun n => (base n)^168
  have growth : ∀ᶠ n : ℕ in atTop, n≤ f n ∧ sqrt (log (f n)) ≤ (19/10:ℝ)*sqrt (log n) := by
    filter_upwards [eventually_ge_atTop 1,base_lim.eventually_ge_atTop 2] with n hn hb
    obtain ⟨hl,hu⟩ := bracket (show 0<n by omega)
    have htwo : 2^48 ≤ (base n)^120 := by
      calc (2:ℕ)^48 ≤ (base n)^48 := Nat.pow_le_pow_left hb _
           _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
    have hnf : n ≤ f n := hu.le.trans <| calc
      _ ≤ (base n)^120*(base n)^48 := Nat.mul_le_mul_right _ htwo
      _ = _ := by dsimp [f]; ring
    have hnat : (f n)^2 ≤ n^7 := calc
      _ = ((base n)^48)^7 := by dsimp [f]; ring
      _ ≤ _ := Nat.pow_le_pow_left hl _
    have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hfn : (0:ℝ)<f n := by exact_mod_cast (show 0<f n by omega)
    have hnlog : 0≤log (n:ℝ) := log_nonneg (by exact_mod_cast hn)
    have hflog : 0≤log (f n:ℝ) := log_nonneg (by exact_mod_cast (hn.trans hnf))
    have hc : (f n:ℝ)^2 ≤ (n:ℝ)^7 := by exact_mod_cast hnat
    have hlog := Real.log_le_log (pow_pos hfn 2) hc
    rw [Real.log_pow,Real.log_pow] at hlog
    norm_num at hlog
    refine ⟨hnf,?_⟩
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).mp
    rw [Real.sq_sqrt hflog,mul_pow,Real.sq_sqrt hnlog]
    linarith
  let B : ℝ := 2^48
  have hB : 1≤B := by norm_num [B]
  have hbig : 1 ≤ C*B^2 := by
    calc (1:ℝ) = 1*1 := by norm_num
         _ ≤ C*B^2 := mul_le_mul hC (one_le_pow₀ hB) zero_le_one (by linarith)
  apply roth_density_fluctuates f (k:=19/10) (by norm_num) (by norm_num) hbig growth
  filter_upwards [base_lim.eventually hf',eventually_ge_atTop 1] with n hs hn
  obtain ⟨hl,hu⟩ := bracket (show 0<n by omega)
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have ha : (0:ℝ)<(base n)^48 := by dsimp [base]; positivity
  have hr : (rothNumberNat ((base n)^48):ℝ) ≤ rothNumberNat n := by exact_mod_cast rothNumberNat.monotone hl
  have hscale : (n:ℝ) ≤ B*(base n:ℝ)^48 := by dsimp [B]; exact_mod_cast hu.le
  have hcomp : rothDensity ((base n)^48) ≤ B*rothDensity n := by
    dsimp [rothDensity]
    push_cast
    rw [←mul_div_assoc, div_le_div_iff₀ ha hn']
    calc _ ≤ (rothNumberNat n:ℝ)*n := mul_le_mul_of_nonneg_right hr hn'.le
         _ ≤ (rothNumberNat n:ℝ)*(B*(base n:ℝ)^48) := mul_le_mul_of_nonneg_left hscale (by positivity)
         _ = _ := by ring
  have hz : 0≤rothDensity ((base n)^48) := by unfold rothDensity; positivity
  have hpow := pow_le_pow_left₀ hz hcomp 2
  exact not_lt.mpr (hs.trans ((mul_le_mul_of_nonneg_left hpow (by linarith : 0≤C)).trans_eq (by ring)))
#print axioms power_fluct


-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R1.H1.R1.H2.R1
-- Credit: @futurum-dev
-- The helper lemma apFree_iff is copied from the merged reduction Erdos142.erdos_142.variants.lower.R3 (credit @mucoucah).

/-! Hall's marriage theorem. Join i to j when A i ∪ B j has no crossing progression. For a set I of left indices
with neighbourhood N, the hypothesis applied to I and the complement of N gives |I| + (q - |N|) <= q, which is
Hall's condition. An injection f with i joined to f i is a bijection of Fin q, and C i = A i ∪ B (f i) is free of
three-term progressions: a progression in it lies in A i, or in B (f i), or crosses D. -/

namespace OMA142Hall

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

end OMA142Hall

open Finset OMA142Hall in
theorem OMA142Hall.gluing : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.H1 := by
  classical
  intro q D A B hA hB hH0
  let crosses : ℕ → Finset ℕ → Prop := fun D S =>
    ∃ a d : ℕ, 0 < d ∧ a ≤ D ∧ D < a + 2 * d ∧ a ∈ S ∧ a + d ∈ S ∧ a + 2 * d ∈ S
  have hH : ∀ I J : Finset (Fin q), q < I.card + J.card →
      ∃ i ∈ I, ∃ j ∈ J, ¬ crosses D (A i ∪ B j) := hH0
  have hall : ∀ I : Finset (Fin q), I.card ≤
      (I.biUnion (fun i => univ.filter (fun j => ¬ crosses D (A i ∪ B j)))).card := by
    intro I
    by_contra hlt
    rw [not_le] at hlt
    have hc := Finset.card_compl (I.biUnion (fun i => univ.filter (fun j => ¬ crosses D (A i ∪ B j))))
    rw [Fintype.card_fin] at hc
    have hle := Finset.card_le_univ (I.biUnion (fun i => univ.filter (fun j => ¬ crosses D (A i ∪ B j))))
    rw [Fintype.card_fin] at hle
    obtain ⟨i, hi, j, hj, hij⟩ := hH I
      (I.biUnion (fun i => univ.filter (fun j => ¬ crosses D (A i ∪ B j))))ᶜ (by omega)
    exact (Finset.mem_compl.mp hj) (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩)
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).mp hall
  have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hf
  refine ⟨fun i => A i ∪ B (f i), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_left _ hxi⟩
    · obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp h
      obtain ⟨i, rfl⟩ := hsurj j
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_right _ hxj⟩
  · intro i
    have hcr : ¬ crosses D (A i ∪ B (f i)) := (Finset.mem_filter.mp (hft i)).2
    have hAi := (apFree_iff (by norm_num : 1 < 3)).mp (hA i).2
    have hBi := (apFree_iff (by norm_num : 1 < 3)).mp (hB (f i)).2
    refine (apFree_iff (by norm_num : 1 < 3)).mpr ?_
    rintro ⟨a, d, hd, h⟩
    have h0 : a ∈ A i ∪ B (f i) := by simpa using h 0 (by norm_num)
    have h1 : a + d ∈ A i ∪ B (f i) := by simpa using h 1 (by norm_num)
    have h2 : a + 2 * d ∈ A i ∪ B (f i) := by simpa using h 2 (by norm_num)
    have hAr : ∀ x ∈ A i, 1 ≤ x ∧ x ≤ D := fun x hx => Finset.mem_Icc.mp ((hA i).1 hx)
    have hBr : ∀ x ∈ B (f i), D + 1 ≤ x ∧ x ≤ 2 * D := fun x hx => Finset.mem_Icc.mp ((hB (f i)).1 hx)
    by_cases hlow : a + 2 * d ≤ D
    · refine hAi ⟨a, d, hd, fun k hk => ?_⟩
      have hk' := h k hk
      rw [Finset.mem_coe] at hk' ⊢
      rcases Finset.mem_union.mp hk' with hx | hx
      · exact hx
      · have := (hBr _ hx).1
        have : k * d ≤ 2 * d := Nat.mul_le_mul_right d (by omega)
        omega
    · by_cases hhigh : D < a
      · refine hBi ⟨a, d, hd, fun k hk => ?_⟩
        have hk' := h k hk
        rw [Finset.mem_coe] at hk' ⊢
        rcases Finset.mem_union.mp hk' with hx | hx
        · have := (hAr _ hx).2
          omega
        · exact hx
      · exact hcr ⟨a, d, hd, by omega, by omega, h0, h1, h2⟩

open Finset OMA142Hall
namespace FivePad
theorem roth_extremizer (n : ℕ) : ∃ B : Finset ℕ, B ⊆ Icc 1 n ∧
    B.card = rothNumberNat n ∧ (B : Set ℕ).IsAPOfLengthFree 3 := by
  obtain ⟨B,hB,hcard,hfree⟩ := addRothNumber_spec (Ico 1 (n+1))
  refine ⟨B,fun x hx => ?_,?_,(apFree_iff (by norm_num)).mpr ?_⟩
  · have := mem_Ico.mp (hB hx)
    exact mem_Icc.mpr ⟨this.1,by omega⟩
  · simpa [addRothNumber_Ico] using hcard
  · rintro ⟨a,d,hd,he⟩
    have h0 : a∈B := by simpa using he 0 (by decide)
    have h1 : a+d∈B := by simpa using he 1 (by decide)
    have h2 := he 2 (by decide)
    have h := hfree h0 h1 h2 (by omega)
    omega


end FivePad

namespace HallObstruction
open Finset Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R2 (card_le_maxCard)
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1 (H2 first_scale_bound)
def Paint (q : ℕ) (A : Finset ℕ) := ∃ C : Fin q → Finset ℕ, A ⊆ univ.biUnion C ∧
  ∀ i, ((C i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3

theorem roth_chunk {L n : ℕ} (hL : 0<L) (hLn : L≤n) :
    L*rothNumberNat n ≤ 2*n*rothNumberNat L := by
  have hm (j : ℕ) : rothNumberNat (j*L) ≤ j*rothNumberNat L := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul,Nat.succ_mul]
      exact (rothNumberNat_add_le _ _).trans (Nat.add_le_add_right ih _)
  let j := n/L+1
  have hj1 : n ≤ j*L := by
    have := Nat.mod_lt n hL
    have := Nat.mod_add_div n L
    dsimp [j]; rw [Nat.add_mul,Nat.mul_comm (n/L) L]; omega
  have hj2 : j*L ≤ 2*n := by
    have := Nat.div_mul_le_self n L
    dsimp [j]; rw [Nat.add_mul]; omega
  calc _ ≤ L*(j*rothNumberNat L) := Nat.mul_le_mul_left _ ((rothNumberNat.monotone hj1).trans (hm j))
       _ = (j*L)*rothNumberNat L := by ring
       _ ≤ _ := Nat.mul_le_mul_right _ hj2

theorem roth_le_four (L : ℕ) : rothNumberNat L ≤ r 4 (4*L) := by
  obtain ⟨B,hB,hcard,h3⟩ := FivePad.roth_extremizer L
  rw [←hcard]
  apply card_le_maxCard (hB.trans (Icc_subset_Icc_right (by omega)))
  apply (OMA142Hall.apFree_iff (k:=4) (by decide)).mpr
  rintro ⟨a,d,hd,hp⟩
  exact (OMA142Hall.apFree_iff (k:=3) (by decide)).mp h3 ⟨a,d,hd,fun i hi => hp i (hi.trans (by decide : (3:ℕ)<4))⟩

theorem forced (hs : H2) : ∃ C : ℕ, ∀ n q (A : Finset ℕ), 0<q → A ⊆ Icc 1 n →
    (A : Set ℕ).IsAPOfLengthFree 4 → ¬ Paint q A → q^2*rothNumberNat n ≤ 2*C*n := by
  classical
  obtain ⟨C,hC⟩ := first_scale_bound OMA142Hall.gluing hs
  refine ⟨C,?_⟩
  intro n q A hq hA h4 hbad
  let B := fun L => ∃ X : Finset ℕ, X⊆Icc 1 L ∧ (X:Set ℕ).IsAPOfLengthFree 4 ∧ ¬ Paint q X
  have hb : ∃ L, B L := ⟨n,A,hA,h4,hbad⟩
  let L := Nat.find hb
  have hLn : L ≤ n := Nat.find_min' hb ⟨A,hA,h4,hbad⟩
  obtain ⟨X,hX,hX4,hXbad⟩ := Nat.find_spec hb
  have hL0 : 0<L := by
    by_contra! hz
    have hze : L=0 := by omega
    exact hXbad ⟨fun _ => ∅,by intro y hy; have h := mem_Icc.mp (hX hy); change 1≤y ∧ y≤L at h; omega,
      by intro i; apply (OMA142Hall.apFree_iff (by decide)).mpr; rintro ⟨a,d,hd,ht⟩; simpa using ht 0 (by decide)⟩
  have cost := hC q L X hq hX hX4 hXbad (by
    intro d hd Y hY hY4
    by_contra hn
    exact Nat.find_min hb hd ⟨Y,hY,hY4,hn⟩)
  have hr : q^2*rothNumberNat L ≤ C*L := (Nat.mul_le_mul_left _ (roth_le_four L)).trans cost
  apply Nat.le_of_mul_le_mul_left (c:=L) _ hL0
  calc L*(q^2*rothNumberNat n) = q^2*(L*rothNumberNat n) := by ring
       _ ≤ q^2*(2*n*rothNumberNat L) := Nat.mul_le_mul_left _ (roth_chunk hL0 hLn)
       _ = (2*n)*(q^2*rothNumberNat L) := by ring
       _ ≤ 2*n*(C*L) := Nat.mul_le_mul_left _ hr
       _ = _ := by ring
#print axioms forced
end HallObstruction


namespace HallObstruction
open Finset Filter Real SparseCore
theorem no_paint {a : ℕ} (ha : 0<a) {A : Finset ℕ} (hsize : a^111<A.card)
    (thin : ∀ Y ⊆ A, (Y : Set ℕ).IsAPOfLengthFree 3 → Y.card < 4000*a^63*rothNumberNat (a^48))
    (q : ℕ) (hq : q*(8000*rothNumberNat (a^48)) ≤ a^48) : ¬ Paint q A := by
  classical
  rintro ⟨C,hC,hfree⟩
  let F := fun i => A ∩ C i
  have hcov : A ⊆ univ.biUnion F := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (hC hx)
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_inter.mpr ⟨hx,hi⟩⟩
  have hf : ∀ i, ((F i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
    intro i T hT
    exact hfree i T (fun y hy => (mem_inter.mp (hT hy)).2)
  have hcards : A.card ≤ q*(4000*a^63*rothNumberNat (a^48)) := calc
    _ ≤ (univ.biUnion F).card := card_le_card hcov
    _ ≤ ∑ i, (F i).card := card_biUnion_le
    _ ≤ ∑ _i : Fin q, 4000*a^63*rothNumberNat (a^48) := sum_le_sum fun i _ =>
      (thin _ inter_subset_left (hf i)).le
    _ = _ := by simp
  have hs : q*(4000*rothNumberNat (a^48)) ≤ a^48 :=
    (Nat.mul_le_mul_left q (Nat.mul_le_mul_right _ (by decide : 4000≤8000))).trans hq
  have he := Nat.mul_le_mul_left (a^63) hs
  rw [show a^63*(q*(4000*rothNumberNat (a^48)))=q*(4000*a^63*rothNumberNat (a^48)) by ring,
    show a^63*a^48=a^111 by ring] at he
  omega

theorem refuted : ¬ OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro h
  obtain ⟨C,hupper⟩ := forced h
  let B : ℝ := (2*(C:ℝ)+1)*16000^2
  have hB : 1≤B := by dsimp [B]; nlinarith only [show (0:ℝ)≤C by positivity]
  apply power_fluct hB
  have ht : Tendsto (fun a : ℕ => a^48) atTop atTop := tendsto_pow_atTop (by decide)
  have hl : Tendsto rothDensity atTop (nhds 0) := rothNumberNat_isLittleO_id.tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop 4000,roth_window,ht.eventually
    (hl.eventually_lt_const (by norm_num : (0:ℝ)<1/16000))] with a ha hu hd
  let M := a^48
  let n := a^168
  let r := rothNumberNat M
  let q := M/(8000*r)
  have ha0 : 0<a := by omega
  have hn0 : 0<n := by dsimp [n]; positivity
  have hm0 : 0<M := by dsimp [M]; positivity
  have hr0 : 0<r := (Nat.pow_pos ha0).trans_le hu.1
  have hm' : (0:ℝ)<M := by exact_mod_cast hm0
  have hn' : (0:ℝ)<n := by exact_mod_cast hn0
  have hd' : 16000*r ≤ M := by
    change (r:ℝ)/M < 1/16000 at hd
    have hh := (div_lt_iff₀ hm').mp hd
    exact_mod_cast (show 16000*(r:ℝ) ≤ M by linarith)
  have hqr : q*(8000*r) ≤ M := Nat.div_mul_le_self _ _
  have hb0 : 0<8000*r := by positivity
  have hq : 1≤q := by
    apply (Nat.le_div_iff_mul_le hb0).mpr
    omega
  have hM : M ≤ 16000*r*q := by
    have e := Nat.mod_add_div M (8000*r)
    have hz := Nat.mod_lt M hb0
    have hj : 8000*r ≤ (8000*r)*q := by simpa using Nat.mul_le_mul_left (8000*r) hq
    change M ≤ 16000*r*q
    rw [show 16000*r*q = 2*((8000*r)*q) by ring]
    change M%(8000*r)+(8000*r)*q=M at e
    omega
  obtain ⟨A,hA,hAs,hAf,hthin⟩ := from_parameters ha hu.1 hu.2
  have hbad := no_paint ha0 hAs hthin q hqr
  have cost := hupper n q A hq hA hAf hbad
  have hlow : (1:ℝ) ≤ 16000*rothDensity M*q := by
    change 1 ≤ 16000*((r:ℝ)/M)*q
    have hh : (M:ℝ) ≤ 16000*(r:ℝ)*q := by exact_mod_cast hM
    rw [show 16000*((r:ℝ)/M)*q = (16000*r*q)/M by ring]
    exact (le_div_iff₀ hm').mpr (by simpa using hh)
  have hupper' : (q:ℝ)^2*rothDensity n ≤ 2*C := by
    unfold rothDensity
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hn').mpr
    exact_mod_cast cost
  have hrn : 0≤rothDensity n := by unfold rothDensity; positivity
  have hlast : rothDensity n ≤ B*(rothDensity M)^2 := calc
    _ = 1^2*rothDensity n := by ring
    _ ≤ (16000*rothDensity M*q)^2*rothDensity n :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one hlow 2) hrn
    _ = (16000*rothDensity M)^2*((q:ℝ)^2*rothDensity n) := by ring
    _ ≤ (16000*rothDensity M)^2*(2*C) := mul_le_mul_of_nonneg_left hupper' (sq_nonneg _)
    _ ≤ _ := by dsimp [B]; nlinarith only [sq_nonneg (rothDensity M)]
  exact not_lt.mpr hlast
#print axioms refuted
end HallObstruction

