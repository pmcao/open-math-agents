import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1
import Mathlib

/-! A finite alternative for the density comparison, using binary digits to separate
three-term progressions according to the valuation of their common difference. -/

namespace DyadicPacking
open Finset Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R2 (card_le_maxCard)
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1 (free_of_noAP)

def palette (V : Finset ℕ) (x : ℕ) := V.filter fun j => (x / 2^j) % 2 = 1

/-- The lowest nonzero bit of d flips on adding d, independently of the starting point. -/
theorem colors_differ {V : Finset ℕ} {x d : ℕ} (hd : 0 < d) (hv : padicValNat 2 d ∈ V) :
    palette V x ≠ palette V (x+d) := by
  let j := padicValNat 2 d
  let m := d.divMaxPow 2
  have decomp : 2^j * m = d := Nat.pow_padicValNat_mul_divMaxPow 2 d
  have odd : ¬2 ∣ m := Nat.not_dvd_divMaxPow (by decide : 1 < 2) hd.ne'
  have quotient : (x+d)/2^j = x/2^j + m := by
    rw [← decomp, Nat.add_mul_div_left _ _ (by positivity)]
  intro same
  have mem : j ∈ palette V x ↔ j ∈ palette V (x+d) := by rw [same]
  simp only [palette, mem_filter, show j ∈ V from hv, true_and, quotient] at mem
  omega

/-- If all triple steps lie on the selected valuation levels, at most 2^|V|
three-free color classes cover S. -/
theorem covered_bound {N : ℕ} {S V : Finset ℕ} (hS : S ⊆ Icc 1 N)
    (covered : ∀ a d : ℕ, 0 < d → a ∈ S → a+d ∈ S → a+2*d ∈ S → padicValNat 2 d ∈ V) :
    S.card ≤ 2^V.card * r 3 N := by
  let cell (p : Finset ℕ) := S.filter fun x => palette V x = p
  have cover : S ⊆ V.powerset.biUnion cell := by
    intro x hx
    exact mem_biUnion.mpr ⟨palette V x, mem_powerset.mpr (filter_subset ..),mem_filter.mpr ⟨hx,rfl⟩⟩
  have size (p : Finset ℕ) : (cell p).card ≤ r 3 N := by
    apply card_le_maxCard ((filter_subset ..).trans hS)
    apply free_of_noAP (by decide : 1 < 3)
    rintro ⟨a,d,hd,terms⟩
    have ha : a ∈ cell p := by simpa [cell] using terms 0 (by decide)
    have hb : a+d ∈ cell p := by simpa [cell] using terms 1 (by decide)
    have hc := terms 2 (by decide)
    have v := covered a d hd (mem_filter.mp ha).1 (mem_filter.mp hb).1 (mem_filter.mp hc).1
    exact colors_differ hd v ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  simpa only [card_powerset] using (card_le_card cover).trans
    (card_biUnion_le_card_mul _ _ _ (fun p _ => size p))

def vertices (p : ℕ × ℕ) : Finset ℕ := {p.1,p.1+p.2,p.1+2*p.2}

/-- For any forbidden collection of scales V there is a packing of off-scale
progressions covering all but at most 2^|V| r3(N) points, in the cardinality bound below. -/
theorem off_scale_packing {N : ℕ} (S V : Finset ℕ) (hS : S ⊆ Icc 1 N) :
    ∃ P : Finset (ℕ × ℕ), (∀ p ∈ P, 0 < p.2 ∧ vertices p ⊆ S ∧ padicValNat 2 p.2 ∉ V) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (vertices p) (vertices q)) ∧
      S.card ≤ 3*P.card + 2^V.card * r 3 N := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hall : ∀ a d : ℕ, 0 < d → a ∈ S → a+d ∈ S → a+2*d ∈ S → padicValNat 2 d ∈ V
    · exact ⟨∅, by simp, by simp, by simpa using covered_bound hS hall⟩
    push Not at hall
    obtain ⟨a,d,hd,ha,hb,hc,hv⟩ := hall
    let p := (a,d)
    have sub : vertices p ⊆ S := insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
    have hproper : S \ vertices p ⊂ S := by
      apply (ssubset_iff_of_subset sdiff_subset).mpr
      exact ⟨a,ha,fun h => (mem_sdiff.mp h).2 (mem_insert_self ..)⟩
    obtain ⟨P,ok,disj,count⟩ := ih _ hproper (sdiff_subset.trans hS)
    have sep {q} (hq : q ∈ P) : Disjoint (vertices p) (vertices q) := by
      apply disjoint_left.mpr
      intro x hp hx
      exact (mem_sdiff.mp ((ok q hq).2.1 hx)).2 hp
    have np : p ∉ P := by
      intro hp
      exact not_disjoint_iff.mpr ⟨a,mem_insert_self ..,mem_insert_self ..⟩ (sep hp)
    refine ⟨insert p P, ?_, ?_, ?_⟩
    · intro q hq
      obtain rfl | hq := mem_insert.mp hq
      · exact ⟨hd,sub,hv⟩
      · exact ⟨(ok _ hq).1,(ok _ hq).2.1.trans sdiff_subset,(ok _ hq).2.2⟩
    · intro u hu w hw ne
      rcases mem_insert.mp hu with rfl | hu <;> rcases mem_insert.mp hw with rfl | hw
      · exact (ne rfl).elim
      · exact sep hw
      · exact (sep hu).symm
      · exact disj _ hu _ hw ne
    · have card := card_sdiff_add_card_eq_card sub
      have hp : (vertices p).card = 3 := by
        change (insert a (insert (a+d) {a+2*d}) : Finset ℕ).card = 3
        rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega),
          card_insert_of_notMem (by simp only [mem_singleton]; omega), card_singleton]
      rw [card_insert_of_notMem np]
      omega

/-- A batch of t disjoint triples sharing the same binary valuation. -/
def Batch (S : Finset ℕ) (v t : ℕ) (Q : Finset (ℕ × ℕ)) : Prop :=
  Q.card = t ∧
    (∀ p ∈ Q, 0 < p.2 ∧ vertices p ⊆ S ∧ padicValNat 2 p.2 = v) ∧
    ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → Disjoint (vertices p) (vertices q)

theorem fresh_batch {N t : ℕ} (S V : Finset ℕ) (ht : 0 < t) (hS : S ⊆ Icc 1 N)
    (large : 2^V.card * r 3 N + 3*((Nat.log 2 N+1)*(t-1)) < S.card) :
    ∃ v ∉ V, ∃ Q, Batch S v t Q := by
  obtain ⟨P,ok,disj,count⟩ := off_scale_packing S V hS
  let val (p : ℕ × ℕ) := padicValNat 2 p.2
  have scale (p : ℕ × ℕ) (hp : p ∈ P) : val p ∈ range (Nat.log 2 N+1) := by
    have last : p.1+2*p.2 ∈ vertices p := by simp [vertices]
    have top := (mem_Icc.mp (hS ((ok p hp).2.1 last))).2
    have powle : 2^val p ≤ p.2 := Nat.le_of_dvd (ok p hp).1 pow_padicValNat_dvd
    have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) (powle.trans (show p.2 ≤ N by omega))
    exact mem_range.mpr (by omega)
  obtain ⟨v,_,hv⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to scale
    (n := t-1) (by rw [card_range]; omega)
  obtain ⟨Q,hQ,hsize⟩ := exists_subset_card_eq (show t ≤ (P.filter (fun p => val p = v)).card by omega)
  have someQ : Q.Nonempty := card_pos.mp (hsize ▸ ht)
  obtain ⟨p,hp⟩ := someQ
  have hpP := mem_filter.mp (hQ hp)
  have fresh := (ok p hpP.1).2.2
  change val p ∉ V at fresh
  rw [hpP.2] at fresh
  refine ⟨v,fresh,Q,hsize,?_,?_⟩
  · intro p hp
    obtain ⟨hpP,e⟩ := mem_filter.mp (hQ hp)
    exact ⟨(ok p hpP).1,(ok p hpP).2.1,e⟩
  · exact fun p hp q hq ne => disj p (mem_filter.mp (hQ hp)).1 q (mem_filter.mp (hQ hq)).1 ne

private theorem batch_bounds {S : Finset ℕ} {v t : ℕ} {Q : Finset (ℕ × ℕ)} (h : Batch S v t Q) :
    Q.biUnion vertices ⊆ S ∧ (Q.biUnion vertices).card ≤ 3*t := by
  refine ⟨?_,?_⟩
  · intro x hx
    obtain ⟨p,hp,hx⟩ := mem_biUnion.mp hx
    exact (h.2.1 _ hp).2.1 hx
  · rw [← h.1,Nat.mul_comm]
    apply card_biUnion_le_card_mul
    intro p _
    exact (card_insert_le ..).trans (by have := card_insert_le (p.1+p.2) ({p.1+2*p.2} : Finset ℕ); simp at this; omega)

/-- Large S contains k distinct valuation levels, each with t vertex-disjoint
triples. The batches themselves are vertex-disjoint and avoid all levels in V. -/
theorem disjoint_batches {N t : ℕ} (k : ℕ) (S V : Finset ℕ) (ht : 0 < t) (hS : S ⊆ Icc 1 N)
    (large : 2^(V.card+k) * r 3 N + 3*((Nat.log 2 N+1)*(t-1)) + 3*k*t < S.card) :
    ∃ (v : Fin k → ℕ) (Q : Fin k → Finset (ℕ × ℕ)), Function.Injective v ∧
      (∀ i, v i ∉ V ∧ Batch S (v i) t (Q i)) ∧
      (∀ i j, i ≠ j → Disjoint ((Q i).biUnion vertices) ((Q j).biUnion vertices)) := by
  classical
  induction k generalizing S V with
  | zero => exact ⟨Fin.elim0, Fin.elim0, (fun i => i.elim0), (fun i => i.elim0), (fun i => i.elim0)⟩
  | succ k ih =>
    have hpow : 2^V.card * r 3 N ≤ 2^(V.card+(k+1)) * r 3 N :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    obtain ⟨j,hj,P,hP⟩ := fresh_batch S V ht hS (by omega)
    let B := P.biUnion vertices
    have hB := batch_bounds hP
    have rest := card_sdiff_add_card_eq_card hB.1
    have smaller : 2^((insert j V).card+k) * r 3 N + 3*((Nat.log 2 N+1)*(t-1)) + 3*k*t <
        (S \ B).card := by
      rw [card_insert_of_notMem hj, show V.card+1+k = V.card+(k+1) by omega]
      change (S \ B).card+B.card=S.card at rest
      have weight : B.card ≤ 3*t := hB.2
      have step : 3*(k+1)*t = 3*k*t + 3*t := by ring
      omega
    obtain ⟨v,Q,hi,each,sep⟩ := ih (S \ B) (insert j V) (sdiff_subset.trans hS) smaller
    have apart (i : Fin k) : Disjoint B ((Q i).biUnion vertices) := by
      apply disjoint_left.mpr
      intro x hx hy
      exact (mem_sdiff.mp ((batch_bounds (each i).2).1 hy)).2 hx
    refine ⟨Fin.cons j v,Fin.cons P Q,?_,?_,?_⟩
    · intro a b
      refine Fin.cases ?_ (fun u => ?_) a <;> refine Fin.cases ?_ (fun w => ?_) b
      · exact fun _ => rfl
      · intro eq
        exact ((each w).1 (mem_insert.mpr (Or.inl eq.symm))).elim
      · intro eq
        exact ((each u).1 (mem_insert.mpr (Or.inl eq))).elim
      · exact fun eq => congrArg Fin.succ (hi eq)
    · refine Fin.cases ⟨hj,hP⟩ (fun i => ?_)
      obtain ⟨fresh,hbatch⟩ := each i
      refine ⟨fun h => fresh (mem_insert_of_mem h), hbatch.1, ?_, hbatch.2.2⟩
      intro p hp
      obtain ⟨hd,hs,he⟩ := hbatch.2.1 p hp
      exact ⟨hd,hs.trans sdiff_subset,he⟩
    · intro a b
      refine Fin.cases ?_ (fun u => ?_) a <;> refine Fin.cases ?_ (fun w => ?_) b
      · simp
      · exact fun _ => apart w
      · exact fun _ => (apart u).symm
      · exact fun ne => sep u w (fun e => ne (congrArg Fin.succ e))

/-- Any finite violation of the cubed density comparison with constant 16
has large disjoint batches at k distinct scales for every k with 4^k |S| ≤ N.
At each level the batch size is floor(|S|/(12*(floor(log₂ N)+1))). -/
theorem batches_of_density_violation {N k : ℕ} (S : Finset ℕ) (hS : S ⊆ Icc 1 N)
    (bad : 16*N*(r 3 N)^2 < S.card^3)
    (levels : 4^k*S.card ≤ N) (enough : 12*(Nat.log 2 N+1) ≤ S.card) :
    let t := S.card / (12*(Nat.log 2 N+1))
    ∃ (v : Fin k → ℕ) (Q : Fin k → Finset (ℕ × ℕ)), Function.Injective v ∧
      (∀ i, Batch S (v i) t (Q i)) ∧
      (∀ i j, i ≠ j → Disjoint ((Q i).biUnion vertices) ((Q j).biUnion vertices)) := by
  let L := Nat.log 2 N+1
  let t := S.card/(12*L)
  have hL : 0 < L := Nat.succ_pos _
  have ht : 0 < t := Nat.div_pos enough (by positivity)
  have hn : 0 < S.card := lt_of_lt_of_le (by positivity) enough
  have powerId : (2^k : ℕ)^2 = 4^k := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
  have bound : (4*2^k*r 3 N)^2 * S.card < S.card^2 * S.card := by
    calc
      _ = (16*(r 3 N)^2)*(4^k*S.card) := by rw [← powerId]; ring
      _ ≤ (16*(r 3 N)^2)*N := Nat.mul_le_mul_left _ levels
      _ < _ := by nlinarith only [bad]
  have small : 4*(2^k*r 3 N) < S.card := by
    have square := Nat.lt_of_mul_lt_mul_right bound
    by_contra! ge
    have rev := Nat.pow_le_pow_left ge 2
    nlinarith only [square,rev]
  have leN : 2^k ≤ N := calc
    _ ≤ 4^k := Nat.pow_le_pow_left (by decide : 2 ≤ 4) k
    _ ≤ 4^k*S.card := Nat.le_mul_of_pos_right _ hn
    _ ≤ N := levels
  have hk : k ≤ L := (Nat.le_log_of_pow_le (by decide : 1 < 2) leN).trans (Nat.le_succ _)
  have capacity := Nat.div_mul_le_self S.card (12*L)
  change t*(12*L) ≤ S.card at capacity
  have a := Nat.mul_le_mul_left L (Nat.sub_le t 1)
  have b := Nat.mul_le_mul_right t hk
  have charge : 2^k*r 3 N + 3*(L*(t-1)) + 3*k*t < S.card := by
    nlinarith only [small,capacity,a,b]
  obtain ⟨v,Q,inj,hQ,sep⟩ := disjoint_batches k S ∅ ht hS (by simpa only [card_empty,zero_add] using charge)
  exact ⟨v,Q,inj,fun i => (hQ i).2,sep⟩

end DyadicPacking

#print axioms DyadicPacking.covered_bound
#print axioms DyadicPacking.off_scale_packing
#print axioms DyadicPacking.disjoint_batches
#print axioms DyadicPacking.batches_of_density_violation
