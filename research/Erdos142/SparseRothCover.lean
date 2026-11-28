import GreedyRoth
import FormalConjecturesForMathlib.Combinatorics.AP.Basic

namespace GreedyRoth
open Finset

/-- Below the next triangular number, peeling off greedy classes gives a partition
with at most `k` colors. Empty color classes are allowed. -/
theorem partition_of_lt (k : ℕ) (S : Finset ℕ) (h : S.card < (k+2).choose 2) :
    ∃ B : Fin k → Finset ℕ, (∀ i, B i ⊆ S ∧ ThreeAPFree (B i : Set ℕ)) ∧
      (∀ x ∈ S, ∃ i, x ∈ B i) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) := by
  classical
  induction k generalizing S with
  | zero =>
    change S.card < 1 at h
    have hS : S = ∅ := card_eq_zero.mp (by omega)
    exact ⟨Fin.elim0, (fun i => i.elim0), by simp [hS], (fun i => i.elim0)⟩
  | succ k ih =>
    obtain ⟨A, hA, hfree, hsize⟩ := triangular S
    have hrem : (S \ A).card < (k+2).choose 2 := by
      rw [card_sdiff_of_subset hA]
      have hstep : (k+1+2).choose 2 = (k+2) + (k+2).choose 2 :=
        (Nat.choose_succ_succ (k+2) 1).trans (by rw [Nat.choose_one_right])
      have hpos : 0 < (k+2).choose 2 := Nat.choose_pos (by omega)
      by_cases hbig : k+2 ≤ A.card
      · omega
      · have hsmall := Nat.choose_le_choose 2 (show A.card+1 ≤ k+2 by omega)
        by_cases hempty : A.card = 0
        · rw [hempty] at hsize
          change S.card ≤ 0 at hsize
          omega
        · omega
    obtain ⟨C, hC, hcover, hdisj⟩ := ih _ hrem
    have hsep (i : Fin k) : Disjoint A (C i) := Finset.disjoint_left.mpr fun _ hx hy =>
      (mem_sdiff.mp ((hC i).1 hy)).2 hx
    refine ⟨Fin.cons A C, ?_, ?_, ?_⟩
    · refine Fin.cases ⟨hA, hfree⟩ (fun i => ?_)
      exact ⟨(hC i).1.trans sdiff_subset, (hC i).2⟩
    · intro x hx
      by_cases ha : x ∈ A
      · exact ⟨0, ha⟩
      · obtain ⟨i, hi⟩ := hcover x (mem_sdiff.mpr ⟨hx, ha⟩)
        exact ⟨i.succ, hi⟩
    · intro i j
      refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
      · simp
      · exact fun _ => hsep b
      · exact fun _ => (hsep a).symm
      · exact fun hne => hdisj a b (fun e => hne (congrArg Fin.succ e))

/-- There is a disjoint coloring with q(q+1)/2 at most the cardinality of S. -/
theorem partition_cost (S : Finset ℕ) :
    ∃ (q : ℕ) (B : Fin q → Finset ℕ), q * (q+1) ≤ 2*S.card ∧
      (∀ i, B i ⊆ S ∧ ThreeAPFree (B i : Set ℕ)) ∧
      (∀ x ∈ S, ∃ i, x ∈ B i) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) := by
  classical
  have hex : ∃ k : ℕ, S.card < (k+2).choose 2 := by
    refine ⟨S.card, ?_⟩
    rw [Nat.choose_succ_succ (S.card+1) 1, Nat.choose_one_right]
    omega
  let q := Nat.find hex
  obtain ⟨B, hB⟩ := partition_of_lt q S (Nat.find_spec hex)
  refine ⟨q, B, ?_, hB⟩
  cases he : q with
  | zero => simp
  | succ k =>
    have hprev := Nat.find_min hex (show k < Nat.find hex by change k < q; omega)
    change ¬ S.card < (k+2).choose 2 at hprev
    have heq := Nat.add_one_mul_choose_eq (k+1) 1
    rw [Nat.choose_one_right] at heq
    nlinarith

private theorem free_in_project {B : Set ℕ} (hf : ThreeAPFree B) : B.IsAPOfLengthFree 3 := by
  rintro T hT ⟨a, d, hcard, hterms⟩
  have term (i : ℕ) (hi : (i : ℕ∞) < 3) : a + i • d ∈ B :=
    hT (hterms ▸ ⟨i, hi, rfl⟩)
  have ha := term 0 (by decide)
  have hb := term 1 (by decide)
  have hc := term 2 (by decide)
  simp only [zero_smul, add_zero, one_smul, two_smul] at ha hb hc
  have hab := hf ha hb hc (by omega)
  have hd : d = 0 := by omega
  subst d
  have hsingle : T = {a} := by
    rw [hterms]
    ext x
    simp only [smul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, _, rfl⟩
      rfl
    · rintro rfl
      exact ⟨0, by decide, rfl⟩
  rw [hsingle] at hcard
  simp at hcard

/-- The sparse-cover hypothesis of PR 37005 with cost 2N, for arbitrary S in [1,N]. -/
theorem sparse_cover (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 N) (hs : S.card ^ 2 ≤ N) :
    ∃ (q : ℕ) (B : Fin q → Finset ℕ), S ⊆ univ.biUnion B ∧
      (∀ i, B i ⊆ Icc 1 N ∧ (B i : Set ℕ).IsAPOfLengthFree 3) ∧
      (q : ℝ)^2 * S.card ≤ 2*N := by
  obtain ⟨q, B, hcost, hB, hc, _⟩ := partition_cost S
  refine ⟨q, B, ?_, fun i => ⟨(hB i).1.trans hS, free_in_project (hB i).2⟩, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := hc x hx
    exact mem_biUnion.mpr ⟨i, mem_univ _, hi⟩
  · have hq : q^2 ≤ 2*S.card := by nlinarith
    have h := Nat.mul_le_mul_right S.card hq
    exact_mod_cast (show q^2 * S.card ≤ 2*N by nlinarith)

end GreedyRoth

#print axioms GreedyRoth.partition_cost
#print axioms GreedyRoth.sparse_cover
