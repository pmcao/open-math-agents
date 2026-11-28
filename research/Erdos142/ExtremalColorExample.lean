import ColoredSupersaturation

/-! A four-free extremizer in [1,19] forces a monochromatic arithmetic
progression under every two-coloring. -/
namespace ExtremalColorExample
open Finset Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R2 (no_positive_step card_le_maxCard)
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1 (free_of_noAP)
open ColoredSupersaturation

def exampleSet : Finset ℕ := {1,2,3,5,6,8,9,10,15,17,18,19}

/-- Branch on a member of the first uncovered edge until the deletion budget runs out. -/
def canHit : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | 0, _::_ => false
  | k+1, e::es => e.any fun x => canHit k (es.filter fun f => !(f.contains x))

private theorem hitting_sound {D : Finset ℕ} {E : List (List ℕ)} {k : ℕ}
    (size : D.card ≤ k) (hits : ∀ e ∈ E, ∃ x ∈ D, x ∈ e) : canHit k E = true := by
  induction k generalizing D E with
  | zero =>
    cases E with
    | nil => rfl
    | cons e es =>
      obtain ⟨x,hx,_⟩ := hits e (by simp)
      have := card_pos.mpr ⟨x,hx⟩
      omega
  | succ k ih =>
    cases E with
    | nil => rfl
    | cons e es =>
      obtain ⟨x,hx,hxe⟩ := hits e (by simp)
      apply List.any_eq_true.mpr
      refine ⟨x,hxe,ih (D := D.erase x) (by rw [card_erase_of_mem hx]; omega) ?_⟩
      intro f hf
      obtain ⟨hmem,ex⟩ := List.mem_filter.mp hf
      obtain ⟨y,hy,hyf⟩ := hits f (by simp [hmem])
      have nx : x ∉ f := by simpa using ex
      exact ⟨y,mem_erase.mpr ⟨fun eq => nx (eq ▸ hyf),hy⟩,hyf⟩

def progressions : List (List ℕ) :=
  (List.range 19).flatMap fun a =>
    (((List.range 6).map (·+1)).filter fun d => a+1+3*d ≤ 19).map
      fun d => [a+1,a+1+d,a+1+2*d,a+1+3*d]

set_option maxRecDepth 8192 in
private theorem no_budget : canHit 6 progressions = false := by decide

theorem upper {S : Finset ℕ} (sub : S ⊆ Icc 1 19) (free : (S : Set ℕ).IsAPOfLengthFree 4) :
    S.card ≤ 12 := by
  by_contra! big
  let D := Icc 1 19 \ S
  have size : D.card ≤ 6 := by rw [Finset.card_sdiff_of_subset sub]; simp; omega
  have hits (e) (he : e ∈ progressions) : ∃ x ∈ D, x ∈ e := by
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp he
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
    obtain ⟨hd,top⟩ := List.mem_filter.mp hd
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hd
    simp only [decide_eq_true_eq] at top
    by_contra! missing
    apply no_positive_step (by decide : 1 < 4) free
    refine ⟨a+1,v+1,by omega,?_⟩
    intro i hi
    have mem : a+1+i*(v+1) ∈ [a+1,a+1+(v+1),a+1+2*(v+1),a+1+3*(v+1)] := by
      interval_cases i <;> simp
    have bound : a+1+i*(v+1) ∈ Icc 1 19 := by apply mem_Icc.mpr; interval_cases i <;> constructor <;> omega
    by_contra hn
    exact missing _ (mem_sdiff.mpr ⟨bound,hn⟩) mem
  have bad := hitting_sound size hits
  rw [no_budget] at bad
  contradiction

theorem four_free : (exampleSet : Set ℕ).IsAPOfLengthFree 4 := by
  apply free_of_noAP (by decide : 1<4)
  rintro ⟨a,d,hd,h⟩
  have ha : a ∈ exampleSet := by simpa using h 0 (by decide)
  have hend := h 3 (by decide)
  have top := (mem_Icc.mp ((by decide : exampleSet ⊆ Icc 1 19) hend)).2
  have no : ∀ a ∈ exampleSet, ∀ d ∈ Icc 1 19,
      ¬(a+d ∈ exampleSet ∧ a+2*d ∈ exampleSet ∧ a+3*d ∈ exampleSet) := by decide
  exact no a ha d (mem_Icc.mpr ⟨hd,by omega⟩) ⟨by simpa using h 1 (by decide),h 2 (by decide),hend⟩

theorem extremal : r 4 19 = exampleSet.card ∧ exampleSet.card = 12 := by
  have size : exampleSet.card = 12 := by decide
  refine ⟨le_antisymm ?_ (card_le_maxCard (by decide : exampleSet ⊆ Icc 1 19) four_free),size⟩
  apply csSup_le'
  rintro _ ⟨S,hS,hf,rfl⟩
  rw [size]
  exact upper hS hf

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem boolean_certificate (b1 b2 b3 b5 b6 b8 b9 b10 b15 b17 b18 b19 : Bool) :
    (b1 = b2 ∧ b1 = b3) ∨
    (b1 = b3 ∧ b1 = b5) ∨
    (b1 = b5 ∧ b1 = b9) ∨
    (b1 = b8 ∧ b1 = b15) ∨
    (b1 = b9 ∧ b1 = b17) ∨
    (b1 = b10 ∧ b1 = b19) ∨
    (b2 = b5 ∧ b2 = b8) ∨
    (b2 = b6 ∧ b2 = b10) ∨
    (b2 = b10 ∧ b2 = b18) ∨
    (b3 = b6 ∧ b3 = b9) ∨
    (b3 = b9 ∧ b3 = b15) ∨
    (b3 = b10 ∧ b3 = b17) ∨
    (b5 = b10 ∧ b5 = b15) ∨
    (b6 = b8 ∧ b6 = b10) ∨
    (b8 = b9 ∧ b8 = b10) ∨
    (b15 = b17 ∧ b15 = b19) ∨
    (b17 = b18 ∧ b17 = b19) := by
  all_goals cases b10 <;> try simp
  all_goals cases b1 <;> try simp
  all_goals cases b3 <;> try simp
  all_goals cases b9 <;> try simp
  all_goals cases b2 <;> try simp
  all_goals cases b5 <;> try simp
  all_goals cases b8 <;> try simp
  all_goals cases b15 <;> try simp
  all_goals cases b17 <;> try simp
  all_goals cases b6 <;> try simp
  all_goals cases b19 <;> try simp

theorem forced_triple (c : ℕ → Bool) : (triples exampleSet c).Nonempty := by
  have edge (a d : ℕ) (h : c a = c (a+d) ∧ c a = c (a+2*d))
      (valid : (a,d) ∈ exampleSet ×ˢ range (exampleSet.sup id+1) ∧ 0<d ∧ DyadicPacking.vertices (a,d) ⊆ exampleSet) :
      (triples exampleSet c).Nonempty :=
    ⟨(a,d),mem_filter.mpr ⟨valid.1,valid.2.1,valid.2.2,h⟩⟩
  rcases boolean_certificate (c 1) (c 2) (c 3) (c 5) (c 6) (c 8) (c 9) (c 10) (c 15) (c 17) (c 18) (c 19) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact edge 1 1 h (by decide)
  · exact edge 1 2 h (by decide)
  · exact edge 1 4 h (by decide)
  · exact edge 1 7 h (by decide)
  · exact edge 1 8 h (by decide)
  · exact edge 1 9 h (by decide)
  · exact edge 2 3 h (by decide)
  · exact edge 2 4 h (by decide)
  · exact edge 2 8 h (by decide)
  · exact edge 3 3 h (by decide)
  · exact edge 3 6 h (by decide)
  · exact edge 3 7 h (by decide)
  · exact edge 5 5 h (by decide)
  · exact edge 6 2 h (by decide)
  · exact edge 8 1 h (by decide)
  · exact edge 15 2 h (by decide)
  · exact edge 17 1 h (by decide)

/-- The minimum number of monochromatic triples for this extremizer is exactly one. -/
theorem one_triple : ∃ c : ℕ → Bool, (triples exampleSet c).card = 1 := by
  exact ⟨fun x => decide (x ∈ ({1,2,9,10,15} : Finset ℕ)),by decide⟩

end ExtremalColorExample
#print axioms ExtremalColorExample.extremal
#print axioms ExtremalColorExample.forced_triple
#print axioms ExtremalColorExample.one_triple
