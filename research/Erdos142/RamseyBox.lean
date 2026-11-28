import ColoredSupersaturation
import Mathlib.Combinatorics.HalesJewett

/-! Hales–Jewett double counting for digit boxes. Input coordinates are
independent choices of increasing three-term progressions. -/
namespace RamseyBox
open Finset Combinatorics ColoredSupersaturation

def point (p : ℕ × ℕ) (v : Fin 3) := p.1+v.val*p.2
def word {ι : Type*} (x : ι → ℕ × ℕ) (v : Fin 3) := fun i => point (x i) v

noncomputable def gridEdges {ι : Type*} [Fintype ι] {κ : Type*} [DecidableEq κ]
    (D : Finset ℕ) (color : (ι → ℕ) → κ) : Finset (ι → ℕ × ℕ) := by
  classical
  let choices := allTriples D ∪ D.image (fun a => (a,0))
  exact ((Fintype.piFinset fun _ : ι => choices).filter fun p =>
    (∃ i, 0<(p i).2) ∧ ∀ v : Fin 3, color (word p v) = color (word p 0))

theorem part_of_mem {D : Finset ℕ} {p : ℕ × ℕ} (hp : p ∈ allTriples D) :
    0<p.2 ∧ ∀ v : Fin 3, point p v ∈ D := by
  obtain ⟨_,hd,sub,_,_⟩ := mem_filter.mp hp
  refine ⟨hd,fun v => sub ?_⟩
  fin_cases v <;> simp [point,DyadicPacking.vertices]

/-- For each color count there is a fixed positive dimension h. Every coloring
of a digit box then has at least T^h/(4^h h M^(h-1)) distinct monochromatic
coordinatewise arithmetic progressions, where T counts increasing digit
triples and D is contained in [0,M). -/
theorem many_lines (q : ℕ) : ∃ (ι : Type) (_ : Fintype ι), 0 < Fintype.card ι ∧
    ∀ (M : ℕ) (D : Finset ℕ) (_sub : D ⊆ range M) (color : (ι → ℕ) → Fin q),
    (allTriples D).card^(Fintype.card ι) ≤
      (gridEdges D color).card * (4^(Fintype.card ι) *
        (Fintype.card ι * M^(Fintype.card ι-1))) := by
  classical
  obtain ⟨ι,inst,HJ⟩ := Line.exists_mono_in_high_dimension (Fin 3) (Fin (q+1))
  let _ := inst
  obtain ⟨l0,_⟩ := HJ (fun _ => 0)
  have nonempty : Nonempty ι := ⟨l0.proper.choose⟩
  refine ⟨ι,inst,Fintype.card_pos,?_⟩
  intro M D sub color
  let E := allTriples D
  let coords (x : ι → E) (v : ι → Fin 3) := fun i => point (x i).val (v i)
  have exists_line (x : ι → E) := HJ (fun v => (color (coords x v)).castSucc)
  choose l hl using exists_line
  let a (x : ι → E) := (l x).proper.choose
  have ha (x) : (l x).idxFun (a x) = none := (l x).proper.choose_spec
  let out (x : ι → E) (i : ι) : ℕ × ℕ := match (l x).idxFun i with
    | none => (x i).val
    | some v => (point (x i).val v,0)
  have words (x : ι → E) (v : Fin 3) : word (out x) v = coords x (l x v) := by
    funext i
    cases h : (l x).idxFun i <;> simp [word,coords,out,h,point]
  have hout (x) : out x ∈ gridEdges D color := by
    apply mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mpr (fun i => ?_),⟨a x,?_⟩,?_⟩
    · cases h : (l x).idxFun i with
      | none => simpa only [out,h] using mem_union_left (D.image (fun a => (a,0))) (x i).property
      | some v => exact mem_union_right _ (mem_image.mpr ⟨_,(part_of_mem (x i).property).2 v,by simp [out,h]⟩)
    · simpa [out,ha] using (part_of_mem (x (a x)).property).1
    · intro v
      obtain ⟨c,hc⟩ := hl x
      rw [words,words]
      exact Fin.castSucc_injective _ ((hc v).trans (hc 0).symm)
  let Aux := (i : ι) × ({j : ι // j ≠ i} → Fin M)
  let digits (x : ι → E) : Aux :=
    ⟨a x,fun j => ⟨(x j.val).val.2,by
      have h := mem_range.mp (sub ((part_of_mem (x j.val).property).2 2))
      change (x j.val).val.1+2*(x j.val).val.2<M at h
      omega⟩⟩
  let decode (s : Aux) (i : ι) : ℕ := if h : i=s.1 then 0 else (s.2 ⟨i,h⟩).val
  let encode (x : ι → E) : (gridEdges D color) × (ι → Option (Fin 3)) × Aux :=
    (⟨out x,hout x⟩,(l x).idxFun,digits x)
  have inject : Function.Injective encode := by
    intro x y eqn
    have o : out x = out y := congrArg (fun z => z.1.val) eqn
    have pat : (l x).idxFun = (l y).idxFun := congrArg (fun z => z.2.1) eqn
    have ds : digits x = digits y := congrArg (fun z => z.2.2) eqn
    funext i
    apply Subtype.ext
    have obs := congrFun o i
    cases h : (l x).idxFun i with
    | none => simpa [out,h,← pat] using obs
    | some v =>
      have hx : i ≠ a x := by intro e; subst i; rw [ha] at h; contradiction
      have hy : i ≠ a y := by intro e; subst i; rw [pat,ha] at h; contradiction
      have same_step := congrArg (fun z => decode z i) ds
      simp [digits,decode,hx,hy] at same_step
      have same_point := congrArg Prod.fst obs
      simp [out,h,← pat,point] at same_point
      exact Prod.ext (by rwa [same_step,Nat.add_left_inj] at same_point) same_step
  have size := Fintype.card_le_of_injective encode inject
  have aux : Fintype.card Aux = Fintype.card ι * M^(Fintype.card ι-1) := by
    change Fintype.card (Sigma _) = _
    rw [Fintype.card_sigma]
    simp [Fintype.card_subtype_compl]
  simpa [aux, Nat.mul_assoc] using size

end RamseyBox
#print axioms RamseyBox.many_lines
