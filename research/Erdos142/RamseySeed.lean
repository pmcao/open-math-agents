import ColoredSupersaturation

/-! Three residue classes turn a three-free set into a four-free set with many
increasing triples. This is the popular-defect construction of team note #185737. -/
namespace RamseySeed
open Finset ColoredSupersaturation
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1 (free_of_noAP)

theorem rich {m : ℕ} (hm : 0 < m) (A : Finset ℕ) (sub : A ⊆ Icc 1 m)
    (free : ThreeAPFree (A : Set ℕ)) :
    ∃ D ⊆ range (64*m), A.card ≤ D.card ∧ (D : Set ℕ).IsAPOfLengthFree 4 ∧
       A.card^3 ≤ (5*m)*(allTriples D).card := by
  classical
  let U := A ×ˢ (A ×ˢ A)
  let label (p : ℕ × ℕ × ℕ) := p.1+p.2.2+2*(m-p.2.1)
  let labels := range (4*m+1)
  let fiber (e : ℕ) := U.filter (fun p => label p=e)
  have bounds {p} (hp : p ∈ U) : p.1≤ m ∧ p.2.1≤ m ∧ p.2.2≤ m := by
    obtain ⟨x,y,z⟩ := p
    obtain ⟨hx,hyz⟩ := mem_product.mp hp
    obtain ⟨hy,hz⟩ := mem_product.mp hyz
    exact ⟨(mem_Icc.mp (sub hx)).2,(mem_Icc.mp (sub hy)).2,(mem_Icc.mp (sub hz)).2⟩
  have maps {p} (hp : p∈U) : label p ∈ labels := by
    have := bounds hp; apply mem_range.mpr; dsimp [label]; omega
  obtain ⟨e,he,high⟩ := exists_max_image labels (fun e => (fiber e).card) (by simp [labels])
  have sum := card_eq_sum_card_fiberwise (s := U) (t := labels) (f := label) (fun _ hp => maps hp)
  have many : A.card^3 ≤ (5*m)*(fiber e).card := calc
    _ = U.card := by simp [U,card_product]; ring
    _ = _ := sum
    _ ≤ ∑ _ ∈ labels, (fiber e).card := sum_le_sum (fun i hi => high i hi)
    _ ≤ _ := by simp [labels]; gcongr; omega
  have eb : e≤4*m := by have := mem_range.mp he; omega
  let offset : Fin 3 → ℕ := ![0,20*m+1,5*(10*m-e)+2]
  let lane (i : Fin 3) (x : ℕ) := 5*x+offset i
  let D := (univ : Finset (Fin 3)).biUnion fun i => A.image (lane i)
  have entry {x : ℕ} (hx : x∈D) : ∃ i a, a∈A ∧ lane i a=x := by simpa [D] using hx
  have lands (i : Fin 3) {x} (hx : x∈A) : lane i x∈D := mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ hx⟩
  have residue (i : Fin 3) (x : ℕ) : lane i x % 5 = i.val := by
    fin_cases i <;> simp [lane,offset]
    omega
  have low {x} (hx : x∈D) : x%5<3 := by
    obtain ⟨i,a,_,rfl⟩ := entry hx
    rw [residue]; exact i.isLt
  refine ⟨D,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,a,ha,rfl⟩ := entry hx
    have := (mem_Icc.mp (sub ha)).2
    apply mem_range.mpr
    fin_cases i <;> simp [lane,offset] <;> omega
  · have inj : Function.Injective (lane 0) := by intro x y eqn; dsimp [lane] at eqn; omega
    have hs : A.image (lane 0) ⊆ D := image_subset_iff.mpr (fun _ hx => lands 0 hx)
    simpa [card_image_of_injective _ inj] using card_le_card hs
  · apply free_of_noAP (by decide : 1<4)
    rintro ⟨a,d,hd,h⟩
    have p0 : a ∈ D := by simpa using h 0 (by decide)
    have p1 : a+d ∈ D := by simpa using h 1 (by decide)
    have p2 : a+2*d ∈ D := h 2 (by decide)
    have p3 : a+3*d ∈ D := h 3 (by decide)
    have modcheck : ∀ x ∈ range 5, ∀ y ∈ range 5, x<3 → (x+y)%5<3 →
        (x+2*y)%5<3 → (x+3*y)%5<3 → y=0 := by decide
    have eqmod (i : ℕ) : (a%5+i*(d%5))%5=(a+i*d)%5 := by simp [Nat.add_mod,Nat.mul_mod]
    have dz := modcheck (a%5) (mem_range.mpr (Nat.mod_lt _ (by decide))) (d%5)
      (mem_range.mpr (Nat.mod_lt _ (by decide))) (low p0) (by simpa [Nat.add_mod] using low p1)
      (by rw [eqmod]; exact low p2) (by rw [eqmod]; exact low p3)
    obtain ⟨i,x,hx,ex⟩ := entry p0
    obtain ⟨j,y,hy,ey⟩ := entry p1
    obtain ⟨k,z,hz,ez⟩ := entry p2
    have mx := residue i x; have my := residue j y; have mz := residue k z
    rw [ex] at mx; rw [ey] at my; rw [ez] at mz
    have ij : i=j := Fin.ext (by omega)
    have ik : i=k := Fin.ext (by omega)
    subst j; subst k
    dsimp [lane] at ex ey ez
    have same := free hx hy hz (by omega)
    omega
  · let key (p : ℕ × ℕ × ℕ) := (lane 0 p.1,lane 1 p.2.1-lane 0 p.1)
    have rows {p} (hp : p ∈ fiber e) :
        0<(key p).2 ∧ (key p).1+(key p).2=lane 1 p.2.1 ∧ (key p).1+2*(key p).2=lane 2 p.2.2 := by
      obtain ⟨hs,lab⟩ := mem_filter.mp hp
      have := bounds hs
      dsimp [label] at lab
      simp [key,lane,offset]; omega
    have mono {p} (hp : p ∈ fiber e) : key p ∈ allTriples D := by
      obtain ⟨pos,mid,last⟩ := rows hp
      obtain ⟨hx,hyz⟩ := mem_product.mp (mem_filter.mp hp).1
      obtain ⟨hy,hz⟩ := mem_product.mp hyz
      exact mem_of_triple (a := (key p).1) (d := (key p).2) pos (lands 0 hx)
        (by rw [mid]; exact lands 1 hy) (by rw [last]; exact lands 2 hz) rfl rfl
    have inj : Set.InjOn key (fiber e : Set _) := by
      intro p hp q hq eqn
      have a := congrArg Prod.fst eqn
      have b := congrArg (fun (v : ℕ × ℕ) => v.1+v.2) eqn
      have c := congrArg (fun (v : ℕ × ℕ) => v.1+2*v.2) eqn
      change (key p).1+(key p).2 = (key q).1+(key q).2 at b
      change (key p).1+2*(key p).2 = (key q).1+2*(key q).2 at c
      rw [(rows hp).2.1,(rows hq).2.1] at b
      rw [(rows hp).2.2,(rows hq).2.2] at c
      dsimp [key,lane] at a b c
      exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
    have cmp := card_le_card (image_subset_iff.mpr (fun _ hp => mono hp) : (fiber e).image key ⊆ allTriples D)
    rw [card_image_of_injOn inj] at cmp
    exact many.trans (Nat.mul_le_mul_left _ cmp)

end RamseySeed
#print axioms RamseySeed.rich
