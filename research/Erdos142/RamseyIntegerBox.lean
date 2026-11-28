import RamseyBox

/-! Encoding the monochromatic lines as integer progressions without carries. -/
namespace RamseyBox
open Finset ColoredSupersaturation Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R2 (no_positive_step)
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1 (free_of_noAP)

private def eval (B : ℕ) {n : ℕ} (x : Fin n → ℕ) := Nat.ofDigits B (List.ofFn x)

private theorem eval_add {n : ℕ} (B) (x y : Fin n → ℕ) :
    eval B (fun i => x i+y i) = eval B x+eval B y := by
  induction n with
  | zero => simp [eval]
  | succ n ih =>
    simp only [eval,List.ofFn_succ,Nat.ofDigits_cons]
    have h := ih (fun i => x i.succ) (fun i => y i.succ)
    unfold eval at h
    rw [h]; ring

private noncomputable def pack {ι : Type*} [Fintype ι] (B) (x : ι → ℕ) :=
  eval B (fun j => x ((Fintype.equivFin ι).symm j))

private theorem pack_add {ι : Type*} [Fintype ι] (B) (x y : ι → ℕ) :
    pack B (fun i => x i+y i) = pack B x+pack B y := eval_add ..

private theorem pack_inj {ι : Type*} [Fintype ι] {B : ℕ} (hb : 1<B) {x y : ι → ℕ}
    (hx : ∀ i, x i<B) (hy : ∀ i, y i<B) (eqn : pack B x = pack B y) : x=y := by
  have seq := Nat.ofDigits_inj_of_len_eq hb (by simp [List.length_ofFn])
    (List.forall_mem_ofFn_iff.mpr (fun _ => hx _)) (List.forall_mem_ofFn_iff.mpr (fun _ => hy _)) eqn
  funext i
  simpa using congrFun (List.ofFn_inj.mp seq) (Fintype.equivFin ι i)

private theorem mid_free {D : Finset ℕ} (free : (D : Set ℕ).IsAPOfLengthFree 4)
    {x y z w : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hw : w ∈ D)
    (m1 : x+z=y+y) (m2 : y+w=z+z) : x=y := by
  have run {a b c e : ℕ} (h : a<b) (h1 : a+c=b+b) (h2 : b+e=c+c)
      (ha : a∈D) (hb : b∈D) (hc : c∈D) (he : e∈D) : False := by
    apply no_positive_step (by decide : 1<4) free
    refine ⟨a,b-a,by omega,?_⟩
    intro i hi
    interval_cases i
    · simpa using ha
    · rw [show a+1*(b-a)=b by omega]; exact hb
    · rw [show a+2*(b-a)=c by omega]; exact hc
    · rw [show a+3*(b-a)=e by omega]; exact he
  by_contra ne
  rcases lt_or_gt_of_ne ne with h|h
  · exact run h m1 m2 hx hy hz hw
  · exact run (a := w) (b := z) (c := y) (e := x) (by omega) (by omega) (by omega) hw hz hy hx

/-- Integer transfer of the Hales–Jewett count. One set in the indicated interval
works simultaneously for all q-colorings. -/
theorem integer_boxes (q : ℕ) : ∃ h : ℕ, 0<h ∧ ∀ (M : ℕ) (_hM : 0<M) (D : Finset ℕ),
    D ⊆ range M → (D : Set ℕ).IsAPOfLengthFree 4 →
    ∃ S : Finset ℕ, S ⊆ Icc 1 ((2*M)^h) ∧ D.card^h ≤ S.card ∧ (S : Set ℕ).IsAPOfLengthFree 4 ∧
      ∀ c : ℕ → Fin q, (allTriples D).card^h ≤
        (triples S c).card * (4^h * (h*M^(h-1))) := by
  classical
  obtain ⟨ι,inst,hi,bound⟩ := many_lines q
  let _ := inst
  refine ⟨Fintype.card ι,hi,?_⟩
  intro M hM D sub free
  let B := 2*M
  have hb : 1<B := by dsimp [B]; omega
  let box := Fintype.piFinset fun _ : ι => D
  let enc (x : ι → ℕ) := 1+pack B x
  let S := box.image enc
  have digit {x : ι → ℕ} (hx : x ∈ box) (i : ι) : x i<M :=
    mem_range.mp (sub (Fintype.mem_piFinset.mp hx i))
  have unpack {x y z : ι → ℕ} (hx : x ∈ box) (hy : y ∈ box) (hz : z ∈ box)
      (eqn : enc x+enc z=enc y+enc y) (i : ι) : x i+z i=y i+y i := by
    have sum : pack B (fun j => x j+z j) = pack B (fun j => y j+y j) := by
      rw [pack_add,pack_add]; dsimp [enc] at eqn; omega
    apply congrFun (pack_inj hb (fun j => ?_) (fun j => ?_) sum) i
    · have := digit hx j; have := digit hz j; dsimp [B]; omega
    · have := digit hy j; dsimp [B]; omega
  refine ⟨S,?_,?_,?_,?_⟩
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    have top := Nat.ofDigits_lt_base_pow_length hb
      (List.forall_mem_ofFn_iff.mpr (fun j => (digit hx ((Fintype.equivFin ι).symm j)).trans_le
        (show M ≤ B by dsimp [B]; omega)))
    simp only [List.length_ofFn] at top
    change pack B x < B^(Fintype.card ι) at top
    change enc x ∈ Icc 1 (B^(Fintype.card ι))
    exact mem_Icc.mpr ⟨by dsimp [enc]; omega,by dsimp [enc]; omega⟩
  · have inj : Set.InjOn enc (box : Set _) := by
      intro x hx y hy eqn
      exact pack_inj hb (fun i => (digit hx i).trans_le (by dsimp [B]; omega))
        (fun i => (digit hy i).trans_le (by dsimp [B]; omega)) (Nat.add_left_cancel eqn)
    change _ ≤ (box.image enc).card
    rw [card_image_of_injOn inj]
    simp [box,Fintype.card_piFinset]
  · apply free_of_noAP (by decide : 1<4)
    rintro ⟨a,d,hd,terms⟩
    have get (i : Fin 4) : ∃ x ∈ box, enc x = a+i.val*d := mem_image.mp (terms _ i.isLt)
    choose x hx eqn using get
    have e0 := eqn 0; have e1 := eqn 1; have e2 := eqn 2; have e3 := eqn 3
    simp only [Fin.val_zero,zero_mul,add_zero,Fin.val_one,one_mul] at e0 e1
    change enc (x 2) = a+2*d at e2
    change enc (x 3) = a+3*d at e3
    have same : x 0=x 1 := by
      funext i
      exact mid_free free (Fintype.mem_piFinset.mp (hx 0) i) (Fintype.mem_piFinset.mp (hx 1) i)
        (Fintype.mem_piFinset.mp (hx 2) i) (Fintype.mem_piFinset.mp (hx 3) i)
        (unpack (hx 0) (hx 1) (hx 2) (by omega) i) (unpack (hx 1) (hx 2) (hx 3) (by omega) i)
    rw [same] at e0; omega
  · intro c
    let G := gridEdges D (c ∘ enc)
    let key (p : ι → ℕ × ℕ) := (enc (word p 0),pack B (fun i => (p i).2))
    have terms {p} (hp : p ∈ G) (v : Fin 3) : word p v ∈ box := by
      apply Fintype.mem_piFinset.mpr
      intro i
      obtain ha|ha := mem_union.mp (Fintype.mem_piFinset.mp (mem_filter.mp hp).1 i)
      · exact (part_of_mem ha).2 v
      · obtain ⟨a,ha,eqn⟩ := mem_image.mp ha
        simpa [word,point,←eqn] using ha
    have e1 (p) : enc (word p 1) = (key p).1+(key p).2 := by
      have eq : word p 1 = fun i => word p 0 i + (p i).2 := by funext i; simp [word,point]
      simp [key,enc,eq,pack_add,Nat.add_assoc]
    have e2 (p) : enc (word p 2) = (key p).1+2*(key p).2 := by
      have eq : word p 2 = fun i => word p 1 i + (p i).2 := by funext i; simp [word,point]; omega
      dsimp only [enc]
      rw [eq,pack_add,← Nat.add_assoc]
      change enc (word p 1) + _ = _
      rw [e1]; change (key p).1+(key p).2+(key p).2 = _; omega
    have small {p} (hp : p ∈ G) (i : ι) : (p i).2<B := by
      have h := digit (terms hp 1) i; simp [word,point] at h; dsimp [B]; omega
    have maps {p} (hp : p ∈ G) : key p ∈ triples S c := by
      obtain ⟨i,hi⟩ := (mem_filter.mp hp).2.1
      have positive : 0<(key p).2 := by
        by_contra! no
        have eq0 : pack B (fun _ : ι => 0) = 0 := by simp [pack,eval,List.ofFn_const,Nat.ofDigits_replicate_zero]
        have eq := pack_inj hb (small hp) (fun _ => by omega : ∀ _ : ι, 0<B)
          (show pack B (fun i => (p i).2) = pack B (fun _ => 0) by rw [eq0]; exact Nat.eq_zero_of_le_zero no)
        have := congrFun eq i; omega
      have h (v) := mem_image_of_mem enc (terms hp v)
      have hc := (mem_filter.mp hp).2.2
      apply ColoredSupersaturation.mem_of_triple positive (h 0)
        (e1 p ▸ h 1) (e2 p ▸ h 2)
      · exact e1 p ▸ (hc 1).symm
      · exact e2 p ▸ (hc 2).symm
    have inj : Set.InjOn key (G : Set _) := by
      intro p hp s hs eqn
      have fst : pack B (word p 0) = pack B (word s 0) := Nat.add_left_cancel (congrArg Prod.fst eqn)
      have snd := pack_inj hb (small hp) (small hs) (congrArg Prod.snd eqn)
      have starts := pack_inj hb (fun i => (digit (terms hp 0) i).trans_le (by dsimp [B]; omega))
        (fun i => (digit (terms hs 0) i).trans_le (by dsimp [B]; omega)) fst
      funext i
      exact Prod.ext (by simpa [word,point] using congrFun starts i) (congrFun snd i)
    have cmp := card_le_card (image_subset_iff.mpr (fun _ hp => maps hp) : G.image key ⊆ triples S c)
    rw [card_image_of_injOn inj] at cmp
    exact (bound M D sub (c ∘ enc)).trans (Nat.mul_le_mul_right _ cmp)

end RamseyBox
#print axioms RamseyBox.integer_boxes
