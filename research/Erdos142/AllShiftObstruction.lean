import DenseCoverRefutation
import Mathlib
open Finset
open scoped Classical
namespace ParallelGrid
def shape (s d : ℕ) : Finset ℕ := {0,s,2*s,d,d+s,d+2*s}
def forcedRatio (s d : ℕ) := 2*d=s ∨ d=s ∨ 2*d=3*s ∨ d=2*s ∨ d=3*s ∨ d=4*s
set_option maxHeartbeats 2000000 in
theorem shape_four {s d : ℕ} (hs : 0<s) (hd : 0<d) :
    (∃ a h : ℕ, 0<h ∧ a ∈ shape s d ∧ a+h ∈ shape s d ∧
        a+2*h ∈ shape s d ∧ a+3*h ∈ shape s d) ↔ forcedRatio s d := by
  constructor
  · rintro ⟨a,h,hh,m0,m1,m2,m3⟩
    simp only [shape,mem_insert,mem_singleton] at m0 m1 m2 m3
    unfold forcedRatio
    omega
  · unfold forcedRatio
    rintro (h|h|h|h|h|h)
    · refine ⟨0,d,hd,?_,?_,?_,?_⟩ <;> simp [shape] <;> omega
    · refine ⟨0,s,hs,?_,?_,?_,?_⟩ <;> simp [shape] <;> omega
    · refine ⟨s,d-s,by omega,?_,?_,?_,?_⟩ <;> simp [shape] <;> omega
    · refine ⟨0,s,hs,?_,?_,?_,?_⟩ <;> simp [shape] <;> omega
    · refine ⟨0,s,hs,?_,?_,?_,?_⟩ <;> simp [shape] <;> omega
    · refine ⟨0,2*s,by omega,?_,?_,?_,?_⟩ <;> simp [shape] <;> omega

def starts (A : Finset ℕ) (s d : ℕ) := A.filter fun x => x+s∈A ∧ x+2*s∈A ∧
  x+d∈A ∧ x+d+s∈A ∧ x+d+2*s∈A

theorem forced_empty {s d : ℕ} (hs : 0<s) (hd : 0<d) {A : Finset ℕ}
    (hA : (A:Set ℕ).IsAPOfLengthFree 4) (h : forcedRatio s d) : starts A s d = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hx0,hx1,hx2,hx3,hx4,hx5⟩ := mem_filter.mp hx
  have mem {i : ℕ} (hi : i∈shape s d) : x+i∈A := by
    simp only [shape,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> (first | assumption | simpa only [add_zero,←Nat.add_assoc] using hx0 | simpa only [←Nat.add_assoc] using hx4 | simpa only [←Nat.add_assoc] using hx5)
  obtain ⟨a,b,hb,h0,h1,h2,h3⟩ := (shape_four hs hd).mpr h
  apply (OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1.apFree_iff
    (k:=4) (by decide)).mp hA ⟨x+a,b,hb,?_⟩
  intro i hi
  interval_cases i <;> simp only [zero_mul,one_mul,add_zero,mem_coe,Nat.add_assoc] <;> first
    | exact mem h0 | exact mem h1 | exact mem h2 | exact mem h3

theorem four_probes (A : Finset ℕ) (hA : (A:Set ℕ).IsAPOfLengthFree 4) (L : ℕ)
    (h : (starts A 3 2).card ≤ L ∨ (starts A 4 3).card ≤ L ∨
      (starts A 3 4).card ≤ L ∨ (starts A 1 6).card ≤ L) :
    ∃ d : ℕ, 0<d ∧ d≤6 ∧ ∀ s : ℕ, 0<s → s≤4 → (starts A s d).card ≤ L := by
  have cut {s d : ℕ} (hs : 0<s) (hd : 0<d) (hh : forcedRatio s d) : (starts A s d).card ≤ L := by
    rw [forced_empty hs hd hA hh]; simp
  rcases h with h|h|h|h
  · refine ⟨2,by decide,by decide,?_⟩
    intro s hs hle
    interval_cases s <;> first | exact h | exact cut (by decide) (by decide) (by norm_num [forcedRatio])
  · refine ⟨3,by decide,by decide,?_⟩
    intro s hs hle
    interval_cases s <;> first | exact h | exact cut (by decide) (by decide) (by norm_num [forcedRatio])
  · refine ⟨4,by decide,by decide,?_⟩
    intro s hs hle
    interval_cases s <;> first | exact h | exact cut (by decide) (by decide) (by norm_num [forcedRatio])
  · refine ⟨6,by decide,by decide,?_⟩
    intro s hs hle
    interval_cases s <;> first | exact h | exact cut (by decide) (by decide) (by norm_num [forcedRatio])

theorem starts_mono {A B : Finset ℕ} (h : A ⊆ B) {s d : ℕ} : starts A s d ⊆ starts B s d := by
  intro x hx
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h h0,h h1,h h2,h h3,h h4,h h5⟩

theorem unit_shape {d : ℕ} (hd : 0<d) :
    ∃ s : ℕ, 0<s ∧ s≤4 ∧ ¬ forcedRatio s d := by
  by_cases h : d≤4
  · interval_cases d
    · exact ⟨3,by decide,by decide,by norm_num [forcedRatio]⟩
    · exact ⟨3,by decide,by decide,by norm_num [forcedRatio]⟩
    · exact ⟨4,by decide,by decide,by norm_num [forcedRatio]⟩
    · exact ⟨3,by decide,by decide,by norm_num [forcedRatio]⟩
  · exact ⟨1,by decide,by decide,by unfold forcedRatio; omega⟩

theorem single_shape {s d : ℕ} (hs : 0<s) (hd : 0<d) (h : ¬ forcedRatio s d) :
    let F := (shape s d).image (1+·)
    (F:Set ℕ).IsAPOfLengthFree 4 ∧ F ⊆ Icc 1 (1+d+2*s) ∧ 1 ∈ starts F s d := by
  let F := (shape s d).image (1+·)
  have mem {z : ℕ} (hz : z∈F) : 1≤z ∧ z-1∈shape s d := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact ⟨by omega,by simpa using hy⟩
  refine ⟨?_,?_,?_⟩
  · apply (OMA142Hall.apFree_iff (k:=4) (by decide)).mpr
    rintro ⟨a,b,hb,hp⟩
    obtain ⟨ha,m0⟩ := mem (z:=a) (by simpa only [zero_mul,add_zero,mem_coe] using hp 0 (by decide))
    have m1 := (mem (z:=a+b) (by simpa only [one_mul,mem_coe] using hp 1 (by decide))).2
    have m2 := (mem (hp 2 (by decide))).2
    have m3 := (mem (hp 3 (by decide))).2
    exact h ((shape_four hs hd).mp ⟨a-1,b,hb,m0,
      by simpa [show a-1+b=a+b-1 by omega] using m1,
      by simpa [show a-1+2*b=a+2*b-1 by omega] using m2,
      by simpa [show a-1+3*b=a+3*b-1 by omega] using m3⟩)
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    simp only [shape,mem_insert,mem_singleton] at hj
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · change 1 ∈ starts F s d
    apply mem_filter.mpr
    have hit {i : ℕ} (hi : i∈shape s d) : 1+i∈F := mem_image_of_mem _ hi
    refine ⟨by simpa only [Nat.add_zero] using hit (i:=0) (by simp [shape]), hit (by simp [shape]),
      hit (by simp [shape]),hit (by simp [shape]),?_,?_⟩
    · simpa only [Nat.add_assoc] using hit (i:=d+s) (by simp [shape])
    · simpa only [Nat.add_assoc] using hit (i:=d+2*s) (by simp [shape])

theorem shift_start {F : Finset ℕ} {s d x : ℕ} (b : ℕ) (hx : x∈starts F s d) :
    b+x∈starts (F.image (b+·)) s d := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := mem_filter.mp hx
  have hit {i : ℕ} (h : i∈F) : b+i∈F.image (b+·) := mem_image_of_mem _ h
  exact mem_filter.mpr ⟨hit h0,by simpa only [Nat.add_assoc] using hit h1,
    by simpa only [Nat.add_assoc] using hit h2,by simpa only [Nat.add_assoc] using hit h3,
    by simpa only [Nat.add_assoc] using hit h4,by simpa only [Nat.add_assoc] using hit h5⟩

theorem every_shift_motif (L : ℕ) : ∃ (k : ℕ) (F : Finset ℕ), F ⊆ Icc 1 k ∧
    (F:Set ℕ).IsAPOfLengthFree 4 ∧ ∀ d, 0<d → d≤L → ∃ s, 0<s ∧ s≤4 ∧ (starts F s d).Nonempty := by
  induction L with
  | zero =>
    refine ⟨0,∅,empty_subset _,?_,by omega⟩
    apply (OMA142Hall.apFree_iff (k:=4) (by decide)).mpr
    rintro ⟨a,d,hd,h⟩
    simpa using h 0 (by decide)
  | succ L ih =>
    obtain ⟨k,F,hF,hff,old⟩ := ih
    obtain ⟨s,hs,h4,hno⟩ := unit_shape (Nat.zero_lt_succ L)
    let G := (shape s (L+1)).image (1+·)
    obtain ⟨hg,hin,hstart⟩ := single_shape hs (Nat.zero_lt_succ L) hno
    let m := max k (1+(L+1)+2*s)
    let Z := F ∪ G.image (2*m+·)
    have hf' : F ⊆ Icc 1 m := hF.trans (Icc_subset_Icc_right (le_max_left _ _))
    have hg' : G ⊆ Icc 1 m := hin.trans (Icc_subset_Icc_right (le_max_right _ _))
    refine ⟨3*m,Z,?_,OMA.Erdos142Amplification.separated_four_free (by rfl : 2*m≤2*m) hf' hg' hff hg,?_⟩
    · intro y hy
      rcases mem_union.mp hy with hf|hv
      · have hv := mem_Icc.mp (hf' hf); exact mem_Icc.mpr ⟨hv.1,by omega⟩
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
        have hv := mem_Icc.mp (hg' hu); exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro d hd hle
      by_cases hold : d≤L
      · obtain ⟨s',hs',h4',x,hx⟩ := old d hd hold
        exact ⟨s',hs',h4',x,starts_mono subset_union_left hx⟩
      · have he : d=L+1 := by omega
        subst d
        exact ⟨s,hs,h4,2*m+1,starts_mono subset_union_right (shift_start (2*m) hstart)⟩

def digitSet (P : ℕ) (B F : Finset ℕ) := (B ×ˢ F).image (fun z => P*z.1+z.2)
theorem digit_mem {P x : ℕ} {B F : Finset ℕ} :
    x∈digitSet P B F ↔ ∃ b∈B, ∃ i∈F, P*b+i=x := by
  simp [digitSet,mem_image,Prod.exists,and_assoc]
theorem midpoint_digits {P K b c u i j f : ℕ} (hP : 2*K<P) (hi : i≤K) (hj : j≤K) (hf : f≤K)
    (eq : (P*b+i)+(P*u+f)=2*(P*c+j)) : b+u=2*c ∧ i+f=2*j := by
  have he : (i+f)+P*(b+u)=(2*j)+P*(2*c) := by nlinarith only [eq]
  have m := congrArg (fun z : ℕ => z%P) he
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show i+f<P by omega),
    Nat.mod_eq_of_lt (show 2*j<P by omega)] at m
  refine ⟨Nat.eq_of_mul_eq_mul_left (show 0<P by omega) (by omega),m⟩
theorem rigid {A : Finset ℕ} (hA : (A:Set ℕ).IsAPOfLengthFree 4) {a b c e : ℕ}
    (ha : a∈A) (hb : b∈A) (hc : c∈A) (he : e∈A) (hm : a+c=2*b) (hn : b+e=2*c) :
    a=b := by
  have forbid {x y z t : ℕ} (hx : x∈A) (hy : y∈A) (hz : z∈A) (ht : t∈A)
      (hxy : x<y) (h1 : x+z=2*y) (h2 : y+t=2*z) : False := by
    apply (OMA142Hall.apFree_iff (k:=4) (by decide)).mp hA ⟨x,y-x,by omega,?_⟩
    intro l hl
    interval_cases l <;> simp only [zero_mul,one_mul,add_zero,mem_coe]
    · exact hx
    · simpa [show x+(y-x)=y by omega] using hy
    · simpa [show x+2*(y-x)=z by omega] using hz
    · simpa [show x+3*(y-x)=t by omega] using ht
  by_contra h
  rcases lt_or_gt_of_ne h with h|h
  · exact forbid ha hb hc he h hm hn
  · exact forbid he hc hb ha (by omega) (by omega) (by omega)

theorem digit_four_free {P K : ℕ} (hp : 2*K<P) {B F : Finset ℕ} (hk : ∀ x∈F, x≤K)
    (hb : (B:Set ℕ).IsAPOfLengthFree 4) (hf : (F:Set ℕ).IsAPOfLengthFree 4) :
    (digitSet P B F : Set ℕ).IsAPOfLengthFree 4 := by
  apply (OMA142Hall.apFree_iff (k:=4) (by decide)).mpr
  rintro ⟨a,d,hd,h⟩
  have h0 : a∈digitSet P B F := by simpa using h 0 (by decide)
  have h1 : a+d∈digitSet P B F := by simpa using h 1 (by decide)
  obtain ⟨b,hb',i,hi,e0⟩ := digit_mem.mp h0
  obtain ⟨c,hc,j,hj,e1⟩ := digit_mem.mp h1
  obtain ⟨u,hu,k,hh,e2⟩ := digit_mem.mp (h 2 (by decide))
  obtain ⟨v,hv,l,hl,e3⟩ := digit_mem.mp (h 3 (by decide))
  obtain ⟨p1,q1⟩ := midpoint_digits (b:=b) (c:=c) (u:=u) hp (hk _ hi) (hk _ hj) (hk _ hh) (by omega)
  obtain ⟨p2,q2⟩ := midpoint_digits (b:=c) (c:=u) (u:=v) hp (hk _ hj) (hk _ hh) (hk _ hl) (by omega)
  have pp := rigid hb hb' hc hu hv p1 p2
  have qq := rigid hf hi hj hh hl q1 q2
  rw [pp,qq] at e0
  omega

theorem copies {s d t P : ℕ} (hP : 0<P) {F : Finset ℕ} (hx : t∈starts F s d) (B : Finset ℕ) :
    B.card ≤ (starts (digitSet P B F) s d).card := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := mem_filter.mp hx
  apply card_le_card_of_injOn (fun b => P*b+t)
  · intro b hb
    have hit {i : ℕ} (h : i∈F) : P*b+i∈digitSet P B F := digit_mem.mpr ⟨b,hb,i,h,rfl⟩
    exact mem_filter.mpr ⟨hit h0,by simpa only [Nat.add_assoc] using hit h1,
      by simpa only [Nat.add_assoc] using hit h2,by simpa only [Nat.add_assoc] using hit h3,
      by simpa only [Nat.add_assoc] using hit h4,by simpa only [Nat.add_assoc] using hit h5⟩
  · intro x _ y _ hh
    exact Nat.eq_of_mul_eq_mul_left hP (Nat.add_right_cancel hh)

open Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R2
theorem finite_obstruction (L : ℕ) : ∃ C : ℕ, 0<C ∧ ∀ᶠ n : ℕ in Filter.atTop,
    ∃ A ⊆ Icc 1 n, (A:Set ℕ).IsAPOfLengthFree 4 ∧
      ∀ d : ℕ, 0<d → d≤L → ∃ s : ℕ, 0<s ∧ s≤4 ∧ r 4 n ≤ C*(starts A s d).card := by
  obtain ⟨K,F,hF,hfree,hprobes⟩ := every_shift_motif L
  let P := 2*K+1
  let j := 4*P
  have hP : 0<P := by dsimp [P]; omega
  have hPK : 2*K<P := by dsimp [P]; omega
  have hj : 4*P ≤ 2^j := (Nat.lt_two_pow_self (n:=j)).le
  refine ⟨2^j,by positivity,?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2*P)] with n hn
  let l := n/(2*P)
  have hden : 0<2*P := by positivity
  have hl : 1≤l := (Nat.le_div_iff_mul_le hden).mpr (by simpa using hn)
  have hnl : n ≤ (4*P)*l := by
    have hb := Nat.mod_lt n hden
    have he := Nat.mod_add_div n (2*P)
    change n%(2*P)+(2*P)*l=n at he
    have hm : 2*P ≤ (2*P)*l := by simpa using Nat.mul_le_mul_left (2*P) hl
    rw [show 4*P*l=2*((2*P)*l) by ring]
    omega
  obtain ⟨B,hB,hBfree,hBc⟩ := extremizer (k:=4) (by decide) l
  refine ⟨digitSet P B F,?_,digit_four_free hPK (fun i hi => (mem_Icc.mp (hF hi)).2) hBfree hfree,?_⟩
  · intro x hx
    obtain ⟨b,hb,i,hi,rfl⟩ := digit_mem.mp hx
    have hbf := mem_Icc.mp (hB hb)
    have hif := mem_Icc.mp (hF hi)
    have hl' : (2*P)*l ≤ n := by simpa [l,Nat.mul_comm] using Nat.div_mul_le_self n (2*P)
    have hpl : P ≤ P*l := by simpa using Nat.mul_le_mul_left P hl
    have hpb := Nat.mul_le_mul_left P hbf.2
    rw [show (2*P)*l=2*(P*l) by ring] at hl'
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro d hd hdl
    obtain ⟨s,hs,h4,t,ht⟩ := hprobes d hd hdl
    refine ⟨s,hs,h4,?_⟩
    have hmul (k : ℕ) : r 4 (2^k*l) ≤ 2^k*r 4 l := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ',Nat.mul_assoc,Nat.mul_assoc]
        exact (maxCard_double_le 4 _).trans (Nat.mul_le_mul_left 2 ih)
    have hlen : n ≤ 2^j*l := hnl.trans (Nat.mul_le_mul_right l hj)
    exact (maxCard_monotone 4 hlen).trans ((hmul j).trans (Nat.mul_le_mul_left _
      (hBc ▸ copies hP ht B)))
#print axioms finite_obstruction
end ParallelGrid

