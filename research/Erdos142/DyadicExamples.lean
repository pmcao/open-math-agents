import DyadicPacking
import GreedyRoth

/-! Disjoint triples can fill a four-progression-free set at prescribed binary scales. -/

namespace DyadicExamples
open Finset DyadicPacking
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1 (free_of_noAP)

private theorem tags (m : ℕ) : ∃ T ⊆ range ((m+1)^2),
    ThreeAPFree (T : Set ℕ) ∧ m ≤ T.card := by
  obtain ⟨T,hT,hf,h⟩ := GreedyRoth.triangular (range ((m+1)^2))
  refine ⟨T,hT,hf,?_⟩
  rw [card_range, Nat.choose_two_right] at h
  simp at h
  by_contra! small
  have := Nat.mul_le_mul (show T.card+1 ≤ m by omega) small.le
  nlinarith [Nat.div_mul_le_self ((T.card+1)*T.card) 2]

/-- If the low digits of all three numbers lie below half the base, a midpoint
equation projects to a midpoint equation on their high digits. -/
private theorem project {B a b c u v w : ℕ} (hu : u+w < B) (hv : v+v < B)
    (eqn : B*a+u+(B*c+w) = B*b+v+(B*b+v)) : a+c=b+b := by
  have sum : B*(a+c)+(u+w) = B*(b+b)+(v+v) := by nlinarith only [eqn]
  have h := congrArg (fun x => x/B) sum
  simpa [Nat.mul_add_div (by omega : 0 < B), Nat.div_eq_of_lt hu, Nat.div_eq_of_lt hv] using h

private theorem vertex_form {a d x : ℕ} (h : x ∈ vertices (a,d)) :
    x = a ∨ x = a+d ∨ x = a+2*d := by simpa [vertices] using h

/-- For k scales and t triples per scale, the 3kt points partition into those
triples. Every nonconstant three-term progression lies in one of the triples. -/
theorem packed_examples (k t : ℕ) :
    ∃ (S : Finset ℕ) (Q : Fin k → Finset (ℕ × ℕ)),
      S ⊆ Icc 1 ((2*(2^k+2))*((k*t+1)^2)) ∧ S.card = 3*k*t ∧
      (S : Set ℕ).IsAPOfLengthFree 4 ∧
      (∀ i, Batch S i.val t (Q i)) ∧
      (∀ i j, i ≠ j → Disjoint ((Q i).biUnion vertices) ((Q j).biUnion vertices)) ∧
      (∀ a d : ℕ, 0 < d → a ∈ S → a+d ∈ S → a+2*d ∈ S →
        ∃ i, (a,d) ∈ Q i) := by
  classical
  let B := 2*(2^k+2)
  obtain ⟨T,hT,hf,hsize⟩ := tags (k*t)
  let e := Fintype.equivFinOfCardEq (α := Fin k × Fin t) (n := k*t) (by simp)
  let tag (p : Fin k × Fin t) := T.orderEmbOfCardLe hsize (e p)
  have belongs (p) : tag p ∈ T := T.orderEmbOfCardLe_mem hsize _
  have inj : Function.Injective tag := (T.orderEmbOfCardLe hsize).injective.comp e.injective
  let pair (p : Fin k × Fin t) : ℕ × ℕ := (B*tag p+1,2^p.1.val)
  let block (p) := vertices (pair p)
  let S := (univ : Finset (Fin k × Fin t)).biUnion block
  let Q (i : Fin k) := (univ : Finset (Fin t)).image fun j => pair (i,j)
  have step (p : Fin k × Fin t) : 2*2^p.1.val ≤ 2^k := by
    rw [mul_comm, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) p.1.isLt
  have low {p x} (hx : x ∈ block p) :
      ∃ r, x = B*tag p+r ∧ 1 ≤ r ∧ r ≤ 2^k+1 := by
    have lim := step p
    rcases vertex_form hx with h|h|h
    · exact ⟨1,h,by decide,by omega⟩
    · exact ⟨1+2^p.1.val,by change x=B*tag p+1+2^p.1.val at h; omega,by omega,by omega⟩
    · exact ⟨1+2*2^p.1.val,by change x=B*tag p+1+2*2^p.1.val at h; omega,by omega,by omega⟩
  have digit {p x} (hx : x ∈ block p) : x/B = tag p := by
    obtain ⟨r,rfl,_,hr⟩ := low hx
    simp [Nat.mul_add_div (show 0 < B by dsimp [B]; omega),Nat.div_eq_of_lt (show r<B by dsimp [B]; omega)]
  have apart {p q} (ne : p ≠ q) : Disjoint (block p) (block q) :=
    disjoint_left.mpr fun _ hx hy => ne (inj ((digit hx).symm.trans (digit hy)))
  have size (p) : (block p).card = 3 := by
    simp [block,pair,vertices]
  have same {p q s x y z} (hx : x ∈ block p) (hy : y ∈ block q) (hz : z ∈ block s)
      (eqn : x+z=y+y) : p=q ∧ q=s := by
    obtain ⟨u,rfl,_,hu⟩ := low hx
    obtain ⟨v,rfl,_,hv⟩ := low hy
    obtain ⟨w,rfl,_,hw⟩ := low hz
    have h := project (B := B) (by dsimp [B]; omega : u+w<B) (by dsimp [B]; omega : v+v<B) eqn
    have hpq := hf (belongs p) (belongs q) (belongs s) h
    exact ⟨inj hpq, inj (by omega)⟩
  have locate {x} (hx : x ∈ S) : ∃ p, x ∈ block p := by simpa [S] using hx
  have classify {a d} (hd : 0 < d) (ha : a ∈ S) (hb : a+d ∈ S) (hc : a+2*d ∈ S) :
      ∃ p, (a,d) = pair p := by
    obtain ⟨p,hp⟩ := locate ha
    obtain ⟨q,hq⟩ := locate hb
    obtain ⟨s,hs⟩ := locate hc
    obtain ⟨rfl,rfl⟩ := same hp hq hs (by omega)
    refine ⟨p,Prod.ext ?_ ?_⟩ <;>
      rcases vertex_form hp with h|h|h <;> rcases vertex_form hq with h'|h'|h' <;>
      rcases vertex_form hs with h''|h''|h'' <;> simp only [pair] at h h' h'' ⊢ <;> omega
  have pinj : Function.Injective pair := by
    intro p q h
    have eqn : B*tag p+1 = B*tag q+1 := congrArg Prod.fst h
    have hb : 0 < B := by dsimp [B]; positivity
    exact inj (Nat.eq_of_mul_eq_mul_left hb (Nat.add_right_cancel eqn))
  refine ⟨S,Q,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨p,hp⟩ := locate hx
    obtain ⟨u,rfl,hu,ub⟩ := low hp
    have bound := mem_range.mp (hT (belongs p))
    have prod := Nat.mul_le_mul_left B (Nat.succ_le_of_lt bound)
    rw [Nat.mul_succ] at prod
    apply mem_Icc.mpr
    dsimp [B] at *
    omega
  · change (univ.biUnion block).card = _
    rw [card_biUnion (fun _ _ _ _ h => apart h)]
    simp [size]; ring
  · apply free_of_noAP (by decide : 1 < 4)
    rintro ⟨a,d,hd,h⟩
    have pt (i) (hi : i<4) : a+i*d ∈ S := h i hi
    obtain ⟨p,hp⟩ := classify hd (by simpa using pt 0 (by decide))
      (by simpa using pt 1 (by decide)) (pt 2 (by decide))
    obtain ⟨q,hq⟩ := classify (a := a+d) hd (by simpa using pt 1 (by decide))
      (by convert pt 2 (by decide) using 1; omega) (by convert pt 3 (by decide) using 1; omega)
    have hbp : a+d ∈ block p := by dsimp [block]; rw [← hp]; simp [vertices]
    have hbq : a+d ∈ block q := by dsimp [block]; rw [← hq]; simp [vertices]
    have epq := inj ((digit hbp).symm.trans (digit hbq))
    subst q
    have := congrArg Prod.fst (hp.trans hq.symm)
    simp at this
    omega
  · intro i
    refine ⟨?_,?_,?_⟩
    · dsimp only [Q]
      rw [card_image_of_injective _ (fun x y h => congrArg Prod.snd (pinj h))]
      simp
    · intro z hz
      obtain ⟨j,_,rfl⟩ := mem_image.mp hz
      exact ⟨by dsimp [pair]; positivity, subset_biUnion_of_mem block (mem_univ _),
        by simp [pair]⟩
    · intro p hp q hq ne
      obtain ⟨a,_,rfl⟩ := mem_image.mp hp
      obtain ⟨b,_,rfl⟩ := mem_image.mp hq
      exact apart (fun e => ne (congrArg pair e))
  · intro i j ne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨p,hp,hx⟩ := mem_biUnion.mp hx
    obtain ⟨q,hq,hy⟩ := mem_biUnion.mp hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    obtain ⟨b,_,rfl⟩ := mem_image.mp hq
    exact ne (congrArg Prod.fst (inj ((digit hx).symm.trans (digit hy))))
  · intro a d hd ha hb hc
    obtain ⟨⟨i,j⟩,eqn⟩ := classify hd ha hb hc
    exact ⟨i,mem_image.mpr ⟨j,mem_univ _,eqn.symm⟩⟩

private theorem room {k : ℕ} (hk : 32 ≤ k) : 4*(k*16+1)^2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    have h := Nat.mul_le_mul hk hk
    have a := Nat.mul_le_mul_left k hk
    nlinarith only [ih,h,a,hk]

/-- At N = 4^k, these four-free examples satisfy every scale-count and batch-size
conclusion of the density-violation theorem, including its density-independent
size hypothesis. At least floor(k/2) distinct scales are demanded. -/
theorem realizes_all_batches {k : ℕ} (hk : 32 ≤ k) :
    let N := 4^k
    ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧ S.card = 48*k ∧
      (S : Set ℕ).IsAPOfLengthFree 4 ∧ 12*(Nat.log 2 N+1) ≤ S.card ∧
      4^(k/2)*S.card ≤ N ∧
      ∀ l, 4^l*S.card ≤ N →
        ∃ (Q : Fin l → Finset (ℕ × ℕ)),
          (∀ i, Batch S i.val (S.card/(12*(Nat.log 2 N+1))) (Q i)) ∧
          ∀ i j, i ≠ j → Disjoint ((Q i).biUnion vertices) ((Q j).biUnion vertices) := by
  classical
  dsimp only
  obtain ⟨S,P,inside,card,free,batches,dis,_⟩ := packed_examples k 16
  have n : S.card = 48*k := by rw [card]; ring
  have four : (4:ℕ)^k = 2^(2*k) := by rw [Nat.pow_mul]
  have prod : (4:ℕ)^k = 2^k*2^k := by rw [four,two_mul,pow_add]
  have logN : Nat.log 2 (4^k) = 2*k := by rw [four,Nat.log_pow (by decide)]
  have capacity := room hk
  have base : 2 ≤ 2^k := by exact Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ k by omega)
  have lo : S.card ≤ 2^k := by rw [n]; nlinarith [capacity]
  have fits : 2*(2^k+2)*(k*16+1)^2 ≤ 4^k := calc
    _ ≤ (2^k)*(4*(k*16+1)^2) := by
      have h := Nat.mul_le_mul_right ((k*16+1)^2) base
      nlinarith only [h]
    _ ≤ 4^k := prod ▸ Nat.mul_le_mul_left _ capacity
  refine ⟨S,inside.trans (Icc_subset_Icc_right fits),n,free,by rw [logN,n]; omega,?_,?_⟩
  · have a : 4^(k/2) ≤ 2^k := by
      rw [show (4:ℕ)^(k/2)=2^(2*(k/2)) by rw [Nat.pow_mul]]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [prod]
    exact Nat.mul_le_mul a lo
  · intro l allowed
    have le : l ≤ k := (Nat.pow_le_pow_iff_right (by decide : 1 < 4)).mp <|
      (Nat.le_mul_of_pos_right (4^l) (show 0<S.card by omega)).trans allowed
    let q := S.card/(12*(Nat.log 2 (4^k)+1))
    have count : q ≤ 16 := by
      dsimp [q]
      rw [logN,n]
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      omega
    have thin (i : Fin l) : ∃ R ⊆ P (Fin.castLE le i), R.card = q :=
      exists_subset_card_eq (count.trans_eq (batches (Fin.castLE le i)).1.symm)
    choose Q sub eqn using thin
    refine ⟨Q,?_,?_⟩
    · intro i
      obtain ⟨_,ok,sep⟩ := batches (Fin.castLE le i)
      exact ⟨eqn i,fun p h => ok p (sub i h),fun a ha b hb ne => sep a (sub i ha) b (sub i hb) ne⟩
    · intro i j ne
      have inc (u : Fin l) : (Q u).biUnion vertices ⊆ (P (Fin.castLE le u)).biUnion vertices := by
        intro x hx
        obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
        exact mem_biUnion.mpr ⟨a,sub u ha,hx⟩
      exact (dis (Fin.castLE le i) (Fin.castLE le j) (fun e => ne (Fin.ext (congrArg (fun z : Fin k => z.val) e)))).mono (inc i) (inc j)

end DyadicExamples
#print axioms DyadicExamples.packed_examples
#print axioms DyadicExamples.realizes_all_batches
