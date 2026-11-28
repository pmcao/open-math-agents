import RamseyIntegerBox
import RamseySeed
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-! The uniform linear monochromatic-triple bound fails on arbitrary four-free
sets even when the coloring is chosen after the set and the number of colors
is any fixed finite constant. -/
namespace RamseyBox
open Finset ColoredSupersaturation

private theorem behrend_seed {n d : ℕ} (hn : 0<n) (hd : 0<d) :
    ∃ A ⊆ Icc 1 ((2*d)^n), ThreeAPFree (A : Set ℕ) ∧ d^n ≤ n*d^2*A.card := by
  let m := (2*d)^n
  have eq : addRothNumber (Icc 1 m) = rothNumberNat m := by
    rw [← Finset.Ico_add_one_right_eq_Icc,addRothNumber_Ico]
    simp
  obtain ⟨A,sub,size,free⟩ := addRothNumber_spec (Icc 1 m)
  have le : ((2*d-1)^n) ≤ m := Nat.pow_le_pow_left (Nat.sub_le ..) n
  have realbound := (Behrend.bound_aux' n d).trans
    (by exact_mod_cast rothNumberNat.mono le : (rothNumberNat ((2*d-1)^n) : ℝ) ≤ rothNumberNat m)
  push_cast at realbound
  have h := (div_le_iff₀ (by positivity : (0:ℝ)<n*d^2)).mp realbound
  rw [← eq,← size,mul_comm (A.card:ℝ)] at h
  exact ⟨A,sub,free,by exact_mod_cast h⟩

/-- After raising the three seed estimates to their required powers, the
common width powers cancel. Choosing n=2t+1 leaves one factor of d. -/
private theorem arithmetic {h n K d a T V p : ℕ} (hh : 0<h) (hd : 0<d)
    (nval : n=2*(3*h+h*p)+1) (seed : d^n ≤ n*d^2*a)
    (raw : a^3 ≤ (5*((2*d)^n))*T)
    (box : T^h ≤ V*(4^h*(h*(64*((2*d)^n))^(h-1))))
    (few : V*a^(h*p) ≤ K*(128*((2*d)^n))^(h*(p+1))) :
    let t := 3*h+h*p
    d ≤ (n^t * 5^h * K * 128^(h*(p+1)) * 4^h * h * 64^h) * (2^n)^t := by
  let t := 3*h+h*p
  let m := (2*d)^n
  let F := n^t * 5^h * K * 128^(h*(p+1)) * 4^h * h * 64^h
  change d ≤ F*(2^n)^t
  have collapse : (64*m)^(h-1)*m ≤ (64*m)^h := by
    calc
      _ ≤ (64*m)^(h-1)*(64*m) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hh]
  have big : (T^h*m)*a^(h*p) ≤ (K*(128*m)^(h*(p+1)))*(4^h*(h*(64*m)^h)) := calc
    _ ≤ ((V*(4^h*(h*(64*m)^(h-1))))*m)*a^(h*p) := by gcongr
    _ = (V*a^(h*p))*(4^h*(h*((64*m)^(h-1)*m))) := by ring
    _ ≤ _ := by gcongr
  have combined : (d^n)^t*m ≤ F*(d^2)^t*m^t := calc
    _ ≤ (n*d^2*a)^t*m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left seed _)
    _ = (n*d^2)^t * (((a^3)^h*m)*a^(h*p)) := by
      rw [mul_pow]; dsimp only [t]; rw [pow_add a, pow_mul a]; ring
    _ ≤ (n*d^2)^t * ((((5*m)*T)^h*m)*a^(h*p)) := by gcongr
    _ = ((n*d^2)^t*(5*m)^h) * ((T^h*m)*a^(h*p)) := by rw [mul_pow (5*m) T]; ring
    _ ≤ ((n*d^2)^t*(5*m)^h) * ((K*(128*m)^(h*(p+1)))*(4^h*(h*(64*m)^h))) :=
      Nat.mul_le_mul_left _ big
    _ = _ := by
      have powers : m^t = m^h*m^(h*(p+1))*m^h := by rw [← pow_add,← pow_add]; dsimp [t]; congr 1; ring
      dsimp only [F]; rw [powers]; simp only [mul_pow]; ring
  have eq : m = 2^n*d^n := Nat.mul_pow ..
  have rhs : F*(d^2)^t*m^t = (d^n)^t*((F*(2^n)^t)*d^(2*t)) := by
    rw [eq,mul_pow (2^n) (d^n),← pow_mul d 2]; ring
  rw [rhs] at combined
  have cancel := Nat.le_of_mul_le_mul_left combined (by positivity)
  have le : d^n ≤ m := Nat.pow_le_pow_left (by omega) _
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<d^(2*t))
  calc
    d^(2*t)*d = d^n := by rw [nval,pow_succ]
    _ ≤ _ := le.trans cancel
    _ = _ := Nat.mul_comm ..

/-- Even an arbitrary fixed inverse power of the set density cannot repair
the linear bound. The interval width grows at most polynomially in the
requested constant and lower cutoff, for fixed q and p. -/
theorem density_moment (q p : ℕ) : ∃ B e : ℕ, 0<e ∧ ∀ K cutoff : ℕ,
    ∃ (N : ℕ) (S : Finset ℕ), cutoff ≤ N ∧ N ≤ B*(K+cutoff+1)^e ∧ S ⊆ Icc 1 N ∧
      (S : Set ℕ).IsAPOfLengthFree 4 ∧ ∀ c : ℕ → Fin q,
        K*N^(p+1) < (triples S c).card*S.card^p := by
  obtain ⟨h,hh,boxes⟩ := integer_boxes q
  let t := 3*h+h*p
  let n := 2*t+1
  let G := n^t*5^h*128^(h*(p+1))*4^h*h*64^h*(2^n)^t
  refine ⟨(128*(2*(G+1))^n)^h,n*h,Nat.mul_pos (Nat.succ_pos _) hh,?_⟩
  intro K cutoff
  let C := (n^t*5^h*K*128^(h*(p+1))*4^h*h*64^h)*(2^n)^t
  let d := C+cutoff+1
  let m := (2*d)^n
  have hd : 0<d := by dsimp [d]; omega
  have hn : 0<n := Nat.succ_pos _
  have hm : 0 < m := by dsimp [m]; positivity
  obtain ⟨A,sub,free,size⟩ := behrend_seed hn hd
  obtain ⟨D,subD,largeD,freeD,raw⟩ := RamseySeed.rich hm A sub free
  obtain ⟨S,subS,largeS,freeS,count⟩ := boxes (64*m) (by positivity) D subD freeD
  let N := (128*m)^h
  have ambient : (2*(64*m))^h = N := by dsimp [N]; congr 1; ring
  rw [ambient] at subS
  refine ⟨N,S,?_,?_,subS,freeS,?_⟩
  · have l1 : d ≤ m := le_trans (show d ≤ 2*d by omega) (Nat.le_self_pow hn.ne' _)
    have l2 := Nat.le_self_pow hh.ne' (128*m)
    change cutoff ≤ (128*m)^h
    have : cutoff ≤ d := by dsimp [d]; omega
    omega
  · have coef : C = G*K := by dsimp only [C,G]; ring
    have cap : 2*d ≤ (2*(G+1))*(K+cutoff+1) := by
      dsimp only [d]; rw [coef]; nlinarith only [Nat.zero_le (G*cutoff),Nat.zero_le G,Nat.zero_le K]
    calc
      N ≤ (128*((2*(G+1))*(K+cutoff+1))^n)^h :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap n)) h
      _ = _ := by rw [mul_pow (2*(G+1)),← Nat.mul_assoc,mul_pow,pow_mul]
  · intro c
    by_contra! few
    have powA : A.card^(h*p) ≤ S.card^p := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left ((Nat.pow_le_pow_left largeD h).trans largeS) p
    have few' := (Nat.mul_le_mul_left (triples S c).card powA).trans few
    change _ ≤ K*((128*m)^h)^(p+1) at few'
    rw [← pow_mul] at few'
    have le : d ≤ C := arithmetic hh hd rfl size raw (count c) few'
    dsimp [d] at le; omega

theorem superlinear (q K cutoff : ℕ) :
    ∃ (N : ℕ) (S : Finset ℕ), cutoff ≤ N ∧ S ⊆ Icc 1 N ∧
      (S : Set ℕ).IsAPOfLengthFree 4 ∧ ∀ c : ℕ → Fin q, K*N < (triples S c).card := by
  obtain ⟨_,_,_,build⟩ := density_moment q 0
  obtain ⟨N,S,hN,_,sub,free,many⟩ := build K cutoff
  exact ⟨N,S,hN,sub,free,by simpa using many⟩

end RamseyBox
#print axioms RamseyBox.density_moment
#print axioms RamseyBox.superlinear
