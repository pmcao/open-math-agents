import Mathlib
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

