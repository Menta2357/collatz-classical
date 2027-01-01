import TerrasClock

namespace K2CostWindow
open TerrasClock

/-- A relative upper bound for the actual additive of ANY shortcut word. -/
theorem cost_bound (x n : Nat) :
    4 * additive x n + 2^n ≤ 3^(oddCount x n) * 2^n := by
  induction n with
  | zero => simp [additive, oddCount]
  | succ n ih =>
    have pos : 0 < (2:Nat)^n := Nat.pow_pos (by decide)
    by_cases h : orbit x n % 2 = 1
    · simp only [additive, oddCount, if_pos h, Nat.pow_succ]
      rw [show 3^(oddCount x n) * 3 * (2^n * 2) =
          3^(oddCount x n) * 2^n * 6 by
        rw [show (6:Nat)=3*2 by decide]; ac_rfl]
      omega
    · simp only [additive, oddCount, if_neg h, Nat.add_zero, Nat.pow_succ,
        ← Nat.mul_assoc]
      omega

/-- The window radius depends on the clock, not on any source or parity assumption. -/
theorem upper (x n r : Nat) (budget : 2^n ≤ 4*r) :
    2^n * orbit x n < 3^(oddCount x n) * (x+r) := by
  have b := cost_bound x n
  have p : 0 < (2:Nat)^n := Nat.pow_pos (by decide)
  have w := Nat.mul_le_mul_left (3^(oddCount x n)) budget
  rw [show 3^(oddCount x n) * (4*r) = 4*(3^(oddCount x n)*r) by ac_rfl] at w
  rw [exact_book, Nat.mul_add]
  omega

private theorem compare (x y n r : Nat) (budget : 2^n ≤ 4*r)
    (sep : 3^(oddCount x n)*(x+r) ≤ 3^(oddCount y n)*y) :
    orbit x n < orbit y n := by
  have h := Nat.lt_of_lt_of_le (upper x n r budget) sep
  have h' : 2^n * orbit x n < 2^n * orbit y n := by
    rw [exact_book y n]
    exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
  exact Nat.lt_of_mul_lt_mul_left h'

/-- Two open intervals bounded by consecutive powers of three preclude a
    synchronous meeting. This is pointwise, even for changing parity words. -/
theorem separate (x y n r g : Nat) (budget : 2^n ≤ 4*r)
    (lo : 3^g*(y+r) ≤ x) (hi : x+r ≤ 3^(g+1)*y) :
    orbit x n ≠ orbit y n := by
  by_cases h : oddCount y n ≤ oddCount x n + g
  · have u := Nat.pow_le_pow_right (show 0 < (3:Nat) by decide) h
    apply Ne.symm
    apply Nat.ne_of_lt
    apply compare y x n r budget
    calc
      _ ≤ 3^(oddCount x n+g)*(y+r) := Nat.mul_le_mul_right _ u
      _ = 3^(oddCount x n)*(3^g*(y+r)) := by rw [Nat.pow_add, Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ lo
  · have b : oddCount x n + (g+1) ≤ oddCount y n := by omega
    apply Nat.ne_of_lt
    apply compare x y n r budget
    calc
      _ ≤ 3^(oddCount x n)*(3^(g+1)*y) := Nat.mul_le_mul_left _ hi
      _ = 3^(oddCount x n+(g+1))*y := by rw [← Nat.mul_assoc, ← Nat.pow_add]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) b)

end K2CostWindow
