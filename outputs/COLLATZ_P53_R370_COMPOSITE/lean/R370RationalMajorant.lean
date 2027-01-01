import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace R370RationalMajorant
def r : ℚ := 19/20
def c0 : ℚ := 708/1000
def c1 : ℚ := 1225/1000

-- Generic square certificate: q is any nonnegative majorant, not a radical.
theorem renew (x y q a b : ℚ)
    (hx : x ≤ q^2) (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hy : y ≤ a^2*x+b^2) :
    y ≤ (a*q+b)^2 := by
  have hm := mul_le_mul_of_nonneg_left hx (sq_nonneg a)
  have hc : 0 ≤ (2:ℚ)*a*q*b := by positivity
  calc
    y ≤ a^2*x+b^2 := hy
    _ ≤ a^2*q^2+b^2 := add_le_add_right hm _
    _ ≤ (a*q+b)^2 := by nlinarith only [hc]

theorem coeffs :
    (1:ℚ)/2 ≤ c0^2 ∧ (3:ℚ)/2 ≤ c1^2 ∧
    (c0+c1)/2 = (1933:ℚ)/2000 ∧
    (r*c0+c1/r)/2 = (186397:ℚ)/190000 ∧
    r*c0 = (3363:ℚ)/5000 ∧
    (c0+c1)/2 ≤ (99:ℚ)/100 ∧
    (r*c0+c1/r)/2 ≤ (99:ℚ)/100 ∧
    r*c0 ≤ (99:ℚ)/100 ∧
    (1/r)^2/2 ≤ 1 ∧ r^2/2 ≤ 1 := by
  norm_num [r,c0,c1]

-- Normalized additive error can only cost one unit of the old r^d.
theorem scaled_step (x y q b s c m : ℚ)
    (hx : x ≤ q^2) (hq : 0 ≤ q) (hb : 0 ≤ b)
    (hs : 0 ≤ s) (hc : 0 ≤ c) (hm : m ≤ c^2)
    (hx0 : 0 ≤ x) (hcost : s^2/2 ≤ 1)
    (hy : y ≤ s^2*(m*x+b^2/2)) :
    y ≤ (s*c*q+b)^2 := by
  have hmx : m*x ≤ c^2*x := mul_le_mul_of_nonneg_right hm hx0
  have hcost' : s^2*(b^2/2) ≤ b^2 := by
    have hh := mul_le_mul_of_nonneg_right hcost (sq_nonneg b)
    calc
      s^2*(b^2/2) = (s^2/2)*b^2 := by ring
      _ ≤ b^2 := by simpa using hh
  have hy' : y ≤ (s*c)^2*x+b^2 := by
    calc
      y ≤ s^2*(m*x+b^2/2) := hy
      _ ≤ s^2*(c^2*x+b^2/2) := mul_le_mul_of_nonneg_left (add_le_add_right hmx _) (sq_nonneg s)
      _ = (s*c)^2*x+s^2*(b^2/2) := by ring
      _ ≤ (s*c)^2*x+b^2 := add_le_add_left hcost' _
  exact renew x y q (s*c) b hx hq (mul_nonneg hs hc) hb hy'

theorem mean (q b a0 a1 : ℚ) (hq : 0 ≤ q)
    (hmean : (a0+a1)/2 ≤ (99:ℚ)/100) :
    ((a0*q+b)+(a1*q+b))/2 ≤ ((99:ℚ)/100)*q+b := by
  have h := mul_le_mul_of_nonneg_right hmean hq
  calc
    ((a0*q+b)+(a1*q+b))/2 = ((a0+a1)/2)*q+b := by ring
    _ ≤ ((99:ℚ)/100)*q+b := add_le_add_right h _

theorem initial : r^8*(1660:ℚ)/81 ≤ 5^2 := by norm_num [r]

end R370RationalMajorant
