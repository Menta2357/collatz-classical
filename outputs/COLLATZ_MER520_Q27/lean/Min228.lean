import Std
namespace Min228
theorem ratio (i v : Nat) (hi : 10000 ≤ i)
  (eq : 3^49*(v+1)=2^49*(2^28*(24*i+17)+1)) :
  9472*(16*i+11)<10000*v ∧ 10000*v<9473*(16*i+11) := by
  rw [Nat.mul_add,Nat.mul_one] at eq
  revert eq; intro eq
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=3^49)
    rw [Nat.mul_left_comm (3^49) 10000]
    generalize 3^49*v = w at eq ⊢
    omega
  · apply Nat.lt_of_mul_lt_mul_left (a:=3^49)
    rw [Nat.mul_left_comm (3^49) 10000]
    generalize 3^49*v = w at eq ⊢
    omega
theorem large (i t : Nat) (entry : 9*i+7=2^(4+162*t))
    (h : t%3^45=33104629393929314343) : 10000≤i := by
  have ht := Nat.mod_le t (3^45)
  have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 17≤4+162*t)
  omega
end Min228
