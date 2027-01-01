import MemoryPeriod
namespace MCycle
open TerrasClock (orbit oddCount)
set_option maxHeartbeats 3000000

theorem interval {a d c e q p : Nat} (det : c*d=a*e+1)
    (lo : a*q < d*p) (hi : e*p < c*q) : d+e ≤ q ∧ a+c ≤ p := by
  have add (l r : Nat) :
      l*(e*p)+l+(r*(a*q)+r) ≤ l*(c*q)+r*(d*p) := by
    have H := Nat.add_le_add (Nat.mul_le_mul_left l (Nat.succ_le_of_lt hi))
      (Nat.mul_le_mul_left r (Nat.succ_le_of_lt lo))
    rwa [Nat.mul_succ,Nat.mul_succ] at H
  constructor
  · have H := add d e
    rw [show d*(c*q)=(c*d)*q by ac_rfl,det,Nat.add_mul,Nat.one_mul,
        show e*(a*q)=a*e*q by ac_rfl, show d*(e*p)=e*(d*p) by ac_rfl] at H
    omega
  · have H := add a c
    rw [show c*(d*p)=(c*d)*p by ac_rfl,det,Nat.add_mul,Nat.one_mul,
        show a*(e*p)=a*e*p by ac_rfl, show c*(a*q)=a*(c*q) by ac_rfl] at H
    omega

theorem return_limit {a d c e b x q : Nat} (det : c*d=a*e+1)
    (lower : (3*b+1)^a < 2^d*b^a) (upper : 2^e < 3^c)
    (positive : 0<b) (start : b ≤ x) (low : ∀ j, x ≤ orbit x j)
    (pos : 0<q) (cycle : orbit x q=x) :
    d+e ≤ q ∧ a+c ≤ oddCount x q := by
  have gt := MemoryRecord.ratio positive start pos (fun j _ => low j) lower
  have book := TerrasClock.exact_book x q
  rw [cycle] at book
  have weak : 3^(oddCount x q) ≤ 2^q :=
    Nat.le_of_mul_le_mul_right (by omega : 3^(oddCount x q)*x ≤ 2^q*x) (by omega)
  generalize oddCount x q=p at *
  apply interval det gt
  apply Nat.lt_of_not_ge
  intro ge
  have left := Nat.pow_lt_pow_left upper (Nat.ne_of_gt pos)
  have right := Nat.pow_le_pow_left weak e
  have mid := Nat.pow_le_pow_right (by decide : 0 < (3:Nat)) ge
  rw [←Nat.pow_mul,←Nat.pow_mul] at left right
  rw [Nat.mul_comm p e,Nat.mul_comm q e] at right
  exact (Nat.not_lt_of_ge (Nat.le_trans mid right)) left

end MCycle
