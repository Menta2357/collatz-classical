import ShadowOrientedRegion32HighClosureRowsV2
namespace ShadowOrientedRegion32FirstReturnObstruction
open ShadowOrientedPrice43NarrowDual ShadowOrientedMinimum
open CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 1500000

theorem grow (h : Nat) (hh : 6≤h) : 32*2^h < 3^(h+1) := by
  have H (k : Nat) : 32*2^(6+k)<3^(6+k+1) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 6+(k+1)=6+k+1 by omega, Nat.pow_succ, Nat.pow_succ]
      omega
  rw [show h=6+(h-6) by omega]
  exact H (h-6)

/-- The first Y-return with exactly one intervening even step has full
forward price: the ternary shadow forces j divisible by 3. Its price
cannot be paid uniformly from a budget of 32(m+1) for h>=6. -/
theorem firstFull {h v j : Nat} (hh : 6≤h) (hv : 0<v)
    (E : 4*Y j+1=3^(h+1)*v) :
    j%3=0 ∧ score j false=4*Y j ∧ 32*(2^h*v)≤score j false := by
  have F : 4*Y j+1=81*(3^(h-3)*v) := by
    rw [E,show h+1=4+(h-3) by omega,Nat.pow_add,show (3:Nat)^4=81 by decide,Nat.mul_assoc]
  have J : j%3=0 := by unfold Y at F; omega
  have S : score j false=4*Y j := by simp [score,J]
  have G := Nat.mul_lt_mul_of_pos_right (grow h hh) hv
  rw [Nat.mul_assoc,E.symm] at G
  exact ⟨J,S,by rw [S]; omega⟩
end ShadowOrientedRegion32FirstReturnObstruction
