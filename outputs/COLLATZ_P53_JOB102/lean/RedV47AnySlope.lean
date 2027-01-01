import RedV47PositiveRealization
namespace RedV47
set_option maxHeartbeats 1500000
theorem anySlope (d a b e f : Nat) (hb:b%2=1) (H:f=3^d*b) :
    ∃ n r : Nat, r<2^n ∧ ∀ t : Nat,
      TerrasClock.orbit (a+b*(r+2^n*t)) n=TerrasClock.orbit (e+f*(r+2^n*t)) n := by
  by_cases P:3^d*a≤e
  · apply positiveMeet d (e-3^d*a) a b e f hb
    intro t;rw [H,Nat.mul_add,Nat.mul_assoc];omega
  · have cpos:0<3^d*a-e := by omega
    have R : ∀ t : Nat, e+f*t+(3^d*a-e)=3^d*(a+b*t) := by
      intro t;rw [H,Nat.mul_add,Nat.mul_assoc];omega
    obtain ⟨n,r,hr,J⟩:=RedV45.secondHeight 0 d (3^d*a-e) a b e f cpos hb R
    exact ⟨n+0+6,r,hr,J⟩
#print axioms anySlope
end RedV47
