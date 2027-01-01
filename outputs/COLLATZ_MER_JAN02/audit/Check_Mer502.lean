import Mer502
#print Mer501.P
#print Mer491.triple
#print Mer502.time
#print Mer502.bits
#check Mer502.finite
#check Mer502.density
#check Mer502.terminal
#print axioms Mer502.jump
#print axioms Mer502.small
#print axioms Mer502.finite
#print axioms Mer502.density
#print axioms Mer502.arm
#print axioms Mer502.terminal
example : Mer472.first Mer501.P 0 = 0 := by decide
example : Mer501.v 0 = 0 := by simp [Mer501.v,Mer501.n,Nat.log2]
example : Mer501.v 1 ≤ Mer501.v 0+1 := Mer502.jump (by decide) (by decide)
example : Mer501.v (32^39) = 1 := by
  have l := Mer501.lower (by decide : 0<32^39)
  have u := Mer501.upper (32^39)
  have a := (Nat.pow_lt_pow_iff_right (by decide : 1<32)).mp u
  have b := (Nat.pow_lt_pow_iff_right (by decide : 1<32)).mp
    (Nat.lt_of_le_of_lt l (by decide : 32^39<32^40))
  unfold Mer501.v
  omega
