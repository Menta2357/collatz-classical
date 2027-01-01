import Mer503
#print Mer503.Result
#print Mer501.P
#check Mer503.package
#check Mer503.fixed
#check Mer503.fifth
#print axioms Mer503.fifth
#print axioms Mer503.power
#print axioms Mer503.terminal
#print axioms Mer503.twice
#print axioms Mer503.fixed
#print axioms Mer503.package
example : 2*1=2^1 ∧ 2*2=2^2 := by decide
example : (0:Nat)^5 ≤ 4^5*0^4 := Mer503.fifth (k:=0) (by simp)
example : (3:Nat)^2 < 16 := by decide
example : ¬ ((3:Nat)^3 < 16) := by decide
