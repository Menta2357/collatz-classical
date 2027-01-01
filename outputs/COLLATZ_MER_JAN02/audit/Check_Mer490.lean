import Mer490
#print Mer490.failAt
#check Mer490.clock
#check Mer490.height
#check Mer490.terminal
#check Mer490.physical
#print axioms Mer490.clock
#print axioms Mer490.budget
#print axioms Mer490.height
#print axioms Mer490.terminal
#print axioms Mer490.physical
example : Mer490.time 2000 = 7838 ∧ Mer489.last 7 2000 = 350 := by decide
example : Mer489.last 7 4080710436 = 716800000 := by decide
example : Mer489.last 7 4080710435 < 716800000 := by decide
example : Mer490.b 4080710435 = 0 ∧ Mer490.b 4080710436 = 1 := by decide
