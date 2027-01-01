import Mer492
#print Mer472.first
#print Mer491.P
#print Mer491.triple
#print Mer490.failAt
#check Mer492.window
#check Mer492.finite
#check Mer492.density
#check Mer492.terminal
#print axioms Mer492.sumBound
#print axioms Mer492.complete
#print axioms Mer492.window
#print axioms Mer492.finite
#print axioms Mer492.density
#print axioms Mer492.clock
#print axioms Mer492.power
#print axioms Mer492.terminal
example : Mer472.first Mer491.P 0 = 0 := by decide
example : Mer490.b 4080710435 = 0 ∧ Mer490.b 4080710436 = 1 := by decide
example : Mer490.b (4080710436*6) = 6 := by decide
example : Mer490.time 0 = 0 ∧ Mer490.time 2000 = 7838 := by decide
