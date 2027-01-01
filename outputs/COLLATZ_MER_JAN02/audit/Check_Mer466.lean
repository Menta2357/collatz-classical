import Mer466
#print Mer466.event
#print Mer466.Bound
#print axioms Mer466.size
#print axioms Mer466.mono
#print axioms Mer466.bound
#print axioms Mer466.arms
example : Mer466.event 1 1 = false := by decide
example : Mer466.event 2 14 = true := by decide
example : Mer466.u 800 = 79 := by decide
