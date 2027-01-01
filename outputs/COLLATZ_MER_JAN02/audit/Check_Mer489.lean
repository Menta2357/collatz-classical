import Mer489
#check Mer489.uniform
#check Mer489.height
#check Mer489.clock
#print axioms Mer489.last_le
#print axioms Mer489.uniform
#print axioms Mer489.clock
#print axioms Mer489.height
example : Mer489.last 0 100 = 100 ∧ Mer489.time 0 100 = 100 := by decide
example : Mer489.last 1 100 = 78 ∧ Mer489.time 1 100 = 178 := by decide
example : Mer489.last 7 100 = 16 ∧ Mer489.time 7 100 = 383 := by decide
example : Mer489.last 7 0 = 0 ∧ Mer489.time 7 0 = 0 := by decide
