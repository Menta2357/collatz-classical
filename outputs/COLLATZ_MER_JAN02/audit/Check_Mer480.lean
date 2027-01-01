import Mer480
open Mer480
#print Mer480.countHit
#print Mer480.Gplus
#print Mer480.cost
#check Mer480.globalBound
#check Mer480.cauchy
#print axioms Mer480.separate
#print axioms Mer480.partition
#print axioms Mer480.hits
#print axioms Mer480.subtotal
#print axioms Mer480.shift
#print axioms Mer480.budget
#print axioms Mer480.globalBound
#print axioms Mer480.cauchy
example : Gplus 0 0 [1] = 2 := by decide
example : Gplus 1 1 [1,5] = 8 := by decide
example : countHit 3 3 [5] = 2 ∧ Gplus 3 3 [5] = 24 := by decide
example : Gplus 0 0 [1,1] > (0+2)*4^0 := by decide
example : countHit 3 2 [] = 0 := by decide
