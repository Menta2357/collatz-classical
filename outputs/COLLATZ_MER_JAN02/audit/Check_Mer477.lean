import Mer477
open Mer477
#print Mer477.mass
#print Mer477.countHit
#check Mer477.bound
#check Mer477.hits
#print axioms Mer477.support
#print axioms Mer477.appendSum
#print axioms Mer477.permSum
#print axioms Mer477.packed
#print axioms Mer477.subset
#print axioms Mer477.energy
#print axioms Mer477.cross
#print axioms Mer477.cauchy
#print axioms Mer477.bound
#print axioms Mer477.hits
example : countHit 0 [] = 0 := by decide
example : countHit 0 [0,1] = 1 := by decide
example : countHit 0 [1,1] = 1 ∧ mass 0 [1,1] = 2 := by decide
example : countHit 2 [1,5,8] = 2 := by decide
