import Mer476
open Mer474
#check Mer476.upper
#check Mer476.sharp
#check Mer476.exactFiber
#check Mer476.compare
#print axioms Mer476.upper
#print axioms Mer476.sharp
#print axioms Mer476.empty
#print axioms Mer476.exactFiber
#print axioms Mer476.localBounds
#print axioms Mer476.sumPair
#print axioms Mer476.compare
example : fiber 0 2 = 0 := by decide
example : hist 2 1 2 = fiber 2 5 := by decide
example : TerrasClock.orbit 15 3 = 53 := by decide
example : fiber 3 54 = 0 := by decide
