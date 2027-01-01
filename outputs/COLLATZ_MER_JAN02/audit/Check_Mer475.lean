import Mer475
open Mer475
#print Mer475.E
#print Mer475.G
#print Mer475.pair
#check Mer475.compare
#print axioms Mer475.overhead
#print axioms Mer475.ceiling
#print axioms Mer475.charged
#print axioms Mer475.squares
#print axioms Mer475.localBounds
#print axioms Mer475.sumPair
#print axioms Mer475.compare
example : E 0 = 1 ∧ G 0 = 1 := by decide
example : E 1 = 4 ∧ G 1 = 6 := by decide
example : term 0 2 = 0 := by decide
