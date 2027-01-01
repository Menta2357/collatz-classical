import Mer493
#print Mer493.W
#check Mer493.price
#check Mer493.block
#print axioms Mer493.reverseBern
#print axioms Mer493.block
#print axioms Mer493.transfer
#print axioms Mer493.price
example : 2^1*2^4 ≤ Mer493.W 2 4 4 := by decide
example : Mer493.W 2 4 2 < 2^1*2^4 := by decide
example : Mer493.W 2 1 1 < 2^1*2^1 := by decide
example : Mer493.W 2 0 0 = 1 := by decide
example : 2^1*4^16 ≤ Mer493.W 4 16 12 := by decide
