import Mer422
open Mer422
#print Mer422.good
#print Mer422.count
#check Mer422.exactHalf
#print axioms Mer422.succ
#print axioms Mer422.splitSum
#print axioms Mer422.slopeOdd
#print axioms Mer422.digit
#print axioms Mer422.branches
#print axioms Mer422.mirror
#print axioms Mer422.asTotal
#print axioms Mer422.balance
#print axioms Mer422.exactHalf
#print axioms Mer422.half
example : count 1 (good 0 0 1 0) = 1 := by decide
example : count 8 (good 3 2 9 15) = 4 := by decide
example : count 16 (good 4 2 27 37) = 11 ∧ count 16 (tie 4 2 27 37) = 6 := by decide
example : count 2 (good 1 1 2 0) = 0 := by decide
