import Mer469
#print Mer469.failAt
#print Mer469.Bound
#check Mer469.tail
#print axioms Mer469.exactPrice
#print axioms Mer469.floorPrice
#print axioms Mer469.price
#print axioms Mer469.totalWeight
#print axioms Mer469.period
#print axioms Mer469.block
#print axioms Mer469.tail
#print axioms Mer469.combine
#print axioms Mer469.arms
example : Mer469.high 0 1 1 0 = false := by decide
example : Mer469.high 2 14 1 0 = false := by decide
example : Mer469.high 2 3 1 0 = true := by decide
