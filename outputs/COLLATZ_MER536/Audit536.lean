import Mer536
#print axioms Mer536.small
#print axioms Mer536.lower
#print axioms Mer536.accumulate
#print axioms Mer536.bounds
#print axioms Mer536.repeatTwo
#print axioms Mer536.counterexample
example : 27*(2*171+63)<64*171 := by decide
example : 64*170≤27*(2*170+63) := by decide
example : TerrasClock.oddCount 2 6 = 3 := by decide
