import Mer494
#print Mer494.bad
#print Mer494.outside
#check Mer494.period
#check Mer494.block
#check Mer494.dyadic
#print axioms Mer494.totalWeight
#print axioms Mer494.period
#print axioms Mer494.odds
#print axioms Mer494.upper
#print axioms Mer494.reflect
#print axioms Mer494.block
#print axioms Mer494.dyadic
example : Mer494.outside 2 4 0 = false ∧ Mer494.outside 2 4 4 = false := by decide
example : Mer494.outside 4 4 0 = true ∧ Mer494.outside 4 4 4 = true := by decide
example : Mer494.outside 4 4 1 = false ∧ Mer494.outside 4 4 3 = false := by decide
example : Mer494.bad 4 0 1 = false := by decide
example : Mer422.count 16 (Mer494.low 4 4 16 3) = 1 ∧
    Mer422.count 16 (Mer494.high 4 4 16 3) = 1 := by decide
