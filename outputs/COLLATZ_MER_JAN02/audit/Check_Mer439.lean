import Mer439
open Mer439
#check Mer439.threshold
#check Mer439.charge
#check Mer439.period
#check Mer439.doubleBound
#print Mer439.Stays
#print Mer439.bad
#print Mer439.Miss
#print axioms Mer439.physical
#print axioms Mer439.pad
#print axioms Mer439.threshold
#print axioms Mer439.weightBound
#print axioms Mer439.charge
#print axioms Mer439.totalWeight
#print axioms Mer439.period
#print axioms Mer439.sumBound
#print axioms Mer439.doubleBound
example : 5*3^1*84375^1 = 3*5^1*weight 8 5 := by decide
example : 5*3^3*84375^1 = 3*5^3*weight 8 3 := by decide
example : 385^5 < 256*128^5 := by decide
example : 34*65536^40*5000 < 9*84375^40 := by decide
