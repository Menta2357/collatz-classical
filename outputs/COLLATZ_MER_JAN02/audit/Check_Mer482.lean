import Mer482
open Mer482
#print Mer482.bad
#print Mer482.outside
#check Mer482.tails
#check Mer482.dyadic
#print axioms Mer482.reflect
#print axioms Mer482.lower
#print axioms Mer482.length
#print axioms Mer482.tails
#print axioms Mer482.rate
#print axioms Mer482.dyadic
example : outside 1000 499=false ∧ outside 1000 501=false := by decide
example : outside 1000 498=true ∧ outside 1000 502=true := by decide
example : (Mer481.band (bad 0) 0).length=0 := by decide
example : (Mer481.band (bad 2) 3).length=4 := by decide
