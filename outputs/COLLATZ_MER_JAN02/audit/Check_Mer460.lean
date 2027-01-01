import Mer460
#print axioms Mer460.advance
#print axioms Mer460.leftEq
#print axioms Mer460.rightEq
#print axioms Mer460.evaluation
#print axioms Mer460.central
#print axioms Mer460.average
#print axioms Mer460.originals
#check Mer460.central
#check Mer460.average
#check Mer460.originals
example : Mer457.central Mer459.F0 Mer459.F1 = 16877137524839997 := Mer460.central
example : 16877137524839997 + 3072*87825941 + 11091276508611 = 60*2^48 := by decide
