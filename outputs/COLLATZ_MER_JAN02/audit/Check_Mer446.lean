import Mer446
open Mer446
#print axioms Mer446.letter
#print axioms Mer446.bernoulli
#print axioms Mer446.letters
#print axioms Mer446.listBound
#print axioms Mer446.margin
#print axioms Mer446.weighted
#print axioms Mer446.concentration
#print axioms Mer446.concrete
#check Mer446.concrete
example : tail [] 0 61 = 1 := by decide
example : tail [59,59,61] 2 60 = 5 := by decide
example : tail [59,59,61] 2 61 = 1 := by decide
example : tail [0,3072] 3 0 = 8 := by decide
example : (2^19+3072)*(2^19+60)<2^19*(2^19+3072+61) := by decide
