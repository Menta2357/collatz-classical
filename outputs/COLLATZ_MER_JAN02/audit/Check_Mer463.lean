import Mer463
#print axioms Mer463.blocks
#print axioms Mer463.multiple
#print axioms Mer463.bound
#print axioms Mer463.aligned
#print axioms Mer463.octave
#print axioms Mer463.arms
#check Mer463.bound
#check Mer463.aligned
#check Mer463.arms
example : Mer463.clock 321551 = 321551 := by decide
example : Mer463.clock 321598 = 321551 := by decide
example : Mer463.clock 321599 = 321599 := by decide
example : Mer463.index 321550 = 6697 := by decide
