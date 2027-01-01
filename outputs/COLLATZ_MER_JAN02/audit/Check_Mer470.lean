import Mer470
#print Mer470.fails
#print Mer470.pair
#print Mer470.scale
#print Mer470.cost
#check Mer470.octave
#print axioms Mer470.upper
#print axioms Mer470.terminal
#print axioms Mer470.raw
#print axioms Mer470.base
#print axioms Mer470.aligned
#print axioms Mer470.octave
example : Mer463.clock 321551 = 321551 := by decide
example : Mer463.clock 321598 = 321551 := by decide
example : Mer470.time 321598 ≤ 179*321598/100 := by decide
