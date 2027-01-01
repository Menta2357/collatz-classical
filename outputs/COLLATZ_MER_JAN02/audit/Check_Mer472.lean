import Mer472
#print Mer472.first
#print Mer472.both
#print Mer472.direct
#check Mer472.allN
#print axioms Mer472.sumBound
#print axioms Mer472.split
#print axioms Mer472.complete
#print axioms Mer472.window
#print axioms Mer472.level
#print axioms Mer472.allN
example : Mer472.first (fun _ => true) 0 = 0 := by decide
example : Mer472.first (fun i => decide (i=0)) 2 = 0 := by decide
example : Mer472.first (fun i => decide (i=1)) 1 = 1 := by decide
example : Mer472.first (fun i => decide (i=2)) 2 = 1 := by decide
example : Mer471.v 39999999=0 ∧ Mer471.v 40000000=1 := by decide
