import Mer499
#print Mer499.Budget
#check Mer499.limits
#print axioms Mer499.limits
#check Mer499.down
#print axioms Mer499.down
#check Mer499.uniform
#print axioms Mer499.uniform
#check Mer499.seed
#print axioms Mer499.seed
example : ¬ Mer499.Budget 37 (32^37) (32*37) := by unfold Mer499.Budget; decide
example : Mer499.Budget 38 (32^38) (32*38) := by unfold Mer499.Budget; decide
example : Mer499.Budget 0 32768 1 := by unfold Mer499.Budget; decide
example : ¬ Mer499.Budget 1 655359 1 := by unfold Mer499.Budget; decide
example : Mer499.Budget 1 655360 1 := by unfold Mer499.Budget; decide
