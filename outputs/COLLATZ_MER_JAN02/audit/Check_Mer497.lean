import Mer497
#print Mer497.stage
#print Mer497.triple
#check Mer497.step
#check Mer497.block
#check Mer497.empty
#print axioms Mer497.firstFail
#print axioms Mer497.step
#print axioms Mer497.block
#print axioms Mer497.empty
example : Mer497.stage 64 0 (fun _ => false) 1 = false := by decide
example : Mer497.stage 64 0 (fun _ => true) 1 = true := by decide
example : Mer497.stage 64 2 (fun _ => false) 7 = true := by decide
example : Mer497.stage 64 2 (fun x => x == 5) 6 = true := by decide
