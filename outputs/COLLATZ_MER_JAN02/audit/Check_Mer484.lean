import Mer484
open Mer484
#print Mer484.stage
#print Mer484.Reach
#check Mer484.step
#check Mer484.iterate
#print axioms Mer484.union
#print axioms Mer484.firstFail
#print axioms Mer484.root
#print axioms Mer484.transport
#print axioms Mer484.step
#print axioms Mer484.iterate
example : (Mer481.band (stage 1 (fun _ => false)) 1).length = 2 := by decide
example : (Mer481.band (stage 0 (fun x => decide (x=2))) 1).length = 1 := by decide
example : Mer480.countHit 1 1 ([].flatMap (Mer481.band (fun _ => true))) = 0 := by decide
example : Mer480.countHit 1 0 ([1,1].flatMap (Mer481.band (fun _ => true))) = 2 := by decide
