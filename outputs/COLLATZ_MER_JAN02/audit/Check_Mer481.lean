import Mer481
open Mer481 Mer480
#print Mer481.Good
#check Mer481.transport
#check Mer481.filtered
#check Mer481.member
#print axioms Mer481.localEnergy
#print axioms Mer481.one
#print axioms Mer481.disjoint
#print axioms Mer481.flatten
#print axioms Mer481.clean
#print axioms Mer481.prune
#print axioms Mer481.transport
#print axioms Mer481.filtered
#print axioms Mer481.quadratic
#print axioms Mer481.member
example : countHit 3 3 ([2,2].flatMap (band (fun x => decide (x=5)))) = 2 := by decide
example : countHit 3 3 ([0,2].flatMap (band (fun _ => true))) = 4 := by decide
example : countHit 3 3 ([].flatMap (band (fun _ => true))) = 0 := by decide
example : 0 ∉ [0].flatMap (band (fun _ => true)) := by decide
