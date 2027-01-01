import Mer424
open Mer424 Mer422
#check Mer424.progression
#check Mer424.ofSeven
#print Mer424.Dense
#print axioms Mer424.addCount
#print axioms Mer424.splitCount
#print axioms Mer424.blocks
#print axioms Mer424.cellZero
#print axioms Mer424.cellChild
#print axioms Mer424.descend
#print axioms Mer424.adaptive
#print axioms Mer424.progression
#print axioms Mer424.pack
#print axioms Mer424.ofSeven
example : count 128 (fun i => decide (i < 7)) = 7 := by decide
example : 7*count 1 (fun _ => false) ≤ count 128 (fun _ => false) :=
  adaptive (k:=0) (G:=fun _ => false) (H:=fun _ => false) (by intro i hi h; contradiction)
example : count 256 (fun i => decide (i%128 < 7)) = 14 := by decide
