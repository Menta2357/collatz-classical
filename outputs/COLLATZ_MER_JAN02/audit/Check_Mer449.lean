import Mer449
open Mer449 TerrasClock
#print axioms Mer449.lengthTrace
#print axioms Mer449.snoc
#print axioms Mer449.tracks
#print axioms Mer449.lastBit
#print axioms Mer449.physical
#print axioms Mer449.residue
#print axioms Mer449.cap
#print axioms Mer449.exactCost
#print axioms Mer449.dominates
#print axioms Mer449.dominates48
#check Mer449.dominates48
example : trace 3 4 = [true,true,false,false] := by decide
example : (readWord (trace 127 7)).q = 7 := by decide
example : 2^7*orbit 127 7%6561 ≠ (readWord (trace 127 7)).A%6561 := by decide
example : cost (fun _ _ => 1) (trace 127 7) = 3072 := by decide
example : (readWord (trace 255 8)).q = 8 := by decide
example : cost (fun _ d => if d then 7 else 9) (trace 255 8) = 7 := by decide
example : cost (fun _ d => if d then 7 else 9) (trace 255 9) = 9 := by decide
