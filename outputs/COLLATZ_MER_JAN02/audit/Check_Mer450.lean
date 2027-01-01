import Mer450
open Mer450 Mer449 TerrasClock
#print axioms Mer450.tick
#print axioms Mer450.initial
#print axioms Mer450.concat
#print axioms Mer450.slice
#print axioms Mer450.window
#print axioms Mer450.partialBound
#print axioms Mer450.bound
#print axioms Mer450.indicator
#check Mer450.bound
#check Mer450.indicator
example (z : Nat) : ((trace z 95).drop 47).take 48 = trace (orbit z 47) 48 :=
  Mer450.slice z 47 48 95 (by decide)
example (z : Nat) : ((trace z 95).drop 0).take 48 = trace (orbit z 0) 48 :=
  Mer450.slice z 0 48 95 (by decide)
example (f : Table) (hf : Bounded f) (z : Nat) :
    actual f z 47 ≤ 47*3072 := partialBound hf z 0 47 (by decide)
example : actual (fun _ d => if d then 2 else 1) 1 48 = 72 := by decide
