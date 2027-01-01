import Mer479
open Mer479
#print Mer479.sources
#print Mer479.charge
#check Mer479.localFiber
#print axioms Mer479.locate
#print axioms Mer479.same
#print axioms Mer479.spread
#print axioms Mer479.distance
#print axioms Mer479.increment
#print axioms Mer479.insertion
#print axioms Mer479.member
#print axioms Mer479.localFiber
example : sources 1 1 2 = [] := by decide
example : sources 3 3 5 = [12,13] := by decide
example : 6*(sources 1 1 5).length^2 < 2*M 1 1*((sources 1 1 5).map (charge 1)).sum := by decide
example : sources 3 0 9 = [9] := by decide
