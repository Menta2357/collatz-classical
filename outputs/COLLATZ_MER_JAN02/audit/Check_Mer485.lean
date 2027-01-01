import Mer485
open Mer485
#print Mer485.F1
#print Mer485.F2
#print Mer485.failAt
#check Mer485.middle
#check Mer485.start
#check Mer485.physical
#print axioms Mer485.mem
#print axioms Mer485.size
#print axioms Mer485.reach
#print axioms Mer485.middle
#print axioms Mer485.start
#print axioms Mer485.budget
#print axioms Mer485.octave
#print axioms Mer485.physical
example : Mer471.v 39999999=0 ∧ Mer471.v 40000000=1 := by decide
example : 350000*(64*Mer471.v 40000000)=Mer483.third 40000000 := by decide
example : 560 ∈ J 1000 560 ∧ 1005 ∈ J 1000 560 ∧ 1006 ∉ J 1000 560 := by
  simp only [mem]; decide
example : Mer485.time 1000=2310 := by decide
