import Mer495
#print Mer495.next
#check Mer495.logs
#check Mer495.constants
#check Mer495.lengths
#check Mer495.three
#print axioms Mer495.logs
#print axioms Mer495.constants
#print axioms Mer495.cube
#print axioms Mer495.positive
#print axioms Mer495.lengths
#print axioms Mer495.three
example : Mer495.p 64 = 101 := by
  apply Nat.le_antisymm
  · have := (Nat.log2_lt (by decide : 3^64≠0)).mpr (by decide : 3^64<2^102)
    unfold Mer495.p
    omega
  · exact (Nat.le_log2 (by decide : 3^64≠0)).mpr (by decide)
example : Mer495.next 64 1 = 0 := by
  have := (Mer495.lengths (by decide : 64≤64) 1).2
  omega
example : 2*23^3 < 29^3 := by decide
example : 3^29 < 2^46 := by decide
