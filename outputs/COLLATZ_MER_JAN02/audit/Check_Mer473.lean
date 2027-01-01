import Mer473
#print Mer473.Success
#print Mer473.bad
#print Mer472.first
#check Mer473.density
#check Mer473.terminal
#print axioms Mer473.localBound
#print axioms Mer473.finite
#print axioms Mer473.density
#print axioms Mer473.power
#print axioms Mer473.terminal
example : Mer472.first Mer473.bad 0 = 0 := by decide
example : Mer473.bad 1 = true := by
  apply decide_eq_true
  intro h
  have p := h.2.1
  rw [show Nat.log2 1 = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((Nat.log2_lt (by decide : 1 ≠ 0)).mpr (by decide : 1<2^1)))] at p
  exact (by decide : ¬ 100*Mer470.time 0 ≤ 179*0) p
example : 100*Mer470.time 44 > 179*44 := by decide
example : 100*Mer470.time 45 ≤ 179*45 := by decide
example : 1260 ≤ 2^11 := by decide
