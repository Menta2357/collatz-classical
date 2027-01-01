import Cube503
open Cube503 TerrasClock Mer329

#check Cube503.squeeze
#check Cube503.charge
#check Cube503.fusion
#check Cube503.highBlocks
#check Cube503.slowBlocks
#check Cube503.obstruction

#print axioms Cube503.leastOfFailure
#print axioms Cube503.stays
#print axioms Cube503.squeeze
#print axioms Cube503.charge
#print axioms Cube503.gap
#print axioms Cube503.fusion
#print axioms Cube503.peel
#print axioms Cube503.maximal
#print axioms Cube503.highPeak
#print axioms Cube503.highUpper
#print axioms Cube503.highBlocks
#print axioms Cube503.slowBlocks
#print axioms Cube503.offset
#print axioms Cube503.oddRun
#print axioms Cube503.reject
#print axioms Cube503.firstStretch
#print axioms Cube503.obstruction

-- The threshold at k=3 is 512 for the squared height. It is first met at t=3.
example : High 3 7 := ⟨3, by decide, by decide⟩
example : ¬ High 3 6 := by
  rintro ⟨t,h,e⟩
  rcases (show t=0 ∨ t=1 ∨ t=2 ∨ t=3 by omega) with rfl|rfl|rfl|rfl <;> revert e <;> decide
example : orbit 7 3 = 26 ∧ orbit 6 3 = 8 := by decide
example : ¬ Least 1 := fun h => h.2.1 ⟨0,rfl⟩
example : (2^7 : ℕ)∣127+1 ∧ oddCount 127 7 = 7 := by decide
example : orbit 3 5=1 ∧ orbit 4 2=1 := by decide
