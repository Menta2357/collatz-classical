import Mer496
#check Mer496.powers
#check Mer496.geometry
#check Mer496.telescope
#check Mer496.physical
#print axioms Mer496.powers
#print axioms Mer496.geometry
#print axioms Mer496.telescope
#print axioms Mer496.physical
example : Mer494.bad 64 0 1 = false := by decide
example : Mer494.bad 64 2 6 = false ∧ TerrasClock.orbit 6 2 = 5 := by decide
example : Mer494.bad 64 2 7 = true := by decide
example : Mer494.outside 64 64 31 = false ∧ Mer494.outside 64 64 33 = false := by decide
