import Mer464
open Mer464
#print axioms Mer464.member
#print axioms Mer464.charge
#print axioms Mer464.block
#print axioms Mer464.cover
#print axioms Mer464.lengthBound
#print axioms Mer464.twice
#print axioms Mer464.transport
#check Mer464.lengthBound
#check Mer464.twice
#check Mer464.transport
example : (E 1 0).length=0 := by decide
example : (E 0 5).length=5 := by decide
example : (E 1 256).length=93 := by decide +kernel
example : (E 1 257).length=93 := by decide +kernel
example : TerrasClock.oddCount 7 8 = 5 := by decide
example : heavy 1 7 = true := by decide
