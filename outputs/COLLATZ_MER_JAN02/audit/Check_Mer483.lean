import Mer483
open Mer483
#print Mer483.Geo
#check Mer483.geometry
#check Mer483.chain
#check Mer483.terminal
#print axioms Mer483.powers
#print axioms Mer483.geometry
#print axioms Mer483.next
#print axioms Mer483.chain
#print axioms Mer483.terminal
example : Geo 0 0 0 := by unfold Geo; decide
example : second 1000=750 ∧ third 1000=560 := by decide
example : Geo 1005 1000 810 ∧ Geo 810 750 664 ∧ Geo 664 560 555 := by unfold Geo; decide
example : Mer482.bad 2 14=false ∧ (TerrasClock.orbit 14 2)=11 := by decide
