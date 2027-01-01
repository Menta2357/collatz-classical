import Mer478
open Mer478
#print Mer478.A
#print Mer478.p
#check Mer478.octave
#check Mer478.progression
#print axioms Mer478.book
#print axioms Mer478.first
#print axioms Mer478.lin
#print axioms Mer478.progression
#print axioms Mer478.octave
example : P 0 0 1 1=1 ∧ S 0 0 1 1=0 := by decide
example : P 3 3 8 1=64 ∧ S 3 3 8 1=48 := by decide
example : P 3 2 7 3=32 ∧ S 3 2 7 3=16 := by decide
example : P 0 1 1 1 ≠ 2 ∧ 4*S 0 1 1 1 ≠ 2 := by decide
