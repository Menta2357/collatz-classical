import Mer459
open Mer459
#print axioms Mer459.good
#check Mer459.good
example : Mer455.Good 6561 F0 F1 := Mer459.good
example : node_0_0.x = 2187 ∧ node_0_0.y = 1 := by decide
example : node_0_1.x = 1 ∧ node_0_1.y = 2187 := by decide
example : node_0_16.x = 209 ∧ node_0_16.y = 310 := by decide
example : node_1_0.x = (2187*Mer455.B+1)*Mer455.B+2187 := by decide
