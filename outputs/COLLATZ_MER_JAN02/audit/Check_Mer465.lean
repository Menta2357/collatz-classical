import Mer465
open Mer465 TerrasClock
#print axioms Mer465.error
#print axioms Mer465.clock
#print axioms Mer465.arms
#print axioms Mer465.band
example : orbit 47 0 < H 0 0 := by decide
example : orbit 101 0 < H 0 1 := by decide
example : 2^t 400 ≤ 3^200 := clock (by decide)
example : t 800 = 632 ∧ Q 1000 = 501 := by decide
example : oddCount 14 2 = 1 ∧ orbit 14 2 = 11 := by decide
