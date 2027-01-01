import Mer453
open Mer453
#print axioms Mer453.clock
#print axioms Mer453.even
#print axioms Mer453.odd
#print axioms Mer453.cyclic
#print axioms Mer453.mono
#print axioms Mer453.recurrence
#print axioms Mer453.start
#print axioms Mer453.zeroLevel
#check Mer453.recurrence
example : 5^(8%3) % (5^3-1) = 5^8 % (5^3-1) := cyclic (by decide) 3 8
example : e 8 [true,true] = 5 := by decide
example : e 7 [true,true] = 15 := by decide
example : h 7 0 = 1 := by decide
example : S 2 8 2 = 39 := by decide
