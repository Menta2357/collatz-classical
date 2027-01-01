import Mer455
open Mer455
#print axioms Mer455.empty
#print axioms Mer455.singleCap
#print axioms Mer455.singleAt
#print axioms Mer455.leaf
#print axioms Mer455.capAppend
#print axioms Mer455.high
#print axioms Mer455.low
#print axioms Mer455.append
#print axioms Mer455.packed
#check Mer455.append
#check Mer455.packed
example : Good 2 (2187*B+209) (1*B+310) := by
  exact Mer455.append (leaf (0,false)) (leaf (8,true))
example : At (2187*B+209) 1 2187 :=
  high (singleAt 2187) (singleCap (8,true) false)
example : At (1*B+310) 0 310 :=
  low 1 (singleAt 310) (by decide : 0<1)
example (e : Label) : Good 1 (price e false) (price e true) := by
  simpa using Mer455.append (leaf e) Mer455.empty
