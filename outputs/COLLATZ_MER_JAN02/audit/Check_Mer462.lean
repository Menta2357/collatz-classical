import Mer462
open Mer422 Mer462
#print axioms Mer462.one
#print axioms Mer462.union
#print axioms Mer462.split
#print axioms Mer462.bound
#print axioms Mer462.octave
#check Mer462.split
#check Mer462.bound
#check Mer462.octave
example : count 2 (land 1 1 3 [2]) = 2 := by decide
example : count 2 (land 1 1 3 [2,2]) = 2 := by decide
example : count 2 (land 1 1 3 []) = 0 := by decide
