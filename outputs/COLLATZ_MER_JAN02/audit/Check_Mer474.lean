import Mer474
open Mer474
#print Mer474.tag
#check Mer474.histogram
#check Mer474.multiplicity
#print axioms Mer474.locate
#print axioms Mer474.unique
#print axioms Mer474.two
#print axioms Mer474.inject
#print axioms Mer474.cancel
#print axioms Mer474.label
#print axioms Mer474.histogram
#print axioms Mer474.multiplicity
example : hist 0 0 0=1 := by decide
example : hist 2 1 2=1 := by decide
example : fiber 2 5=1 ∧ fiber 2 8=0 := by decide
example : Band 1 3 ∧ Band 1 8 ∧ ¬Band 1 9 := by unfold Band; decide
