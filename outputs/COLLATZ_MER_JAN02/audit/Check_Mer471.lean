import Mer471
#print Mer471.v
#check Mer471.octave
#print axioms Mer471.bern
#print axioms Mer471.ratio
#print axioms Mer471.rates
#print axioms Mer471.collect
#print axioms Mer471.price
#print axioms Mer471.octave
example : Mer471.v 0=0 ∧ Mer471.v 39999999=0 ∧ Mer471.v 40000000=1 := by decide
example : 813372*83≥67509805 ∧ 813371*83<67509805 := by decide
example : Mer463.index 40000000 ≥ 813372 := by decide
