import Mer467
#print Mer467.Bound
#print axioms Mer467.budget
#print axioms Mer467.ternary
#print axioms Mer467.groups
#print axioms Mer467.saving
#print axioms Mer467.tail
#print axioms Mer467.reduce
#print axioms Mer467.arms
example : Mer467.up (Mer465.Q 321551)+(6*321551+24)/25+321598/625 ≤
    321551+4*(Mer466.u 321551/11) := by decide
example : 3^41 < 2^65 ∧ 2^180 < 84375^11 := by decide
