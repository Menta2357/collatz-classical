import Mer500
#print Mer499.Budget
#check Mer500.algebra
#print axioms Mer500.algebra
#check Mer500.liftIH
#print axioms Mer500.liftIH
#check Mer500.invariant
#print axioms Mer500.invariant
#check Mer500.height
#print axioms Mer500.height
example : 2*1*1*(72+96)+1*96 ≤ 2*1*1*96+3*1*96 :=
  Mer500.algebra (u:=48) (g:=72) (by decide) (by decide) (by decide) (by decide) (by decide)
example : Mer498.time 0 32768 = 0 := by decide
example : 64*1*(4+4) ≤ 64*1*(4+2+6)+12*4 ∧
    2*1*1*(5+2)+3*1*2 ≤ 2*1*1*4+6*1*2 ∧
    ¬ (2*1*1*(5+4)+1*4 ≤ 2*1*1*4+3*1*4) := by decide
