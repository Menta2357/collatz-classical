import Mer491
#print Mer491.triple
#print Mer491.Bound
#print Mer491.P
#check Mer491.union
#check Mer491.scaled
#check Mer491.octave
#print axioms Mer491.covered
#print axioms Mer491.arm
#print axioms Mer491.union
#print axioms Mer491.scaled
#print axioms Mer491.growth
#print axioms Mer491.absorb
#print axioms Mer491.octave
example : Mer490.b 20403552179 = 4 ∧ Mer490.b 20403552180 = 5 := by decide
example : Mer490.b 24484262615 = 5 ∧ 24484262615+7=24484262622 := by decide
example : 165*24484262622^2 < 2^77 := by decide
example : Mer472.layer Mer491.P 0 = 1 := by
  have lvl : Nat.log2 1 = 0 := Mer472.level 0 0 (by decide)
  have p : Mer491.P 1 = true := by
    unfold Mer491.P Mer491.triple
    rw [lvl]
    decide
  simp [Mer472.layer, Mer422.count, List.range_succ, p]
