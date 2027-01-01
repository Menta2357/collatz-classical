import Mer501
#print Mer501.P
#print Mer491.triple
#print Mer501.f
#check Mer501.budget
#check Mer501.scaled
#check Mer501.strong
#check Mer501.octave
#print axioms Mer501.upper
#print axioms Mer501.lower
#print axioms Mer501.budget
#print axioms Mer501.scaled
#print axioms Mer501.absorb
#print axioms Mer501.strong
#print axioms Mer501.octave
private theorem checkN (k a : Nat) (lo : 32^a ≤ k) (hi : k < 32^(a+1)) :
    Mer501.n k = a := by
  have pos := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0<32)) lo
  have u := Mer501.upper k
  have l := Mer501.lower pos
  have h1 := (Nat.pow_lt_pow_iff_right (by decide : 1<32)).mp (Nat.lt_of_le_of_lt lo u)
  have h2 := (Nat.pow_lt_pow_iff_right (by decide : 1<32)).mp (Nat.lt_of_le_of_lt l hi)
  omega
example : Mer501.v 0 = 0 := by simp [Mer501.v,Mer501.n,Nat.log2]
example : Mer501.n 32 = 1 := checkN _ _ (by decide) (by decide)
example : Mer501.n (32^38-1) = 37 := checkN _ _ (by decide) (by decide)
example : Mer501.n (32^38) = 38 := checkN _ _ (by decide) (by decide)
example : Mer501.v (32^39) = 1 := by
  rw [Mer501.v,checkN (32^39) 39 (by decide) (by decide)]
