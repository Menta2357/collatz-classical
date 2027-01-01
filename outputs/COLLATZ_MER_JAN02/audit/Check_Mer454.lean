import Mer454
open Mer453 Mer454
#print axioms Mer454.room
#print axioms Mer454.packed
#print axioms Mer454.fits
#print axioms Mer454.bound
#print axioms Mer454.finalBound
#print axioms Mer454.exactRec
#print axioms Mer454.finalFalse
#print axioms Mer454.finalTrue
#print axioms Mer454.byBit
#check Mer454.exactRec
#check Mer454.byBit
example : finalSum (2^61) 8 47 false = U0 (2^61) ∧ finalSum (2^61) 8 47 true = U1 (2^61) :=
  byBit (by decide)
example (B t k : Nat) (hb : 2^48+1<B) (ht : t≤48) :
    S B k t ≤ 2^t*B^6560 ∧ 2^t*B^6560 < N B :=
  bound (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) ht) 1) hb) k
example : h 7 47 = 779 := by decide
example : finalSum 4 8 1 true = 4^2 + 4^5 := by decide
