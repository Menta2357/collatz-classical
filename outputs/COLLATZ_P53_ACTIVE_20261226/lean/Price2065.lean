import Level35

namespace Full2065
open P53Balance (NewDown weights522)

theorem weight_a (t : Nat) : AutoRank.wt weights522 (a t) = 1 := by
  have hi : AutoRank.high weights522 2065 463856467968 = 1 := by decide +kernel
  have lo : AutoRank.low weights522 2065 463856467968 = 1 := by decide +kernel
  have hu := AutoRank.upper weights522 2065 463856467968 t
  have hl := AutoRank.lower weights522 2065 463856467968 t
  rw [hi] at hu
  rw [lo] at hl
  change AutoRank.wt weights522 (a t) ≤ 1 at hu
  change 1 ≤ AutoRank.wt weights522 (a t) at hl
  omega

theorem weight_c (t : Nat) : AutoRank.wt weights522 (c t) = 1 := by
  have hi : AutoRank.high weights522 3921 880602513408 = 1 := by decide +kernel
  have lo : AutoRank.low weights522 3921 880602513408 = 1 := by decide +kernel
  have hu := AutoRank.upper weights522 3921 880602513408 t
  have hl := AutoRank.lower weights522 3921 880602513408 t
  rw [hi] at hu
  rw [lo] at hl
  change AutoRank.wt weights522 (c t) ≤ 1 at hu
  change 1 ≤ AutoRank.wt weights522 (c t) at hl
  omega

theorem c_not_priced (t : Nat) : ¬NewDown (a t) (c t) := by
  intro down
  unfold NewDown P53Balance.newRank AutoRank.rank at down
  rw [weight_a t, weight_c t] at down
  unfold a c at down
  omega

#print axioms c_not_priced
end Full2065
