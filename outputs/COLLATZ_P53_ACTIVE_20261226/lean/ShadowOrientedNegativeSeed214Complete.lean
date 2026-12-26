import ShadowOrientedNegativeSeed214Batch16
namespace ShadowOrientedNegativeSeed214Complete
open ShadowOrientedNegativeSeed214 ShadowOrientedPrice43NarrowDual
set_option maxHeartbeats 1500000
/-- Uniform tails, eligible seed and orientation only. -/
theorem exclude {r h c : Nat} (rp : 0<r) (rh : r≤8192) (hh : 214≤h)
    (cp : 0<c) (rev : Bool) (eligible : if rev then r∉badR else r∉badF) :
    ¬WMin (2^h*c-r) rev :=
  sound (ShadowOrientedNegativeSeed214Batch16.covered r rp rh) hh cp rev eligible
end ShadowOrientedNegativeSeed214Complete
