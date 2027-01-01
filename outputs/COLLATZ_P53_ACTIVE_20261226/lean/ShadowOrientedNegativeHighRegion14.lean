import ShadowOrientedNegativeHighFour
namespace ShadowOrientedNegativeHighRegion14
open ShadowOrientedPrice43NarrowDual
open CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 1500000
/-- A more economical convergent region, for n+1 divisible by 27*2^24.
Two strict fourfold transports, from a source already in Region68. -/
theorem region {a w : Nat} {rev : Bool} (LM : WMin a rev) (wp : 0<w)
    (B : 14*(452984832*w)≤ShadowOrientedPrice43NarrowDual.score a rev) :
    Converges (452984832*w-1) := by
  let V:=28311552*w
  have E : 452984832*w=16*V := by unfold V; omega
  rw [E] at B ⊢
  have P : 0<V := by unfold V; omega
  have R : 68*(V-1+1)≤ShadowOrientedPrice43NarrowDual.score a rev := by omega
  have C:=ShadowOrientedRegion68V2.region (n:=V-1) LM (by unfold V; omega) R
  have B1 : 54*V≤ShadowOrientedPrice43NarrowDual.score a rev := by omega
  have L := ShadowOrientedNegativeHighFour.four LM wp B1 C
  have V4 : 28311552*(4*w)=4*V := by unfold V; omega
  have B2 : 54*(28311552*(4*w))≤ShadowOrientedPrice43NarrowDual.score a rev := by rw [V4]; omega
  have C4 : Converges (28311552*(4*w)-1) := by rw [V4]; exact L
  have N:=ShadowOrientedNegativeHighFour.four LM (w:=4*w) (by omega) B2 C4
  rw [V4] at N
  rw [show 4*(4*V)=16*V by omega] at N
  exact N
end ShadowOrientedNegativeHighRegion14
