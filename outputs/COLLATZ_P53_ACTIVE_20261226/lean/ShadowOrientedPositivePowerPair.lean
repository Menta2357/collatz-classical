import ShadowOrientedPositiveWeightedEquiv
namespace ShadowOrientedPositivePowerPair
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual
open CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 1500000

theorem component {a : Nat} {rev : Bool} (LM : WMin a rev)
    (d k : Nat) (hd : d%2=1) (twice : Bool)
    (bound : 4*(34*(27*(3^k*d)))≤ShadowOrientedPrice43NarrowDual.score a rev) :
    Converges (27*d+1) ↔
      Converges (if twice then 2*(27*(3^k*d))+1 else 27*(3^k*d)+1) := by
  have H := ShadowOrientedPositiveWeightedEquiv.chain LM d k hd bound
  cases twice
  · exact H
  · have D : (3^k*d)%2=1 := by rw [Nat.mul_mod,ShadowOrientedPositiveCompleteV2.powerOdd,hd]
    exact H.trans (ShadowOrientedPositiveWeightedEquiv.pair LM true (3^k*d) D bound)

theorem twoPowers {a : Nat} {rev : Bool} (LM : WMin a rev)
    (d i j : Nat) (hd : d%2=1) (tx ty : Bool)
    (bound : 4*(34*(27*(3^(max i j)*d)))≤ShadowOrientedPrice43NarrowDual.score a rev) :
    Converges (if tx then 2*(27*(3^i*d))+1 else 27*(3^i*d)+1) ↔
      Converges (if ty then 2*(27*(3^j*d))+1 else 27*(3^j*d)+1) := by
  have A := Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide : 0<(3:Nat)) (Nat.le_max_left i j))
  have B := Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide : 0<(3:Nat)) (Nat.le_max_right i j))
  have I : 4*(34*(27*(3^i*d)))≤ShadowOrientedPrice43NarrowDual.score a rev := by omega
  have J : 4*(34*(27*(3^j*d)))≤ShadowOrientedPrice43NarrowDual.score a rev := by omega
  exact (component LM d i hd tx I).symm.trans (component LM d j hd ty J)
end ShadowOrientedPositivePowerPair
