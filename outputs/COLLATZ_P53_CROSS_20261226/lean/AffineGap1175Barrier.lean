import AffineGapClockBarrierV2
namespace AffineGap1175Barrier
open TerrasClock AffineGapUniversalLiftV2
open ShadowBurdaDyadicSignedCut19
set_option maxHeartbeats 600000
theorem firstCut (N w : Nat) (W : 0<w) :
    orbit (2^N*w) N=w ∧ orbit (9*(2^N*w)-1) N=3^(N+2)*w-1 := by
  refine ⟨SignedRationalShadowCycle41V2.evens N w,?_⟩
  have P : 0<9*(2^N*w) := Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) W)
  have E : 9*(2^N*w)-1+1=2^N*(9*w) := by
    calc
      _=9*(2^N*w) := by omega
      _=_ := by ac_rfl
  have A := oddBook (9*(2^N*w)-1) N (9*w) E
  have B : 3^N*(9*w)=3^(N+2)*w := by rw [Nat.pow_add,Nat.mul_assoc]
  rw [B] at A
  omega
theorem clock (N a c k l t0 : Nat) ( _C : 0<c)
    (F : ∀ t, orbit (X c a (t0+2^l*t)) k=
      orbit (X (3^(N+2)*c-1) (N+2+a) (t0+2^l*t)) k) :
    N+2≤k := by
  have H := (AffineGapClockBarrierV2.clockLower _ _ _ _ _ _ _ F).2
  omega
end AffineGap1175Barrier
