import K2Composite
namespace R370Live322Sync438
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit)
open K2Delayed (affine slope)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def V (t : Nat) := 1+2^257*(268591935800872+2^48*t)
def I (t : Nat) := K2Delayed.I (V t)
def base := I 0
def stride := K2Delayed.D*2^305

theorem origin_affine (t : Nat) : I t=base+stride*t := by
  unfold base I V stride K2Delayed.I
  have p : (2:Nat)^305=2^257*2^48 := by rw [←pow_add]
  rw [p]
  ring

theorem sync (t : Nat) : orbit (X (I t)) 438 = orbit (Y (I t)) 438 := by
  have cert : (3*stride)%2^438=0 ∧ (27*stride)%2^438=0 ∧
      orbit (X base) 438=orbit (Y base) 438 ∧ slope (X base) (3*stride) 438=slope (Y base) (27*stride) 438 := by
    decide +kernel
  obtain ⟨px,py,meet,sl⟩:=cert
  rw [origin_affine]
  have ax : X (base+stride*t)=X base+3*stride*t := by unfold X;ring
  have ay : Y (base+stride*t)=Y base+27*stride*t := by unfold Y;ring
  rw [ax,ay,affine _ _ _ _ px,affine _ _ _ _ py,meet,sl]

theorem transfer (t : Nat) : Transfer (I t) := R370GlobalSync160.direct 438 _ (sync t)
end R370Live322Sync438
