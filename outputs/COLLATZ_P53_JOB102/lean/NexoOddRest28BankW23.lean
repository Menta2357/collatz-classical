import Job90OddRest28Anchor33Delta1021
namespace NexoOddRest28AnchorW2
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown weights522)
open JointGate92V7Last22Guard (AvoidGate)
open Rest28Triple (Get)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 2000
def O : Prog := ⟨34323005035654769661,590295810358705651712⟩
def J : Prog := ⟨454035109643197,7808611824626688⟩
theorem origin_witness : O.at 0 = 34323005035654769661 := by decide +kernel
theorem checkJ : Q19Exact.checkLeaf J := by decide +kernel
theorem sepJ : Q19Exact.separate J := by decide +kernel
theorem gateJ : AvoidGate J.a J.d := by decide +kernel
theorem priceJ (w : Nat) : NewDown (O.at w) (J.at w) :=
  AutoRank.sound weights522 ⟨O.a,O.d,J.a,J.d⟩ (by decide +kernel) w
theorem paidJ (w : Nat) (get : Get (O.at w)) : Transfer (J.at w) :=
  Q19Exact.payExact checkJ sepJ (priceJ w) ⟨Q19Exact.notPhase w (by decide +kernel : Q19Exact.neq J 167),Q19Exact.notPhase w (by decide +kernel : Q19Exact.neq J 1021)⟩ gateJ get
theorem paid (w : Nat) (get : Get (O.at w)) : Transfer (O.at w) := by
  have Hx := shift_meet (xp O) 60 (xp J) 1 (by decide +kernel) w
  have Hy := shift_meet (yp J) 2 (yp O) 61 (by decide +kernel) w
  rw [xp_at,xp_at] at Hx
  rw [yp_at,yp_at] at Hy
  exact fun H => Hy (paidJ w get (Hx H))
#print axioms paid
end NexoOddRest28AnchorW2

namespace NexoOddRest28AnchorW3
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown weights522)
open JointGate92V7Last22Guard (AvoidGate)
open Rest28Triple (Get)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 2000
def O : Prog := ⟨2185318094738910205,2305843009213693952⟩
def J : Prog := ⟨58406826307672659,61628086298345472⟩
theorem origin_witness : O.at 19 = 45996335269799095293 := by decide +kernel
theorem checkJ : Q19Exact.checkLeaf J := by decide +kernel
theorem sepJ : Q19Exact.separate J := by decide +kernel
theorem gateJ : AvoidGate J.a J.d := by decide +kernel
theorem priceJ (w : Nat) : NewDown (O.at w) (J.at w) :=
  AutoRank.sound weights522 ⟨O.a,O.d,J.a,J.d⟩ (by decide +kernel) w
theorem paidJ (w : Nat) (get : Get (O.at w)) : Transfer (J.at w) :=
  Q19Exact.payExact checkJ sepJ (priceJ w) ⟨Q19Exact.notPhase w (by decide +kernel : Q19Exact.neq J 167),Q19Exact.notPhase w (by decide +kernel : Q19Exact.neq J 1021)⟩ gateJ get
theorem paid (w : Nat) (get : Get (O.at w)) : Transfer (O.at w) := by
  have Hx := shift_meet (xp O) 61 (xp J) 32 (by decide +kernel) w
  have Hy := shift_meet (yp J) 7 (yp O) 36 (by decide +kernel) w
  rw [xp_at,xp_at] at Hx
  rw [yp_at,yp_at] at Hy
  exact fun H => Hy (paidJ w get (Hx H))
#print axioms paid
end NexoOddRest28AnchorW3

