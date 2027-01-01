import Job89AnchorX50Inv3MaxDelta1021
namespace NexoOddRest28Anchor33
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown weights522)
open JointGate92V7Last22Guard (AvoidGate)
open Rest28Triple (Get)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 2000
def O : Prog := ⟨10976344567366118397,9444732965739290427392⟩
def J : Prog := ⟨440045857980172153,378642962217034579968⟩
theorem origin_zero : O.at 0 = JointGate92V7Last22Guard.edge22 60 := by decide +kernel
theorem checkJ : Q19Exact.checkLeaf J := by decide +kernel
theorem sepJ : Q19Exact.separate J := by decide +kernel
theorem gateJ : AvoidGate J.a J.d := by decide +kernel
theorem priceJ (w : Nat) : NewDown (O.at w) (J.at w) :=
  AutoRank.sound weights522 ⟨O.a,O.d,J.a,J.d⟩ (by decide +kernel) w
theorem paidJ (w : Nat) (get : Get (O.at w)) : Transfer (J.at w) :=
  Q19Exact.payExact checkJ sepJ (priceJ w) ⟨Q19Exact.notPhase w (by decide +kernel : Q19Exact.neq J 167),Q19Exact.notPhase w (by decide +kernel : Q19Exact.neq J 1021)⟩ gateJ get
theorem paid (w : Nat) (get : Get (O.at w)) : Transfer (O.at w) := by
  have Hx := shift_meet (xp O) 33 (xp J) 3 (by decide +kernel) w
  have Hy := shift_meet (yp J) 43 (yp O) 73 (by decide +kernel) w
  rw [xp_at,xp_at] at Hx
  rw [yp_at,yp_at] at Hy
  exact fun H => Hy (paidJ w get (Hx H))
#print axioms paid
end NexoOddRest28Anchor33
