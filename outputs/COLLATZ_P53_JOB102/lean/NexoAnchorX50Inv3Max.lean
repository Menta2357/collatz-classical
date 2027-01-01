import Job88Early75MaxDelta1021
namespace NexoAnchorX50Inv3Max
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown weights522)
open JointGate92V7Last22Guard (AvoidGate)
open Rest28Triple (Get)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 2000
def O : Prog := ⟨46140450457874951165,73786976294838206464⟩
def J : Prog := ⟨92593851063626905,148074416822550528⟩
theorem origin (w : Nat) : O.at (2290426741+2717908992*w) = Rest28Shadow34.a+Rest28Shadow34.ad*w := by
  dsimp [O,Prog.at,Rest28Shadow34.a,Rest28Shadow34.ad]
  omega
theorem checkJ : Q19Exact.checkLeaf J := by decide +kernel
theorem sepJ : Q19Exact.separate J := by decide +kernel
theorem gateJ : AvoidGate J.a J.d := by decide +kernel
theorem priceJ (w : Nat) : NewDown (O.at w) (J.at w) :=
  AutoRank.sound weights522 ⟨O.a,O.d,J.a,J.d⟩ (by decide +kernel) w
theorem paidJ (w : Nat) (get : Get (O.at w)) : Transfer (J.at w) :=
  Q19Exact.payExact checkJ sepJ (priceJ w) ⟨Q19Exact.notPhase w (by decide +kernel : Q19Exact.neq J 167),Q19Exact.notPhase w (by decide +kernel : Q19Exact.neq J 1021)⟩ gateJ get
theorem paid (w : Nat) (get : Get (O.at w)) : Transfer (O.at w) := by
  have Hx := shift_meet (xp O) 50 (xp J) 3 (by decide +kernel) w
  have Hy := shift_meet (yp J) 19 (yp O) 66 (by decide +kernel) w
  rw [xp_at,xp_at] at Hx
  rw [yp_at,yp_at] at Hy
  exact fun H => Hy (paidJ w get (Hx H))
#print axioms origin
#print axioms paid
end NexoAnchorX50Inv3Max

