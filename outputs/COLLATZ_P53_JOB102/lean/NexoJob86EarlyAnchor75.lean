import Job86V83FiveDelta1021
namespace NexoJob86EarlyAnchor75
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown weights522)
open JointGate92V7Last22Guard (AvoidGate)
open Rest28Triple (Get)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 2000
def O : Prog := ⟨223037465953455034198871960461369696244296701,903180180540490237232196590042258640992206848⟩
def J : Prog := ⟨32819318088292554586882396885185527425,132900351559704721009002057564294217728⟩
theorem origin (v : Nat) : O.at v = Q19Second.org (32367+2^17*v) := by
  dsimp [O,Prog.at,Q19Second.org,Q19Second.u,Q19Mask.org,Q19Mask.w,Rest28Shadow34.a,Rest28Shadow34.ad]
  omega
theorem checkJ : Q19Exact.checkLeaf J := by decide +kernel
theorem sepJ : Q19Exact.separate J := by decide +kernel
theorem gateJ : AvoidGate J.a J.d := by decide +kernel
theorem priceJ (v : Nat) : NewDown (O.at v) (J.at v) :=
  AutoRank.sound weights522 ⟨O.a,O.d,J.a,J.d⟩ (by decide +kernel) v
theorem paidJ (v : Nat) (get : Get (O.at v)) : Transfer (J.at v) :=
  Q19Exact.payExact checkJ sepJ (priceJ v) ⟨Q19Exact.notPhase v (by decide +kernel : Q19Exact.neq J 167),Q19Exact.notPhase v (by decide +kernel : Q19Exact.neq J 1021)⟩ gateJ get
theorem paid (v : Nat) (get : Get (O.at v)) : Transfer (O.at v) := by
  have Hx := shift_meet (xp O) 75 (xp J) 0 (by decide +kernel) v
  have Hy := shift_meet (yp J) 30 (yp O) 105 (by decide +kernel) v
  rw [xp_at,xp_at] at Hx
  rw [yp_at,yp_at] at Hy
  exact fun H => Hy (paidJ v get (Hx H))
#print axioms origin
#print axioms checkJ
#print axioms paidJ
#print axioms paid
end NexoJob86EarlyAnchor75
