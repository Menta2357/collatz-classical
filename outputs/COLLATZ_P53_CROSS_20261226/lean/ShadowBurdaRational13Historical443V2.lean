import ShadowBurdaRational13HistoricalV4
namespace ShadowBurdaRational13Historical443V2
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown)
open Rest28Triple (Get)
open JointGate92V7Last22Guard (AvoidGate)
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
def b : Prog := ⟨3266781,4718592⟩
theorem pay443 (a l : Nat) (L3 : l%3=2) (size : 2^56*(472+6144*l)<a)
    (get : Get a) : Transfer (242107+3145728*l) := by
  let t:=l/3
  have E : l=2+3*t := by unfold t; omega
  have O : 242107+3145728*l=Base0A11443.a (118+1536*l) := by unfold Base0A11443.a; omega
  have B : Base0A11443.b (118+1536*l)=b.at t := by simp only [Base0A11443.b,b,Prog.at]; omega
  rw [O]
  apply Base0A11443.transferViaB
  rw [B]
  apply Q19Exact.payExact (p:=b) (w:=t) (by decide +kernel) (by decide +kernel)
    _ (by simp only [b,Prog.at]; omega) (by decide +kernel) get
  exact ShadowBurdaRational13HistoricalV4.price a l _ size (by simp only [b,Prog.at]; omega)
end ShadowBurdaRational13Historical443V2
