import ShadowBurdaRational13Historical891
namespace ShadowBurdaRational13Historical1019
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown)
open Rest28Triple (Get)
open JointGate92V7Last22Guard (AvoidGate)
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
def p : Prog := ⟨11025403,15925248⟩
theorem pay1019 (a l : Nat) (L3 : l%3=2) (size : 2^56*(472+6144*l)<a)
    (get : Get a) : Transfer (408571+5308416*l) := by
  let t:=l/3
  have E : l=2+3*t := by unfold t; omega
  have B : 408571+5308416*l=p.at t := by simp only [p,Prog.at]; omega
  rw [B]
  apply Q19Exact.payExact (p:=p) (w:=t) (by decide +kernel) (by decide +kernel)
    _ (by simp only [p,Prog.at]; omega) (by decide +kernel) get
  exact ShadowBurdaRational13HistoricalV4.price a l _ size (by simp only [p,Prog.at]; omega)
end ShadowBurdaRational13Historical1019
