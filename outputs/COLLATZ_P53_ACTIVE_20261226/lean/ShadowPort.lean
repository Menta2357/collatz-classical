import Rest28Auto
import K16Iff
namespace ShadowPort
open PartitionK17 Phase85Unweighted CentralBridge
open CollatzResidualBase0Rank0P53K17J22Mature (Cut)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open GapSkewFast103 Frontier2047HostPartition
open P53Balance (NewDown weights522)
open RebaseJointLast22GuardNo1873 (Delta)
open JointGate92V7Last22Guard (AvoidGate gateRows)
set_option maxHeartbeats 0
set_option maxRecDepth 32768



open Rest28Shadow34 (a ad m)


def W (u : Nat) := 182028237709+274877906944*u
def Extra (i : Nat) := ∃ u, i=a+ad*W u

theorem corridor (u : Nat) : (m (W u)+8)%2^38=0 := by
  unfold m W
  omega

theorem fresh (u : Nat) : LiveNow (a+ad*W u) ∧ ¬K17FirstTwo.Candidate (a+ad*W u) :=
  Rest28Mixed.fresh _

theorem bridge (u : Nat) (get : Rest28Triple.Get (a+ad*W u)) :
    Converges (m (W u)) → Converges (3*m (W u)-2) := by
  rw [show a+ad*W u=36505087086134539528872574118046629981181+55125743441192031081066686403946450255872*u by unfold a ad W; omega] at get
  have p : Transfer ((⟨75270358399674403438723106746285424587,113664554643482446027941506314200416256⟩ : Prog).at u) :=
    Rest28Triple.pay (a:=36505087086134539528872574118046629981181) (d:=55125743441192031081066686403946450255872)
      (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have e := shift_meet ⟨3528298049984737661190145628732129272,5328025998913239657559758108478144512⟩ 6 (xp ⟨75270358399674403438723106746285424587,113664554643482446027941506314200416256⟩) 12 (by decide +kernel) u
  have f := shift_meet (yp ⟨75270358399674403438723106746285424587,113664554643482446027941506314200416256⟩) 44 ⟨10584894149954212983570436886196387814,15984077996739718972679274325434433536⟩ 38 (by decide +kernel) u
  rw [xp_at] at e
  rw [yp_at] at f
  rw [show 3*m (W u)-2=(⟨10584894149954212983570436886196387814,15984077996739718972679274325434433536⟩ : Prog).at u by dsimp only [m,W,Prog.at]; omega,
      show m (W u)=(⟨3528298049984737661190145628732129272,5328025998913239657559758108478144512⟩ : Prog).at u by dsimp only [m,W,Prog.at]; omega]
  exact fun h => f (p (e h))

theorem transfer (u : Nat) (get : Rest28Triple.Get (a+ad*W u)) :
    Transfer (a+ad*W u) := Rest28Triple.route _ (bridge u get) get

end ShadowPort
