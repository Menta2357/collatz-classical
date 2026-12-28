import Job101Phase1021Shadow39Delta
namespace NexoPhase1021SignedGap6Direct
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def O : Prog := ⟨15167171581,17179869184⟩
theorem whole (u : Nat) : Transfer (O.at u) := by
  have H := shift_meet (xp O) 34 (yp O) 34 (by decide +kernel) u
  rw [xp_at,yp_at] at H
  exact H
#print axioms whole
end NexoPhase1021SignedGap6Direct
