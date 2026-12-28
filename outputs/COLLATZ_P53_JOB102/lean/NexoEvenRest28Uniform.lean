import Job98WholeOddRest28Delta1021
namespace NexoEvenRest28Uniform
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open NexoPaletteHistoricalBridge63 (Good payLeaf)
open Rest28Triple (Get)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def O : Prog := ⟨5139679450293955581,11673330234144325632⟩
def J : Prog := ⟨274735623754855585,623984373770747904⟩
theorem paid (w : Nat) (get : Get (O.at w)) : Transfer (O.at w) := by
  have Hx := shift_meet (xp O) 28 (xp J) 0 (by decide +kernel) w
  have Hy := shift_meet (yp J) 29 (yp O) 57 (by decide +kernel) w
  rw [xp_at,xp_at] at Hx
  rw [yp_at,yp_at] at Hy
  exact fun H => Hy (payLeaf O J (by decide +kernel) w get (Hx H))
#print axioms paid
end NexoEvenRest28Uniform
