import ShadowBurdaDyadicInverseBankV2
namespace ShadowBurdaDyadicInverseTerminalV2
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
set_option maxHeartbeats 500000
set_option maxRecDepth 32768
theorem terminal (w : Nat) :
    Converges (X (4096+32768*w)) ↔ Converges (Y (4096+32768*w)) := by
  have E := meet_sound ⟨12290,98304⟩ 15 ⟨821,6561⟩ 0 (by decide +kernel) w
  have F := meet_sound ⟨110612,884736⟩ 15 ⟨821,6561⟩ 0 (by decide +kernel) w
  change orbit (12290+98304*w) 15=821+6561*w at E
  change orbit (110612+884736*w) 15=821+6561*w at F
  have L := converges_shift (X (4096+32768*w)) 15
  have R := converges_shift (Y (4096+32768*w)) 15
  rw [show X (4096+32768*w)=12290+98304*w by unfold X; omega,E] at L
  rw [show Y (4096+32768*w)=110612+884736*w by unfold Y; omega,F] at R
  rw [show X (4096+32768*w)=12290+98304*w by unfold X; omega, show Y (4096+32768*w)=110612+884736*w by unfold Y; omega]
  exact L.symm.trans R
end ShadowBurdaDyadicInverseTerminalV2
