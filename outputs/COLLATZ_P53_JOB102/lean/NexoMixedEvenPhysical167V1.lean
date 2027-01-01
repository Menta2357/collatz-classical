import NexoMixedEvenCut167V1
namespace MixedEvenPhysical167
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open MixedEvenCut167
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
def W : Prog := ⟨3038509016765479197867690650968174143389354772868314054197530745404630532022984690448283,4875350274935449109714542574119395952027187289753292590336100207677256789954114433254464⟩
def Z : Prog := ⟨3038509016765479197867690650968174143389354772868314054197530745404630532022984690448277,4875350274935449109714542574119395952027187289753292590336100207677256789954114433254464⟩
theorem bridge (t : Nat) (pay : Transfer (S.at t)) : Converges (W.at t) → Converges (Z.at t) := by
  have L := shift_meet W 0 (xp S) 11 (by decide +kernel) t
  rw [xp_at] at L
  have R := shift_meet (yp S) 11 Z 0 (by decide +kernel) t
  rw [yp_at] at R
  exact fun H => R (pay (L H))
#print axioms bridge
end MixedEvenPhysical167
