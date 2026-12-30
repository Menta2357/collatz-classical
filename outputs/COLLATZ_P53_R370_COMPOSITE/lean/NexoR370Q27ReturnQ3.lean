import NexoR370Q3Recursive
namespace NexoR370Q27ReturnQ3
open Pruned370 NexoReserveMinimalOneArm NexoR370Dominant326Adaptive NexoTernaryHeightX NexoR370Q3Recursive
set_option maxHeartbeats 500000
theorem excluded (w h t v n : Nat) (H : Z w+1=2^h*t)
    (G : 3^h*t=13+32*v) (hit : Hits (4+9*v) n) :
    ¬MinimalBad (N w) := by
  intro bad
  have C := bad.2.2 (M w) (by unfold M; omega) (by unfold M N; omega)
  have A := oddRun h (Z w) t H
  have E : orbit (Z w) h=12+32*v := by omega
  have F := pairRun (Z w) h t H
  have FF : orbit (3*Z w+2) h=38+96*v := by omega
  have P := trace_sound 5 ⟨12,32⟩ ⟨4,9⟩ (by decide +kernel) v
  have Q := trace_sound 5 ⟨38,96⟩ ⟨11,27⟩ (by decide +kernel) v
  change orbit (12+32*v) 5=4+9*v at P
  change orbit (38+96*v) 5=11+27*v at Q
  have J := join hit
  have J' : orbit (4+9*v) n=orbit (11+27*v) n := by
    have K : 3*(4+9*v)-1=11+27*v := by omega
    rwa [K] at J
  apply bad.2.1
  apply (conv_shift (N w) (10+(h+(5+n)))).mp
  rw [orbit_add,nterm,orbit_add,FF,orbit_add,Q,←J',←P,←orbit_add,←E,←orbit_add,←mterm,←orbit_add]
  exact (conv_shift _ _).mpr C
#print axioms excluded
end NexoR370Q27ReturnQ3
