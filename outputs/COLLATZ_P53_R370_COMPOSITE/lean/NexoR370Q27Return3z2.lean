import NexoR370Dominant326Adaptive
namespace NexoR370Q27Return3z2
open Pruned370 NexoReserveMinimalOneArm NexoR370Dominant326Adaptive NexoTernaryHeightX
set_option maxHeartbeats 500000
theorem lower (v : Nat) : orbit (56+64*v) 6=3*(8+9*v)+2 := by
  have E := trace_sound 6 ⟨56,64⟩ ⟨26,27⟩ (by decide +kernel) v
  change orbit (56+64*v) 6=26+27*v at E
  rw [E]; omega
theorem upper (v : Nat) : orbit (170+192*v) 6=8+9*v := by
  exact trace_sound 6 ⟨170,192⟩ ⟨8,9⟩ (by decide +kernel) v
theorem excluded (w h t v k c : Nat) (H : Z w+1=2^h*t)
    (G : 3^h*t=57+64*v) (H2 : 8+9*v+1=2^k*c)
    (good : (3^k*c)%4=3) : ¬MinimalBad (N w) := by
  intro bad
  have C := bad.2.2 (M w) (by unfold M; omega) (by unfold M N; omega)
  have A := oddRun h (Z w) t H
  have E : orbit (Z w) h=56+64*v := by omega
  have F := pairRun (Z w) h t H
  have FF : orbit (3*Z w+2) h=170+192*v := by omega
  have J := adaptiveJoin (8+9*v) k c H2 good
  apply bad.2.1
  apply (conv_shift (N w) (10+(h+(6+(k+2))))).mp
  rw [orbit_add,nterm,orbit_add,FF,orbit_add,upper,←J,←lower,←orbit_add,←E,←orbit_add,←mterm,←orbit_add]
  exact (conv_shift _ _).mpr C
#print axioms lower
#print axioms upper
#print axioms excluded
end NexoR370Q27Return3z2
