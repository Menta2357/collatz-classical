import NexoPhase1021Gap3HeightProjection
namespace NexoPhase1021Gap3PrincipalProjection
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add)
open NexoPhase1021Gap15Direct (O M pref18 block)
set_option maxHeartbeats 6000000
def Support (i : Nat) := ∃ v a z t : Nat, i=O.at v ∧ M v=4^a*z ∧ 3^a*z=177778+262144*t
theorem whole (i : Nat) (s : Support i) : Transfer i := by
  obtain ⟨v,a,z,t,rfl,e,g⟩ := s
  have P := NexoGap3Offset4HeightHP.principal t
  intro hi
  have L := (converges_shift (X (O.at v)) (28+2*a)).mpr hi
  have l : orbit (X (O.at v)) (28+2*a)=9*(14062+20736*t)+8 := by
    rw [show 28+2*a=18+(2*a+10) by omega,orbit_add,(pref18 v).1,e,orbit_add,(block a z).1,g]
    rw [show 177778+262144*t=626+1024*(173+256*t) by omega,(NexoPhase1021Gap3Projection.bridge (173+256*t)).1]
    omega
  have r : orbit (Y (O.at v)) (28+2*a)=9*(14062+20736*t)+5 := by
    rw [show 28+2*a=18+(2*a+10) by omega,orbit_add,(pref18 v).2,e,orbit_add,(block a z).2,g]
    rw [show 177778+262144*t=626+1024*(173+256*t) by omega,(NexoPhase1021Gap3Projection.bridge (173+256*t)).2]
    omega
  rw [l] at L
  apply (converges_shift (Y (O.at v)) (28+2*a)).mp
  rw [r]
  exact P L
theorem sample : Support 11488228349 := by
  refine ⟨43824,0,20066+177147*43824,29614,by decide,by decide,by decide⟩
#print axioms whole
#print axioms sample
end NexoPhase1021Gap3PrincipalProjection
