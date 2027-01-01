import NexoPhase1021Gap3Projection
namespace NexoPhase1021Gap3HeightProjection
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add)
open NexoPhase1021Gap15Direct (O M pref18 block)
open NexoPhase1021Gap3Projection (bridge)
set_option maxHeartbeats 6000000
def Support (i : Nat) := ∃ v a z k h m b : Nat, i=O.at v ∧ 0<a ∧ M v=4^a*z ∧ 3^a*z=626+1024*k ∧
  3≤h ∧ 0<m ∧ 2^(h+1)*m=3*b+1 ∧
  (2^(h+1)*m)%2187=931 ∧ (3^(h+1)*m)%4=3 ∧ 9*(49+81*k)+2=32*b
theorem whole (i : Nat) (s : Support i) : Transfer i := by
  obtain ⟨v,a,z,k,h,m,b,rfl,ha,e,g,hh,hm,E,C,T,ec⟩ := s
  have P := NexoGap3Offset4HeightHP.guarded h m b (49+81*k) hh hm E C T ec
  intro hi
  have L := (converges_shift (X (O.at v)) (28+2*a)).mpr hi
  have l : orbit (X (O.at v)) (28+2*a)=9*(49+81*k)+8 := by
    rw [show 28+2*a=18+(2*a+10) by omega,orbit_add,(pref18 v).1,e,orbit_add,(block a z).1,g,(bridge k).1]
  have r : orbit (Y (O.at v)) (28+2*a)=9*(49+81*k)+5 := by
    rw [show 28+2*a=18+(2*a+10) by omega,orbit_add,(pref18 v).2,e,orbit_add,(block a z).2,g,(bridge k).2]
  rw [l] at L
  apply (converges_shift (Y (O.at v)) (28+2*a)).mp
  rw [r]
  exact P.2.2 L
theorem sample : Support 530613564413 := by
  refine ⟨2024130,1,89642144294,262623469,3,1121792047,5982890917,
    by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
#print axioms whole
#print axioms sample
end NexoPhase1021Gap3HeightProjection
