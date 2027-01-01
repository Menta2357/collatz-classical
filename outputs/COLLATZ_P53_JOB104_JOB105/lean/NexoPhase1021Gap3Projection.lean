import NexoPhase1021Gap15Direct
import NexoGap3Offset4HeightHP
namespace NexoPhase1021Gap3Projection
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add)
open NexoPhase1021Gap15Direct (O M pref18)
set_option maxHeartbeats 6000000
theorem bridge (k : Nat) :
    orbit (2+3*(626+1024*k)) 10=9*(49+81*k)+8 ∧
    orbit (2+27*(626+1024*k)) 10=9*(49+81*k)+5 := by
  have l := meet_sound ⟨1880,3072⟩ 10 ⟨449,729⟩ 0 (by decide +kernel) k
  have r := meet_sound ⟨16904,27648⟩ 10 ⟨446,729⟩ 0 (by decide +kernel) k
  change orbit (1880+3072*k) 10=449+729*k at l
  change orbit (16904+27648*k) 10=446+729*k at r
  rw [show 2+3*(626+1024*k)=1880+3072*k by omega,show 2+27*(626+1024*k)=16904+27648*k by omega,l,r]
  constructor <;> omega
def Support (i : Nat) := ∃ v k h m b : Nat, i=O.at v ∧ M v=626+1024*k ∧
    3≤h ∧ 0<m ∧ 2^(h+1)*m=3*b+1 ∧
    (2^(h+1)*m)%2187=931 ∧ (3^(h+1)*m)%4=3 ∧ 9*(49+81*k)+2=32*b
theorem whole (i : Nat) (s : Support i) : Transfer i := by
  obtain ⟨v,k,h,m,b,rfl,e,hh,hm,E,C,T,ec⟩ := s
  have P := NexoGap3Offset4HeightHP.guarded h m b (49+81*k) hh hm E C T ec
  intro hi
  have L := (converges_shift (X (O.at v)) 28).mpr hi
  have l : orbit (X (O.at v)) 28=9*(49+81*k)+8 := by
    rw [show 28=18+10 by decide,orbit_add,(pref18 v).1,e,(bridge k).1]
  have r : orbit (Y (O.at v)) 28=9*(49+81*k)+5 := by
    rw [show 28=18+10 by decide,orbit_add,(pref18 v).2,e,(bridge k).2]
  rw [l] at L
  apply (converges_shift (Y (O.at v)) 28).mp
  rw [r]
  exact P.2.2 L
theorem sample : Support 200466789373 := by
  refine ⟨764720,132292845,3,565086823,3013796389,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
#print axioms bridge
#print axioms whole
#print axioms sample
end NexoPhase1021Gap3Projection
