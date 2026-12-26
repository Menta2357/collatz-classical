import ShadowBurdaRational13Historical1107
namespace ShadowBurdaRational13HistoricalNet
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaRational13
open Rest28Triple (Get)
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
def Guard (i : Nat) : Prop :=
  i%3≠2 ∧ i%54≠9 ∧ ∃ e : Row, e∈entries ∧ ∃ t q u w : Nat,
    i=e.root.at t ∧ 34≤q ∧ 13*e.base.at t=4+16^q*u ∧ 13*w=4+3^q*u
theorem net (i : Nat) (g : Guard i) :
    LiveNow i ∧ ¬CompressionDelta.Updated i ∧
    i%2048≠1037 ∧ i%2048≠1663 ∧ i%2048≠471 ∧ i%2048≠1175 ∧
    ¬ShadowBurdaThreeBank.Guard i ∧ ¬ShadowBurdaAdjacentAdaptiveV3.Guard i ∧
    ¬ShadowBurdaAdjacentEvenV2.Guard i ∧ (Get i → Transfer i) := by
  obtain ⟨h3,h54,e,em,t,q,u,w,rfl,hq,E,R⟩ := g
  have H := List.all_eq_true.mp checked e em
  simp only [entryOK,Bool.and_eq_true] at H
  have safe := ShadowBurdaGenericCheck.sound e.phase H.2
  have eq := ShadowBurdaRational13NetV2.rootForm e em t
  rw [eq] at h3 h54
  obtain ⟨l,c,x,y,z,v⟩ := ShadowBurdaGenericFreshV2.net _ _ safe h3 h54
  rw [←eq] at l c x y z v
  refine ⟨l,c,x,y,z,v,ShadowBurdaRational13NetV2.outsideThree e em t,?_,?_,
    ShadowBurdaRational13Historical1107.allPaid e em t q u w hq E R⟩
  · intro G
    obtain ⟨_,_,f,fm,s,p,h,b,eq,_,_,_,_,_⟩ := G
    exact ShadowBurdaRational13NetV2.offAdj e em t f fm s eq
  · intro G
    obtain ⟨_,_,f,fm,s,h,b,eq,_,_,_,_,_,_⟩ := G
    exact ShadowBurdaRational13NetV2.offAdj e em t f fm s eq
end ShadowBurdaRational13HistoricalNet
