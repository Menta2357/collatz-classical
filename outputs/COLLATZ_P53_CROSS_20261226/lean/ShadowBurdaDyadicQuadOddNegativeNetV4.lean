import ShadowBurdaDyadicQuadOddNegativeDisjointV2
namespace ShadowBurdaDyadicQuadOddNegativeNetV4
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicAdjacentNet (phase outsideThree offAdj offRational)
open ShadowBurdaDyadicEvenNet (uniqueRows)
open ShadowBurdaDyadicSingleOddNet (notOdd notEven notPort notOne)
open ShadowBurdaDyadicMultiOddNetV2 (notSingleCore)
open ShadowBurdaDyadicTripleOddNet (notTwoCore)
set_option maxHeartbeats 200000
set_option maxRecDepth 32768
open ShadowBurdaDyadicQuadOddNet (notTripleOld)

open ShadowBurdaDyadicQuadOddNegativeDisjointV2 (notQuadCore)
def Guard (i : Nat) : Prop :=
  i%3≠2 ∧ i%54≠9 ∧ ∃ r : Row, r∈entries ∧ ∃ n u v w z t : Nat,
    i=r.e.root.at n ∧ r.sep=4 ∧ r.e.base.at n+1=2^0*u ∧ u%2=1 ∧ v%2=1 ∧ w%2=1 ∧ z%2=1 ∧
    3*u+1=2^1*v ∧ 3*v+1=2^1*w ∧ 3*w+1=2^1*z ∧ 3*z+1=2^1*(512*t+483) ∧ ∃ f : PairRow, f∈ShadowBurdaDyadicOddPort.rows ∧ ∃ s : Nat,9*t+8=f.root.at s
theorem netOld (i : Nat) (g : Guard i) :
    LiveNow i ∧ ¬CompressionDelta.Updated i ∧
    i%2048≠1037 ∧ i%2048≠1663 ∧ i%2048≠471 ∧ i%2048≠1175 ∧
    ¬ShadowBurdaThreeBank.Guard i ∧ ¬ShadowBurdaAdjacentAdaptiveV3.Guard i ∧
    ¬ShadowBurdaAdjacentEvenV2.Guard i ∧
    ¬ShadowBurdaRational13NetV2.Guard i ∧ ¬ShadowBurdaRational13CheapNet.Guard i ∧
    ¬ShadowBurdaRational13LowNetV2.Guard i ∧ ¬ShadowBurdaDirectLowV2.Guard i ∧ ¬ShadowBurdaDyadicAdjacentNet.Guard i ∧ ¬ShadowBurdaDyadicEvenNet.Guard i ∧ ¬ShadowBurdaDyadicOddNet.Guard i ∧ ¬ShadowBurdaDyadicOddOneNet.Guard i ∧
    ¬ShadowBurdaDyadicSingleOddNet.Guard i ∧ ¬ShadowBurdaDyadicSingleOddEvenEndNet.Guard i ∧ ¬ShadowBurdaDyadicMultiOddNetV2.Guard i ∧ ¬ShadowBurdaDyadicMultiOddNegativeNet.Guard i ∧ ¬ShadowBurdaDyadicTripleOddNet.Guard i ∧ ¬ShadowBurdaDyadicTripleOddNegativeNet.Guard i ∧ Transfer i := by
  obtain ⟨h3,h54,r,rm,n,u,v,w,z,t,rfl,hs,E,ou,ov,ow,oz,F,G,J,Q,f,fm,s,P⟩ := g
  have H := List.all_eq_true.mp entryOK r rm
  simp only [Bool.and_eq_true] at H
  have ed := (of_decide_eq_true H.1.2).2.1
  have safe := sound r.e.root.a H.2
  have eq : r.e.root.at n=ShadowBurdaGenericFreshV2.a r.e.root.a n := by unfold Prog.at ShadowBurdaGenericFreshV2.a; rw [ed]
  rw [eq] at h3 h54
  obtain ⟨l,cc,x,y,z0,w0⟩ := ShadowBurdaGenericFreshV2.net _ _ safe h3 h54
  rw [←eq] at l cc x y z0 w0
  have hj : 0+1<r.sep := by omega
  refine ⟨l,cc,x,y,z0,w0,outsideThree r rm n,?_,?_,?_,?_,?_,?_,notOdd r rm n 0 u hj E ou,notEven r rm n 0 u hj E ou,notPort r rm n 0 u hj E ou,notOne r rm n 0 u hj E ou,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨_,_,f,fm,s,p,h,b,eq,_,_,_,_,_⟩
    exact offAdj r rm n f fm s eq
  · rintro ⟨_,_,f,fm,s,h,b,eq,_,_,_,_⟩
    exact offAdj r rm n f fm s eq
  · rintro ⟨_,_,f,fm,s,p,v,b,eq,_⟩
    exact offRational r rm n f fm s eq
  · rintro ⟨_,_,f,fm,s,p,v,b,eq,_⟩
    exact offRational r rm n f fm s eq
  · rintro ⟨_,_,f,fm,s,p,v,b,eq,_⟩
    exact offRational r rm n f fm s eq
  · rintro ⟨_,_,f,fm,s,p,v,b,eq,_⟩
    exact offRational r rm n f fm s eq
  · rintro ⟨_,_,f',fm',s',k,u',t',eq,_,E',ou',F',_,_,_,_⟩
    exact notSingleCore r f' rm fm' n s' 0 k 0 u v u' (2*t'+1) (by omega) E ou ov F E' ou' F' eq
  · rintro ⟨_,_,f',fm',s',k,u',p',eq,_,E',ou',F',_⟩
    exact notSingleCore r f' rm fm' n s' 0 k 0 u v u' p' (by omega) E ou ov F E' ou' F' eq
  · rintro ⟨_,_,f',fm',s',k,b',u',v',t',eq,_,E',ou',ov',F',G',_⟩
    exact notTwoCore r f' rm fm' n s' 0 k 0 b' 0 u v w u' v' (16*t'+12) (by omega) E ou ov F G ow E' ou' ov' F' G' eq
  · rintro ⟨_,_,f',fm',s',k,b',u',v',t',eq,_,E',ou',ov',F',G',_⟩
    exact notTwoCore r f' rm fm' n s' 0 k 0 b' 0 u v w u' v' (64*t'+25) (by omega) E ou ov F G ow E' ou' ov' F' G' eq
  · rintro ⟨_,_,f',fm',s',k,b',d',u',v',w',t',h',c',eq,_,E',ou',ov',ow',F',G',J',_⟩
    exact notTripleOld r f' rm fm' n s' k b' d' u v w z u' v' w' (512*t'+282) hs E ou ov F G ow J oz E' ou' ov' F' G' ow' J' eq
  · rintro ⟨_,_,f',fm',s',k,b',d',u',v',w',t',eq,_,E',ou',ov',ow',F',G',J',_⟩
    exact notTripleOld r f' rm fm' n s' k b' d' u v w z u' v' w' (64*t'+53) hs E ou ov F G ow J oz E' ou' ov' F' G' ow' J' eq
  · apply ShadowBurdaDyadicQuadOddV2.transfer r rm n u v w z (512*t+483) hs (by simpa using E) ou ov ow oz F G J Q
    rw [show 512*t+483+81=512*t+564 by omega]
    exact (ShadowBurdaDyadicQuadOddNegative.pair t f fm s P).mp
private theorem odd483 (t : Nat) : (512*t+483)%2=1 := by omega
private theorem even196 (t : Nat) : (512*t+196)%2=0 := by omega
theorem notPositive (i : Nat) (g : Guard i) : ¬ShadowBurdaDyadicQuadOddNet.Guard i := by
  obtain ⟨_,_,r,rm,n,u,v,w,z,t,rfl,hs,E,ou,ov,ow,oz,F,G,J,Q,f,fm,s,P⟩ := g
  rintro ⟨_,_,f',fm',s',u',v',w',z',t',eq,_,E',ou',ov',ow',oz',F',G',J',Q',_⟩
  exact notQuadCore r f' rm fm' n s' u v w z (512*t+483) u' v' w' z' (512*t'+196) E F G J Q (odd483 t) E' F' G' J' Q' (even196 t') eq
end ShadowBurdaDyadicQuadOddNegativeNetV4
