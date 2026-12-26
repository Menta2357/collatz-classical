import ShadowBurdaDyadicGapHighDisjoint
namespace ShadowBurdaDyadicGapNet
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicAdjacentNet (outsideThree offAdj offRational)
open ShadowBurdaDyadicGapDisjoint (Fresh notOdd notEven notPort notOne notSingle notEvenEnd)
open ShadowBurdaDyadicGapHighDisjoint (notTwo notThree notFour)
set_option maxHeartbeats 500000
set_option maxRecDepth 32768
def Guard (i : Nat) : Prop :=
  i%3≠2 ∧ i%54≠9 ∧ ∃ r : Row, r∈entries ∧ ∃ n j u p k c q : Nat,
    i=r.e.root.at n ∧ j<r.sep ∧ r.e.base.at n+1=2^j*u ∧ u%2=1 ∧
    3*u+1=2^(r.sep-j)*p ∧ p%2=1 ∧ Fresh p ∧ k%5=0 ∧
    orbit p k=q ∧ orbit (p+3) k=q+c ∧ ShadowBurdaDyadicGapRouterBank.Paid c q
theorem netBase (r : Row) (rm : r∈entries) (n : Nat)
    (h3 : r.e.root.at n%3≠2) (h54 : r.e.root.at n%54≠9) :
    LiveNow (r.e.root.at n) ∧ ¬CompressionDelta.Updated (r.e.root.at n) ∧
    r.e.root.at n%2048≠1037 ∧ r.e.root.at n%2048≠1663 ∧ r.e.root.at n%2048≠471 ∧ r.e.root.at n%2048≠1175 ∧
    ¬ShadowBurdaThreeBank.Guard (r.e.root.at n) ∧ ¬ShadowBurdaAdjacentAdaptiveV3.Guard (r.e.root.at n) ∧
    ¬ShadowBurdaAdjacentEvenV2.Guard (r.e.root.at n) ∧
    ¬ShadowBurdaRational13NetV2.Guard (r.e.root.at n) ∧ ¬ShadowBurdaRational13CheapNet.Guard (r.e.root.at n) ∧
    ¬ShadowBurdaRational13LowNetV2.Guard (r.e.root.at n) ∧ ¬ShadowBurdaDirectLowV2.Guard (r.e.root.at n) := by
  have H := List.all_eq_true.mp entryOK r rm
  simp only [Bool.and_eq_true] at H
  have ed := (of_decide_eq_true H.1.2).2.1
  have safe := sound r.e.root.a H.2
  have eq : r.e.root.at n=ShadowBurdaGenericFreshV2.a r.e.root.a n := by unfold Prog.at ShadowBurdaGenericFreshV2.a; rw [ed]
  rw [eq] at h3 h54
  obtain ⟨l,cc,x,y,z,v⟩ := ShadowBurdaGenericFreshV2.net _ _ safe h3 h54
  rw [←eq] at l cc x y z v
  refine ⟨l,cc,x,y,z,v,outsideThree r rm n,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨_,_,f,fm,s,p,h,b,eq,_,_,_,_,_⟩
    exact offAdj r rm n f fm s eq
  · rintro ⟨_,_,f,fm,s,h,b,eq,_,_,_,_,_⟩
    exact offAdj r rm n f fm s eq
  · rintro ⟨_,_,f,fm,s,p,v,b,eq,_⟩
    exact offRational r rm n f fm s eq
  · rintro ⟨_,_,f,fm,s,p,v,b,eq,_⟩
    exact offRational r rm n f fm s eq
  · rintro ⟨_,_,f,fm,s,p,v,b,eq,_⟩
    exact offRational r rm n f fm s eq
  · rintro ⟨_,_,f,fm,s,p,v,b,eq,_⟩
    exact offRational r rm n f fm s eq
theorem net (i : Nat) (g : Guard i) :
    LiveNow i ∧ ¬CompressionDelta.Updated i ∧
    i%2048≠1037 ∧ i%2048≠1663 ∧ i%2048≠471 ∧ i%2048≠1175 ∧
    ¬ShadowBurdaThreeBank.Guard i ∧ ¬ShadowBurdaAdjacentAdaptiveV3.Guard i ∧
    ¬ShadowBurdaAdjacentEvenV2.Guard i ∧
    ¬ShadowBurdaRational13NetV2.Guard i ∧ ¬ShadowBurdaRational13CheapNet.Guard i ∧
    ¬ShadowBurdaRational13LowNetV2.Guard i ∧ ¬ShadowBurdaDirectLowV2.Guard i ∧
    ¬ShadowBurdaDyadicAdjacentNet.Guard i ∧ ¬ShadowBurdaDyadicEvenNet.Guard i ∧
    ¬ShadowBurdaDyadicOddNet.Guard i ∧ ¬ShadowBurdaDyadicOddOneNet.Guard i ∧
    ¬ShadowBurdaDyadicSingleOddNet.Guard i ∧ ¬ShadowBurdaDyadicSingleOddEvenEndNet.Guard i ∧
    ¬ShadowBurdaDyadicMultiOddNetV2.Guard i ∧ ¬ShadowBurdaDyadicMultiOddNegativeNet.Guard i ∧
    ¬ShadowBurdaDyadicTripleOddNet.Guard i ∧ ¬ShadowBurdaDyadicTripleOddNegativeNet.Guard i ∧
    ¬ShadowBurdaDyadicQuadOddNet.Guard i ∧ ¬ShadowBurdaDyadicQuadOddNegativeNetV4.Guard i ∧
    Transfer i := by
  obtain ⟨h3,h54,r,rm,n,j,u,p,k,c,q,rfl,hj,E,ou,F,po,Fr,clk,L,R,P⟩ := g
  obtain ⟨l,cc,x,y,z,v,th,a,b,rr,rs,rt,rd⟩ := netBase r rm n h3 h54
  obtain ⟨two,twoN⟩ := notTwo r rm n j u p E ou F
  obtain ⟨three,threeN⟩ := notThree r rm n j u p E ou F
  obtain ⟨four,fourN⟩ := notFour r rm n j u p E ou F
  exact ⟨l,cc,x,y,z,v,th,a,b,rr,rs,rt,rd,notOdd r rm n j u hj E ou,
    notEven r rm n j u hj E ou,notPort r rm n j u p E ou F Fr,notOne r rm n j u p E ou F po,
    notSingle r rm n j u p E ou F Fr,notEvenEnd r rm n j u p E ou F po,
    two,twoN,three,threeN,four,fourN,ShadowBurdaDyadicGapRouterBank.transfer r rm n j u p k c q hj E ou F L R P⟩
end ShadowBurdaDyadicGapNet
