import ShadowBurdaDyadicGapMixedRouter
namespace ShadowBurdaDyadicGapEvenNet
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicAdjacentNet (outsideThree offAdj offRational)
open ShadowBurdaDyadicGapDisjoint (Fresh sameP sameSep notOdd notEven notPort notSingle)
open ShadowBurdaDyadicGapHighDisjoint (notTwo notThree notFour)
set_option maxHeartbeats 500000
set_option maxRecDepth 32768
def Guard (i : Nat) : Prop :=
  i%3≠2 ∧ i%54≠9 ∧ ∃ r : Row, r∈entries ∧ ∃ n j u p k c q : Nat,
    i=r.e.root.at n ∧ j<r.sep ∧ r.e.base.at n+1=2^j*u ∧ u%2=1 ∧
    3*u+1=2^(r.sep-j)*p ∧ p%8=6 ∧ 3≤k ∧
    orbit p k=q ∧ orbit (p+3) k=q+c ∧ ShadowBurdaDyadicGapRouterBank.Paid c q
private theorem freshEven (p : Nat) (E : p%8=6) : Fresh p := by
  intro f fm s H
  omega
private theorem sepPos (f : Row) (fm : f∈entries) : 1≤f.sep := by
  have H := List.all_eq_true.mp entryOK f fm
  simp only [Bool.and_eq_true] at H
  exact (of_decide_eq_true H.1.2).2.2.2.1
private theorem notOne (r : Row) (rm : r∈entries) (n j u p : Nat)
    (E : r.e.base.at n+1=2^j*u) (ou : u%2=1) (F : 3*u+1=2^(r.sep-j)*p)
    (po : p%8=6) : ¬ShadowBurdaDyadicOddOneNet.Guard (r.e.root.at n) := by
  rintro ⟨_,_,f,fm,s,t,h,c,eq,E',_,_,_⟩
  have A : 3*(17+32*t)+1=2^(f.sep-(f.sep-1))*(26+48*t) := by
    rw [show f.sep-(f.sep-1)=1 by have := sepPos f fm; omega]; simp; omega
  have P := sameP r f rm fm n s j (f.sep-1) u (17+32*t) p (26+48*t) E ou F E' (by omega) A eq
  omega
private theorem notEvenEnd (r : Row) (rm : r∈entries) (n j u p : Nat)
    (E : r.e.base.at n+1=2^j*u) (ou : u%2=1) (F : 3*u+1=2^(r.sep-j)*p)
    (po : p%8=6) : ¬ShadowBurdaDyadicSingleOddEvenEndNet.Guard (r.e.root.at n) := by
  rintro ⟨_,_,f,fm,s,k,v,t,eq,_,E',ov,F',P⟩
  have H := sameP r f rm fm n s j k u v p t E ou F E' ov F' eq
  rcases P with ⟨a,h,c,A,_,_,_⟩|⟨a,h,c,A,_,_,_,_,_⟩ <;> omega
private theorem notGap (r : Row) (rm : r∈entries) (n j u p : Nat)
    (E : r.e.base.at n+1=2^j*u) (ou : u%2=1) (F : 3*u+1=2^(r.sep-j)*p)
    (po : p%8=6) : ¬ShadowBurdaDyadicGapNet.Guard (r.e.root.at n) := by
  rintro ⟨_,_,f,fm,s,k,v,t,l,c,q,eq,_,E',ov,F',op,_,_,_,_,_⟩
  have H := sameP r f rm fm n s j k u v p t E ou F E' ov F' eq
  omega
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
    ¬ShadowBurdaDyadicGapNet.Guard i ∧ Transfer i := by
  obtain ⟨h3,h54,r,rm,n,j,u,p,k,c,q,rfl,hj,E,ou,F,po,clk,L,R,P⟩ := g
  obtain ⟨l,cc,x,y,z,v,th,a,b,rr,rs,rt,rd⟩ := ShadowBurdaDyadicGapNet.netBase r rm n h3 h54
  have Fr := freshEven p po
  obtain ⟨two,twoN⟩ := notTwo r rm n j u p E ou F
  obtain ⟨three,threeN⟩ := notThree r rm n j u p E ou F
  obtain ⟨four,fourN⟩ := notFour r rm n j u p E ou F
  exact ⟨l,cc,x,y,z,v,th,a,b,rr,rs,rt,rd,notOdd r rm n j u hj E ou,
    notEven r rm n j u hj E ou,notPort r rm n j u p E ou F Fr,notOne r rm n j u p E ou F po,
    notSingle r rm n j u p E ou F Fr,notEvenEnd r rm n j u p E ou F po,
    two,twoN,three,threeN,four,fourN,notGap r rm n j u p E ou F po,ShadowBurdaDyadicGapRouterBank.transfer r rm n j u p k c q hj E ou F L R P⟩
end ShadowBurdaDyadicGapEvenNet
