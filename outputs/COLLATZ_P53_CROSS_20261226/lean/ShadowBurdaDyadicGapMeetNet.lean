import ShadowBurdaDyadicBank1AltReturn
namespace ShadowBurdaDyadicGapMeetNet
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicAdjacentNet (outsideThree offAdj offRational)
open ShadowBurdaDyadicGapDisjoint (Fresh sameP notOdd notEven notPort notOne notSingle notEvenEnd)
open ShadowBurdaDyadicGapHighDisjoint (notTwo notThree notFour)
set_option maxHeartbeats 500000
set_option maxRecDepth 32768
def NoFive (p : Nat) : Prop :=
  ∀ k c q, k%5=0 → orbit p k=q → orbit (p+3) k=q+c → ¬ShadowBurdaDyadicGapRouterBank.Paid c q
def Guard (i : Nat) : Prop :=
  i%3≠2 ∧ i%54≠9 ∧ ∃ r : Row, r∈entries ∧ ∃ n j u p k : Nat,
    i=r.e.root.at n ∧ j<r.sep ∧ r.e.base.at n+1=2^j*u ∧ u%2=1 ∧
    3*u+1=2^(r.sep-j)*p ∧ p%2=1 ∧ Fresh p ∧ NoFive p ∧ orbit p k=orbit (p+3) k
private theorem notGap (r : Row) (rm : r∈entries) (n j u p : Nat)
    (E : r.e.base.at n+1=2^j*u) (ou : u%2=1) (F : 3*u+1=2^(r.sep-j)*p)
    (NF : NoFive p) : ¬ShadowBurdaDyadicGapNet.Guard (r.e.root.at n) := by
  rintro ⟨_,_,f,fm,s,k,v,t,l,c,q,eq,_,E',ov,F',_,_,clk,L,R,P⟩
  have H := sameP r f rm fm n s j k u v p t E ou F E' ov F' eq
  rw [←H] at L R
  exact NF l c q clk L R P
private theorem notEvenGap (r : Row) (rm : r∈entries) (n j u p : Nat)
    (E : r.e.base.at n+1=2^j*u) (ou : u%2=1) (F : 3*u+1=2^(r.sep-j)*p)
    (po : p%2=1) : ¬ShadowBurdaDyadicGapEvenNet.Guard (r.e.root.at n) := by
  rintro ⟨_,_,f,fm,s,k,v,t,l,c,q,eq,_,E',ov,F',op,_,_,_,_⟩
  have H := sameP r f rm fm n s j k u v p t E ou F E' ov F' eq
  omega
private theorem direct (p k : Nat) (M : orbit p k=orbit (p+3) k) : Converges (p+3) → Converges p := by
  intro hc
  have H := (converges_shift (p+3) k).mpr hc
  rw [←M] at H
  exact (converges_shift p k).mp H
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
    ¬ShadowBurdaDyadicGapNet.Guard i ∧ ¬ShadowBurdaDyadicGapEvenNet.Guard i ∧ Transfer i := by
  obtain ⟨h3,h54,r,rm,n,j,u,p,k,rfl,hj,E,ou,F,po,Fr,NF,M⟩ := g
  obtain ⟨l,cc,x,y,z,v,th,a,b,rr,rs,rt,rd⟩ := ShadowBurdaDyadicGapNet.netBase r rm n h3 h54
  obtain ⟨two,twoN⟩ := notTwo r rm n j u p E ou F
  obtain ⟨three,threeN⟩ := notThree r rm n j u p E ou F
  obtain ⟨four,fourN⟩ := notFour r rm n j u p E ou F
  exact ⟨l,cc,x,y,z,v,th,a,b,rr,rs,rt,rd,notOdd r rm n j u hj E ou,
    notEven r rm n j u hj E ou,notPort r rm n j u p E ou F Fr,notOne r rm n j u p E ou F po,
    notSingle r rm n j u p E ou F Fr,notEvenEnd r rm n j u p E ou F po,
    two,twoN,three,threeN,four,fourN,notGap r rm n j u p E ou F NF,notEvenGap r rm n j u p E ou F po,ShadowBurdaDyadicSingleOddEvenEnd.transfer r rm n j u p hj E ou F (direct p k M)⟩
end ShadowBurdaDyadicGapMeetNet
