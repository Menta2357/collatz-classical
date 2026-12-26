import ShadowBurdaDyadicInverseWholeFamiliesV3
namespace ShadowBurdaDyadicInverseWholeNetV2
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicGapDisjoint (sameSep oddUnique notDiv)
open ShadowBurdaDyadicQuadOddNegativeDisjointV2 (sameBase)
set_option maxHeartbeats 1000000
def Guard (i : Nat) : Prop :=
  i%3≠2 ∧ i%54≠9 ∧ ∃ r : Row, r∈entries ∧ ∃ t p h c : Nat,
    i=r.e.root.at t ∧ r.e.base.at t+1=2^r.sep*(2*p) ∧ p+1=2^h*c ∧
    13≤h ∧ c%2=1 ∧ (3^h*c)%4=1 ∧ ShadowBurdaDyadicInverseWholeBank.Paid (ShadowBurdaAdjacentInverseWallV2.target h c) ∧ (ShadowBurdaAdjacentInverseWallV2.target h c)%32768≠4096
private theorem sepPos (r : Row) (rm : r∈entries) : 1≤r.sep := by
  have H := List.all_eq_true.mp entryOK r rm
  simp only [Bool.and_eq_true] at H
  exact (of_decide_eq_true H.1.2).2.2.2.1
private theorem sameProduct (r f : Row) (rm : r∈entries) (fm : f∈entries) (n s a b : Nat)
    (E : r.e.base.at n+1=2^r.sep*a) (F : f.e.base.at s+1=2^f.sep*b)
    (eq : r.e.root.at n=f.e.root.at s) : a=b := by
  have H := sameBase r f rm fm n s eq
  have S := sameSep r f rm fm n s eq
  rw [E,F,←S] at H
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2)) H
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
    ¬ShadowBurdaDyadicGapNet.Guard i ∧ ¬ShadowBurdaDyadicGapEvenNet.Guard i ∧
    ¬ShadowBurdaDyadicGapMeetNet.Guard i ∧ ¬ShadowBurdaDyadicInverseNet.Guard i ∧ Transfer i := by
  obtain ⟨h3,h54,r,rm,n,p,h,c,rfl,E,P,hh,co,ph,C,NS⟩ := g
  obtain ⟨l,cc,x,y,z,v,th,a,b,rr,rs,rt,rd⟩ := ShadowBurdaDyadicGapNet.netBase r rm n h3 h54
  refine ⟨l,cc,x,y,z,v,th,a,b,rr,rs,rt,rd,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,ShadowBurdaDyadicInverseWholeBank.transfer r rm n p h c E P hh ph C⟩
  · rintro ⟨_,_,f,fm,s,p',k,d,eq,F,Q,od,sg⟩
    have H := sameProduct r f rm fm n s (2*p) (2*p') E F eq
    have pp : p=p' := by omega
    rw [←pp,P] at Q
    obtain ⟨hk,cd⟩ := oddUnique h k c d co od Q
    rw [←hk,←cd,ph] at sg
    contradiction
  · rintro ⟨_,_,f,fm,s,k,d,eq,F,_⟩
    have H := sameProduct r f rm fm n s (2*p) (1+2*(4^k*d)) E F eq
    omega
  · rintro ⟨_,_,f,fm,s,t,eq,F,_⟩
    exact notDiv f r fm rm s n (f.sep-1) (4*t+3) (2*p) (by have := sepPos f fm; omega) F (by omega) E eq.symm
  · rintro ⟨_,_,f,fm,s,t,k,d,eq,F,_⟩
    exact notDiv f r fm rm s n (f.sep-1) (17+32*t) (2*p) (by have := sepPos f fm; omega) F (by omega) E eq.symm
  · rintro ⟨_,_,f,fm,s,j,u,t,eq,lt,F,ou,_⟩
    exact notDiv f r fm rm s n j u (2*p) (by omega) F ou E eq.symm
  · rintro ⟨_,_,f,fm,s,j,u,t,eq,lt,F,ou,_⟩
    exact notDiv f r fm rm s n j u (2*p) (by omega) F ou E eq.symm
  · rintro ⟨_,_,f,fm,s,j,k,u,v,t,eq,lt,F,ou,_⟩
    exact notDiv f r fm rm s n j u (2*p) (by omega) F ou E eq.symm
  · rintro ⟨_,_,f,fm,s,j,k,u,v,t,eq,lt,F,ou,_⟩
    exact notDiv f r fm rm s n j u (2*p) (by omega) F ou E eq.symm
  · rintro ⟨_,_,f,fm,s,j,k,d,u,v,w,t,h',c',eq,lt,F,ou,_⟩
    exact notDiv f r fm rm s n j u (2*p) (by omega) F ou E eq.symm
  · rintro ⟨_,_,f,fm,s,j,k,d,u,v,w,t,eq,lt,F,ou,_⟩
    exact notDiv f r fm rm s n j u (2*p) (by omega) F ou E eq.symm
  · rintro ⟨_,_,f,fm,s,u,v,w,z,t,eq,hs,F,ou,_⟩
    exact notDiv f r fm rm s n 0 u (2*p) (by omega) F ou E eq.symm
  · rintro ⟨_,_,f,fm,s,u,v,w,z,t,eq,hs,F,ou,_⟩
    exact notDiv f r fm rm s n 0 u (2*p) (by omega) F ou E eq.symm
  · rintro ⟨_,_,f,fm,s,j,u,t,k,d,q,eq,lt,F,ou,_⟩
    exact notDiv f r fm rm s n j u (2*p) lt F ou E eq.symm
  · rintro ⟨_,_,f,fm,s,j,u,t,k,d,q,eq,lt,F,ou,_⟩
    exact notDiv f r fm rm s n j u (2*p) lt F ou E eq.symm
  · rintro ⟨_,_,f,fm,s,j,u,t,k,eq,lt,F,ou,_⟩
    exact notDiv f r fm rm s n j u (2*p) lt F ou E eq.symm
  · rintro ⟨_,_,f,fm,s,p',k,d,eq,F,Q,hk,od,sg,J⟩
    have H := sameProduct r f rm fm n s (2*p) (2*p') E F eq
    have pp : p=p' := by omega
    rw [←pp,P] at Q
    obtain ⟨hk',cd⟩ := oddUnique h k c d co od Q
    rw [←hk',←cd] at J
    have J' : (3^(h-1)*c)%2^(15+2)=4*4096+3 := J
    obtain ⟨_,w,W⟩ := ShadowBurdaDyadicInverseWholeNormalizeV2.normalize h c 4096 15 hh J'
    apply NS
    rw [W]
    change (4096+32768*w)%32768=4096
    rw [Nat.add_mul_mod_self_left]
def entry231 : Entry := ⟨⟨231,2048⟩,⟨82,729⟩,true⟩
def pair2 : PairRow := ⟨⟨2,16⟩,4,⟨2,9⟩⟩
theorem paid231 (w : Nat) : ShadowBurdaDyadicInverseWholeBank.Paid (231+32768*w) := by
  refine ⟨ShadowBurdaThreeBank.bank1,by simp [ShadowBurdaThreeBank.banks],entry231,?_,pair2,?_,16*w,5+729*w,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · simp [entry231,Prog.at]; omega
  · simp [entry231,pair2,Prog.at]; omega
def witnessRow : Row := ⟨1,⟨⟨365,2048⟩,⟨1171,6561⟩,false⟩⟩
theorem witness : Guard 28375751278957 := by
  refine ⟨by decide,by decide,witnessRow,by simp [witnessRow,entries],13855347304,22726233415679,13,2774198415,?_,?_,?_,by decide,by decide,by decide,?_,by decide⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have H := paid231 11248190154
    exact H
end ShadowBurdaDyadicInverseWholeNetV2
