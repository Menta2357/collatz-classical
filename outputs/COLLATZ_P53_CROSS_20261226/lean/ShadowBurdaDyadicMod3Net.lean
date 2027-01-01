import ShadowBurdaDyadicMod3CRT
namespace ShadowBurdaDyadicMod3Net
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicGapDisjoint (sameSep oddUnique notDiv)
open ShadowBurdaDyadicQuadOddNegativeDisjointV2 (sameBase)
set_option maxHeartbeats 1000000
def Guard (i : Nat) : Prop :=
  i%3≠2 ∧ i%54≠9 ∧ ∃ r : Row, r∈entries ∧ ∃ t h b v : Nat,
    i=r.e.root.at t ∧ r.e.base.at t+1=2^r.sep*(1+2*(4^h*b)) ∧
    3^h*b=16*v+11 ∧ b%4≠0 ∧ v%8192∈ShadowBurdaDyadicMod3MaskV2.residues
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
    ¬ShadowBurdaDyadicGapMeetNet.Guard i ∧ ¬ShadowBurdaDyadicInverseNet.Guard i ∧ ¬ShadowBurdaDyadicInverseWholeNetV2.Guard i ∧ ¬ShadowBurdaDyadicEvenReturnNet.Guard i ∧ ¬ShadowBurdaDyadicMod1NetV2.Guard i ∧ Transfer i := by
  obtain ⟨h3,h54,r,rm,n,h,b,v,rfl,E,F,B,mask⟩ := g
  obtain ⟨⟨ff,ffm,ss,PP⟩,fresh⟩ := ShadowBurdaDyadicMod3MaskV2.sound v mask
  let p:=1+2*(4^h*b)
  have E' : r.e.base.at n+1=2^r.sep*p := E
  have po : p%2=1 := by unfold p; omega
  obtain ⟨l,cc,x,y,z,vv,th,aa,bb,rr,rs,rt,rd⟩ := ShadowBurdaDyadicGapNet.netBase r rm n h3 h54
  refine ⟨l,cc,x,y,z,vv,th,aa,bb,rr,rs,rt,rd,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,ShadowBurdaDyadicMod3Return.transfer r rm n h b v E F ff ffm ss PP⟩
  · rintro ⟨_,_,f,fm,s,t,k',d',eq,F',_⟩
    have H := sameProduct r f rm fm n s p (2*t) E' F' eq
    omega
  · rintro ⟨_,_,f,fm,s,h',b',eq,F',g,gm,j,J⟩
    have U := sameProduct r f rm fm n s p (1+2*(4^h'*b')) E' F' eq
    have U' : 4^h*b=4^h'*b' := by unfold p at U; omega
    obtain ⟨D,D4,al,br,ne⟩ := of_decide_eq_true (List.all_eq_true.mp ShadowBurdaDyadicEvenReturnFreshV2.rowOK g gm)
    have D' : b'%4≠0 := by
      intro Z
      have W : (3^h'*b')%4=0 := by rw [Nat.mul_mod,Z,Nat.mul_zero,Nat.zero_mod]
      rw [J] at W
      unfold Prog.at at W
      rw [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_zero_of_dvd D4,Nat.zero_mul,Nat.add_zero,Nat.mod_mod] at W
      exact br W
    obtain ⟨hh,bb⟩ := ShadowBurdaDyadicEvenReturnFreshV2.unique4 h h' b b' B D' U'
    rw [←hh,←bb] at J
    rw [F] at J
    exact fresh g gm j J
  · rintro ⟨_,_,f,fm,s,t,eq,F,_⟩
    exact notDiv f r fm rm s n (f.sep-1) (4*t+3) p (by have := sepPos f fm; omega) F (by omega) E' eq.symm
  · rintro ⟨_,_,f,fm,s,t,k,d,eq,F,_⟩
    exact notDiv f r fm rm s n (f.sep-1) (17+32*t) p (by have := sepPos f fm; omega) F (by omega) E' eq.symm
  · rintro ⟨_,_,f,fm,s,j,u,t,eq,lt,F,ou,_⟩
    exact notDiv f r fm rm s n j u p (by omega) F ou E' eq.symm
  · rintro ⟨_,_,f,fm,s,j,u,t,eq,lt,F,ou,_⟩
    exact notDiv f r fm rm s n j u p (by omega) F ou E' eq.symm
  · rintro ⟨_,_,f,fm,s,j,k,u,v,t,eq,lt,F,ou,_⟩
    exact notDiv f r fm rm s n j u p (by omega) F ou E' eq.symm
  · rintro ⟨_,_,f,fm,s,j,k,u,v,t,eq,lt,F,ou,_⟩
    exact notDiv f r fm rm s n j u p (by omega) F ou E' eq.symm
  · rintro ⟨_,_,f,fm,s,j,k,d,u,v,w,t,h',c',eq,lt,F,ou,_⟩
    exact notDiv f r fm rm s n j u p (by omega) F ou E' eq.symm
  · rintro ⟨_,_,f,fm,s,j,k,d,u,v,w,t,eq,lt,F,ou,_⟩
    exact notDiv f r fm rm s n j u p (by omega) F ou E' eq.symm
  · rintro ⟨_,_,f,fm,s,u,v,w,z,t,eq,hs,F,ou,_⟩
    exact notDiv f r fm rm s n 0 u p (by omega) F ou E' eq.symm
  · rintro ⟨_,_,f,fm,s,u,v,w,z,t,eq,hs,F,ou,_⟩
    exact notDiv f r fm rm s n 0 u p (by omega) F ou E' eq.symm
  · rintro ⟨_,_,f,fm,s,j,u,t,k,d,q,eq,lt,F,ou,_⟩
    exact notDiv f r fm rm s n j u p lt F ou E' eq.symm
  · rintro ⟨_,_,f,fm,s,j,u,t,k,d,q,eq,lt,F,ou,_⟩
    exact notDiv f r fm rm s n j u p lt F ou E' eq.symm
  · rintro ⟨_,_,f,fm,s,j,u,t,k,eq,lt,F,ou,_⟩
    exact notDiv f r fm rm s n j u p lt F ou E' eq.symm
  · rintro ⟨_,_,f,fm,s,t,h',c',eq,F',_⟩
    have H := sameProduct r f rm fm n s p (2*t) E' F' eq
    omega
  · rintro ⟨_,_,f,fm,s,t,h',c',eq,F',_⟩
    have H := sameProduct r f rm fm n s p (2*t) E' F' eq
    omega
  · rintro ⟨_,_,f,fm,s,h',b',v',k',d',eq,F',Q,PP',hk,B',_⟩
    have H := sameProduct r f rm fm n s p (1+2*(4^h'*b')) E' F' eq
    have U : 4^h*b=4^h'*b' := by unfold p at H; omega
    obtain ⟨hh,bb⟩ := ShadowBurdaDyadicEvenReturnFreshV2.unique4 h h' b b' B (by omega) U
    rw [←hh,←bb,F] at Q
    omega
  · rintro ⟨_,_,f,fm,s,h',b',v',eq,F',Q,B',_⟩
    have H := sameProduct r f rm fm n s p (1+2*(4^h'*b')) E' F' eq
    have U : 4^h*b=4^h'*b' := by unfold p at H; omega
    obtain ⟨hh,bb⟩ := ShadowBurdaDyadicEvenReturnFreshV2.unique4 h h' b b' B B' U
    rw [←hh,←bb,F] at Q
    omega
def witnessRow : Row := ⟨1,⟨⟨365,2048⟩,⟨1171,6561⟩,false⟩⟩
theorem witness : Guard 3987132781 := by
  refine ⟨by decide,by decide,witnessRow,by simp [witnessRow,entries],1946842,0,3193307883,199581742,?_,?_,?_,by decide,?_⟩
  all_goals decide +kernel
end ShadowBurdaDyadicMod3Net
