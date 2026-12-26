import ShadowBurdaDyadicQuadOddV2
namespace ShadowBurdaDyadicQuadOddNet
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicAdjacentNet (phase outsideThree offAdj offRational)
open ShadowBurdaDyadicEvenNet (uniqueRows)
open ShadowBurdaDyadicSingleOddNet (notOdd notEven notPort notOne)
open ShadowBurdaDyadicMultiOddNetV2 (notSingleCore)
open ShadowBurdaDyadicTripleOddNet (notTwoCore)
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
private theorem valuationLower (j k u v : Nat) (lt : j<k) (odd : u%2=1)
    (E : 2^j*u=2^k*v) : False := by
  have P : (2:Nat)^k=2^j*(2*2^(k-j-1)) := by
    rw [Nat.mul_comm 2,←Nat.pow_succ,←Nat.pow_add]; congr 1; omega
  rw [P,Nat.mul_assoc] at E
  have G := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2)) E
  rw [Nat.mul_assoc] at G
  omega

private theorem oddEqual (j k u v : Nat) (ou : u%2=1) (ov : v%2=1)
    (E : 2^j*u=2^k*v) : j=k ∧ u=v := by
  have jk : j=k := by
    rcases Nat.lt_trichotomy j k with lt|eq|gt
    · exact (valuationLower j k u v lt ou E).elim
    · exact eq
    · exact (valuationLower k j v u gt ov E.symm).elim
  rw [←jk] at E
  exact ⟨jk,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2)) E⟩
theorem notTripleOld (r f : Row) (rm : r∈entries) (fm : f∈entries)
    (n s k b' d' u v w z u' v' w' p' : Nat) (hs : r.sep=4)
    (E : r.e.base.at n+1=2^0*u) (ou : u%2=1) (ov : v%2=1) (F : 3*u+1=2^(1+0)*v)
    (G : 3*v+1=2^(1+0)*w) (ow : w%2=1) (J : 3*w+1=2^1*z) (oz : z%2=1)
    (E' : f.e.base.at s+1=2^k*u') (ou' : u'%2=1) (ov' : v'%2=1) (F' : 3*u'+1=2^(1+b')*v')
    (G' : 3*v'+1=2^(1+d')*w') (ow' : w'%2=1) (J' : 3*w'+1=2^(f.sep-k-2-b'-d')*p')
    (eq : r.e.root.at n=f.e.root.at s) : False := by
  have ep := congrArg (fun x : Nat=>x%2048) eq
  change r.e.root.at n%2048=f.e.root.at s%2048 at ep
  rw [phase r rm n,phase f fm s] at ep
  have H := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp uniqueRows r rm) f fm)
  obtain ⟨S,A,D⟩ := H.resolve_left (by omega)
  have Hr := List.all_eq_true.mp entryOK r rm
  have Hf := List.all_eq_true.mp entryOK f fm
  simp only [Bool.and_eq_true] at Hr Hf
  have dr := (of_decide_eq_true Hr.1.2).2.1
  have df := (of_decide_eq_true Hf.1.2).2.1
  simp only [Prog.at] at eq
  rw [dr,df,ep] at eq
  have ns : n=s := by omega
  have ex : r.e.base.at n=f.e.base.at s := by simp [Prog.at,A,D,ns]
  rw [←ex,E] at E'
  obtain ⟨jk,uv⟩ := oddEqual 0 k u u' ou ou' E'
  rw [←uv,F] at F'
  obtain ⟨bb,vv⟩ := oddEqual (1+0) (1+b') v v' ov ov' F'
  have bb' : 0=b' := by omega
  rw [←vv,G] at G'
  obtain ⟨dd,ww⟩ := oddEqual (1+0) (1+d') w w' ow ow' G'
  have dd' : 0=d' := by omega
  rw [←ww,←S,←jk,←bb',←dd',J] at J'
  rw [hs] at J'
  exact valuationLower 1 (4-0-2-0-0) z p' (by decide) oz J'
def Guard (i : Nat) : Prop :=
  i%3≠2 ∧ i%54≠9 ∧ ∃ r : Row, r∈entries ∧ ∃ n u v w z t : Nat,
    i=r.e.root.at n ∧ r.sep=4 ∧ r.e.base.at n+1=2^0*u ∧ u%2=1 ∧ v%2=1 ∧ w%2=1 ∧ z%2=1 ∧
    3*u+1=2^1*v ∧ 3*v+1=2^1*w ∧ 3*w+1=2^1*z ∧ 3*z+1=2^1*(512*t+196) ∧ ∃ f : PairRow, f∈ShadowBurdaDyadicOddPort.rows ∧ ∃ s : Nat,9*t+3=f.root.at s
theorem net (i : Nat) (g : Guard i) :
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
  · apply ShadowBurdaDyadicQuadOddV2.transfer r rm n u v w z (512*t+196) hs (by simpa using E) ou ov ow oz F G J Q
    rw [show 512*t+196+81=512*t+277 by omega]
    exact (ShadowBurdaDyadicQuadOddV2.pair t f fm s P).mp
end ShadowBurdaDyadicQuadOddNet
