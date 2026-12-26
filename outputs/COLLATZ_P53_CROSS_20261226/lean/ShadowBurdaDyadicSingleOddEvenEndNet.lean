import ShadowBurdaDyadicSingleOddEvenEnd
namespace ShadowBurdaDyadicSingleOddEvenEndNet
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicAdjacentNet (phase outsideThree offAdj offRational)
open ShadowBurdaDyadicEvenNet (uniqueRows)
open ShadowBurdaDyadicSingleOddNet (notOdd notEven notPort notOne)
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
theorem notSingle (r : Row) (rm : r∈entries) (n j u p : Nat)
    (E : r.e.base.at n+1=2^j*u) (odd : u%2=1) (F : 3*u+1=2^(r.sep-j)*p) (even : p%2=0) :
    ¬ShadowBurdaDyadicSingleOddNet.Guard (r.e.root.at n) := by
  rintro ⟨_,_,f,fm,s,k,v,t,eq,_,E',odd',F',_,_,_,_⟩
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
  have jk : j=k := by
    rcases Nat.lt_trichotomy j k with lt|eq|gt
    · exact (valuationLower j k u v lt odd E').elim
    · exact eq
    · exact (valuationLower k j v u gt odd' E'.symm).elim
  rw [←jk] at E'
  have uv := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2)) E'
  rw [←uv,←jk,←S,F] at F'
  have pp := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2)) F'
  omega
def Paid (p : Nat) : Prop :=
  (∃ v h c : Nat, p=16*v+10 ∧ 3*v+3=2^h*c ∧ c%2=1 ∧ (3^h*c)%4=3) ∨
  (∃ v h b : Nat, p=16*v+2 ∧ 3*v=4^h*b ∧
   ∃ f : ShadowBurdaGroup1Minus1.PairRow, f∈ShadowBurdaAdjacentEvenV2.rows ∧ ∃ s : Nat, 3^h*b=f.root.at s)
theorem paidEven (p : Nat) (H : Paid p) : p%2=0 := by
  rcases H with ⟨v,h,c,eq,_,_,_⟩|⟨v,h,b,eq,_,_,_,_,_⟩ <;> omega
theorem paidConv (p : Nat) (H : Paid p) : Converges (p+3) → Converges p := by
  rcases H with ⟨v,h,c,rfl,E,odd,ph⟩|⟨v,h,b,rfl,E,f,fm,s,G⟩
  · rw [show 16*v+10+3=16*v+13 by omega]
    exact (ShadowBurdaDyadicSingleOddEvenEnd.pairOdd v h c E odd ph).mp
  · rw [show 16*v+2+3=16*v+5 by omega]
    exact (ShadowBurdaDyadicSingleOddEvenEnd.pairEven v h b E f fm s G).mp
def Guard (i : Nat) : Prop :=
  i%3≠2 ∧ i%54≠9 ∧ ∃ r : Row, r∈entries ∧ ∃ n j u p : Nat,
    i=r.e.root.at n ∧ j+1<r.sep ∧ r.e.base.at n+1=2^j*u ∧ u%2=1 ∧
    3*u+1=2^(r.sep-j)*p ∧ Paid p

theorem net (i : Nat) (g : Guard i) :
    LiveNow i ∧ ¬CompressionDelta.Updated i ∧
    i%2048≠1037 ∧ i%2048≠1663 ∧ i%2048≠471 ∧ i%2048≠1175 ∧
    ¬ShadowBurdaThreeBank.Guard i ∧ ¬ShadowBurdaAdjacentAdaptiveV3.Guard i ∧
    ¬ShadowBurdaAdjacentEvenV2.Guard i ∧
    ¬ShadowBurdaRational13NetV2.Guard i ∧ ¬ShadowBurdaRational13CheapNet.Guard i ∧
    ¬ShadowBurdaRational13LowNetV2.Guard i ∧ ¬ShadowBurdaDirectLowV2.Guard i ∧ ¬ShadowBurdaDyadicAdjacentNet.Guard i ∧ ¬ShadowBurdaDyadicEvenNet.Guard i ∧ ¬ShadowBurdaDyadicOddNet.Guard i ∧ ¬ShadowBurdaDyadicOddOneNet.Guard i ∧ ¬ShadowBurdaDyadicSingleOddNet.Guard i ∧ Transfer i := by
  obtain ⟨h3,h54,r,rm,t,j,u,n,rfl,hj,E,odd,F,P⟩ := g
  have H := List.all_eq_true.mp entryOK r rm
  simp only [Bool.and_eq_true] at H
  have ed := (of_decide_eq_true H.1.2).2.1
  have safe := sound r.e.root.a H.2
  have eq : r.e.root.at t=ShadowBurdaGenericFreshV2.a r.e.root.a t := by unfold Prog.at ShadowBurdaGenericFreshV2.a; rw [ed]
  rw [eq] at h3 h54
  obtain ⟨l,cc,x,y,z,v⟩ := ShadowBurdaGenericFreshV2.net _ _ safe h3 h54
  rw [←eq] at l cc x y z v
  refine ⟨l,cc,x,y,z,v,outsideThree r rm t,?_,?_,?_,?_,?_,?_,notOdd r rm t j u hj E odd,notEven r rm t j u hj E odd,notPort r rm t j u hj E odd,notOne r rm t j u hj E odd, notSingle r rm t j u n E odd F (paidEven n P), ShadowBurdaDyadicSingleOddEvenEnd.transfer r rm t j u n (by omega) E odd F (paidConv n P)⟩
  · rintro ⟨_,_,f,fm,s,p,h,b,eq,_,_,_,_,_⟩
    exact offAdj r rm t f fm s eq
  · rintro ⟨_,_,f,fm,s,h,b,eq,_,_,_,_,_⟩
    exact offAdj r rm t f fm s eq
  · rintro ⟨_,_,f,fm,s,p,v,b,eq,_,_,_,_⟩
    exact offRational r rm t f fm s eq
  · rintro ⟨_,_,f,fm,s,p,v,b,eq,_,_,_⟩
    exact offRational r rm t f fm s eq
  · rintro ⟨_,_,f,fm,s,p,v,b,eq,_,_,_,_⟩
    exact offRational r rm t f fm s eq
  · rintro ⟨_,_,f,fm,s,p,v,b,eq,_,_,_,_⟩
    exact offRational r rm t f fm s eq
end ShadowBurdaDyadicSingleOddEvenEndNet
