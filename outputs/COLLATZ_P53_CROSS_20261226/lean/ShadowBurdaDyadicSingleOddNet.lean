import ShadowBurdaDyadicSingleOdd
namespace ShadowBurdaDyadicSingleOddNet
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicAdjacentNet (phase outsideThree offAdj offRational)
open ShadowBurdaDyadicEvenNet (uniqueRows)
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
theorem notMultiple (r f : Row) (rm : r∈entries) (fm : f∈entries) (n s j u b : Nat)
    (hj : j+1<r.sep) (E : r.e.base.at n+1=2^j*u) (odd : u%2=1)
    (F : f.e.base.at s+1=2^(f.sep-1)*b) (eq : r.e.root.at n=f.e.root.at s) : False := by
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
  rw [←ex,←S,E] at F
  have pow : (2:Nat)^(r.sep-1)=2^j*(2*2^(r.sep-j-2)) := by
    rw [Nat.mul_comm 2,←Nat.pow_succ,←Nat.pow_add]; congr 1; omega
  rw [pow,Nat.mul_assoc] at F
  have G := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2)) F
  rw [Nat.mul_assoc] at G
  omega
theorem notOdd (r : Row) (rm : r∈entries) (n j u : Nat) (hj : j+1<r.sep)
    (E : r.e.base.at n+1=2^j*u) (odd : u%2=1) : ¬ShadowBurdaDyadicAdjacentNet.Guard (r.e.root.at n) := by
  rintro ⟨_,_,f,fm,s,p,k,c,eq,F,_,_,_⟩
  have hk : 1≤f.sep := by
    have H := List.all_eq_true.mp entryOK f fm
    simp only [Bool.and_eq_true] at H
    exact (of_decide_eq_true H.1.2).2.2.2.1
  rw [show (2:Nat)^f.sep=2^(f.sep-1)*2 by rw [←Nat.pow_succ]; congr 1; omega,Nat.mul_assoc] at F
  exact notMultiple r f rm fm n s j u (2*(2*p)) hj E odd F eq
theorem notEven (r : Row) (rm : r∈entries) (n j u : Nat) (hj : j+1<r.sep)
    (E : r.e.base.at n+1=2^j*u) (odd : u%2=1) : ¬ShadowBurdaDyadicEvenNet.Guard (r.e.root.at n) := by
  rintro ⟨_,_,f,fm,s,k,b,eq,F,_,_,_,_⟩
  have hk : 1≤f.sep := by
    have H := List.all_eq_true.mp entryOK f fm
    simp only [Bool.and_eq_true] at H
    exact (of_decide_eq_true H.1.2).2.2.2.1
  rw [show (2:Nat)^f.sep=2^(f.sep-1)*2 by rw [←Nat.pow_succ]; congr 1; omega,Nat.mul_assoc] at F
  exact notMultiple r f rm fm n s j u (2*(1+2*(4^k*b))) hj E odd F eq
theorem notPort (r : Row) (rm : r∈entries) (n j u : Nat) (hj : j+1<r.sep)
    (E : r.e.base.at n+1=2^j*u) (odd : u%2=1) : ¬ShadowBurdaDyadicOddNet.Guard (r.e.root.at n) := by
  rintro ⟨_,_,f,fm,s,t,eq,F,_,_,_,_⟩
  exact notMultiple r f rm fm n s j u (4*t+3) hj E odd F eq
theorem notOne (r : Row) (rm : r∈entries) (n j u : Nat) (hj : j+1<r.sep)
    (E : r.e.base.at n+1=2^j*u) (odd : u%2=1) : ¬ShadowBurdaDyadicOddOneNet.Guard (r.e.root.at n) := by
  rintro ⟨_,_,f,fm,s,t,h,c,eq,F,_,_,_⟩
  exact notMultiple r f rm fm n s j u (17+32*t) hj E odd F eq
def Guard (i : Nat) : Prop :=
  i%3≠2 ∧ i%54≠9 ∧ ∃ r : Row, r∈entries ∧ ∃ n j u t : Nat,
    i=r.e.root.at n ∧ j+1<r.sep ∧ r.e.base.at n+1=2^j*u ∧ u%2=1 ∧
    3*u+1=2^(r.sep-j)*(2*t+1) ∧ ∃ f : PairRow, f∈ShadowBurdaDyadicOddPort.rows ∧ ∃ s : Nat,t=f.root.at s

theorem net (i : Nat) (g : Guard i) :
    LiveNow i ∧ ¬CompressionDelta.Updated i ∧
    i%2048≠1037 ∧ i%2048≠1663 ∧ i%2048≠471 ∧ i%2048≠1175 ∧
    ¬ShadowBurdaThreeBank.Guard i ∧ ¬ShadowBurdaAdjacentAdaptiveV3.Guard i ∧
    ¬ShadowBurdaAdjacentEvenV2.Guard i ∧
    ¬ShadowBurdaRational13NetV2.Guard i ∧ ¬ShadowBurdaRational13CheapNet.Guard i ∧
    ¬ShadowBurdaRational13LowNetV2.Guard i ∧ ¬ShadowBurdaDirectLowV2.Guard i ∧ ¬ShadowBurdaDyadicAdjacentNet.Guard i ∧ ¬ShadowBurdaDyadicEvenNet.Guard i ∧ ¬ShadowBurdaDyadicOddNet.Guard i ∧ ¬ShadowBurdaDyadicOddOneNet.Guard i ∧ Transfer i := by
  obtain ⟨h3,h54,r,rm,t,j,u,n,rfl,hj,E,odd,F,f,fm,s,G⟩ := g
  have H := List.all_eq_true.mp entryOK r rm
  simp only [Bool.and_eq_true] at H
  have ed := (of_decide_eq_true H.1.2).2.1
  have safe := sound r.e.root.a H.2
  have eq : r.e.root.at t=ShadowBurdaGenericFreshV2.a r.e.root.a t := by unfold Prog.at ShadowBurdaGenericFreshV2.a; rw [ed]
  rw [eq] at h3 h54
  obtain ⟨l,cc,x,y,z,v⟩ := ShadowBurdaGenericFreshV2.net _ _ safe h3 h54
  rw [←eq] at l cc x y z v
  refine ⟨l,cc,x,y,z,v,outsideThree r rm t,?_,?_,?_,?_,?_,?_,notOdd r rm t j u hj E odd,notEven r rm t j u hj E odd,notPort r rm t j u hj E odd,notOne r rm t j u hj E odd, ShadowBurdaDyadicSingleOdd.transfer r rm t j u n (by omega) E odd F f fm s G⟩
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
end ShadowBurdaDyadicSingleOddNet
