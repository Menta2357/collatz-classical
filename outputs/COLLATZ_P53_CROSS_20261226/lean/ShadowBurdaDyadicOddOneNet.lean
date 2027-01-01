import ShadowBurdaDyadicOddOneV2
namespace ShadowBurdaDyadicOddOneNet
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicAdjacentNet (phase outsideThree offAdj offRational)
open ShadowBurdaDyadicEvenNet (uniqueRows)
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
theorem notMultiple (r f : Row) (rm : r∈entries) (fm : f∈entries) (n u t b : Nat)
    (E : r.e.base.at n+1=2^(r.sep-1)*(17+32*t)) (F : f.e.base.at u+1=2^f.sep*b)
    (eq : r.e.root.at n=f.e.root.at u) : False := by
  have ep := congrArg (fun x : Nat=>x%2048) eq
  change r.e.root.at n%2048=f.e.root.at u%2048 at ep
  rw [phase r rm n,phase f fm u] at ep
  have H := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp uniqueRows r rm) f fm)
  obtain ⟨S,A,D⟩ := H.resolve_left (by omega)
  have Hr := List.all_eq_true.mp entryOK r rm
  have Hf := List.all_eq_true.mp entryOK f fm
  simp only [Bool.and_eq_true] at Hr Hf
  have dr := (of_decide_eq_true Hr.1.2).2.1
  have df := (of_decide_eq_true Hf.1.2).2.1
  have hk := (of_decide_eq_true Hr.1.2).2.2.2.1
  simp only [Prog.at] at eq
  rw [dr,df,ep] at eq
  have tu : n=u := by omega
  have ex : r.e.base.at n=f.e.base.at u := by simp [Prog.at,A,D,tu]
  rw [←ex,←S,E,show (2:Nat)^r.sep=2^(r.sep-1)*2 by rw [←Nat.pow_succ]; congr 1; omega,Nat.mul_assoc] at F
  have G := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2)) F
  omega
theorem notPortCore (r f : Row) (rm : r∈entries) (fm : f∈entries) (n u t b : Nat)
    (E : r.e.base.at n+1=2^(r.sep-1)*(17+32*t)) (F : f.e.base.at u+1=2^(f.sep-1)*(4*b+3))
    (eq : r.e.root.at n=f.e.root.at u) : False := by
  have ep := congrArg (fun x : Nat=>x%2048) eq
  change r.e.root.at n%2048=f.e.root.at u%2048 at ep
  rw [phase r rm n,phase f fm u] at ep
  have H := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp uniqueRows r rm) f fm)
  obtain ⟨S,A,D⟩ := H.resolve_left (by omega)
  have Hr := List.all_eq_true.mp entryOK r rm
  have Hf := List.all_eq_true.mp entryOK f fm
  simp only [Bool.and_eq_true] at Hr Hf
  have dr := (of_decide_eq_true Hr.1.2).2.1
  have df := (of_decide_eq_true Hf.1.2).2.1
  simp only [Prog.at] at eq
  rw [dr,df,ep] at eq
  have tu : n=u := by omega
  have ex : r.e.base.at n=f.e.base.at u := by simp [Prog.at,A,D,tu]
  rw [←ex,←S,E] at F
  have G := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2)) F
  omega
theorem notPort (r : Row) (rm : r∈entries) (n t : Nat)
    (E : r.e.base.at n+1=2^(r.sep-1)*(17+32*t)) : ¬ShadowBurdaDyadicOddNet.Guard (r.e.root.at n) := by
  rintro ⟨_,_,f,fm,u,v,eq,F,_,_,_,_⟩
  exact notPortCore r f rm fm n u t v E F eq
theorem notOdd (r : Row) (rm : r∈entries) (n t : Nat)
    (E : r.e.base.at n+1=2^(r.sep-1)*(17+32*t)) : ¬ShadowBurdaDyadicAdjacentNet.Guard (r.e.root.at n) := by
  rintro ⟨_,_,f,fm,u,p,k,c,eq,F,_,_,_⟩
  exact notMultiple r f rm fm n u t (2*p) E F eq
theorem notEven (r : Row) (rm : r∈entries) (n t : Nat)
    (E : r.e.base.at n+1=2^(r.sep-1)*(17+32*t)) : ¬ShadowBurdaDyadicEvenNet.Guard (r.e.root.at n) := by
  rintro ⟨_,_,f,fm,u,k,b,eq,F,_,_,_,_⟩
  exact notMultiple r f rm fm n u t (1+2*(4^k*b)) E F eq
def Guard (i : Nat) : Prop :=
  i%3≠2 ∧ i%54≠9 ∧ ∃ r : Row, r∈entries ∧ ∃ n t h c : Nat,
    i=r.e.root.at n ∧ r.e.base.at n+1=2^(r.sep-1)*(17+32*t) ∧ 6+9*t=2^h*c ∧ c%2=1 ∧ (3^h*c)%4=3
theorem net (i : Nat) (g : Guard i) :
    LiveNow i ∧ ¬CompressionDelta.Updated i ∧
    i%2048≠1037 ∧ i%2048≠1663 ∧ i%2048≠471 ∧ i%2048≠1175 ∧
    ¬ShadowBurdaThreeBank.Guard i ∧ ¬ShadowBurdaAdjacentAdaptiveV3.Guard i ∧
    ¬ShadowBurdaAdjacentEvenV2.Guard i ∧
    ¬ShadowBurdaRational13NetV2.Guard i ∧ ¬ShadowBurdaRational13CheapNet.Guard i ∧
    ¬ShadowBurdaRational13LowNetV2.Guard i ∧ ¬ShadowBurdaDirectLowV2.Guard i ∧ ¬ShadowBurdaDyadicAdjacentNet.Guard i ∧ ¬ShadowBurdaDyadicEvenNet.Guard i ∧ ¬ShadowBurdaDyadicOddNet.Guard i ∧ Transfer i := by
  obtain ⟨h3,h54,r,rm,t,n,h,b,rfl,E,F,odd,ph⟩ := g
  have H := List.all_eq_true.mp entryOK r rm
  simp only [Bool.and_eq_true] at H
  have ed := (of_decide_eq_true H.1.2).2.1
  have safe := sound r.e.root.a H.2
  have eq : r.e.root.at t=ShadowBurdaGenericFreshV2.a r.e.root.a t := by unfold Prog.at ShadowBurdaGenericFreshV2.a; rw [ed]
  rw [eq] at h3 h54
  obtain ⟨l,cc,x,y,z,v⟩ := ShadowBurdaGenericFreshV2.net _ _ safe h3 h54
  rw [←eq] at l cc x y z v
  refine ⟨l,cc,x,y,z,v,outsideThree r rm t,?_,?_,?_,?_,?_,?_,notOdd r rm t n E,notEven r rm t n E,notPort r rm t n E, ShadowBurdaDyadicOddOneV2.transfer r rm t n h b E F odd ph⟩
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
end ShadowBurdaDyadicOddOneNet
