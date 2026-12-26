import ShadowBurdaDyadicEvenRule
namespace ShadowBurdaDyadicEvenNet
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicAdjacentNet (phase outsideThree offAdj offRational)
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
theorem uniqueRows : entries.all (fun r => entries.all (fun f => decide
    (r.e.root.a≠f.e.root.a ∨ (r.sep=f.sep ∧ r.e.base.a=f.e.base.a ∧ r.e.base.d=f.e.base.d))))=true := by
  decide +kernel
theorem notOdd (r : Row) (rm : r∈entries) (t h b : Nat)
    (E : r.e.base.at t+1=2^r.sep*(1+2*(4^h*b))) : ¬ShadowBurdaDyadicAdjacentNet.Guard (r.e.root.at t) := by
  rintro ⟨_,_,f,fm,u,p,k,c,eq,F,_,_,_⟩
  have ep := congrArg (fun x : Nat=>x%2048) eq
  change r.e.root.at t%2048=f.e.root.at u%2048 at ep
  rw [phase r rm t,phase f fm u] at ep
  have H := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp uniqueRows r rm) f fm)
  obtain ⟨S,A,D⟩ := H.resolve_left (by omega)
  have Hr := List.all_eq_true.mp entryOK r rm
  have Hf := List.all_eq_true.mp entryOK f fm
  simp only [Bool.and_eq_true] at Hr Hf
  have dr := (of_decide_eq_true Hr.1.2).2.1
  have df := (of_decide_eq_true Hf.1.2).2.1
  simp only [Prog.at] at eq
  rw [dr,df,ep] at eq
  have tu : t=u := by omega
  have ex : r.e.base.at t=f.e.base.at u := by simp [Prog.at,A,D,tu]
  rw [←ex,←S,E] at F
  have G := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2)) F
  omega
def Guard (i : Nat) : Prop :=
  i%3≠2 ∧ i%54≠9 ∧ ∃ r : Row, r∈entries ∧ ∃ t h b : Nat,
    i=r.e.root.at t ∧ r.e.base.at t+1=2^r.sep*(1+2*(4^h*b)) ∧ ∃ f : ShadowBurdaGroup1Minus1.PairRow, f∈ShadowBurdaAdjacentEvenV2.rows ∧ ∃ s : Nat, 3^h*b=f.root.at s
theorem net (i : Nat) (g : Guard i) :
    LiveNow i ∧ ¬CompressionDelta.Updated i ∧
    i%2048≠1037 ∧ i%2048≠1663 ∧ i%2048≠471 ∧ i%2048≠1175 ∧
    ¬ShadowBurdaThreeBank.Guard i ∧ ¬ShadowBurdaAdjacentAdaptiveV3.Guard i ∧
    ¬ShadowBurdaAdjacentEvenV2.Guard i ∧
    ¬ShadowBurdaRational13NetV2.Guard i ∧ ¬ShadowBurdaRational13CheapNet.Guard i ∧
    ¬ShadowBurdaRational13LowNetV2.Guard i ∧ ¬ShadowBurdaDirectLowV2.Guard i ∧ ¬ShadowBurdaDyadicAdjacentNet.Guard i ∧ Transfer i := by
  obtain ⟨h3,h54,r,rm,t,h,b,rfl,E,f,fm,s,F⟩ := g
  have H := List.all_eq_true.mp entryOK r rm
  simp only [Bool.and_eq_true] at H
  have ed := (of_decide_eq_true H.1.2).2.1
  have safe := sound r.e.root.a H.2
  have eq : r.e.root.at t=ShadowBurdaGenericFreshV2.a r.e.root.a t := by unfold Prog.at ShadowBurdaGenericFreshV2.a; rw [ed]
  rw [eq] at h3 h54
  obtain ⟨l,cc,x,y,z,v⟩ := ShadowBurdaGenericFreshV2.net _ _ safe h3 h54
  rw [←eq] at l cc x y z v
  refine ⟨l,cc,x,y,z,v,outsideThree r rm t,?_,?_,?_,?_,?_,?_,notOdd r rm t h b E, ShadowBurdaDyadicEvenRule.transfer r rm t h b E f fm s F⟩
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
end ShadowBurdaDyadicEvenNet
