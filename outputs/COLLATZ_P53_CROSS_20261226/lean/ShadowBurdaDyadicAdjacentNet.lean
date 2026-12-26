import ShadowBurdaDyadicAdjacent
namespace ShadowBurdaDyadicAdjacentNet
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
theorem phase (r : Row) (rm : r∈entries) (t : Nat) : r.e.root.at t%2048=r.e.root.a := by
  have H := List.all_eq_true.mp entryOK r rm
  simp only [Bool.and_eq_true] at H
  have ed := (of_decide_eq_true H.1.2).2.1
  have safe := sound r.e.root.a H.2
  have ht := safe.1.1
  unfold Prog.at
  rw [ed]
  omega
theorem sepThree : entries.all (fun r => ShadowBurdaThreeBank.banks.all (fun b =>
    (ShadowBurdaThreeBank.safeEntries b).all (fun f => decide (f.root.d=2048 ∧ r.e.root.a≠f.root.a))))=true := by
  decide +kernel
theorem outsideThree (r : Row) (rm : r∈entries) (t : Nat) : ¬ShadowBurdaThreeBank.Guard (r.e.root.at t) := by
  rintro ⟨_,_,b,bm,f,fm,s,sm,w,eq⟩
  have H := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp sepThree r rm) b bm) f fm)
  have fcheck := (List.mem_filter.mp fm).2
  have hf := (sound f.root.a fcheck).1.1
  have ep := congrArg (fun n : Nat=>n%2048) eq
  change r.e.root.at t%2048=(ShadowBurdaGenericCheck.cylinder f s w)%2048 at ep
  rw [phase r rm t] at ep
  unfold ShadowBurdaGenericCheck.cylinder Prog.at at ep
  rw [H.1] at ep
  exact H.2 (by omega)
theorem sepAdj : entries.all (fun r => ShadowBurdaAdjacentAdaptiveV3.entries.all (fun f =>
    decide (f.root.d=2048 ∧ f.root.a<2048 ∧ r.e.root.a≠f.root.a)))=true := by decide +kernel
theorem offAdj (r : Row) (rm : r∈entries) (t : Nat)
    (f : Entry) (fm : f∈ShadowBurdaAdjacentAdaptiveV3.entries) (u : Nat) (eq : r.e.root.at t=f.root.at u) : False := by
  have H := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp sepAdj r rm) f fm)
  have ep := congrArg (fun n : Nat=>n%2048) eq
  change r.e.root.at t%2048=f.root.at u%2048 at ep
  rw [phase r rm t] at ep
  unfold Prog.at at ep
  rw [H.1] at ep
  exact H.2.2 (by omega)
theorem sepRational : entries.all (fun r => ShadowBurdaRational13.entries.all (fun f =>
    decide (r.e.root.a≠f.phase)))=true := by decide +kernel
theorem offRational (r : Row) (rm : r∈entries) (t : Nat)
    (f : ShadowBurdaRational13.Row) (fm : f∈ShadowBurdaRational13.entries) (u : Nat)
    (eq : r.e.root.at t=f.root.at u) : False := by
  have H := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp sepRational r rm) f fm)
  have ep := congrArg (fun n : Nat=>n%2048) eq
  change r.e.root.at t%2048=f.root.at u%2048 at ep
  rw [phase r rm t,ShadowBurdaRational13NetV2.phase f fm u] at ep
  exact H ep
def Guard (i : Nat) : Prop :=
  i%3≠2 ∧ i%54≠9 ∧ ∃ r : Row, r∈entries ∧ ∃ t p h c : Nat,
    i=r.e.root.at t ∧ r.e.base.at t+1=2^r.sep*(2*p) ∧ p+1=2^h*c ∧ c%2=1 ∧ (3^h*c)%4=3
theorem net (i : Nat) (g : Guard i) :
    LiveNow i ∧ ¬CompressionDelta.Updated i ∧
    i%2048≠1037 ∧ i%2048≠1663 ∧ i%2048≠471 ∧ i%2048≠1175 ∧
    ¬ShadowBurdaThreeBank.Guard i ∧ ¬ShadowBurdaAdjacentAdaptiveV3.Guard i ∧
    ¬ShadowBurdaAdjacentEvenV2.Guard i ∧
    ¬ShadowBurdaRational13NetV2.Guard i ∧ ¬ShadowBurdaRational13CheapNet.Guard i ∧
    ¬ShadowBurdaRational13LowNetV2.Guard i ∧ ¬ShadowBurdaDirectLowV2.Guard i ∧ Transfer i := by
  obtain ⟨h3,h54,r,rm,t,p,h,c,rfl,E,ent,odd,ph⟩ := g
  have H := List.all_eq_true.mp entryOK r rm
  simp only [Bool.and_eq_true] at H
  have ed := (of_decide_eq_true H.1.2).2.1
  have safe := sound r.e.root.a H.2
  have eq : r.e.root.at t=ShadowBurdaGenericFreshV2.a r.e.root.a t := by unfold Prog.at ShadowBurdaGenericFreshV2.a; rw [ed]
  rw [eq] at h3 h54
  obtain ⟨l,cc,x,y,z,v⟩ := ShadowBurdaGenericFreshV2.net _ _ safe h3 h54
  rw [←eq] at l cc x y z v
  refine ⟨l,cc,x,y,z,v,outsideThree r rm t,?_,?_,?_,?_,?_,?_,transfer r rm t p h c E ent odd ph⟩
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
end ShadowBurdaDyadicAdjacentNet
