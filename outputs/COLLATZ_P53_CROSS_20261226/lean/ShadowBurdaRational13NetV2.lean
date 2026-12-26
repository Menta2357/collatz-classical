import ShadowBurdaRational13
namespace ShadowBurdaRational13NetV2
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaRational13
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
theorem rootForm (e : Row) (em : e∈entries) (t : Nat) :
    e.root.at t=ShadowBurdaGenericFreshV2.a e.phase (e.root.a/2048+(e.root.d/2048)*t) := by
  have H := List.all_eq_true.mp checked e em
  simp only [entryOK,Bool.and_eq_true] at H
  have P := of_decide_eq_true H.1.2
  have A := Nat.mod_add_div e.root.a 2048
  have D := Nat.mod_add_div e.root.d 2048
  rw [P.2.2.1] at A
  rw [P.2.2.2,Nat.zero_add] at D
  unfold Prog.at ShadowBurdaGenericFreshV2.a
  calc
    e.root.a+e.root.d*t=(e.phase+2048*(e.root.a/2048))+(2048*(e.root.d/2048))*t := by calc
      e.root.a+e.root.d*t=(e.phase+2048*(e.root.a/2048))+e.root.d*t := congrArg (fun n : Nat => n+e.root.d*t) A.symm
      _=(e.phase+2048*(e.root.a/2048))+(2048*(e.root.d/2048))*t := congrArg (fun n : Nat => (e.phase+2048*(e.root.a/2048))+n*t) D.symm
    _=e.phase+2048*(e.root.a/2048+(e.root.d/2048)*t) := by rw [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

theorem phase (e : Row) (em : e∈entries) (t : Nat) : e.root.at t%2048=e.phase := by
  have H := List.all_eq_true.mp checked e em
  simp only [entryOK,Bool.and_eq_true] at H
  have safe := ShadowBurdaGenericCheck.sound e.phase H.2
  have lt := safe.1.1
  rw [rootForm e em t]
  unfold ShadowBurdaGenericFreshV2.a
  omega

theorem sepThree : entries.all (fun e => ShadowBurdaThreeBank.banks.all (fun b =>
    (ShadowBurdaThreeBank.safeEntries b).all (fun f => decide (f.root.d=2048 ∧ e.phase≠f.root.a))))=true := by
  decide +kernel

theorem outsideThree (e : Row) (em : e∈entries) (t : Nat) : ¬ShadowBurdaThreeBank.Guard (e.root.at t) := by
  intro G
  obtain ⟨_,_,b,bm,f,fm,r,rm,w,eq⟩ := G
  have H := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp sepThree e em) b bm) f fm)
  have fcheck := (List.mem_filter.mp fm).2
  have hf := (ShadowBurdaGenericCheck.sound f.root.a fcheck).1.1
  have eqm := congrArg (fun q : Nat => q%2048) eq
  change e.root.at t%2048=(ShadowBurdaGenericCheck.cylinder f r w)%2048 at eqm
  rw [phase e em t] at eqm
  unfold ShadowBurdaGenericCheck.cylinder Prog.at at eqm
  rw [H.1] at eqm
  apply H.2
  omega

theorem sepAdj : entries.all (fun e => ShadowBurdaAdjacentAdaptiveV3.entries.all (fun f =>
    decide (f.root.d=2048 ∧ f.root.a<2048 ∧ e.phase≠f.root.a)))=true := by decide +kernel

theorem offAdj (e : Row) (em : e∈entries) (t : Nat)
    (f : ShadowBurdaGenericGroup.Entry) (fm : f∈ShadowBurdaAdjacentAdaptiveV3.entries)
    (u : Nat) (eq : e.root.at t=f.root.at u) : False := by
  have H := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp sepAdj e em) f fm)
  have eqm := congrArg (fun q : Nat => q%2048) eq
  change e.root.at t%2048=(f.root.at u)%2048 at eqm
  rw [phase e em t] at eqm
  unfold Prog.at at eqm
  rw [H.1] at eqm
  exact H.2.2 (by omega)

def Guard (i : Nat) : Prop :=
  i%3≠2 ∧ i%54≠9 ∧ ∃ e : Row, e∈entries ∧ ∃ t q u w : Nat,
    i=e.root.at t ∧ 6≤q ∧ 13*e.base.at t=4+16^q*u ∧
    13*w=4+3^q*u ∧ (w%2048=1176 ∨ w%2048=1319)

theorem net (i : Nat) (g : Guard i) :
    LiveNow i ∧ ¬CompressionDelta.Updated i ∧
    i%2048≠1037 ∧ i%2048≠1663 ∧ i%2048≠471 ∧ i%2048≠1175 ∧
    ¬ShadowBurdaThreeBank.Guard i ∧ ¬ShadowBurdaAdjacentAdaptiveV3.Guard i ∧
    ¬ShadowBurdaAdjacentEvenV2.Guard i ∧ Transfer i := by
  obtain ⟨h3,h54,e,em,t,q,u,w,rfl,hq,E,R,T⟩ := g
  have H := List.all_eq_true.mp checked e em
  simp only [entryOK,Bool.and_eq_true] at H
  have safe := ShadowBurdaGenericCheck.sound e.phase H.2
  have eq := rootForm e em t
  rw [eq] at h3 h54
  obtain ⟨l,c,x,y,z,v⟩ := ShadowBurdaGenericFreshV2.net _ _ safe h3 h54
  rw [←eq] at l c x y z v
  refine ⟨l,c,x,y,z,v,outsideThree e em t,?_,?_,transfer e em t q u w E R T⟩
  · intro G
    obtain ⟨_,_,f,fm,s,p,h,b,eq,_,_,_,_,_⟩ := G
    exact offAdj e em t f fm s eq
  · intro G
    obtain ⟨_,_,f,fm,s,h,b,eq,_,_,_,_,_,_⟩ := G
    exact offAdj e em t f fm s eq
end ShadowBurdaRational13NetV2
