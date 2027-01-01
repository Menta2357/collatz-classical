import ShadowBurdaRational13LowNetV2
namespace ShadowBurdaDirectLowV2
open Phase85Unweighted ShadowBurdaRational13 CentralBridge
open CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaRational13NetV2 (rootForm outsideThree offAdj)
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
theorem impossible (e f : Row) (em : e∈entries) (fm : f∈entries)
    (t s u v w h q : Nat) (hq : h<q)
    (E : 13*e.base.at t=4+16^h*u) (_R : 13*w=4+3^h*u) (U : u%16≠0)
    (EE : 13*f.base.at s=4+16^q*v) (eq : e.root.at t=f.root.at s) : False := by
  have ep := congrArg (fun x : Nat=>x%2048) eq
  change e.root.at t%2048=f.root.at s%2048 at ep
  rw [ShadowBurdaRational13NetV2.phase e em t,ShadowBurdaRational13NetV2.phase f fm s] at ep
  have F := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ShadowBurdaRational13HistoricalCRTV2.uniqueRows e em) f fm)
  obtain ⟨A,D,B,C,pos⟩ := F.resolve_left (by omega)
  simp only [Prog.at] at eq
  rw [←A,←D] at eq
  have ts : t=s := Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel eq)
  have ex : e.base.at t=f.base.at s := by simp [Prog.at,B,C,ts]
  rw [←ex] at EE
  have Z : 16^h*u=16^q*v := Nat.add_left_cancel (E.symm.trans EE)
  have P : (16:Nat)^q=16^h*(16*16^(q-h-1)) := by
    rw [Nat.mul_comm 16,←Nat.pow_succ,←Nat.pow_add]; congr 1; omega
  rw [P,Nat.mul_assoc] at Z
  have H := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<16)) Z
  rw [H,Nat.mul_assoc,Nat.mul_mod 16] at U
  simp at U



def Guard (i : Nat) : Prop :=
  i%3≠2 ∧ i%54≠9 ∧ ∃ e : Row, e∈entries ∧ ∃ t q u w : Nat,
    i=e.root.at t ∧ q≤5 ∧ 13*e.base.at t=4+16^q*u ∧
    13*w=4+3^q*u ∧ (w%2048=1176 ∨ w%2048=1319)
theorem exactHeight (q u w : Nat) (R : 13*w=4+3^q*u)
    (T : w%2048=1176 ∨ w%2048=1319) : u%16≠0 := by
  intro U
  have U' : u=16*(u/16) := by omega
  rw [U',show 3^q*(16*(u/16))=16*(3^q*(u/16)) by ac_rfl] at R
  rcases T with t|t <;> omega
theorem net (i : Nat) (g : Guard i) :
    LiveNow i ∧ ¬CompressionDelta.Updated i ∧
    i%2048≠1037 ∧ i%2048≠1663 ∧ i%2048≠471 ∧ i%2048≠1175 ∧
    ¬ShadowBurdaThreeBank.Guard i ∧ ¬ShadowBurdaAdjacentAdaptiveV3.Guard i ∧
    ¬ShadowBurdaAdjacentEvenV2.Guard i ∧ ¬ShadowBurdaRational13NetV2.Guard i ∧
    ¬ShadowBurdaRational13CheapNet.Guard i ∧ ¬ShadowBurdaRational13LowNetV2.Guard i ∧ Transfer i := by
  obtain ⟨h3,h54,e,em,t,q,u,w,rfl,hq,E,R,T⟩ := g
  have U := exactHeight q u w R T
  have H := List.all_eq_true.mp checked e em
  simp only [entryOK,Bool.and_eq_true] at H
  have safe := ShadowBurdaGenericCheck.sound e.phase H.2
  have eq := rootForm e em t
  rw [eq] at h3 h54
  obtain ⟨l,c,x,y,z,v⟩ := ShadowBurdaGenericFreshV2.net _ _ safe h3 h54
  rw [←eq] at l c x y z v
  refine ⟨l,c,x,y,z,v,outsideThree e em t,?_,?_,?_,?_,?_,transfer e em t q u w E R T⟩
  · intro G
    obtain ⟨_,_,f,fm,s,p,h,b,eq,_,_,_,_,_⟩ := G
    exact offAdj e em t f fm s eq
  · intro G
    obtain ⟨_,_,f,fm,s,h,b,eq,_,_,_,_,_⟩ := G
    exact offAdj e em t f fm s eq
  · rintro ⟨_,_,f,fm,s,p,v,b,eq,hp,EE,RR,TT⟩
    exact impossible e f em fm t s u v w q p (by omega) E R U EE eq
  · rintro ⟨_,_,f,fm,s,p,v,b,eq,hp,EE,RR⟩
    exact impossible e f em fm t s u v w q p (by omega) E R U EE eq
  · rintro ⟨_,_,f,fm,s,p,v,b,eq,hp,ok,EE,RR⟩
    have H : 6≤p := by omega
    exact impossible e f em fm t s u v w q p (by omega) E R U EE eq
end ShadowBurdaDirectLowV2
