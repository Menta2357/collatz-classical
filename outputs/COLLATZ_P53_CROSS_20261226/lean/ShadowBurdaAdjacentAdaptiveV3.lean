import ShadowBurdaThreeBank
namespace ShadowBurdaAdjacentAdaptiveV3
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
def shape : Shape := ⟨2,1,1⟩
def entries : List Entry := [
  ⟨⟨95,2048⟩,⟨306,6561⟩,false⟩,
  ⟨⟨219,2048⟩,⟨234,2187⟩,false⟩,
  ⟨⟨533,2048⟩,⟨189,729⟩,false⟩,
  ⟨⟨573,2048⟩,⟨612,2187⟩,false⟩,
  ⟨⟨621,2048⟩,⟨663,2187⟩,false⟩,
  ⟨⟨845,2048⟩,⟨2709,6561⟩,false⟩,
  ⟨⟨1003,2048⟩,⟨1071,2187⟩,false⟩,
  ⟨⟨1215,2048⟩,⟨3894,6561⟩,false⟩,
  ⟨⟨1303,2048⟩,⟨4176,6561⟩,false⟩,
  ⟨⟨1371,2048⟩,⟨1464,2187⟩,false⟩,
  ⟨⟨1567,2048⟩,⟨5022,6561⟩,false⟩,
  ⟨⟨1607,2048⟩,⟨1716,2187⟩,false⟩,
  ⟨⟨1725,2048⟩,⟨1842,2187⟩,false⟩,
  ⟨⟨2039,2048⟩,⟨6534,6561⟩,false⟩
]
theorem entryOK : entries.all (fun e => validEntry shape e 11 && decide (e.swap=false ∧ e.root.d=2048) && check e.root.a)=true := by
  decide +kernel

theorem adjacent (p h c : Nat) (ent : p+1=2^h*c) (odd : c%2=1)
    (ph : (3^h*c)%4=3) : Converges (2*p) ↔ Converges (2*p+1) := by
  have E := Base0Direct27.suffixBooks ent odd ph
  dsimp only at E
  have A := A11Favorable.bookConv E.1
  have B := A11Favorable.bookConv E.2
  have L := meet_sound ⟨0,2⟩ 1 ⟨0,1⟩ 0 (by decide +kernel) p
  have R := meet_sound ⟨1,2⟩ 1 ⟨2,3⟩ 0 (by decide +kernel) p
  change orbit (0+2*p) 1=0+1*p at L
  change orbit (1+2*p) 1=2+3*p at R
  rw [Nat.zero_add,Nat.zero_add,Nat.one_mul] at L
  rw [show 1+2*p=2*p+1 by omega,show 2+3*p=3*p+2 by omega] at R
  have LC := converges_shift (2*p) 1
  have RC := converges_shift (2*p+1) 1
  rw [L] at LC
  rw [R] at RC
  exact LC.symm.trans (B.trans (A.symm.trans RC))

private theorem eqConv (p q : Prog) (k l : Nat) (ok : meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l ok t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)

theorem transfer (e : Entry) (em : e∈entries) (t p h c : Nat)
    (E : e.base.at t+2=2*p+1) (ent : p+1=2^h*c)
    (odd : c%2=1) (ph : (3^h*c)%4=3) : Transfer (e.root.at t) := by
  have H := List.all_eq_true.mp entryOK e em
  simp only [Bool.and_eq_true] at H
  obtain ⟨⟨ve,ed⟩,sc⟩ := H
  have sw := (of_decide_eq_true ed).1
  simp only [validEntry,sw,Bool.false_eq_true,if_false,Bool.and_eq_true] at ve
  have L := eqConv (xp e.root) (small shape e.base) 11 0 ve.1 t
  have R := eqConv (yp e.root) (large shape e.base) 11 0 ve.2 t
  rw [xp_at,smallAt] at L
  rw [yp_at,largeAt] at R
  change Converges (X (e.root.at t)) ↔ Converges (e.base.at t+2) at L
  change Converges (Y (e.root.at t)) ↔ Converges (1*e.base.at t+1) at R
  rw [E] at L
  rw [show 1*e.base.at t+1=2*p by omega] at R
  exact fun hx => R.mpr ((adjacent p h c ent odd ph).mpr (L.mp hx))

theorem allSep : entries.all (fun e => ShadowBurdaThreeBank.banks.all (fun b =>
    (ShadowBurdaThreeBank.safeEntries b).all (fun f => decide (f.root.d=2048 ∧ e.root.a≠f.root.a))))=true := by
  decide +kernel

theorem outsideThree (e : Entry) (em : e∈entries) (t : Nat) :
    ¬ShadowBurdaThreeBank.Guard (e.root.at t) := by
  intro G
  obtain ⟨_,_,b,bm,f,fm,r,rm,w,eq⟩ := G
  have H := List.all_eq_true.mp entryOK e em
  simp only [Bool.and_eq_true] at H
  have ed := (of_decide_eq_true H.1.2).2
  have safe := sound e.root.a H.2
  have ht := safe.1.1
  have D := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp allSep e em) b bm) f fm)
  have fcheck := (List.mem_filter.mp fm).2
  have hf := (sound f.root.a fcheck).1.1
  have eqm := congrArg (fun q : Nat => q%2048) eq
  unfold ShadowBurdaGenericCheck.cylinder Prog.at at eqm
  rw [ed,D.1] at eqm
  change (e.root.a+2048*t)%2048=(f.root.a+2048*(start f r+r.root.d*w))%2048 at eqm
  apply D.2
  omega

def Guard (i : Nat) : Prop :=
  i%3≠2 ∧ i%54≠9 ∧ ∃ e : Entry, e∈entries ∧ ∃ t p h c : Nat,
    i=e.root.at t ∧ e.base.at t+2=2*p+1 ∧ p+1=2^h*c ∧
    13≤h ∧ c%2=1 ∧ (3^h*c)%4=3

theorem net (i : Nat) (g : Guard i) :
    LiveNow i ∧ ¬CompressionDelta.Updated i ∧
    i%2048≠1037 ∧ i%2048≠1663 ∧ i%2048≠471 ∧ i%2048≠1175 ∧
    ¬ShadowBurdaThreeBank.Guard i ∧ Transfer i := by
  obtain ⟨h3,h54,e,em,t,p,h,c,rfl,E,ent,hh,odd,ph⟩ := g
  have H := List.all_eq_true.mp entryOK e em
  simp only [Bool.and_eq_true] at H
  have ed := (of_decide_eq_true H.1.2).2
  have safe := sound e.root.a H.2
  have eq : e.root.at t=ShadowBurdaGenericFreshV2.a e.root.a t := by simp [Prog.at,ed,ShadowBurdaGenericFreshV2.a]
  have h3' : ShadowBurdaGenericFreshV2.a e.root.a t%3≠2 := by rw [←eq]; exact h3
  have h54' : ShadowBurdaGenericFreshV2.a e.root.a t%54≠9 := by rw [←eq]; exact h54
  obtain ⟨l,c',x,y,z,w⟩ := ShadowBurdaGenericFreshV2.net _ t safe h3' h54'
  rw [←eq] at l c' x y z w
  exact ⟨l,c',x,y,z,w,outsideThree e em t,transfer e em t p h c E ent odd ph⟩
end ShadowBurdaAdjacentAdaptiveV3
