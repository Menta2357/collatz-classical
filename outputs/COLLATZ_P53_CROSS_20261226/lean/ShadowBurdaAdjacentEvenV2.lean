import ShadowBurdaAdjacentInverseWallV2
namespace ShadowBurdaAdjacentEvenV2
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaAdjacentAdaptiveV3
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
private theorem eqConv (p q : Prog) (k l : Nat) (ok : meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l ok t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)

theorem normalize (h b : Nat) :
    (Converges (1+4^h*b) ↔ Converges (1+3^h*b)) ∧
    (Converges (2+3*(4^h*b)) ↔ Converges (2+3*(3^h*b))) := by
  induction h generalizing b with
  | zero => simp
  | succ h ih =>
    have H := ih (3*b)
    have L := eqConv ⟨1,4⟩ ⟨1,3⟩ 2 0 (by decide +kernel) (4^h*b)
    have R := eqConv ⟨2,12⟩ ⟨2,9⟩ 2 0 (by decide +kernel) (4^h*b)
    dsimp only [Prog.at] at L R
    rw [show 4*(4^h*b)=4^(h+1)*b by rw [Nat.pow_succ]; ac_rfl,
        show 3*(4^h*b)=4^h*(3*b) by ac_rfl] at L
    rw [show 12*(4^h*b)=3*(4^(h+1)*b) by
          calc
            12*(4^h*b)=(3*4)*(4^h*b) := rfl
            _=3*(4^(h+1)*b) := by rw [Nat.pow_succ]; ac_rfl,
        show 9*(4^h*b)=3*(4^h*(3*b)) by
          calc
            9*(4^h*b)=(3*3)*(4^h*b) := rfl
            _=3*(4^h*(3*b)) := by ac_rfl] at R
    rw [show 3^h*(3*b)=3^(h+1)*b by rw [Nat.pow_succ,Nat.mul_assoc]] at H
    exact ⟨L.trans H.1,R.trans H.2⟩

def rows := ShadowBurdaGroup1Minus1.pairs.filter (fun r => decide (r.root.a%4≠0))
theorem terminal (h b : Nat) (r : ShadowBurdaGroup1Minus1.PairRow) (rm : r∈rows)
    (s : Nat) (E : 3^h*b=r.root.at s) :
    Converges (2+2*(4^h*b)) ↔ Converges (1+2*(4^h*b)) := by
  have H := normalize h b
  have L := eqConv ⟨2,2⟩ ⟨1,1⟩ 1 0 (by decide +kernel) (4^h*b)
  have R := eqConv ⟨1,2⟩ ⟨2,3⟩ 1 0 (by decide +kernel) (4^h*b)
  dsimp only [Prog.at] at L R
  rw [Nat.one_mul] at L
  have P := ShadowBurdaGroup1Minus1.pairEq r (List.mem_filter.mp rm).1 s
  rw [←E,show 3^h*b+1=1+3^h*b by omega,show 3*(3^h*b)+2=2+3*(3^h*b) by omega] at P
  exact L.trans (H.1.trans (P.trans (H.2.symm.trans R.symm)))

theorem transfer (e : Entry) (em : e∈entries) (t h b : Nat)
    (E : e.base.at t=2*(4^h*b)) (r : ShadowBurdaGroup1Minus1.PairRow) (rm : r∈rows)
    (s : Nat) (F : 3^h*b=r.root.at s) : Transfer (e.root.at t) := by
  have H := List.all_eq_true.mp entryOK e em
  simp only [Bool.and_eq_true] at H
  have ve := H.1.1
  have sw := (of_decide_eq_true H.1.2).1
  simp only [validEntry,sw,Bool.false_eq_true,if_false,Bool.and_eq_true] at ve
  have L := eqConv (xp e.root) (small shape e.base) 11 0 ve.1 t
  have R := eqConv (yp e.root) (large shape e.base) 11 0 ve.2 t
  rw [xp_at,smallAt] at L
  rw [yp_at,largeAt] at R
  change Converges (X (e.root.at t)) ↔ Converges (e.base.at t+2) at L
  change Converges (Y (e.root.at t)) ↔ Converges (1*e.base.at t+1) at R
  rw [E,show 2*(4^h*b)+2=2+2*(4^h*b) by omega] at L
  rw [E,show 1*(2*(4^h*b))+1=1+2*(4^h*b) by omega] at R
  exact fun hx => R.mpr ((terminal h b r rm s F).mp (L.mp hx))

theorem uniquePhase : entries.all (fun e => entries.all (fun f =>
    decide (e.root.a≠f.root.a ∨ e=f)))=true := by decide +kernel

theorem outsideOdd (e : Entry) (em : e∈entries) (t h b : Nat)
    (E : e.base.at t=2*(4^h*b)) : ¬ShadowBurdaAdjacentAdaptiveV3.Guard (e.root.at t) := by
  intro G
  obtain ⟨_,_,f,fm,u,p,k,c,eq,par,_,_,_,_⟩ := G
  have H := List.all_eq_true.mp entryOK e em
  have H' := List.all_eq_true.mp entryOK f fm
  simp only [Bool.and_eq_true] at H H'
  have de := (of_decide_eq_true H.1.2).2
  have df := (of_decide_eq_true H'.1.2).2
  have ae := (ShadowBurdaGenericCheck.sound e.root.a H.2).1.1
  have af := (ShadowBurdaGenericCheck.sound f.root.a H'.2).1.1
  have eqm := congrArg (fun q : Nat => q%2048) eq
  change (e.root.a+e.root.d*t)%2048=(f.root.a+f.root.d*u)%2048 at eqm
  rw [de,df] at eqm
  have ee : e.root.a=f.root.a := by omega
  have same := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp uniquePhase e em) f fm)
  rcases same with n|s
  · exact n ee
  · subst f
    have tu : t=u := by unfold Prog.at at eq; rw [de] at eq; omega
    subst u
    omega

def Guard (i : Nat) : Prop :=
  i%3≠2 ∧ i%54≠9 ∧ ∃ e : Entry, e∈entries ∧ ∃ t h b : Nat,
    i=e.root.at t ∧ e.base.at t=2*(4^h*b) ∧ 7≤h ∧
    ∃ r : ShadowBurdaGroup1Minus1.PairRow, r∈rows ∧ ∃ s : Nat, 3^h*b=r.root.at s

theorem net (i : Nat) (g : Guard i) :
    LiveNow i ∧ ¬CompressionDelta.Updated i ∧
    i%2048≠1037 ∧ i%2048≠1663 ∧ i%2048≠471 ∧ i%2048≠1175 ∧
    ¬ShadowBurdaThreeBank.Guard i ∧ ¬ShadowBurdaAdjacentAdaptiveV3.Guard i ∧ Transfer i := by
  obtain ⟨h3,h54,e,em,t,h,b,rfl,E,hh,r,rm,s,F⟩ := g
  have H := List.all_eq_true.mp entryOK e em
  simp only [Bool.and_eq_true] at H
  have ed := (of_decide_eq_true H.1.2).2
  have safe := ShadowBurdaGenericCheck.sound e.root.a H.2
  have eq : e.root.at t=ShadowBurdaGenericFreshV2.a e.root.a t := by simp [Prog.at,ed,ShadowBurdaGenericFreshV2.a]
  have h3' : ShadowBurdaGenericFreshV2.a e.root.a t%3≠2 := by rw [←eq]; exact h3
  have h54' : ShadowBurdaGenericFreshV2.a e.root.a t%54≠9 := by rw [←eq]; exact h54
  obtain ⟨l,c,x,y,z,w⟩ := ShadowBurdaGenericFreshV2.net _ t safe h3' h54'
  rw [←eq] at l c x y z w
  exact ⟨l,c,x,y,z,w,outsideThree e em t,outsideOdd e em t h b E,transfer e em t h b E r rm s F⟩
#eval rows.length
end ShadowBurdaAdjacentEvenV2
