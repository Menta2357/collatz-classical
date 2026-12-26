import ShadowBurdaDyadicGapAnyCRT
namespace ShadowBurdaDyadicGapMeetFamiliesV2
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicGapMeetNet (Guard)
open ShadowBurdaDyadicGapMeetCatalogV2 (MeetRow)
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
private theorem chooseTrit (e : Row) (em : e∈entries) (n0 l : Nat) :
    ∃ w : Nat, w<3 ∧ e.e.root.at (n0+2^l*w)%3=1 := by
  have R := List.all_eq_true.mp entryOK e em
  simp only [Bool.and_eq_true] at R
  have de := (of_decide_eq_true R.1.2).2.1
  let d := 2048*2^l
  have mod : d%3=1 ∨ d%3=2 := by
    unfold d
    rw [Nat.mul_mod]
    rcases ShadowBurdaAdjacentCRTV3.pow2mod l with H|H <;> rw [H] <;> decide
  obtain ⟨w,hw,E⟩ := ShadowBurdaAdjacentCRTV3.trit (e.e.root.at n0) d mod
  have E' : e.e.root.at (n0+2^l*w)%3=1 := by
    have ex : e.e.root.at (n0+2^l*w)=e.e.root.at n0+d*w := by
      simp [Prog.at,de,d,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
    rw [ex,E]
  exact ⟨w,hw,E'⟩
theorem rowsOK : ShadowBurdaDyadicGapMeetRows.rows.all
    (fun r => decide (r.w.a<8192 ∧ r.w.d=8192))=true := by decide +kernel
theorem families (e : Row) (em : e∈entries) (j : Nat) (hj : j<e.sep)
    (r : MeetRow) (rm : r∈ShadowBurdaDyadicGapMeetRows.rows) :
    ∃ n0, n0<2^(e.sep+19) ∧
      (∀ w : Nat, let i := e.e.root.at (n0+2^(e.sep+19)*w)
        i%3≠2 → i%54≠9 → Guard i) ∧
      (∃ w : Nat, w<3 ∧ Guard (e.e.root.at (n0+2^(e.sep+19)*w))) := by
  have H := of_decide_eq_true (List.all_eq_true.mp rowsOK r rm)
  let t : Prog := ⟨32*r.w.a+6,32*r.w.d⟩
  have D : t.d=2^18 := by simp [t,H.2]
  have A : t.a<t.d := by dsimp [t]; omega
  obtain ⟨n0,nl,S⟩ := ShadowBurdaDyadicGapAnyCRT.uniform e em j hj t 18 D A
  have U : ∀ w : Nat, let i := e.e.root.at (n0+2^(e.sep+19)*w)
        i%3≠2 → i%54≠9 → Guard i := by
    intro w
    dsimp only
    intro h3 h54
    obtain ⟨u,b,s,E,ou,F,G⟩ := S w
    have Z := ShadowBurdaDyadicGapMeetRows.sound r rm s
    have eq : 2*b+1=64*r.w.at s+13 := by
      rw [G]; simp [t,Prog.at,Nat.mul_add,Nat.mul_assoc]; omega
    rw [eq] at F
    exact ⟨h3,h54,e,em,_,j,u,64*r.w.at s+13,r.m,rfl,hj,E,ou,F,by omega,Z.1,Z.2.1,Z.2.2⟩
  obtain ⟨w,hw,E⟩ := chooseTrit e em n0 (e.sep+19)
  exact ⟨n0,nl,U,w,hw,U w (by omega) (by omega)⟩
end ShadowBurdaDyadicGapMeetFamiliesV2
