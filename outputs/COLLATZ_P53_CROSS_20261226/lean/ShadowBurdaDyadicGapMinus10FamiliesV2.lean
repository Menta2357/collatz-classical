import ShadowBurdaDyadicGapMinus10CRTV2
import ShadowBurdaDyadicGapMinus10Rows4
namespace ShadowBurdaDyadicGapMinus10FamiliesV2
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicGapMeetNet (Guard)
open ShadowBurdaDyadicGapMinus10Catalog (TailRow)
open ShadowBurdaAdjacentEvenCRTV3 (bits)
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
theorem families (e : Row) (em : e∈entries) (j : Nat) (hj : j<e.sep)
    (r : TailRow) (rv : ShadowBurdaDyadicGapMinus10Catalog.valid r=true)
    (h : Nat) (hh : 2≤h) (hm : h%5=r.m) :
    ∃ n0, n0<2^(e.sep+1+(2*h+bits r.f.root.d+4)) ∧
      (∀ v : Nat, let i := e.e.root.at (n0+2^(e.sep+1+(2*h+bits r.f.root.d+4))*v)
        i%3≠2 → i%54≠9 → Guard i) ∧
      (∃ v : Nat, v<3 ∧ Guard (e.e.root.at (n0+2^(e.sep+1+(2*h+bits r.f.root.d+4))*v))) := by
  obtain ⟨fm,_,OK⟩ := ShadowBurdaDyadicGapMinus10Catalog.sound r rv
  have O := of_decide_eq_true (List.all_eq_true.mp ShadowBurdaDyadicOddCRT.rowOK r.f fm)
  let k := bits r.f.root.d
  have D : r.f.root.d=2^k := O.1
  have A : r.f.root.a<r.f.root.d := O.2
  obtain ⟨w0,wl,W⟩ := ShadowBurdaDyadicGapMinus10CRTV2.parametric r.f.root k h D A
  let t : Prog := ⟨16*w0+11,16*2^(2*h+k)⟩
  have T : t.d=2^(2*h+k+4) := by dsimp [t]; rw [Nat.pow_add (2:Nat) (2*h+k) 4]; omega
  have TA : t.a<t.d := by dsimp [t]; omega
  obtain ⟨n0,nl,S⟩ := ShadowBurdaDyadicGapAnyCRT.uniform e em j hj t (2*h+k+4) T TA
  have U : ∀ v : Nat, let i := e.e.root.at (n0+2^(e.sep+1+(2*h+k+4))*v)
        i%3≠2 → i%54≠9 → Guard i := by
    intro v
    dsimp only
    intro h3 h54
    obtain ⟨u,b,s,E,ou,F,G⟩ := S v
    let w:=w0+2^(2*h+k)*s
    have eq : 2*b+1=32*w+23 := by
      rw [G]; simp [t,w,Prog.at,Nat.mul_add,Nat.mul_assoc]; omega
    rw [eq] at F
    obtain ⟨b',s',I,J⟩ := W s
    change 3*w+2=4^h*b' at I
    have fr := ShadowBurdaDyadicGapMinus10FreshV3.fresh w h b' hh I
    have NF := ShadowBurdaDyadicGapMinus10Tail.noFive w h b' I fr r.f fm s' J (by rw [hm]; exact OK)
    have M := ShadowBurdaDyadicGapMinus10Tail.meet w h b' I r.f fm s' J
    exact ⟨h3,h54,e,em,_,j,u,32*w+23,5+2*h+r.f.k,rfl,hj,E,ou,F,by omega,fr,NF,M⟩
  obtain ⟨v,vl,E⟩ := chooseTrit e em n0 (e.sep+1+(2*h+k+4))
  exact ⟨n0,nl,U,v,vl,U v (by omega) (by omega)⟩
end ShadowBurdaDyadicGapMinus10FamiliesV2
