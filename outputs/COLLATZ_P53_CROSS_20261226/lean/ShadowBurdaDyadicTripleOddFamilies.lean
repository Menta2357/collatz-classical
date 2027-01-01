import ShadowBurdaDyadicTripleOddCRT
namespace ShadowBurdaDyadicTripleOddFamilies
open Phase85Unweighted ShadowBurdaGenericGroup ShadowBurdaDyadicAdjacent
open CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaAdjacentEvenCRTV3 (bits)
open ShadowBurdaDyadicTripleOddNet (Guard)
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

theorem families (e : Row) (em : e∈entries) (j b d h : Nat) (hj : j+1+b+1+d<e.sep) :
    ∃ n0 : Nat, n0<2^(e.sep+h+11) ∧
      (∀ w : Nat, let i := e.e.root.at (n0+2^(e.sep+h+11)*w)
        i%3≠2 → i%54≠9 → Guard i) ∧
      (∃ w : Nat, w<3 ∧ Guard (e.e.root.at (n0+2^(e.sep+h+11)*w))) := by
  obtain ⟨n0,nl,H⟩ := ShadowBurdaDyadicTripleOddCRT.uniform e em j b d h hj
  have A : ∀ w : Nat, let i := e.e.root.at (n0+2^(e.sep+h+11)*w)
        i%3≠2 → i%54≠9 → Guard i := by
    intro w
    dsimp only
    intro h3 h54
    obtain ⟨u,v,z,t,c,E,ou,ov,ow,F,G,J,P,co,ph⟩ := H w
    exact ⟨h3,h54,e,em,_,j,b,d,u,v,z,t,h,c,rfl,hj,E,ou,ov,ow,F,G,J,P,co,ph⟩
  obtain ⟨w,hw,E⟩ := chooseTrit e em n0 (e.sep+h+11)
  exact ⟨n0,nl,A,w,hw,A w (by omega) (by omega)⟩
theorem witness : Guard 74251945 := by
  let e : Row := ⟨3,⟨⟨1705,2048⟩,⟨16393,19683⟩,false⟩⟩
  refine ⟨by decide,by decide,e,by simp [e,entries],36255,0,0,0,713623559,1070435339,1605653009,4704061,0,42336555,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
end ShadowBurdaDyadicTripleOddFamilies
