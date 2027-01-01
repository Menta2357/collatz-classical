import ShadowBurdaDyadicEvenReturnNet
namespace ShadowBurdaDyadicEvenReturnNetFamilies
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicEvenReturnNet (Guard)
set_option maxHeartbeats 500000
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
theorem families (r : Row) (rm : r∈entries) (h k : Nat) (hh : 11≤k) :
    ∃ t0 : Nat, t0<2^(r.sep+2*h+k+5) ∧
    (∀ w : Nat, let i:=r.e.root.at (t0+2^(r.sep+2*h+k+5)*w)
        i%3≠2 → i%54≠9 → Guard i) ∧
    ∃ w : Nat, w<3 ∧ Guard (r.e.root.at (t0+2^(r.sep+2*h+k+5)*w)) := by
  obtain ⟨t0,lt,H⟩ := ShadowBurdaDyadicEvenReturnCRTV2.uniform r rm h k
  have U : ∀ w : Nat, let i:=r.e.root.at (t0+2^(r.sep+2*h+k+5)*w)
        i%3≠2 → i%54≠9 → Guard i := by
    intro w
    dsimp only
    intro h3 h54
    obtain ⟨b,v,d,E,F,P,B,O,ph⟩ := H w
    exact ⟨h3,h54,r,rm,_,h,b,v,k,d,rfl,E,F,P,hh,B,O,ph⟩
  obtain ⟨w,wl,E⟩ := chooseTrit r rm t0 (r.sep+2*h+k+5)
  exact ⟨t0,lt,U,w,wl,U w (by omega) (by omega)⟩
def witnessRow : Row := ⟨1,⟨⟨365,2048⟩,⟨1171,6561⟩,false⟩⟩
theorem witness : Guard 502083949 := by
  refine ⟨by decide,by decide,witnessRow,by simp [witnessRow,entries],245158,0,402120702,100530175,11,49087,?_,?_,?_,?_,by decide,by decide,by decide,by decide⟩
  all_goals decide +kernel
end ShadowBurdaDyadicEvenReturnNetFamilies
