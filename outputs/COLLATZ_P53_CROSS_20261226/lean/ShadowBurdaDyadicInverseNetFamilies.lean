import ShadowBurdaDyadicInverseNet
namespace ShadowBurdaDyadicInverseNetFamilies
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicInverseNet (Guard)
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
private theorem phMod (h c : Nat) (hh : 13≤h) (C : (3^(h-1)*c)%131072=16387) :
    (3^h*c)%4=1 := by
  let w := 3^(h-1)*c/131072
  have Q := Nat.mod_add_div (3^(h-1)*c) 131072
  rw [C] at Q
  change 16387+131072*w=3^(h-1)*c at Q
  have pow : 3^h*c=3*(3^(h-1)*c) := by
    calc
      3^h*c=3^((h-1)+1)*c := by rw [show h-1+1=h by omega]
      _=3*(3^(h-1)*c) := by rw [Nat.pow_succ]; ac_rfl
  have form : 3^h*c=49161+393216*w := by rw [pow,←Q]; omega
  rw [form, show 393216*w=4*(98304*w) by omega,Nat.add_mul_mod_self_left]
theorem families (r : Row) (rm : r∈entries) (h : Nat) (hh : 13≤h) :
    ∃ t0 : Nat, t0<2^(r.sep+h+18) ∧
    (∀ w : Nat, let i:=r.e.root.at (t0+2^(r.sep+h+18)*w)
        i%3≠2 → i%54≠9 → Guard i) ∧
    ∃ w : Nat, w<3 ∧ Guard (r.e.root.at (t0+2^(r.sep+h+18)*w)) := by
  obtain ⟨t0,lt,H⟩ := ShadowBurdaDyadicInverseFamilies.uniform r rm h
  have U : ∀ w : Nat, let i:=r.e.root.at (t0+2^(r.sep+h+18)*w)
        i%3≠2 → i%54≠9 → Guard i := by
    intro w
    dsimp only
    intro h3 h54
    obtain ⟨p,c,E,P,co,C⟩ := H w
    exact ⟨h3,h54,r,rm,_,p,h,c,rfl,E,P,hh,co,phMod h c hh C,C⟩
  obtain ⟨w,wl,E⟩ := chooseTrit r rm t0 (r.sep+h+18)
  exact ⟨t0,lt,U,w,wl,U w (by omega) (by omega)⟩
def witnessRow : Row := ⟨1,⟨⟨365,2048⟩,⟨1171,6561⟩,false⟩⟩
theorem witness : Guard 31058226790765 := by
  refine ⟨by decide,by decide,witnessRow,by simp [witnessRow,entries],15165149800,24874636959743,13,3036454707,?_,?_,?_,by decide,by decide,by decide,by decide⟩
  all_goals decide +kernel
end ShadowBurdaDyadicInverseNetFamilies
