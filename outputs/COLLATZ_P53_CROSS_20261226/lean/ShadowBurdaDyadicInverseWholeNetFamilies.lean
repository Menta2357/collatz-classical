import ShadowBurdaDyadicInverseWholeNetV2
namespace ShadowBurdaDyadicInverseWholeNetFamilies
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicInverseWholeNetV2 (Guard)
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
theorem families (r : Row) (rm : r∈entries) (h a k : Nat) (hh : 13≤h) (al : a<2^k)
    (pay : ∀ w : Nat, ShadowBurdaDyadicInverseWholeBank.Paid (a+2^k*w))
    (fresh : ∀ w : Nat, (a+2^k*w)%32768≠4096) :
    ∃ t0 : Nat, t0<2^(r.sep+h+k+3) ∧
    (∀ w : Nat, let i:=r.e.root.at (t0+2^(r.sep+h+k+3)*w)
        i%3≠2 → i%54≠9 → Guard i) ∧
    ∃ w : Nat, w<3 ∧ Guard (r.e.root.at (t0+2^(r.sep+h+k+3)*w)) := by
  obtain ⟨t0,lt,H⟩ := ShadowBurdaDyadicInverseWholeFamiliesV3.uniform r rm h a k al
  have U : ∀ w : Nat, let i:=r.e.root.at (t0+2^(r.sep+h+k+3)*w)
        i%3≠2 → i%54≠9 → Guard i := by
    intro w
    dsimp only
    intro h3 h54
    obtain ⟨p,c,E,P,co,C⟩ := H w
    obtain ⟨ph,z,J⟩ := ShadowBurdaDyadicInverseWholeNormalizeV2.normalize h c a k hh C
    refine ⟨h3,h54,r,rm,_,p,h,c,rfl,E,P,hh,co,ph,?_,?_⟩
    · rw [J]; exact pay z
    · rw [J]; exact fresh z
  obtain ⟨w,wl,E⟩ := chooseTrit r rm t0 (r.sep+h+k+3)
  exact ⟨t0,lt,U,w,wl,U w (by omega) (by omega)⟩
end ShadowBurdaDyadicInverseWholeNetFamilies
