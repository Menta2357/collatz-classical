import ShadowBurdaDyadicOddOneCRTV2
namespace ShadowBurdaDyadicOddOneFamilies
open Phase85Unweighted ShadowBurdaDyadicAdjacent
open CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaDyadicOddOneNet (Guard)
set_option maxHeartbeats 5000000
theorem families (r : Row) (rm : r∈entries) (h : Nat) :
    ∃ t0 : Nat, t0<2^(r.sep+h+6) ∧
      (∀ w : Nat, let i := r.e.root.at (t0+2^(r.sep+h+6)*w)
        i%3≠2 → i%54≠9 → Guard i) ∧
      (∃ w : Nat, w<3 ∧ Guard (r.e.root.at (t0+2^(r.sep+h+6)*w))) := by
  obtain ⟨t0,lt,all⟩ := ShadowBurdaDyadicOddOneCRTV2.uniform r rm h
  have H := List.all_eq_true.mp entryOK r rm
  simp only [Bool.and_eq_true] at H
  have de := (of_decide_eq_true H.1.2).2.1
  have A : ∀ w : Nat, let i := r.e.root.at (t0+2^(r.sep+h+6)*w)
      i%3≠2 → i%54≠9 → Guard i := by
    intro w i h3 h54
    obtain ⟨v,c,E,P,C,M⟩ := all w
    exact ⟨h3,h54,r,rm,_,v,h,c,rfl,E,P,C,M⟩
  refine ⟨t0,lt,A,?_⟩
  let d := 2048*2^(r.sep+h+6)
  have mod : d%3=1 ∨ d%3=2 := by
    unfold d
    rw [Nat.mul_mod]
    rcases ShadowBurdaAdjacentCRTV3.pow2mod (r.sep+h+6) with H|H <;> rw [H] <;> decide
  obtain ⟨w,hw,E⟩ := ShadowBurdaAdjacentCRTV3.trit (r.e.root.at t0) d mod
  have E' : r.e.root.at (t0+2^(r.sep+h+6)*w)%3=1 := by
    have ex : r.e.root.at (t0+2^(r.sep+h+6)*w)=r.e.root.at t0+d*w := by
      simp [Prog.at,de,d,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
    rw [ex,E]
  exact ⟨w,hw,A w (by omega) (by omega)⟩
end ShadowBurdaDyadicOddOneFamilies
