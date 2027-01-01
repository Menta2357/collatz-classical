import ShadowBurdaDyadicSingleOddCRT
namespace ShadowBurdaDyadicSingleOddFamilies
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaDyadicAdjacent
open ShadowBurdaAdjacentEvenCRTV3 (bits)
open ShadowBurdaDyadicOddPort (rows)
open ShadowBurdaGenericGroup (PairRow)
set_option maxHeartbeats 5000000
theorem families (e : Row) (em : e∈entries) (j : Nat) (hj : j+1<e.sep) (r : PairRow) (rm : r∈rows)
    :
    ∃ t₀ : Nat, t₀<2^(e.sep+1+bits r.root.d) ∧
      (∀ w : Nat, let i := e.e.root.at (t₀+2^(e.sep+1+bits r.root.d)*w)
        i%3≠2 → i%54≠9 → ShadowBurdaDyadicSingleOddNet.Guard i) ∧
      (∃ w : Nat, w<3 ∧ ShadowBurdaDyadicSingleOddNet.Guard (e.e.root.at (t₀+2^(e.sep+1+bits r.root.d)*w))) := by
  obtain ⟨t₀,lt,all⟩ := ShadowBurdaDyadicSingleOddCRT.uniform e em j hj r rm
  have R := List.all_eq_true.mp entryOK e em
  simp only [Bool.and_eq_true] at R
  have de := (of_decide_eq_true R.1.2).2.1
  have A : ∀ w : Nat, let i := e.e.root.at (t₀+2^(e.sep+1+bits r.root.d)*w)
      i%3≠2 → i%54≠9 → ShadowBurdaDyadicSingleOddNet.Guard i := by
    intro w
    dsimp only
    intro h3 h54
    obtain ⟨u,t,s,E,odd,F,G⟩ := all w
    exact ⟨h3,h54,e,em,_,j,u,t,rfl,hj,E,odd,F,r,rm,s,G⟩
  refine ⟨t₀,lt,A,?_⟩
  let d := 2048*2^(e.sep+1+bits r.root.d)
  have mod : d%3=1 ∨ d%3=2 := by
    unfold d
    rw [Nat.mul_mod]
    rcases ShadowBurdaAdjacentCRTV3.pow2mod (e.sep+1+bits r.root.d) with H|H <;> rw [H] <;> decide
  obtain ⟨w,hw,E⟩ := ShadowBurdaAdjacentCRTV3.trit (e.e.root.at t₀) d mod
  have E' : e.e.root.at (t₀+2^(e.sep+1+bits r.root.d)*w)%3=1 := by
    have ex : e.e.root.at (t₀+2^(e.sep+1+bits r.root.d)*w)=e.e.root.at t₀+d*w := by
      simp [Prog.at,de,d,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
    rw [ex,E]
  exact ⟨w,hw,A w (by omega) (by omega)⟩
end ShadowBurdaDyadicSingleOddFamilies
