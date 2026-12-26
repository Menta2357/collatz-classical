import ShadowBurdaDyadicEvenCRTV3
namespace ShadowBurdaDyadicEvenFamilies
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaDyadicAdjacent
open ShadowBurdaAdjacentEvenCRTV3 (bits)
open ShadowBurdaAdjacentEvenV2 (rows)
set_option maxHeartbeats 5000000
theorem families (e : Row) (em : e∈entries) (r : ShadowBurdaGroup1Minus1.PairRow) (rm : r∈rows)
    (h : Nat) :
    ∃ t₀ : Nat, t₀<2^(e.sep+2*h+1+bits r.root.d) ∧
      (∀ w : Nat, let i := e.e.root.at (t₀+2^(e.sep+2*h+1+bits r.root.d)*w)
        i%3≠2 → i%54≠9 → ShadowBurdaDyadicEvenNet.Guard i) ∧
      (∃ w : Nat, w<3 ∧ ShadowBurdaDyadicEvenNet.Guard (e.e.root.at (t₀+2^(e.sep+2*h+1+bits r.root.d)*w))) := by
  obtain ⟨t₀,lt,all⟩ := ShadowBurdaDyadicEvenCRTV3.uniform e em r rm h
  have R := List.all_eq_true.mp entryOK e em
  simp only [Bool.and_eq_true] at R
  have de := (of_decide_eq_true R.1.2).2.1
  have A : ∀ w : Nat, let i := e.e.root.at (t₀+2^(e.sep+2*h+1+bits r.root.d)*w)
      i%3≠2 → i%54≠9 → ShadowBurdaDyadicEvenNet.Guard i := by
    intro w
    dsimp only
    intro h3 h54
    obtain ⟨b,s,E,F⟩ := all w
    exact ⟨h3,h54,e,em,_,h,b,rfl,E,r,rm,s,F⟩
  refine ⟨t₀,lt,A,?_⟩
  let d := 2048*2^(e.sep+2*h+1+bits r.root.d)
  have mod : d%3=1 ∨ d%3=2 := by
    unfold d
    rw [Nat.mul_mod]
    rcases ShadowBurdaAdjacentCRTV3.pow2mod (e.sep+2*h+1+bits r.root.d) with H|H <;> rw [H] <;> decide
  obtain ⟨w,hw,E⟩ := ShadowBurdaAdjacentCRTV3.trit (e.e.root.at t₀) d mod
  have E' : e.e.root.at (t₀+2^(e.sep+2*h+1+bits r.root.d)*w)%3=1 := by
    have ex : e.e.root.at (t₀+2^(e.sep+2*h+1+bits r.root.d)*w)=e.e.root.at t₀+d*w := by
      simp [Prog.at,de,d,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
    rw [ex,E]
  exact ⟨w,hw,A w (by omega) (by omega)⟩
end ShadowBurdaDyadicEvenFamilies
