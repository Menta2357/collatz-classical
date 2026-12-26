import ShadowBurdaDyadicSingleOddEvenEndFamiliesV2
namespace ShadowBurdaDyadicSingleOddEvenEndAllV3
open Phase85Unweighted ShadowBurdaGenericGroup ShadowBurdaDyadicAdjacent
open CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaAdjacentEvenCRTV3 (bits)
open ShadowBurdaDyadicSingleOddEvenEndNet (Guard Paid)
set_option maxHeartbeats 5000000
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
theorem oddFamilies (e : Row) (em : e∈entries) (j h : Nat) (hj : j+1<e.sep) :
    ∃ n0 : Nat, n0<2^(e.sep+h+6) ∧
      (∀ w : Nat, let i := e.e.root.at (n0+2^(e.sep+h+6)*w)
        i%3≠2 → i%54≠9 → Guard i) ∧
      (∃ w : Nat, w<3 ∧ Guard (e.e.root.at (n0+2^(e.sep+h+6)*w))) := by
  obtain ⟨n0,nl,H⟩ := ShadowBurdaDyadicSingleOddEvenEndFamiliesV2.oddUniform e em j h hj
  have A : ∀ w : Nat, let i := e.e.root.at (n0+2^(e.sep+h+6)*w)
        i%3≠2 → i%54≠9 → Guard i := by
    intro w
    dsimp only
    intro h3 h54
    obtain ⟨u,v,c,E,odd,F,Q,co,ph⟩ := H w
    exact ⟨h3,h54,e,em,_,j,u,16*v+10,rfl,hj,E,odd,F,Or.inl ⟨v,h,c,rfl,Q,co,ph⟩⟩
  obtain ⟨w,hw,E⟩ := chooseTrit e em n0 (e.sep+h+6)
  exact ⟨n0,nl,A,w,hw,A w (by omega) (by omega)⟩
theorem evenFamilies (e : Row) (em : e∈entries) (j h : Nat) (hj : j+1<e.sep)
    (r : ShadowBurdaGroup1Minus1.PairRow) (rm : r∈ShadowBurdaAdjacentEvenV2.rows) :
    ∃ n0 : Nat, n0<2^(e.sep+4+2*h+bits r.root.d) ∧
      (∀ w : Nat, let i := e.e.root.at (n0+2^(e.sep+4+2*h+bits r.root.d)*w)
        i%3≠2 → i%54≠9 → Guard i) ∧
      (∃ w : Nat, w<3 ∧ Guard (e.e.root.at (n0+2^(e.sep+4+2*h+bits r.root.d)*w))) := by
  obtain ⟨n0,nl,H⟩ := ShadowBurdaDyadicSingleOddEvenEndFamiliesV2.evenUniform e em j h hj r rm
  have A : ∀ w : Nat, let i := e.e.root.at (n0+2^(e.sep+4+2*h+bits r.root.d)*w)
        i%3≠2 → i%54≠9 → Guard i := by
    intro w
    dsimp only
    intro h3 h54
    obtain ⟨u,v,b,s,E,odd,F,Q,G⟩ := H w
    exact ⟨h3,h54,e,em,_,j,u,16*v+2,rfl,hj,E,odd,F,Or.inr ⟨v,h,b,rfl,Q,r,rm,s,G⟩⟩
  obtain ⟨w,hw,E⟩ := chooseTrit e em n0 (e.sep+4+2*h+bits r.root.d)
  exact ⟨n0,nl,A,w,hw,A w (by omega) (by omega)⟩
theorem witnessOdd : Guard 432235 := by
  let e : Row := ⟨2,⟨⟨107,2048⟩,⟨345,6561⟩,false⟩⟩
  refine ⟨by decide,by decide,e,by simp [e,entries],211,0,1384717,1038538,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Or.inl ⟨64908,0,194727,by decide,by decide,by decide,by decide⟩
end ShadowBurdaDyadicSingleOddEvenEndAllV3
