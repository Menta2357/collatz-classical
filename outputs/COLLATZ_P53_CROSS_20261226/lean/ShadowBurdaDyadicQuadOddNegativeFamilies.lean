import ShadowBurdaDyadicQuadOddNegativeCRT
namespace ShadowBurdaDyadicQuadOddNegativeFamilies
open Phase85Unweighted ShadowBurdaGenericGroup ShadowBurdaDyadicAdjacent
open CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaAdjacentEvenCRTV3 (bits)
open ShadowBurdaDyadicQuadOddNegativeNetV4 (Guard)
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


theorem families (e : Row) (em : e∈entries) (hs : e.sep=4)
    (r : PairRow) (rm : r∈ShadowBurdaDyadicOddPort.rows) :
    ∃ n0 : Nat, n0<2^(13+bits r.root.d) ∧
      (∀ w : Nat, let i := e.e.root.at (n0+2^(13+bits r.root.d)*w)
        i%3≠2 → i%54≠9 → Guard i) ∧
      (∃ w : Nat, w<3 ∧ Guard (e.e.root.at (n0+2^(13+bits r.root.d)*w))) := by
  obtain ⟨n0,nl,H⟩ := ShadowBurdaDyadicQuadOddNegativeCRT.uniform e em r rm
  have A : ∀ w : Nat, let i := e.e.root.at (n0+2^(13+bits r.root.d)*w)
        i%3≠2 → i%54≠9 → Guard i := by
    intro w
    dsimp only
    intro h3 h54
    obtain ⟨u,v,z,z',t,s,E,ou,ov,ow,oz,F,G,J,Q,P⟩ := H w
    exact ⟨h3,h54,e,em,_,u,v,z,z',t,rfl,hs,by simpa using E,ou,ov,ow,oz,F,G,J,Q,r,rm,s,P⟩
  obtain ⟨w,hw,E⟩ := chooseTrit e em n0 (13+bits r.root.d)
  exact ⟨n0,nl,A,w,hw,A w (by omega) (by omega)⟩
theorem witness : Guard 771340513 := by
  let e : Row := ⟨4,⟨⟨225,2048⟩,⟨2169,19683⟩,false⟩⟩
  let f : PairRow := ⟨⟨184,256⟩,8,⟨20,27⟩⟩
  refine ⟨by decide,by decide,e,by simp [e,entries],376631,7413230143,11119845215,16679767823,25019651735,73299760,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,f,?_,2576944,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp [f,ShadowBurdaDyadicOddPort.rows,ShadowBurdaDyadicOddPort.bank,ShadowBurdaThreeBank.bank4,ShadowBurdaGroup1Minus4.pairs]
  · decide +kernel
end ShadowBurdaDyadicQuadOddNegativeFamilies
