import ShadowBurdaDyadicSignedBridge19AdaptiveNetV2
namespace ShadowBurdaDyadicSignedBridge19AdaptiveFamilies
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicSignedBridge19AdaptiveNetV2 (Guard)
open ShadowBurdaDyadicSignedBridge19AdaptiveCRTV3 (period)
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
theorem families (r : Row) (rm : r∈entries) (n k : Nat) (N : n=6 ∨ n=7) :
    ∃ t0 : Nat, t0<2^(period r n k) ∧
    (∀ w : Nat, let i:=r.e.root.at (t0+2^(period r n k)*w)
        i%3≠2 → i%54≠9 → Guard i) ∧
    ∃ w : Nat, w<3 ∧ Guard (r.e.root.at (t0+2^(period r n k)*w)) := by
  obtain ⟨t0,lt,F⟩ := ShadowBurdaDyadicSignedBridge19AdaptiveCRTV3.uniform r rm n k N
  have U : ∀ w : Nat, let i:=r.e.root.at (t0+2^(period r n k)*w)
        i%3≠2 → i%54≠9 → Guard i := by
    intro w
    dsimp only
    intro h3 h54
    obtain ⟨d,b,v,D,B,G,E,V⟩ := F w
    exact ⟨h3,h54,r,rm,_,n,k,d,b,v,rfl,N,D,B,G,E,V⟩
  obtain ⟨w,wl,E⟩ := chooseTrit r rm t0 (period r n k)
  exact ⟨t0,lt,U,w,wl,U w (by omega) (by omega)⟩
end ShadowBurdaDyadicSignedBridge19AdaptiveFamilies
