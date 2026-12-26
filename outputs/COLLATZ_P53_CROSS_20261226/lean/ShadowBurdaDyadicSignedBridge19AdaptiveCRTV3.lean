import ShadowBurdaDyadicSignedBridge19Lift
namespace ShadowBurdaDyadicSignedBridge19AdaptiveCRTV3
open Phase85Unweighted ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicSignedBridge19AdaptiveChoiceV2
open ShadowBurdaDyadicSignedOddRunUniformV2
set_option maxHeartbeats 1000000
def period (r : Row) (n k : Nat) := r.sep+2*H k+1+(L n k+21)
theorem uniform (r : Row) (rm : r∈entries) (n k : Nat) (N : n=6 ∨ n=7) :
    ∃ t0 : Nat, t0<2^(period r n k) ∧ ∀ w : Nat, ∃ d b v : Nat,
      0<d ∧ b%2=1 ∧
      r.e.base.at (t0+2^(period r n k)*w)+1=2^r.sep*(1+2*(4^(H k)*b)) ∧
      3^(H k)*b+1=2^(n-1)*c (19+k) d ∧
      3^(12+k)*d=36*ShadowBurdaDyadicSignedBridge19UniversalLeaf.leaf.at v+27 := by
  obtain ⟨d0,b0,_dl,du,F,bl,E⟩ := choose n k N
  obtain ⟨t0,lt,J⟩ := ShadowBurdaDyadicSignedBridge19Lift.lift r rm (H k) (L n k+21) b0 bl
  refine ⟨t0,lt,?_⟩
  intro w
  obtain ⟨b,LL,Cb⟩ := J w
  have C' : (3^(H k)*b)%2^(L n k+21)=2^(L n k)*d0-C n := by
    rw [Nat.mul_mod (3^(H k)) b,Cb]
    rw [Nat.mul_mod (3^(H k)) b0,Nat.mod_eq_of_lt bl] at E
    exact E
  obtain ⟨d,D,_odd,U,F',bb⟩ := normalize n k d0 b N du F C'
  obtain ⟨v,V⟩ := ShadowBurdaDyadicSignedBridge19LeafCRTV8.leafOf k d F'
  exact ⟨d,b,v,D,bb,LL,U,V⟩
end ShadowBurdaDyadicSignedBridge19AdaptiveCRTV3
