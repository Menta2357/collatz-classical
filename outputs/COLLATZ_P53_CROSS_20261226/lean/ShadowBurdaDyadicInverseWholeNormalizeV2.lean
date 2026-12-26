import ShadowBurdaDyadicInverseWholeCylindersV2
namespace ShadowBurdaDyadicInverseWholeNormalizeV2
open Phase85Unweighted ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaDyadicInverseWholeBank (Paid)
set_option maxHeartbeats 500000
theorem normalize (h c a k : Nat) (hh : 13≤h)
    (C : (3^(h-1)*c)%2^(k+2)=4*a+3) :
    (3^h*c)%4=1 ∧ ∃ w : Nat, ShadowBurdaAdjacentInverseWallV2.target h c=a+2^k*w := by
  let N := (2:Nat)^k
  let w := 3^(h-1)*c/2^(k+2)
  have Q := Nat.mod_add_div (3^(h-1)*c) (2^(k+2))
  rw [C] at Q
  change 4*a+3+2^(k+2)*w=3^(h-1)*c at Q
  have E : 2^(k+2)=4*N := by unfold N; rw [Nat.pow_add,show (2:Nat)^2=4 by decide,Nat.mul_comm]
  rw [E] at Q
  have pow : 3^h*c=3*(3^(h-1)*c) := by
    calc
      3^h*c=3^((h-1)+1)*c := by rw [show h-1+1=h by omega]
      _=3*(3^(h-1)*c) := by rw [Nat.pow_succ]; ac_rfl
  have form : 3^h*c=9+12*(a+N*w) := by
    rw [pow,←Q]
    simp only [Nat.mul_add,Nat.mul_assoc]
    omega
  have ph : (3^h*c)%4=1 := by rw [form, show 12*(a+N*w)=4*(3*(a+N*w)) by omega,Nat.add_mul_mod_self_left]
  refine ⟨ph,w,?_⟩
  unfold ShadowBurdaAdjacentInverseWallV2.target
  rw [form,Nat.add_mul_div_left 9 _ (by decide : 0<12)]
  simp [N]
theorem transfer (r : Row) (rm : r∈entries) (t p h c a k : Nat)
    (E : r.e.base.at t+1=2^r.sep*(2*p)) (ent : p+1=2^h*c) (hh : 13≤h)
    (C : (3^(h-1)*c)%2^(k+2)=4*a+3)
    (pay : ∀ w : Nat, Paid (a+2^k*w)) : Transfer (r.e.root.at t) := by
  obtain ⟨ph,w,J⟩ := normalize h c a k hh C
  apply ShadowBurdaDyadicInverseWholeBank.transfer r rm t p h c E ent hh ph
  rw [J]
  exact pay w
end ShadowBurdaDyadicInverseWholeNormalizeV2
