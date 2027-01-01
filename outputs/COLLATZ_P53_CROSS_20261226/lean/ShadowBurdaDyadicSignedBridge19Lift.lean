import ShadowBurdaDyadicSignedBridge19LeafCRTV8
namespace ShadowBurdaDyadicSignedBridge19Lift
open Phase85Unweighted ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
set_option maxHeartbeats 600000
theorem lift (r : Row) (rm : r∈entries) (h K b0 : Nat) (bl : b0<2^K) :
    ∃ t0 : Nat, t0<2^(r.sep+2*h+1+K) ∧ ∀ w : Nat, ∃ b : Nat,
      r.e.base.at (t0+2^(r.sep+2*h+1+K)*w)+1=2^r.sep*(1+2*(4^h*b)) ∧ b%2^K=b0 := by
  have P := List.all_eq_true.mp entryOK r rm
  simp only [Bool.and_eq_true] at P
  have od := (of_decide_eq_true P.1.2).2.2.1
  have Ao := of_decide_eq_true (List.all_eq_true.mp ShadowBurdaDyadicEvenReturnCRTV2.offsets r rm)
  let l:=r.sep+2*h+1
  let A:=r.e.base.a+1-2^r.sep
  obtain ⟨t0,lt,J⟩ := ShadowBurdaDyadicAffineLift.lift A r.e.base.d l K b0 od bl
  refine ⟨t0,lt,?_⟩
  intro w
  obtain ⟨z,Z⟩ := J w
  let b:=b0+2^K*z
  let t:=t0+2^(r.sep+2*h+1+K)*w
  have Z' : A+r.e.base.d*t=2^l*b := Z
  have K' : 2^l=2^r.sep*(2*(4^h)) := by
    unfold l
    rw [show r.sep+2*h+1=r.sep+(2*h+1) by omega,Nat.pow_add,Nat.pow_succ,Nat.pow_mul]
    rw [show (2:Nat)^2=4 by decide]
    ac_rfl
  have LL : r.e.base.at t+1=2^r.sep*(1+2*(4^h*b)) := by
    rw [K',Nat.mul_assoc] at Z'
    unfold A at Z'
    change r.e.base.a+r.e.base.d*t+1=2^r.sep*(1+2*(4^h*b))
    have X : 2^r.sep≤r.e.base.a+1 := Ao
    rw [show 2^r.sep*(1+2*(4^h*b))=2^r.sep+2^r.sep*(2*4^h*b) by rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc 2]]
    omega
  have B : b%2^K=b0 := by unfold b; rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt bl]
  exact ⟨b,LL,B⟩
end ShadowBurdaDyadicSignedBridge19Lift
