import Lean
namespace RedV45
set_option maxHeartbeats 1500000
theorem solve (k a b T : Nat) (hb:b%2=1) (ht:T<2^k) :
    ∃ r q : Nat, r<2^k ∧ a+b*r=T+2^k*q := by
  induction k generalizing a T with
  | zero =>
    have E : T=0 := by omega
    subst T
    exact ⟨0,a,by decide,by simp⟩
  | succ k ih =>
    let r0 := (a+T)%2
    have hr0:r0<2 := Nat.mod_lt _ (by decide)
    have Par : (a+b*r0)%2=T%2 := by
      rw [Nat.add_mod,Nat.mul_mod,hb,Nat.one_mul,show r0%2=r0 by omega]
      dsimp [r0]
      omega
    have H : T/2<2^k := by rw [Nat.pow_succ] at ht;omega
    obtain ⟨r,q,hr,E⟩:=ih ((a+b*r0)/2) (T/2) H
    refine ⟨r0+2*r,q,?_,?_⟩
    · rw [Nat.pow_succ];omega
    · rw [Nat.pow_succ]
      calc
        a+b*(r0+2*r) = (a+b*r0)+2*(b*r) := by rw [Nat.mul_add];ac_rfl
        _=2*((a+b*r0)/2+b*r)+T%2 := by omega
        _=2*(T/2+2^k*q)+T%2 := by rw [E]
        _=T+2^k*2*q := by rw [Nat.mul_add,show 2*(2^k*q)=2^k*2*q by ac_rfl];omega
#print axioms solve
end RedV45
