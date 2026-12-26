import ShadowBurdaDyadicInversePayoff
namespace ShadowBurdaDyadicAffineLift
set_option maxHeartbeats 500000
theorem lift (A B k b c : Nat) (odd : B%2=1) (cl : c<2^b) :
    ∃ t0 : Nat, t0<2^(k+b) ∧ ∀ w : Nat, ∃ z : Nat,
      A+B*(t0+2^(k+b)*w)=2^k*(c+2^b*z) := by
  let M := (2:Nat)^(k+b)
  let N := (2:Nat)^k
  let D := (2:Nat)^b
  have E : M=N*D := by unfold M N D; rw [Nat.pow_add]
  have lt : N*c<M := by rw [E]; exact Nat.mul_lt_mul_of_pos_left cl (Nat.pow_pos (by decide))
  obtain ⟨t0,tl,C⟩ := DyadicSelector.existsAffine A B (N*c) (k+b) odd
  have C' : (A+B*t0)%M=N*c := C.trans (Nat.mod_eq_of_lt lt)
  have Q := Nat.mod_add_div (A+B*t0) M
  rw [C'] at Q
  let q:=(A+B*t0)/M
  change N*c+M*q=A+B*t0 at Q
  refine ⟨t0,tl,?_⟩
  intro w
  refine ⟨q+B*w,?_⟩
  change A+B*(t0+M*w)=N*(c+D*(q+B*w))
  calc
    A+B*(t0+M*w)=(A+B*t0)+M*(B*w) := by rw [Nat.mul_add]; ac_rfl
    _=(N*c+M*q)+M*(B*w) := by rw [Q]
    _=N*(c+D*(q+B*w)) := by rw [E]; simp only [Nat.mul_add,Nat.mul_assoc]; ac_rfl
end ShadowBurdaDyadicAffineLift
