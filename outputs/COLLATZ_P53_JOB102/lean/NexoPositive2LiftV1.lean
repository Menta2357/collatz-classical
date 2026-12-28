import NexoPositive2PhysicalV2
namespace Positive2Lift
open CommonReverse9
set_option maxHeartbeats 6000000
def odds : Nat → Nat → Nat
 | 0,_ => 0
 | k+1,x => (if x%2=0 then 0 else 1)+odds k (F x)
theorem stepEven (x t : Nat) (h : x%2=0) :
    F (x+2*t)=F x+t := by
  unfold F
  rw [if_pos (by omega : (x+2*t)%2=0),if_pos h]
  omega
theorem stepOdd (x t : Nat) (h : x%2≠0) :
    F (x+2*t)=F x+3*t := by
  unfold F
  rw [if_neg (by omega : (x+2*t)%2≠0),if_neg h]
  omega
theorem lift (k x d : Nat) : iter k (x+2^k*d)=iter k x+3^(odds k x)*d := by
  induction k generalizing x d with
  | zero => simp [iter,odds]
  | succ k ih =>
    rw [Nat.pow_succ,show 2^k*2*d=2*(2^k*d) by ac_rfl,iter,iter,odds]
    by_cases h : x%2=0
    · rw [stepEven x _ h,ih,if_pos h,Nat.zero_add]
    · rw [stepOdd x _ h,show 3*(2^k*d)=2^k*(3*d) by ac_rfl,ih,if_neg h,
          Nat.add_comm 1,Nat.pow_succ,Nat.mul_assoc]
theorem liftMore (k h x d : Nat) (le : k≤h) :
    iter k (x+2^h*d)=iter k x+2^(h-k)*3^(odds k x)*d := by
  have E : h=k+(h-k) := by omega
  calc
    iter k (x+2^h*d) = iter k (x+2^k*(2^(h-k)*d)) := by
      have P := congrArg (fun z : Nat => 2^z) E
      change 2^h=2^(k+(h-k)) at P
      rw [P,Nat.pow_add,Nat.mul_assoc]
    _ = _ := by rw [lift];congr 1;ac_rfl
#print axioms lift
#print axioms liftMore
end Positive2Lift
