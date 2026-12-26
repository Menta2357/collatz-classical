import TailTerminalGap3Residue
namespace TailTerminalReverseTwoResidue
theorem returnResidue (u k d q : Nat) (hu : u%3=2)
    (e : u+1=2^k*d) (eq : 3^k*d=4*q+1) : q%3=2 := by
  by_cases hk : k=0
  · subst k
    simp at e eq
    omega
  · let m := k-1
    have H : k=m+1 := by unfold m; omega
    rw [H,Nat.pow_succ] at eq
    have E : 3^m*3*d%3=0 := by
      rw [show 3^m*3*d=3*(3^m*d) by ac_rfl]
      omega
    have M := congrArg (fun x : Nat => x%3) eq
    change (3^m*3*d)%3=(4*q+1)%3 at M
    rw [E] at M
    omega
theorem candidateWrongClass (t q : Nat) (hq : q=11566+6144*t) : q%3≠2 := by omega
#print axioms returnResidue
#print axioms candidateWrongClass
end TailTerminalReverseTwoResidue
