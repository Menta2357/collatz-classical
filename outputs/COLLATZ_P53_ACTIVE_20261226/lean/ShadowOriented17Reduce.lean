import ShadowOrientedD2Merge
namespace ShadowOriented17Reduce
open TerrasClock CollatzCharacterBridge.CoberturaInverted ShadowOrientedMinimum
set_option maxHeartbeats 1500000

/-- At the dominant residual 17 mod32, h=v₂(3X+1)=v₂(Y+1)≥5.
    The two arms have exact synchronized long-run reduction:
    (X,Y)→(c,3^(h+1)c−1). No assumption of convergence. -/
theorem reduction {a n c : Nat} (hc : 0<c)
    (eq : 3*X a+1=2^(n+5)*c) :
    orbit (X a) (n+5)=c ∧ orbit (Y a) (n+5)=3^(n+6)*c-1 := by
  have E : 2^(n+5)*c=2*(2^(n+4)*c) := by
    rw [show n+5=(n+4)+1 by omega,Nat.pow_succ]; ac_rfl
  have odd : X a%2=1 := by rw [E] at eq; omega
  have A : orbit (X a) 1=2^(n+4)*c := by
    change shortcut (X a)=_
    have H := shortcut_odd odd
    rw [eq,E] at H
    omega
  have Yeq : Y a=2^(n+5)*(3*c)-1 := by
    have H : Y a+1=3*(3*X a+1) := by unfold X Y; omega
    rw [eq] at H
    rw [← Nat.mul_assoc,Nat.mul_comm (2^(n+5)) 3,Nat.mul_assoc]
    omega
  constructor
  · rw [show n+5=1+(n+4) by omega,orbit_add,A,Shadow17Suffix.evenPeel]
  · have H := (Base0Direct27.oddPrefix (n+5) (3*c) (by omega)).1
    have pow : 3^(n+6)=3^(n+5)*3 := by rw [show n+6=(n+5)+1 by omega,Nat.pow_succ]
    rw [Yeq,pow,Nat.mul_assoc]
    exact H

theorem badReverseSmaller {a n c : Nat} (hc : 0<c)
    (eq : 3*X a+1=2^(n+5)*c) : c<X a := by
  have H := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 5≤n+5 by omega)
  have L := Nat.mul_le_mul_right c H
  have E : (2:Nat)^5=32 := by decide
  rw [E] at L
  omega

end ShadowOriented17Reduce
