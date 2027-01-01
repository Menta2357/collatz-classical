import CoberturaInverted
namespace NexoJ47
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit shortcut orbit_add)
set_option exponentiation.threshold 8192
set_option maxHeartbeats 1500000
theorem evens (k x : Nat) : orbit (2^k*x) k = x := by
  induction k generalizing x with
  | zero => simp [orbit]
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_assoc,TerrasClock.orbit_succ,ih]
    unfold shortcut
    rw [if_neg (by omega)]
    omega
theorem odds (k x n : Nat) (h : n+1=2^k*x) : orbit n k+1=3^k*x := by
  induction k generalizing x with
  | zero => simpa [orbit] using h
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at h
    have e := ih (2*x) h
    rw [TerrasClock.orbit_succ,Nat.pow_succ,Nat.mul_assoc]
    rw [← Nat.mul_assoc,Nat.mul_right_comm] at e
    unfold shortcut
    rw [if_pos (by omega)]
    rw [← Nat.mul_assoc,Nat.mul_right_comm]
    omega

private theorem first (j a : Nat) (h : 9*j+7=2*a) :
    shortcut (3*j+2)=a := by
  unfold shortcut
  rw [if_pos (by omega)]
  omega
theorem left (j r : Nat) (hj : 9*j+7=2^1102*r) : orbit (X j) 1102=r := by
  have hh : 9*j+7=2*(2^1101*r) := by
    rw [← Nat.mul_assoc]
    exact hj
  rw [show (1102:Nat)=1+1101 from rfl,orbit_add]
  have h : orbit (X j) 1=2^1101*r := first j _ hh
  rw [h,evens]
end NexoJ47
