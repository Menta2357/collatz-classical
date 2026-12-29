import Pruned370Core
namespace NexoTernaryHeightX
open Pruned370
set_option maxHeartbeats 0
theorem orbit_add (n a b : Nat) : orbit n (a+b)=orbit (orbit n a) b := by
  induction a generalizing n with
  | zero => simp [orbit]
  | succ a ih =>
    rw [Nat.succ_add]
    change orbit (step n) (a+b)=orbit (orbit (step n) a) b
    exact ih (step n)
theorem oddRun (r n M : Nat) (h : n+1=2^r*M) :
    orbit n r+1=3^r*M := by
  induction r generalizing n M with
  | zero => simpa [orbit] using h
  | succ r ih =>
    rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 M, ←Nat.mul_assoc] at h
    have H : n+1=2*(2^r*M) := by
      simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
    have odd : n%2=1 := by omega
    have S : step n+1=2^r*(3*M) := by
      unfold step
      rw [if_pos odd]
      have E : 2^r*(3*M)=3*(2^r*M) := by simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
      rw [E]
      omega
    have T := ih (step n) (3*M) S
    change orbit (step n) r+1=3^(r+1)*M
    simpa [Nat.pow_succ,Nat.mul_assoc] using T
theorem xPhysical (r i k M : Nat)
    (hi : 4*i+3=3^(r+1)*M) (hk : k+1=2^r*M) :
    orbit (3*k+2) (r+2)=3*i+2 := by
  have E : 3*k+2+1=2^r*(3*M) := by
    have x : 2^r*(3*M)=3*(2^r*M) := by simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    rw [x]
    omega
  have H := oddRun r (3*k+2) (3*M) E
  have J : orbit (3*k+2) r=4*i+2 := by
    rw [show 3^r*(3*M)=3^(r+1)*M by simp [Nat.pow_succ,Nat.mul_assoc]] at H
    omega
  rw [orbit_add,J]
  change step (step (4*i+2))=3*i+2
  have A : step (4*i+2)=2*i+1 := by unfold step; split <;> omega
  rw [A]
  unfold step
  split <;> omega
private theorem ratioAux (s : Nat) : 4*2^(s+1)<3^(s+2) := by
  induction s with
  | zero => decide
  | succ s ih =>
    calc
      4*2^(s+1+1) = 4*(2^(s+1)*2) := congrArg (fun n : Nat => 4*n) (Nat.pow_succ 2 (s+1))
      _ = 2*(4*2^(s+1)) := by omega
      _ < 3*(3^(s+2)) := by omega
      _ = 3^(s+2)*3 := by omega
      _ = 3^(s+1+2) := by
        rw [show s+1+2=s+2+1 by omega]
        exact (Nat.pow_succ 3 (s+2)).symm
theorem ratio (r : Nat) (hr : 0<r) : 4*2^r<3^(r+1) := by
  cases r with
  | zero => omega
  | succ s => exact ratioAux s
theorem smaller (r i k M : Nat) (hr : 0<r)
    (hi : 4*i+3=3^(r+1)*M) (hk : k+1=2^r*M) : k<i := by
  have hm : 0<M := by
    by_cases hz : M=0
    · subst M; simp at hk
    · omega
  have T := Nat.mul_lt_mul_of_pos_right (ratio r hr) hm
  rw [Nat.mul_assoc,←hk,←hi] at T
  omega
#print axioms oddRun
#print axioms xPhysical
#print axioms ratio
#print axioms smaller
end NexoTernaryHeightX
