import Mer500
import Mer491

namespace Mer501
open Mer472

def n (k : Nat) := k.log2/5
def v (k : Nat) := n k - 38
def f (k z : Nat) := Mer498.blocks (n k) k z
def P := Mer491.triple f

theorem upper (k : Nat) : k < 32^(n k+1) := by
  rw [show 32=2^5 by decide, ← Nat.pow_mul]
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (by unfold n; omega))

theorem lower {k : Nat} (hk : 0<k) : 32^n k ≤ k := by
  rw [show 32=2^5 by decide, ← Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by unfold n; omega))
    (Nat.log2_self_le (Nat.ne_of_gt hk))

theorem budget {k : Nat} (hn : 38≤n k) : Mer499.Budget (n k) k (32*n k) := by
  have pos : 0<k := by
    cases k with
    | zero => simp [n,Nat.log2] at hn
    | succ k => omega
  exact Nat.le_trans (Mer499.seed _ hn) (lower pos)

theorem scaled {k : Nat} (hn : 38≤n k) :
    2^(32*n k)*layer P k ≤ 165*(k+7)^2*2^k := by
  have g := Mer491.union f (fun j => 2^(32*n j)) (fun j => 3*(j+7)^2) k
    (fun _ lo hi => Mer499.uniform lo hi (by omega : 1≤32*n k) (budget hn))
  simpa only [P, ← Nat.mul_assoc] using g

theorem absorb {k : Nat} (hn : 38≤n k) : 165*(k+7)^2 ≤ 2^(11*n k) := by
  have a : k < 2^(5*n k+5) := by
    have g := upper k
    rw [show 32=2^5 by decide,← Nat.pow_mul,Nat.mul_succ] at g
    exact g
  have b : k+7 ≤ 2^(5*n k+6) := by
    have c := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤5*n k+5)
    rw [Nat.pow_succ 2 (5*n k+5)]
    omega
  apply Nat.le_trans (Nat.mul_le_mul (by decide : 165≤2^8) (Nat.pow_le_pow_left b 2))
  rw [← Nat.pow_mul,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem strong {k : Nat} (hn : 38≤n k) : 2^(21*n k)*layer P k ≤ 2^k := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<2) (n:=11*n k))
  rw [← Nat.mul_assoc,← Nat.pow_add,show 11*n k+21*n k=32*n k by omega]
  exact Nat.le_trans (scaled hn) (Nat.mul_le_mul_right _ (absorb hn))

theorem octave (k : Nat) : layer P k * 2^v k ≤ 2^k := by
  by_cases hn : 38≤n k
  · rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (by unfold v; omega))) (strong hn)
  · rw [show v k=0 by unfold v; omega,Nat.pow_zero,Nat.mul_one]
    simpa [layer,Mer422.count] using List.length_filter_le (fun j => P (2^k+j)) (List.range (2^k))

end Mer501
