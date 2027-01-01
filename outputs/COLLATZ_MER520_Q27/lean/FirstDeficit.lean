import ComponentBridge
import Gap
import Farey
namespace MCycle
open TerrasClock (orbit oddCount)
set_option maxHeartbeats 1500000

/-- At a minimum a non-expanding prefix satisfies the same rational
    restrictions as a period. No return at the end of the prefix is assumed. -/
theorem deficitLimit {a d c e b x q : Nat} (det : c*d=a*e+1)
    (lower : (3*b+1)^a < 2^d*b^a) (upper : 2^e < 3^c)
    (positive : 0<b) (start : b ≤ x) (low : ∀ j ≤ q, x ≤ orbit x j)
    (pos : 0<q) (weak : 3^oddCount x q ≤ 2^q) :
    d+e ≤ q ∧ a+c ≤ oddCount x q := by
  have gt := MemoryRecord.ratio positive start pos low lower
  generalize oddCount x q=p at *
  apply interval det gt
  apply Nat.lt_of_not_ge
  intro ge
  have left := Nat.pow_lt_pow_left upper (Nat.ne_of_gt pos)
  have right := Nat.pow_le_pow_left weak e
  have mid := Nat.pow_le_pow_right (by decide : 0 < (3:Nat)) ge
  rw [←Nat.pow_mul,←Nat.pow_mul] at left right
  rw [Nat.mul_comm p e,Nat.mul_comm q e] at right
  exact (Nat.not_lt_of_ge (Nat.le_trans mid right)) left

theorem floorMin {y b : Nat} (least : MemberMin y b) (j : Nat) : b ≤ orbit b j := by
  apply least.2.2
  · induction j with
    | zero => exact least.1
    | succ j ih =>
      rw [TerrasClock.orbit_succ]
      unfold TerrasClock.shortcut
      split <;> omega
  · induction j with
    | zero => exact least.2.1
    | succ j ih =>
      rw [TerrasClock.orbit_succ]
      exact (stepSame y _).mp ih

theorem strictWindow {x : Nat} (start : B≤x) (low : ∀ j, x≤orbit x j)
    {n : Nat} (pos : 0<n) (length : n<ad+cd) :
    2^n < 3^oddCount x n := by
  apply Nat.lt_of_not_ge
  intro weak
  exact (Nat.not_le_of_lt length)
    (deficitLimit determinant lowerGap upperGap bpos start (fun j _ => low j) pos weak).1

theorem realDrop {x n : Nat} (start : B≤x) (pos : 0<n) (length : n<ad+cd)
    (weak : 3^oddCount x n ≤ 2^n) : ∃ t ≤ n, orbit x t < x := by
  apply Classical.byContradiction
  intro none
  have low : ∀ j≤n, x≤orbit x j :=
    fun j le => Nat.le_of_not_gt fun lt => none ⟨j,le,lt⟩
  exact (Nat.not_le_of_lt length)
    (deficitLimit determinant lowerGap upperGap bpos start low pos weak).1
end MCycle
