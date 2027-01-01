import Mer464

namespace Mer465
open TerrasClock

def Q (n : Nat) := 501*n/1000
def t (n : Nat) := 8*(79*n/800)
def H (n δ : Nat) := 55*2^δ*3^Q n

theorem error (z n : Nat) : additive z n < 2^n * 3^oddCount z n := by
  induction n with
  | zero => simp [additive,oddCount]
  | succ n ih =>
    have h := Nat.mul_le_mul_left (2^n) (show 1 ≤ 3^oddCount z n from Nat.pow_pos (by decide))
    rw [Nat.mul_one] at h
    by_cases b : orbit z n % 2 = 1
    · simp only [additive,oddCount,if_pos b,Nat.pow_succ]
      rw [show 2^n*2*(3^oddCount z n*3) = 6*(2^n*3^oddCount z n) by
        rw [show 6=2*3 by decide]; ac_rfl]
      omega
    · simp only [additive,oddCount,if_neg b,Nat.add_zero,Nat.pow_succ]
      rw [show 2^n*2*3^oddCount z n = 2*(2^n*3^oddCount z n) by ac_rfl]
      omega

theorem clock {n q : Nat} (lo : 499*n ≤ 1000*q) : 2^t n ≤ 3^q := by
  have h : (2^t n)^12 ≤ (3^q)^12 := by
    calc
      _ = 2^(t n*12) := (Nat.pow_mul ..).symm
      _ ≤ 2^(19*q) := Nat.pow_le_pow_right (by decide) (by unfold t; omega)
      _ = (2^19)^q := Nat.pow_mul ..
      _ ≤ (3^12)^q := Nat.pow_le_pow_left (by decide) _
      _ = _ := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm 12 q]
  exact Nat.le_of_not_gt (fun g => Nat.not_lt_of_ge h (Nat.pow_lt_pow_left g (by decide)))

theorem arms {i z n δ : Nat} (left : 2^(n+δ) ≤ i) (right : i < 2^(n+δ+1))
    (arm : z=3*i+2 ∨ z=27*i+20) :
    3*2^δ*3^oddCount z n ≤ orbit z n ∧
    orbit z n < (54*2^δ+1)*3^oddCount z n := by
  rw [Nat.pow_succ] at right
  rw [Nat.pow_add] at left right
  have h := error z n
  have hp : 0 < 2^n := Nat.pow_pos (by decide)
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hp
    rw [exact_book]
    calc
      _ = 3^oddCount z n*(3*(2^n*2^δ)) := by ac_rfl
      _ ≤ 3^oddCount z n*z := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := Nat.le_add_right ..
  · apply Nat.lt_of_mul_lt_mul_left
    rw [exact_book]
    calc
      _ < 3^oddCount z n*z + 2^n*3^oddCount z n := Nat.add_lt_add_left h _
      _ = (z+2^n)*3^oddCount z n := by rw [Nat.add_mul,Nat.mul_comm z]
      _ ≤ (54*(2^n*2^δ)+2^n)*3^oddCount z n := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [← Nat.mul_assoc (2^n),Nat.mul_add (2^n),Nat.mul_one]; ac_rfl

theorem band {i z n δ : Nat} (left : 2^(n+δ) ≤ i) (right : i < 2^(n+δ+1))
    (arm : z=3*i+2 ∨ z=27*i+20)
    (lo : 499*n ≤ 1000*oddCount z n) (hi : 1000*oddCount z n ≤ 501*n) :
    3*2^δ*3^oddCount z n ≤ orbit z n ∧ orbit z n < H n δ ∧
    2^t n ≤ 3^oddCount z n ∧ H n δ + 2^t n ≤ 56*2^δ*3^Q n := by
  obtain ⟨l,r⟩ := arms left right arm
  have p := Nat.pow_le_pow_right (by decide : 0<3) (show oddCount z n ≤ Q n by unfold Q; omega)
  have d : 1 ≤ 2^δ := Nat.pow_pos (by decide)
  refine ⟨l,Nat.lt_of_lt_of_le r (Nat.mul_le_mul (by omega : 54*2^δ+1 ≤ 55*2^δ) p),clock lo,?_⟩
  have e := Nat.mul_le_mul d (Nat.le_trans (clock lo) p)
  rw [Nat.one_mul] at e
  unfold H
  rw [Nat.mul_assoc, Nat.mul_assoc 56]
  omega

end Mer465
