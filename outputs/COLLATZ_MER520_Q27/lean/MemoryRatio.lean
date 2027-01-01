import MemoryExcess
namespace MemoryRecord
open TerrasClock (orbit shortcut oddCount)
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 16384

/-- Exact product inequality. An odd step from x≥B has 2B T(x)≤(3B+1)x.
    No approximation of a logarithm is needed. -/
theorem product (B x n : Nat) (lb : ∀ t < n, B ≤ orbit x t) :
    (2^n * B^oddCount x n) * orbit x n ≤ (3*B+1)^(oddCount x n)*x := by
  induction n with
  | zero => simp [orbit,oddCount]
  | succ n ih =>
    have prev := ih (fun t h => lb t (by omega))
    have low := lb n (by omega)
    rw [TerrasClock.orbit_succ,oddCount]
    by_cases o : orbit x n % 2 = 1
    · rw [if_pos o,Nat.pow_succ B,Nat.pow_succ (3*B+1),Nat.pow_succ 2]
      have h := TerrasClock.shortcut_odd o
      have step : 2*B*shortcut (orbit x n) ≤ (3*B+1)*orbit x n := by
        calc
          _ = B*(2*shortcut (orbit x n)) := by ac_rfl
          _ = B*(3*orbit x n)+B := by rw [h,Nat.mul_add,Nat.mul_one]
          _ ≤ B*(3*orbit x n)+orbit x n := Nat.add_le_add_left low _
          _ = _ := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_left_comm B, Nat.mul_assoc]
      calc
        _ = (2^n*B^oddCount x n)*(2*B*shortcut (orbit x n)) := by ac_rfl
        _ ≤ (2^n*B^oddCount x n)*((3*B+1)*orbit x n) := Nat.mul_le_mul_left _ step
        _ = (3*B+1)*((2^n*B^oddCount x n)*orbit x n) := by ac_rfl
        _ ≤ (3*B+1)*((3*B+1)^oddCount x n*x) := Nat.mul_le_mul_left _ prev
        _ = _ := by ac_rfl
    · rw [if_neg o,Nat.add_zero (oddCount x n),Nat.pow_succ 2]
      calc
        _ = (2^n*B^oddCount x n)*(2*shortcut (orbit x n)) := by ac_rfl
        _ ≤ _ := by rw [TerrasClock.shortcut_even (by omega : orbit x n % 2=0)]; exact prev

theorem ratio {B x n a d : Nat} (hb : 0<B) (start : B≤x) (npos : 0<n)
    (low : ∀ t ≤ n, x ≤ orbit x t)
    (gap : (3*B+1)^a < 2^d * B^a) : a*n < d*oddCount x n := by
  have est := product B x n (fun t h => Nat.le_trans start (low t (by omega)))
  have cancel := Nat.le_of_mul_le_mul_right
    (Nat.le_trans (Nat.mul_le_mul_left (2^n*B^oddCount x n) (low n (Nat.le_refl _))) est)
    (show 0<x by omega)
  generalize oddCount x n = p at *
  have nz : p ≠ 0 := by
    intro hz; subst p
    have big := Nat.pow_lt_pow_right (a:=2) (by decide) npos
    simp only [Nat.pow_zero,Nat.mul_one] at big cancel
    omega
  apply Nat.lt_of_not_ge
  intro hyp
  have lift := Nat.pow_le_pow_left cancel a
  rw [Nat.mul_pow, ←Nat.pow_mul, ←Nat.pow_mul, ←Nat.pow_mul] at lift
  have big := Nat.pow_lt_pow_left gap nz
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,
      Nat.mul_comm a p] at big
  have cmp := Nat.pow_le_pow_right (n:=2) (by decide) hyp
  rw [Nat.mul_comm a n] at cmp
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_right _ cmp) lift) big

theorem sharp {b : Nat} (hb : 131072 ≤ b) (low : ∀ t, b ≤ orbit b t) :
    ∀ n : Nat, 0<n → 306*n < 485*oddCount b n :=
  fun _ pos => ratio (by decide : 0<131072) hb pos (fun t _ => low t) (by decide +kernel)

theorem local_guard_is_insufficient :
    16*113 < 9*(703+1) ∧ budget 703=80 ∧ seek 703 703 (budget 703)=none ∧
    seek 703 703 81=some 628 ∧ orbit 703 81=628 := by decide +kernel

theorem local_resistant : Resistant 703 := by
  intro n hn le
  have low := seek_miss local_guard_is_insufficient.2.2.1
  exact excess (by decide) hn (fun t h => low t (Nat.le_trans h le))
end MemoryRecord
