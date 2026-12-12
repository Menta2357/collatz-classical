import Common
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace CollatzBandExit

/-- The actual accelerated Collatz map, using the exact 2-adic valuation. -/
def step (n : ℕ) : ℕ := (3 * n + 1) / 2 ^ padicValNat 2 (3 * n + 1)

theorem step_factor (n : ℕ) :
    2 ^ padicValNat 2 (3 * n + 1) * step n = 3 * n + 1 := by
  exact Nat.mul_div_cancel' pow_padicValNat_dvd

theorem step_pos (n : ℕ) : 0 < step n := by
  have hf := step_factor n
  by_contra h
  have hz : step n = 0 := by omega
  rw [hz, mul_zero] at hf
  omega

theorem step_odd (n : ℕ) : step n % 2 = 1 := by
  have hv : padicValNat 2 (step n) = 0 := by
    unfold step
    rw [padicValNat.div_pow pow_padicValNat_dvd, Nat.sub_self]
  have hn : ¬ 2 ∣ step n := by
    intro h
    have := one_le_padicValNat_of_dvd (step_pos n) h
    omega
  have := Nat.mod_lt (step n) (by decide : 0 < 2)
  have := mt Nat.dvd_of_mod_eq_zero hn
  omega

theorem step_not_three (n : ℕ) : step n % 3 ≠ 0 := by
  intro h
  have hf := congrArg (fun z : ℕ => z % 3) (step_factor n)
  simp [Nat.mul_mod, Nat.add_mod, h] at hf

def orbit (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => step (orbit n k)

@[simp] theorem orbit_zero (n : ℕ) : orbit n 0 = n := rfl
@[simp] theorem orbit_succ (n k : ℕ) : orbit n (k + 1) = step (orbit n k) := rfl

theorem orbit_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < orbit n k := by
  cases k with
  | zero => exact hn
  | succ k => exact step_pos _

theorem orbit_odd {n : ℕ} (hn : n % 2 = 1) (k : ℕ) : orbit n k % 2 = 1 := by
  cases k with
  | zero => exact hn
  | succ k => exact step_odd _

theorem orbit_not_three (n k : ℕ) (hk : 1 ≤ k) : orbit n k % 3 ≠ 0 := by
  cases k with
  | zero => omega
  | succ k => exact step_not_three _

def valuation (n k : ℕ) : ℕ := padicValNat 2 (3 * orbit n k + 1)

def valuationSum (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => valuationSum n k + valuation n k

/-- Exact rational ratio: no logarithmic or floating-point approximation. -/
def ratio (n k : ℕ) : ℚ := (2 : ℚ) ^ valuationSum n k / (3 : ℚ) ^ k

@[simp] theorem ratio_zero (n : ℕ) : ratio n 0 = 1 := by
  simp [ratio, valuationSum]

theorem ratio_pos (n k : ℕ) : 0 < ratio n k := by
  exact div_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)

theorem ratio_succ (n k : ℕ) :
    ratio n (k + 1) = (2 : ℚ) ^ valuation n k / 3 * ratio n k := by
  simp only [ratio, valuationSum, pow_add, pow_succ]
  ring

theorem valuation_pos {n : ℕ} (hn : n % 2 = 1) (k : ℕ) :
    1 ≤ valuation n k := by
  apply one_le_padicValNat_of_dvd (by omega)
  apply Nat.dvd_of_mod_eq_zero
  have ho := orbit_odd hn k
  omega

theorem orbit_factor (n k : ℕ) :
    (2 : ℚ) ^ valuation n k * (orbit n (k + 1) : ℚ) = 3 * orbit n k + 1 := by
  exact_mod_cast step_factor (orbit n k)

theorem weighted_step (n k : ℕ) :
    ratio n (k + 1) * orbit n (k + 1) =
      ratio n k * orbit n k + ratio n k / 3 := by
  rw [ratio_succ]
  have h := orbit_factor n k
  calc
    _ = ratio n k / 3 * ((2 : ℚ) ^ valuation n k * orbit n (k + 1)) := by ring
    _ = _ := by rw [h]; ring

/-- Affine telescoping retains every additive +1 contribution. -/
theorem weighted_identity (n k : ℕ) :
    ratio n k * orbit n k = (n : ℚ) +
      (∑ i ∈ Finset.range k, ratio n i) / 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [weighted_step, ih, Finset.sum_range_succ]
    ring

theorem high_pair {n i : ℕ} (hn : n % 2 = 1)
    (hi : ratio n i ≤ 1) (hs : ratio n (i + 1) ≤ 1)
    (hh : (3 : ℚ) / 4 < ratio n i) :
    ratio n i + ratio n (i + 1) ≤ (5 : ℚ) / 3 := by
  have ha : valuation n i = 1 := by
    have hp := valuation_pos hn i
    by_contra h
    have hge : 2 ≤ valuation n i := by omega
    have hpow : (4 : ℚ) ≤ 2 ^ valuation n i := by
      calc
        (4 : ℚ) = 2 ^ (2 : ℕ) := by norm_num
        _ ≤ 2 ^ valuation n i := pow_le_pow_right₀ (by norm_num) hge
    rw [ratio_succ] at hs
    nlinarith [ratio_pos n i]
  rw [ratio_succ, ha]
  norm_num
  linarith

end CollatzBandExit
