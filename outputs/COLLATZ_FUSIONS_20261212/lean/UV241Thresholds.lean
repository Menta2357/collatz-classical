import Common

/-!
Exact integer thresholds for UV241. No orbit, valuation, recurrence coverage
or universal activation is assumed here. Integer subtraction keeps the sign
of the coefficient; the positive cofactor is arbitrary, not selected later.
-/
namespace CollatzBandExit

def coefficientZ (N k : ℕ) : ℤ :=
  2 ^ (2 * k + 3) * 8 ^ N - 3 ^ (k + 1) * 9 ^ N

def debtZ (k : ℕ) : ℤ := 5 * 2 ^ (2 * k - 1) - 3 ^ k

theorem debtZ_one : debtZ 1 = 7 := by norm_num [debtZ]
theorem debtZ_two : debtZ 2 = 31 := by norm_num [debtZ]

theorem coefficientZ_one (N : ℕ) :
    coefficientZ N 1 = (32 : ℤ) * 8 ^ N - 9 * 9 ^ N := by
  norm_num [coefficientZ]

theorem coefficientZ_two (N : ℕ) :
    coefficientZ N 2 = (128 : ℤ) * 8 ^ N - 27 * 9 ^ N := by
  norm_num [coefficientZ]

/-- Once the 9-power side dominates, the weak inequality persists forward. -/
theorem eight_nine_le_forward {a c : ℤ} (hc : 0 ≤ c) {L N : ℕ}
    (hbase : a * 8 ^ L ≤ c * 9 ^ L) (hLN : L ≤ N) :
    a * 8 ^ N ≤ c * 9 ^ N := by
  induction N, hLN using Nat.le_induction with
  | base => exact hbase
  | succ N hN ih =>
      rw [pow_succ, pow_succ]
      have hp : (0 : ℤ) ≤ c * 9 ^ N := mul_nonneg hc (by positivity)
      nlinarith

/-- Strict dominance also persists, with the positive 9-power coefficient. -/
theorem eight_nine_lt_forward {a c : ℤ} (hc : 0 < c) {L N : ℕ}
    (hbase : a * 8 ^ L < c * 9 ^ L) (hLN : L ≤ N) :
    a * 8 ^ N < c * 9 ^ N := by
  induction N, hLN using Nat.le_induction with
  | base => exact hbase
  | succ N hN ih =>
      rw [pow_succ, pow_succ]
      have hp : (0 : ℤ) < c * 9 ^ N := mul_pos hc (by positivity)
      nlinarith

/-- A strict lower bound at the cut gives coefficient >8^N at every earlier
index, by contraposition of forward 9/8 dominance. -/
theorem coefficient_gt_eight_of_cut {a c : ℤ} (hc : 0 ≤ c) {L N : ℕ}
    (hcut : c * 9 ^ L < (a - 1) * 8 ^ L) (hNL : N ≤ L) :
    (8 : ℤ) ^ N < a * 8 ^ N - c * 9 ^ N := by
  have hprefix : c * 9 ^ N < (a - 1) * 8 ^ N := by
    by_contra hnot
    have hstart : (a - 1) * 8 ^ N ≤ c * 9 ^ N := by omega
    have hfinish := eight_nine_le_forward hc hstart hNL
    omega
  nlinarith

theorem uv241_k1_coefficient_gt_eight {N : ℕ} (hN : N ≤ 10) :
    (8 : ℤ) ^ N < coefficientZ N 1 := by
  rw [coefficientZ_one]
  exact coefficient_gt_eight_of_cut (a := 32) (c := 9) (L := 10)
    (by norm_num) (by norm_num) hN

theorem uv241_k2_coefficient_gt_eight {N : ℕ} (hN : N ≤ 13) :
    (8 : ℤ) ^ N < coefficientZ N 2 := by
  rw [coefficientZ_two]
  exact coefficient_gt_eight_of_cut (a := 128) (c := 27) (L := 13)
    (by norm_num) (by norm_num) hN

theorem uv241_k1_coefficient_neg {N : ℕ} (hN : 11 ≤ N) :
    coefficientZ N 1 < 0 := by
  rw [coefficientZ_one]
  have h := eight_nine_lt_forward (a := 32) (c := 9) (L := 11) (N := N)
    (by norm_num) (by norm_num) hN
  linarith

theorem uv241_k2_coefficient_neg {N : ℕ} (hN : 14 ≤ N) :
    coefficientZ N 2 < 0 := by
  rw [coefficientZ_two]
  have h := eight_nine_lt_forward (a := 128) (c := 27) (L := 14) (N := N)
    (by norm_num) (by norm_num) hN
  linarith

theorem uv241_k1_coefficient_gt_debt {N : ℕ} (hN : N ≤ 10) :
    (7 : ℤ) < coefficientZ N 1 := by
  by_cases hz : N = 0
  · subst N
    norm_num [coefficientZ]
  · have hprefix := uv241_k1_coefficient_gt_eight hN
    have hp : (8 : ℤ) ^ 1 ≤ 8 ^ N :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num only [pow_one] at hp
    linarith

theorem uv241_k2_coefficient_gt_debt {N : ℕ} (hN : N ≤ 13) :
    (31 : ℤ) < coefficientZ N 2 := by
  by_cases hz : N = 0
  · subst N
    norm_num [coefficientZ]
  · by_cases ho : N = 1
    · subst N
      norm_num [coefficientZ]
    · have hprefix := uv241_k2_coefficient_gt_eight hN
      have hp : (8 : ℤ) ^ 2 ≤ 8 ^ N :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hp
      linarith

/-- The cut is uniform over every positive integer cofactor b. -/
theorem uv241_k1_budget_iff (N : ℕ) (b : ℤ) (hb : 1 ≤ b) :
    (7 : ℤ) < coefficientZ N 1 * b ↔ N ≤ 10 := by
  constructor
  · intro hbudget
    by_contra hnot
    have hnegative := uv241_k1_coefficient_neg (N := N) (by omega)
    have hm : coefficientZ N 1 * b ≤ coefficientZ N 1 := by
      have h := mul_le_mul_of_nonpos_left hb hnegative.le
      simpa using h
    linarith
  · intro hN
    have hc := uv241_k1_coefficient_gt_debt hN
    have hm := mul_le_mul_of_nonneg_left hb (show 0 ≤ coefficientZ N 1 by linarith)
    nlinarith

theorem uv241_k2_budget_iff (N : ℕ) (b : ℤ) (hb : 1 ≤ b) :
    (31 : ℤ) < coefficientZ N 2 * b ↔ N ≤ 13 := by
  constructor
  · intro hbudget
    by_contra hnot
    have hnegative := uv241_k2_coefficient_neg (N := N) (by omega)
    have hm : coefficientZ N 2 * b ≤ coefficientZ N 2 := by
      have h := mul_le_mul_of_nonpos_left hb hnegative.le
      simpa using h
    linarith
  · intro hN
    have hc := uv241_k2_coefficient_gt_debt hN
    have hm := mul_le_mul_of_nonneg_left hb (show 0 ≤ coefficientZ N 2 by linarith)
    nlinarith

theorem uv241_k1_all_cofactors_iff (N : ℕ) :
    (∀ b : ℤ, 1 ≤ b → 7 < coefficientZ N 1 * b) ↔ N ≤ 10 := by
  constructor
  · intro hall
    exact (uv241_k1_budget_iff N 1 (by norm_num)).mp (hall 1 (by norm_num))
  · intro hN b hb
    exact (uv241_k1_budget_iff N b hb).mpr hN

theorem uv241_k2_all_cofactors_iff (N : ℕ) :
    (∀ b : ℤ, 1 ≤ b → 31 < coefficientZ N 2 * b) ↔ N ≤ 13 := by
  constructor
  · intro hall
    exact (uv241_k2_budget_iff N 1 (by norm_num)).mp (hall 1 (by norm_num))
  · intro hN b hb
    exact (uv241_k2_budget_iff N b hb).mpr hN

theorem uv241_k1_coefficient_pos_iff (N : ℕ) :
    0 < coefficientZ N 1 ↔ N ≤ 10 := by
  constructor
  · intro hpos
    by_contra hnot
    have hneg := uv241_k1_coefficient_neg (N := N) (by omega)
    linarith
  · intro hN
    have := uv241_k1_coefficient_gt_debt hN
    linarith

theorem uv241_k2_coefficient_pos_iff (N : ℕ) :
    0 < coefficientZ N 2 ↔ N ≤ 13 := by
  constructor
  · intro hpos
    by_contra hnot
    have hneg := uv241_k2_coefficient_neg (N := N) (by omega)
    linarith
  · intro hN
    have := uv241_k2_coefficient_gt_debt hN
    linarith

end CollatzBandExit

#print axioms CollatzBandExit.eight_nine_le_forward
#print axioms CollatzBandExit.eight_nine_lt_forward
#print axioms CollatzBandExit.coefficient_gt_eight_of_cut
#print axioms CollatzBandExit.uv241_k1_budget_iff
#print axioms CollatzBandExit.uv241_k2_budget_iff
#print axioms CollatzBandExit.uv241_k1_all_cofactors_iff
#print axioms CollatzBandExit.uv241_k2_all_cofactors_iff
#print axioms CollatzBandExit.uv241_k1_coefficient_pos_iff
#print axioms CollatzBandExit.uv241_k2_coefficient_pos_iff
