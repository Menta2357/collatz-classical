import UV241Thresholds

set_option Elab.async false

namespace CollatzBandExit

/-- No natural subtraction is used for the possibly NEGATIVE coefficient.
The seed and the actual odd-cofactor identity suffice for this arithmetic
bridge; physical realization and source oddness are separate obligations. -/
theorem uv241_source_lt_iff_integer_budget {n N k b q : ℕ}
    (hk : 1 ≤ k) (hseed : n + 5 = 16 * 8 ^ N * b)
    (hcofactor : 3 * 9 ^ N * b = 1 + 2 ^ (2 * k - 1) * q) :
    3 ^ k * q < n ↔ debtZ k < coefficientZ N k * (b : ℤ) := by
  have hs : (n : ℤ) + 5 = 16 * (8 : ℤ) ^ N * (b : ℤ) := by exact_mod_cast hseed
  have hc : 3 * (9 : ℤ) ^ N * (b : ℤ) =
      1 + (2 : ℤ) ^ (2 * k - 1) * (q : ℤ) := by exact_mod_cast hcofactor
  have hp : (2 : ℤ) ^ (2 * k + 3) = 16 * (2 : ℤ) ^ (2 * k - 1) := by
    have he : 2 * k + 3 = (2 * k - 1) + 4 := by omega
    rw [he, pow_add]
    norm_num
    ring
  have hgap : coefficientZ N k * (b : ℤ) - debtZ k =
      (2 : ℤ) ^ (2 * k - 1) * ((n : ℤ) - (3 : ℤ) ^ k * (q : ℤ)) := by
    unfold coefficientZ debtZ
    rw [hp, pow_succ]
    calc
      _ = (2 : ℤ) ^ (2 * k - 1) * (16 * (8 : ℤ) ^ N * (b : ℤ) - 5) -
          (3 : ℤ) ^ k * (3 * (9 : ℤ) ^ N * (b : ℤ) - 1) := by ring
      _ = _ := by rw [← hs, hc]; ring
  have hp0 : (0 : ℤ) < (2 : ℤ) ^ (2 * k - 1) := by positivity
  constructor
  · intro hlt
    have hq : (3 : ℤ) ^ k * (q : ℤ) < (n : ℤ) := by exact_mod_cast hlt
    have h := mul_pos hp0 (sub_pos.mpr hq)
    rw [← hgap] at h
    exact sub_pos.mp h
  · intro hbudget
    have h : (0 : ℤ) < (2 : ℤ) ^ (2 * k - 1) *
        ((n : ℤ) - (3 : ℤ) ^ k * (q : ℤ)) := by
      rw [← hgap]
      exact sub_pos.mpr hbudget
    have hq := (mul_pos_iff_of_pos_left hp0).mp h
    exact_mod_cast sub_pos.mp hq

theorem uv241_k1_source_lt_iff {n N b q : ℕ}
    (hb : 1 ≤ b) (hseed : n + 5 = 16 * 8 ^ N * b)
    (hcofactor : 3 * 9 ^ N * b = 1 + 2 * q) :
    3 * q < n ↔ N ≤ 10 := by
  have hc : 3 * 9 ^ N * b = 1 + 2 ^ (2 * 1 - 1) * q := by simpa using hcofactor
  have h := uv241_source_lt_iff_integer_budget (k := 1) (by decide) hseed hc
  have hbz : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
  have ht := uv241_k1_budget_iff N (b : ℤ) hbz
  norm_num [debtZ] at h
  exact h.trans ht

theorem uv241_k2_source_lt_iff {n N b q : ℕ}
    (hb : 1 ≤ b) (hseed : n + 5 = 16 * 8 ^ N * b)
    (hcofactor : 3 * 9 ^ N * b = 1 + 8 * q) :
    9 * q < n ↔ N ≤ 13 := by
  have hc : 3 * 9 ^ N * b = 1 + 2 ^ (2 * 2 - 1) * q := by simpa using hcofactor
  have h := uv241_source_lt_iff_integer_budget (k := 2) (by decide) hseed hc
  have hbz : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
  have ht := uv241_k2_budget_iff N (b : ℤ) hbz
  norm_num [debtZ] at h
  exact h.trans ht

end CollatzBandExit
