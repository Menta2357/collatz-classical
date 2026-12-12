import EpisodeComposition

namespace CollatzBandExit

/-- Survival above the ORIGINAL n bounds the physical additive cost.
All valuations, including ones and insufficient compensators, are allowed. -/
theorem survival_window_cost_envelope {n p h : ℕ} (hn : 0 < n)
    (hsurvive : ∀ j < h, n ≤ orbit n (p + j)) :
    (n : ℚ) + additiveCost n (p + h) ≤
      ((n : ℚ) + additiveCost n p) * (1 + 1 / (3 * (n : ℚ))) ^ h := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hp := ih (fun j hj => hsurvive j (by omega))
    have hnq : (0 : ℚ) < n := by exact_mod_cast hn
    have hx : (n : ℚ) ≤ (orbit n (p + h) : ℚ) := by
      exact_mod_cast hsurvive h (by omega)
    have hid := weighted_identity n (p + h)
    change ratio n (p + h) * (orbit n (p + h) : ℚ) =
      (n : ℚ) + additiveCost n (p + h) at hid
    have hscaled := mul_le_mul_of_nonneg_left hx (ratio_pos n (p + h)).le
    have hcost : ratio n (p + h) / 3 ≤
        ((n : ℚ) + additiveCost n (p + h)) / (3 * (n : ℚ)) := by
      apply (div_le_div_iff₀ (by norm_num : (0 : ℚ) < 3) (by positivity)).mpr
      nlinarith
    have hc : additiveCost n (p + (h + 1)) =
        additiveCost n (p + h) + ratio n (p + h) / 3 := by
      have he : p + (h + 1) = (p + h) + 1 := by omega
      rw [he]
      unfold additiveCost
      rw [Finset.sum_range_succ]
      ring
    have ha : (0 : ℚ) ≤ 1 + 1 / (3 * (n : ℚ)) := by
      have hd : (0 : ℚ) ≤ 1 / (3 * (n : ℚ)) := div_nonneg (by norm_num) (by positivity)
      linarith
    have hm := mul_le_mul_of_nonneg_right hp ha
    rw [hc, pow_succ]
    have heq : ((n : ℚ) + additiveCost n (p + h)) *
        (1 + 1 / (3 * (n : ℚ))) = (n : ℚ) + additiveCost n (p + h) +
          ((n : ℚ) + additiveCost n (p + h)) / (3 * (n : ℚ)) := by ring
    linarith

/-- A sufficiently large observed ratio forces a descent somewhere in the
window. It need not be the endpoint if an earlier descent already occurred. -/
theorem adaptive_window_descent {n p h : ℕ} (hn : 0 < n)
    (hforce : ((n : ℚ) + additiveCost n p) *
        (1 + 1 / (3 * (n : ℚ))) ^ h < (n : ℚ) * ratio n (p + h)) :
    ∃ j ≤ h, orbit n (p + j) < n := by
  by_contra hnot
  have hsurvive : ∀ j ≤ h, n ≤ orbit n (p + j) := by
    intro j hj
    by_contra hx
    have hl : orbit n (p + j) < n := by omega
    exact hnot ⟨j, hj, hl⟩
  have hc := survival_window_cost_envelope (p := p) (h := h) hn
    (fun j hj => hsurvive j (by omega))
  have hx : (n : ℚ) ≤ (orbit n (p + h) : ℚ) := by
    exact_mod_cast hsurvive h le_rfl
  have hh := mul_le_mul_of_nonneg_left hx (ratio_pos n (p + h)).le
  have hid := weighted_identity n (p + h)
  change ratio n (p + h) * (orbit n (p + h) : ℚ) =
    (n : ℚ) + additiveCost n (p + h) at hid
  nlinarith

/-- The surviving-prefix version certifies the endpoint itself. -/
theorem adaptive_window_endpoint_descent {n p h : ℕ} (hn : 0 < n)
    (hsurvive : ∀ j < h, n ≤ orbit n (p + j))
    (hforce : ((n : ℚ) + additiveCost n p) *
        (1 + 1 / (3 * (n : ℚ))) ^ h < (n : ℚ) * ratio n (p + h)) :
    orbit n (p + h) < n := by
  have hc := survival_window_cost_envelope hn hsurvive
  have hid := weighted_identity n (p + h)
  change ratio n (p + h) * (orbit n (p + h) : ℚ) =
    (n : ℚ) + additiveCost n (p + h) at hid
  have hlt : ratio n (p + h) * (orbit n (p + h) : ℚ) <
      ratio n (p + h) * (n : ℚ) := by nlinarith
  have hh := (mul_lt_mul_left (ratio_pos n (p + h))).mp hlt
  exact_mod_cast hh

/-- Explicit physical valuation-sum form of the all-pattern window test.
No condition on which individual valuations occur is imposed. -/
theorem adaptive_valuation_window_descent {n p h : ℕ} (hn : 0 < n)
    (hforce : ((n : ℚ) + additiveCost n p) * (3 + 1 / (n : ℚ)) ^ h <
      (n : ℚ) * ratio n p * (2 : ℚ) ^ valuationSum (orbit n p) h) :
    ∃ j ≤ h, orbit n (p + j) < n := by
  apply adaptive_window_descent hn
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hd : (0 : ℚ) < (3 : ℚ) ^ h := by positivity
  have ha : (1 + 1 / (3 * (n : ℚ))) = (3 + 1 / (n : ℚ)) / 3 := by
    ring
  rw [ha, div_pow, ratio_shift]
  change ((n : ℚ) + additiveCost n p) *
    ((3 + 1 / (n : ℚ)) ^ h / (3 : ℚ) ^ h) <
      (n : ℚ) * (ratio n p *
        ((2 : ℚ) ^ valuationSum (orbit n p) h / (3 : ℚ) ^ h))
  have hs := (div_lt_div_iff_of_pos_right hd).mpr hforce
  convert hs using 1 <;> ring

end CollatzBandExit
