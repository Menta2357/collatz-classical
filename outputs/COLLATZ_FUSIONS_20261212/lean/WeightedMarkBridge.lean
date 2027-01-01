import RenewalSlack

/-!
UV237's finite weighted bridge on actual chronological renewal words.
Every selected cost is in the ORIGINAL seed's scale. No mixing, coverage,
or existence of a paying exterior is asserted.
-/
namespace CollatzBandExit

/-- Positive-length renewals carry the mark9 weight in the audited channel.
This definition uses the actual selected-return cost, not a counting measure. -/
def positiveLengthMarkMass (n : ℕ) (times lengths : ℕ → ℕ) (r : ℕ) : ℚ :=
  ∑ j ∈ Finset.range r,
    if lengths j = 0 then 0 else renewalSelectedWeight n (times j)

private theorem four_ninths_pow_nonneg (L : ℕ) : 0 ≤ (4 / 9 : ℚ) ^ L := by
  positivity

private theorem four_ninths_pow_le_one (L : ℕ) : (4 / 9 : ℚ) ^ L ≤ 1 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ]
    have hn := four_ninths_pow_nonneg L
    nlinarith

private theorem four_ninths_pow_le_base {L : ℕ} (h : L ≠ 0) :
    (4 / 9 : ℚ) ^ L ≤ 4 / 9 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  rw [pow_succ]
  have hp := four_ninths_pow_le_one k
  nlinarith

private theorem weighted_mark_term_bounds (w : ℚ) (L : ℕ) (hw : 0 ≤ w) :
    (80 / 9 : ℚ) * (if L = 0 then 0 else w) ≤
        16 * (w * (1 - (4 / 9 : ℚ) ^ L)) ∧
      16 * (w * (1 - (4 / 9 : ℚ) ^ L)) ≤
        16 * (if L = 0 then 0 else w) := by
  by_cases h : L = 0
  · simp [h]
  · simp only [h, ite_false]
    have hp := four_ninths_pow_le_base h
    have hn := four_ninths_pow_nonneg L
    constructor <;> nlinarith

theorem positiveLengthMarkMass_nonneg (n : ℕ) (times lengths : ℕ → ℕ) (r : ℕ)
    (h : renewalChain n times lengths r) :
    0 ≤ positiveLengthMarkMass n times lengths r := by
  apply Finset.sum_nonneg
  intro j hj
  have hw : 0 < renewalSelectedWeight n (times j) := by
    rw [renewal_selected_weight_of_local (h j (Finset.mem_range.mp hj)).2]
    exact mul_pos (by norm_num) (ratio_pos n (times j))
  split_ifs <;> positivity

/-- The exact physical slack is bounded by the physical positive-length mass.
These are the constants80/9 and16 of UV237, with every old cost retained. -/
theorem renewal_chain_weight_bounds (n : ℕ) (times lengths : ℕ → ℕ) (r : ℕ)
    (h : renewalChain n times lengths r) :
    (80 / 9 : ℚ) * positiveLengthMarkMass n times lengths r ≤
        5 * (ratio n (times 0) - ratio n (times r)) -
          (additiveCost n (times r) - additiveCost n (times 0)) ∧
      5 * (ratio n (times 0) - ratio n (times r)) -
          (additiveCost n (times r) - additiveCost n (times 0)) ≤
        16 * positiveLengthMarkMass n times lengths r := by
  rw [renewal_chain_weighted_slack n times lengths r h]
  constructor
  · unfold positiveLengthMarkMass
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hw : 0 ≤ renewalSelectedWeight n (times j) := by
      rw [renewal_selected_weight_of_local (h j (Finset.mem_range.mp hj)).2]
      exact mul_nonneg (by norm_num) (ratio_pos n (times j)).le
    exact (weighted_mark_term_bounds _ _ hw).1
  · unfold positiveLengthMarkMass
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hw : 0 ≤ renewalSelectedWeight n (times j) := by
      rw [renewal_selected_weight_of_local (h j (Finset.mem_range.mp hj)).2]
      exact mul_nonneg (by norm_num) (ratio_pos n (times j)).le
    exact (weighted_mark_term_bounds _ _ hw).2

/-- UV237.4, without resetting the accumulated cost at the phase entrance. -/
theorem renewal_chain_historical_cost_bounds
    (n : ℕ) (times lengths : ℕ → ℕ) (r : ℕ)
    (h : renewalChain n times lengths r) :
    additiveCost n (times 0) + 5 * (ratio n (times 0) - ratio n (times r)) -
        16 * positiveLengthMarkMass n times lengths r ≤ additiveCost n (times r) ∧
      additiveCost n (times r) ≤ additiveCost n (times 0) +
        5 * (ratio n (times 0) - ratio n (times r)) -
          (80 / 9 : ℚ) * positiveLengthMarkMass n times lengths r := by
  have hb := renewal_chain_weight_bounds n times lengths r h
  constructor <;> linarith [hb.1, hb.2]

/-- A sufficient payment certificate, NOT an assertion that it ever occurs.
The comparison remains against n and includes its entire prefix cost. -/
theorem renewal_chain_exterior_recovers_original
    (n : ℕ) (times lengths : ℕ → ℕ) (r exterior : ℕ)
    (h : renewalChain n times lengths r)
    (hpaid : (n : ℚ) + additiveCost n (times 0) +
        5 * (ratio n (times 0) - ratio n (times r)) -
        (80 / 9 : ℚ) * positiveLengthMarkMass n times lengths r +
        ratio n (times r) * additiveCost (orbit n (times r)) exterior <
      (n : ℚ) * ratio n (times r) * ratio (orbit n (times r)) exterior) :
    orbit n (times r + exterior) < n := by
  apply (descent_iff_margin_pos n (times r + exterior)).mpr
  have hc := (renewal_chain_historical_cost_bounds n times lengths r h).2
  unfold margin
  rw [ratio_shift, additiveCost_shift]
  nlinarith

end CollatzBandExit
