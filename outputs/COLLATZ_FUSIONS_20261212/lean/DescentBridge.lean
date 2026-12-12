import Dynamics
import Pairing

namespace CollatzBandExit

/-- All additive `+1` contributions, retained in the initial ratio scale. -/
def additiveCost (n k : ℕ) : ℚ :=
  (∑ i ∈ Finset.range k, ratio n i) / 3

/-- Positive margin means strict descent below the original starting value. -/
def margin (n k : ℕ) : ℚ :=
  (n : ℚ) * (ratio n k - 1) - additiveCost n k

theorem additiveCost_nonneg (n k : ℕ) : 0 ≤ additiveCost n k := by
  unfold additiveCost
  exact div_nonneg (Finset.sum_nonneg fun i _ => (ratio_pos n i).le) (by norm_num)

theorem margin_identity (n k : ℕ) :
    margin n k = ratio n k * ((n : ℚ) - orbit n k) := by
  have hid := weighted_identity n k
  change ratio n k * (orbit n k : ℚ) = (n : ℚ) + additiveCost n k at hid
  unfold margin
  nlinarith

theorem descent_iff_margin_pos (n k : ℕ) :
    orbit n k < n ↔ 0 < margin n k := by
  rw [margin_identity]
  have hg := ratio_pos n k
  constructor
  · intro h
    have hq : (orbit n k : ℚ) < n := by exact_mod_cast h
    exact mul_pos hg (sub_pos.mpr hq)
  · intro h
    have hq : (orbit n k : ℚ) < n := by nlinarith
    exact_mod_cast hq

theorem descent_iff_ratio_gt_cost {n k : ℕ} (hn : 0 < n) :
    orbit n k < n ↔ 1 + additiveCost n k / (n : ℚ) < ratio n k := by
  rw [descent_iff_margin_pos]
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hdiv : additiveCost n k / (n : ℚ) * n = additiveCost n k := by
    exact div_mul_cancel₀ _ (ne_of_gt hnq)
  unfold margin
  constructor <;> intro h <;> nlinarith

/-- A lower ratio exit expands the actual state by more than a factor eight. -/
theorem lower_exit_expands {n k : ℕ} (hn : 0 < n)
    (hlow : ratio n k < (1 : ℚ) / 8) :
    8 * n < orbit n k := by
  have hid := weighted_identity n k
  change ratio n k * (orbit n k : ℚ) = (n : ℚ) + additiveCost n k at hid
  have hc := additiveCost_nonneg n k
  have hx : (0 : ℚ) < orbit n k := by exact_mod_cast orbit_pos hn k
  have hq : (8 : ℚ) * n < orbit n k := by nlinarith
  exact_mod_cast hq

/-- A prefix bounded above by one has a uniform affine-cost estimate.
No lower band bound and no claim about a first upper exit is assumed. -/
theorem prefix_cost_bound {n k : ℕ} (ho : n % 2 = 1)
    (hprefix : ∀ i < k, ratio n i ≤ 1) :
    additiveCost n k ≤ (5 * (k : ℚ) + 1) / 18 := by
  have hs := pairing_sum_bound k (ratio n) hprefix (by
    intro i hi hhigh
    exact high_pair ho (hprefix i (by omega)) (hprefix (i + 1) hi) hhigh)
  unfold additiveCost
  linarith

/-- An upper exit with enough explicitly quantified surplus pays every
additive cost in the prefix and therefore gives actual strict descent. -/
theorem strong_upper_exit_descends {n k : ℕ} (hn : 0 < n)
    (ho : n % 2 = 1) (hprefix : ∀ i < k, ratio n i ≤ 1)
    (hstrong : 1 + (5 * (k : ℚ) + 1) / (18 * (n : ℚ)) < ratio n k) :
    orbit n k < n := by
  apply (descent_iff_ratio_gt_cost hn).mpr
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hc := prefix_cost_bound ho hprefix
  have hd := div_le_div_of_nonneg_right hc hnq.le
  have heq : ((5 * (k : ℚ) + 1) / 18) / n =
      (5 * (k : ℚ) + 1) / (18 * (n : ℚ)) := by ring
  rw [heq] at hd
  linarith

end CollatzBandExit
