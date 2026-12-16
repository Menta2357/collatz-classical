import RunCompression
import EpisodeComposition

namespace CollatzBandExit

/-- The macro ratio uses the actual terminal valuation, not a model law. -/
theorem run_ratio {x L u : ℕ}
    (hx : x + 1 = 2 ^ (L + 1) * u) (hu : u % 2 = 1) :
    ratio x (L + 1) =
      (2 : ℚ) ^ (L + 1 + runCompensation x L) / (3 : ℚ) ^ (L + 1) := by
  unfold ratio
  rw [run_valuationSum hx hu]

/-- The complete local affine cost is bounded independently of run length,
but remains present. This statement does not assert compensation. -/
theorem run_additiveCost {x L u : ℕ}
    (hx : x + 1 = 2 ^ (L + 1) * u) (hu : u % 2 = 1) :
    additiveCost x (L + 1) = 1 - (2 / 3 : ℚ) ^ (L + 1) := by
  have hm : (2 : ℚ) ^ (L + 1 + runCompensation x L) *
        (orbit x (L + 1) : ℚ) + (2 : ℚ) ^ (L + 1) =
      (3 : ℚ) ^ (L + 1) * ((x : ℚ) + 1) := by
    exact_mod_cast run_affine_identity hx hu
  have hid := weighted_identity x (L + 1)
  change ratio x (L + 1) * (orbit x (L + 1) : ℚ) =
    (x : ℚ) + additiveCost x (L + 1) at hid
  rw [run_ratio hx hu] at hid
  have hd : (3 : ℚ) ^ (L + 1) ≠ 0 := by positivity
  have hmul : (2 : ℚ) ^ (L + 1 + runCompensation x L) *
      (orbit x (L + 1) : ℚ) =
      (3 : ℚ) ^ (L + 1) * ((x : ℚ) + additiveCost x (L + 1)) := by
    calc
      _ = (3 : ℚ) ^ (L + 1) *
          ((2 : ℚ) ^ (L + 1 + runCompensation x L) / (3 : ℚ) ^ (L + 1) *
            (orbit x (L + 1) : ℚ)) := by field_simp
      _ = _ := by rw [hid]
  have hpow : (2 / 3 : ℚ) ^ (L + 1) * (3 : ℚ) ^ (L + 1) =
      (2 : ℚ) ^ (L + 1) := by
    rw [div_pow]
    exact div_mul_cancel₀ _ hd
  apply mul_right_cancel₀ hd
  nlinarith

theorem run_additiveCost_bounds {x L u : ℕ}
    (hx : x + 1 = 2 ^ (L + 1) * u) (hu : u % 2 = 1) :
    0 < additiveCost x (L + 1) ∧ additiveCost x (L + 1) < 1 := by
  rw [run_additiveCost hx hu]
  have hp : (0 : ℚ) < (2 / 3 : ℚ) ^ (L + 1) := by positivity
  have hlt : (2 / 3 : ℚ) ^ (L + 1) < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  constructor <;> linarith

/-- Restarting a complete run preserves every preceding additive cost. -/
theorem run_additiveCost_shift {n p L u : ℕ}
    (hx : orbit n p + 1 = 2 ^ (L + 1) * u) (hu : u % 2 = 1) :
    additiveCost n (p + (L + 1)) = additiveCost n p +
      ratio n p * (1 - (2 / 3 : ℚ) ^ (L + 1)) := by
  rw [additiveCost_shift, run_additiveCost hx hu]

/-- An explicit sufficient budget for recovery below ORIGINAL n. The
known checkpoint plus one bounds x+B because the true macro cost is <1. -/
theorem run_recovers_original {n p L u : ℕ}
    (hx : orbit n p + 1 = 2 ^ (L + 1) * u) (hu : u % 2 = 1)
    (hbudget : (orbit n p : ℚ) + 1 ≤
      ratio (orbit n p) (L + 1) * (n : ℚ)) :
    orbit n (p + (L + 1)) < n := by
  have hid := weighted_identity (orbit n p) (L + 1)
  change ratio (orbit n p) (L + 1) * (orbit (orbit n p) (L + 1) : ℚ) =
    (orbit n p : ℚ) + additiveCost (orbit n p) (L + 1) at hid
  have hc := (run_additiveCost_bounds hx hu).2
  have hprod : ratio (orbit n p) (L + 1) *
      (orbit (orbit n p) (L + 1) : ℚ) <
      ratio (orbit n p) (L + 1) * (n : ℚ) := by linarith
  have hq := (mul_lt_mul_left (ratio_pos (orbit n p) (L + 1))).mp hprod
  rw [orbit_shift]
  exact_mod_cast hq

/-- Chronological macro concatenation. Every length is positive and every
macro starts at the actual orbit state with the stated odd cofactor. -/
theorem run_chain_additiveCost (n : ℕ) (times lengths cofactors : ℕ → ℕ) (m : ℕ)
    (htimes : ∀ j < m, times (j + 1) = times j + (lengths j + 1))
    (hshape : ∀ j < m,
      orbit n (times j) + 1 = 2 ^ (lengths j + 1) * cofactors j)
    (hodd : ∀ j < m, cofactors j % 2 = 1) :
    additiveCost n (times m) = additiveCost n (times 0) +
      ∑ j ∈ Finset.range m,
        ratio n (times j) * (1 - (2 / 3 : ℚ) ^ (lengths j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hp := ih (fun j hj => htimes j (by omega))
      (fun j hj => hshape j (by omega)) (fun j hj => hodd j (by omega))
    have hs := run_additiveCost_shift (hshape m (by omega)) (hodd m (by omega))
    rw [← htimes m (by omega)] at hs
    rw [hs, hp, Finset.sum_range_succ]
    ring

/-- A structural upper bound charges every macro with its real preceding
ratio. It does not replace that ratio by an independent distribution. -/
theorem run_chain_additiveCost_le (n : ℕ) (times lengths cofactors : ℕ → ℕ)
    (m : ℕ)
    (htimes : ∀ j < m, times (j + 1) = times j + (lengths j + 1))
    (hshape : ∀ j < m,
      orbit n (times j) + 1 = 2 ^ (lengths j + 1) * cofactors j)
    (hodd : ∀ j < m, cofactors j % 2 = 1) :
    additiveCost n (times m) ≤ additiveCost n (times 0) +
      ∑ j ∈ Finset.range m, ratio n (times j) := by
  rw [run_chain_additiveCost n times lengths cofactors m htimes hshape hodd]
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro j hj
  have hp : (0 : ℚ) ≤ (2 / 3 : ℚ) ^ (lengths j + 1) := by positivity
  calc
    _ ≤ ratio n (times j) * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (ratio_pos n (times j)).le
    _ = _ := mul_one _

/-- A sufficient cumulative budget with all history and all macro charges.
No existence, frequency, or independence of successful macros is asserted. -/
theorem run_chain_recovers_original (n : ℕ) (times lengths cofactors : ℕ → ℕ)
    (m : ℕ)
    (htimes : ∀ j < m, times (j + 1) = times j + (lengths j + 1))
    (hshape : ∀ j < m,
      orbit n (times j) + 1 = 2 ^ (lengths j + 1) * cofactors j)
    (hodd : ∀ j < m, cofactors j % 2 = 1)
    (hpaid : (n : ℚ) + additiveCost n (times 0) +
        (∑ j ∈ Finset.range m, ratio n (times j)) <
      ratio n (times m) * (n : ℚ)) :
    orbit n (times m) < n := by
  have hc := run_chain_additiveCost_le n times lengths cofactors m htimes hshape hodd
  have hid := weighted_identity n (times m)
  change ratio n (times m) * (orbit n (times m) : ℚ) =
    (n : ℚ) + additiveCost n (times m) at hid
  have hprod : ratio n (times m) * (orbit n (times m) : ℚ) <
      ratio n (times m) * (n : ℚ) := by linarith
  have hq := (mul_lt_mul_left (ratio_pos n (times m))).mp hprod
  exact_mod_cast hq

end CollatzBandExit
