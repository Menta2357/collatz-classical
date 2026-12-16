import DensityConsumer.Source
import Mathlib.Order.LiminfLimsup

/-!
Conditional lower-density theorem for the ordinary Collatz predecessor set.
NO unconditional positive-density claim, NO existence-of-density-limit claim,
NO effective values for the constants/thresholds, NO global Collatz claim.

The two undischargeable-in-this-package inputs are `UniformMoment` and
`SourceSupply`. The latter explicitly includes the source/seed and arithmetic
multiplicity obligations; it is not the desired density conclusion in disguise.
-/

open Filter

namespace DensityConsumer

noncomputable def densityCoefficient (A K : ℝ) : ℝ :=
  1 / (256 * (33 * A) ^ 2 * K ^ 3)

theorem densityCoefficient_pos {A K : ℝ} (hA : 0 < A) (hK : 0 < K) :
    0 < densityCoefficient A K := by
  unfold densityCoefficient
  positivity

/-- The seed comparison costs exactly the cubic factor in the target a. -/
theorem coefficient_seed_comparison {A K : ℝ} {a r Y : ℕ}
    (hA : 0 < A) (ha : 0 < a) (hr : 0 < r)
    (hseed : (r : ℝ) ≤ K * a) :
    densityCoefficient A K / (a : ℝ) ^ 3 * Y ≤
      (Y : ℝ) / (256 * (r : ℝ) ^ 3 * (33 * A) ^ 2) := by
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  have hp := pow_le_pow_left₀ hrr.le hseed 3
  have hd : 256 * (r : ℝ) ^ 3 * (33 * A) ^ 2 ≤
      256 * (K * a) ^ 3 * (33 * A) ^ 2 := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (by norm_num)) (sq_nonneg _)
  have h := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ Y)
    (by positivity : (0 : ℝ) < 256 * (r : ℝ) ^ 3 * (33 * A) ^ 2) hd
  calc
    _ = (Y : ℝ) / (256 * (K * a) ^ 3 * (33 * A) ^ 2) := by
      simp only [densityCoefficient, div_eq_mul_inv, mul_inv_rev, inv_pow, mul_pow]
      ring
    _ ≤ _ := h

/-- The fully derived finite-cutoff conclusion. Inputs remain visible in its type. -/
theorem eventual_predecessor_count {F : ReferenceFamily} {A K : ℝ}
    (hA : 0 < A) (hK : 0 < K) (hm : UniformMoment F A) (hs : SourceSupply F K)
    (a : ℕ) (ha : 0 < a) (ha3 : ¬ 3 ∣ a) :
    0 < densityCoefficient A K ∧ ∃ Y0 : ℕ, 0 < Y0 ∧ ∀ Y : ℕ, Y0 ≤ Y →
      densityCoefficient A K / (a : ℝ) ^ 3 * Y ≤
        ((predecessorsBelow a Y).card : ℝ) := by
  refine ⟨densityCoefficient_pos hA hK, ?_⟩
  obtain ⟨seed, H, hsource⟩ := hs a ha ha3
  obtain ⟨N, hN⟩ := exists_nat_gt (32 * H)
  refine ⟨max N 1, lt_of_lt_of_le (by decide : 0 < 1) (le_max_right _ _), ?_⟩
  intro Y hY
  have hYpos : 0 < Y := lt_of_lt_of_le (by decide : 0 < 1)
    ((le_max_right N 1).trans hY)
  have hNY : N ≤ Y := (le_max_left N 1).trans hY
  have hNYr : (N : ℝ) ≤ Y := by exact_mod_cast hNY
  have hHX : H < (Y : ℝ) / 32 := by linarith
  obtain ⟨W⟩ := hsource ((Y : ℝ) / 32) hHX
  exact (coefficient_seed_comparison hA ha seed.positive seed.bound).trans
    (W.cutoff_lower_bound hYpos seed.positive hA hm seed.reaches_target)

noncomputable def predecessorRatio (a Y : ℕ) : ℝ :=
  ((predecessorsBelow a Y).card : ℝ) / Y

/-- Genuine liminf of normalized counts on [1,Y), not a chosen lower-bound name. -/
noncomputable def predecessorLowerDensity (a : ℕ) : ℝ :=
  Filter.liminf (predecessorRatio a) Filter.atTop

theorem predecessorRatio_nonneg (a Y : ℕ) : 0 ≤ predecessorRatio a Y := by
  unfold predecessorRatio
  positivity

theorem predecessorRatio_le_one (a Y : ℕ) : predecessorRatio a Y ≤ 1 := by
  classical
  by_cases hY : Y = 0
  · simp [predecessorRatio, hY]
  · have hYr : (0 : ℝ) < Y := by exact_mod_cast Nat.pos_of_ne_zero hY
    apply (div_le_iff₀ hYr).mpr
    have hc : (predecessorsBelow a Y).card ≤ Y := by
      simpa [predecessorsBelow] using
        Finset.card_le_card (Finset.filter_subset (s := Finset.range Y)
          (p := fun n => 0 < n ∧ Reaches n a))
    simpa using (show ((predecessorsBelow a Y).card : ℝ) ≤ Y by exact_mod_cast hc)

theorem lowerDensity_of_eventual_count {a : ℕ} {delta : ℝ}
    (h : ∃ Y0 : ℕ, 0 < Y0 ∧ ∀ Y : ℕ, Y0 ≤ Y →
      delta * Y ≤ ((predecessorsBelow a Y).card : ℝ)) :
    delta ≤ predecessorLowerDensity a := by
  obtain ⟨Y0, hY0, hb⟩ := h
  apply Filter.le_liminf_of_le
    (Filter.isCoboundedUnder_ge_of_le Filter.atTop (predecessorRatio_le_one a))
  apply Filter.eventually_atTop.mpr
  refine ⟨Y0, ?_⟩
  intro Y hY
  have hYr : (0 : ℝ) < Y := by exact_mod_cast lt_of_lt_of_le hY0 hY
  exact (le_div_iff₀ hYr).mpr (hb Y hY)

/-- Positive lower density follows conditionally from the two named inputs. -/
theorem conditional_predecessor_lower_density {F : ReferenceFamily} {A K : ℝ}
    (hA : 0 < A) (hK : 0 < K) (hm : UniformMoment F A) (hs : SourceSupply F K)
    (a : ℕ) (ha : 0 < a) (ha3 : ¬ 3 ∣ a) :
    densityCoefficient A K / (a : ℝ) ^ 3 ≤ predecessorLowerDensity a :=
  lowerDensity_of_eventual_count (eventual_predecessor_count hA hK hm hs a ha ha3).2

theorem exists_uniform_cubic_density_coefficient {F : ReferenceFamily} {A K : ℝ}
    (hA : 0 < A) (hK : 0 < K) (hm : UniformMoment F A) (hs : SourceSupply F K) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ a : ℕ, 0 < a → ¬ 3 ∣ a →
      c0 / (a : ℝ) ^ 3 ≤ predecessorLowerDensity a := by
  exact ⟨densityCoefficient A K, densityCoefficient_pos hA hK,
    conditional_predecessor_lower_density hA hK hm hs⟩

/-- The moment is U^(3/2), not the L^(3/2) norm U itself. -/
theorem coefficient_from_norm {U K : ℝ} (hU : 0 ≤ U) :
    densityCoefficient (U ^ (3 / 2 : ℝ)) K =
      1 / (256 * (33 : ℝ) ^ 2 * U ^ (3 : ℕ) * K ^ 3) := by
  have hpow : (U ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = U ^ (3 : ℕ) := by
    rw [← Real.rpow_mul_natCast hU]
    norm_num
  simp only [densityCoefficient, mul_pow, hpow]
  ring

/-- Explicit activated coefficient, still conditional on the actual analytic inputs. -/
theorem conditional_norm_predecessor_lower_density {F : ReferenceFamily} {U K : ℝ}
    (hU : 0 < U) (hK : 0 < K) (hm : UniformMoment F (U ^ (3 / 2 : ℝ)))
    (hs : SourceSupply F K) (a : ℕ) (ha : 0 < a) (ha3 : ¬ 3 ∣ a) :
    (1 / (256 * (33 : ℝ) ^ 2 * U ^ (3 : ℕ) * K ^ 3)) / (a : ℝ) ^ 3 ≤
      predecessorLowerDensity a := by
  rw [← coefficient_from_norm hU.le]
  exact conditional_predecessor_lower_density (by positivity) hK hm hs a ha ha3

theorem conditional_root_one_positive_lower_density {F : ReferenceFamily} {A K : ℝ}
    (hA : 0 < A) (hK : 0 < K) (hm : UniformMoment F A) (hs : SourceSupply F K) :
    0 < predecessorLowerDensity 1 := by
  have h := conditional_predecessor_lower_density hA hK hm hs 1 (by decide) (by decide)
  simpa using (densityCoefficient_pos hA hK).trans_le (by simpa using h)

end DensityConsumer
