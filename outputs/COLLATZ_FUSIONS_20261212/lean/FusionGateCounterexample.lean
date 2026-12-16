import SignedValleyCharge
import DyadicCoalescence

set_option Elab.async false

/-!
An infinite family of finite, physical counterexamples to a particular
first-reentry rule.  The three macros are (7,2),(2,3),(4,2).  The reentry
starts at9 and its first macro ends at13.  No claim is made about a maximal
later E5 phase, another coalescence family, or a subsequent descent.
-/

namespace CollatzBandExit

def fusionSeed (t : ℕ) : ℕ := 58239 + 16777216 * t

/-- A finite affine chart, certified below on the actual orbit through13.
The otherwise branch has no claimed dynamical meaning. -/
def fusionState (t : ℕ) : ℕ → ℕ
  | 0 => fusionSeed t
  | 1 => 87359 + 25165824 * t
  | 2 => 131039 + 37748736 * t
  | 3 => 196559 + 56623104 * t
  | 4 => 294839 + 84934656 * t
  | 5 => 442259 + 127401984 * t
  | 6 => 663389 + 191102976 * t
  | 7 => 248771 + 71663616 * t
  | 8 => 373157 + 107495424 * t
  | 9 => 69967 + 20155392 * t
  | 10 => 104951 + 30233088 * t
  | 11 => 157427 + 45349632 * t
  | 12 => 236141 + 68024448 * t
  | 13 => 88553 + 25509168 * t
  | _ => 0

def fusionWord : ℕ → ℕ
  | 0 | 1 | 2 | 3 | 4 | 5 => 1
  | 6 => 3
  | 7 => 1
  | 8 => 4
  | 9 | 10 | 11 => 1
  | 12 => 3
  | _ => 0

def fusionPrefixSum : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | 6 => 6
  | 7 => 9
  | 8 => 10
  | 9 => 14
  | 10 => 15
  | 11 => 16
  | 12 => 17
  | 13 => 20
  | _ => 0

private theorem fusion_exact_valuation {x a y : ℕ}
    (hf : 3 * x + 1 = 2 ^ a * y) (hy : y % 2 = 1) :
    padicValNat 2 (3 * x + 1) = a := by
  have hyn : y ≠ 0 := by omega
  have hyv : padicValNat 2 y = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro hd
    have hh := Nat.mod_eq_zero_of_dvd hd
    omega
  rw [hf, padicValNat.mul (by positivity) hyn,
    padicValNat.prime_pow, hyv, Nat.add_zero]

private theorem fusion_state_factor (t j : ℕ) (hj : j < 13) :
    3 * fusionState t j + 1 = 2 ^ fusionWord j * fusionState t (j + 1) ∧
      fusionState t (j + 1) % 2 = 1 := by
  constructor
  · interval_cases j
    all_goals norm_num [fusionState, fusionSeed, fusionWord]
    all_goals ring
  · interval_cases j <;>
      norm_num [fusionState, fusionSeed, Nat.add_mod, Nat.mul_mod]

/-- All thirteen transitions are the REAL accelerated map, for every t. -/
theorem fusion_orbit_prefix (t : ℕ) :
    ∀ j : ℕ, j ≤ 13 → orbit (fusionSeed t) j = fusionState t j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [orbit_succ, ih (by omega)]
    have hf := fusion_state_factor t j (by omega)
    exact step_eq_of_odd_factor hf.1 hf.2

theorem fusion_valuation_word (t : ℕ) {j : ℕ} (hj : j < 13) :
    valuation (fusionSeed t) j = fusionWord j := by
  unfold valuation
  rw [fusion_orbit_prefix t j (by omega)]
  have hf := fusion_state_factor t j hj
  exact fusion_exact_valuation hf.1 hf.2

theorem fusion_seed_valid (t : ℕ) : 1 < fusionSeed t ∧ fusionSeed t % 2 = 1 := by
  constructor
  · unfold fusionSeed
    omega
  · norm_num [fusionSeed, Nat.add_mod, Nat.mul_mod]

/-- Canonical odd cofactors at the three actual macro boundaries. -/
theorem fusion_macro_factors (t : ℕ) :
    ∃ u0 u1 u2 : ℕ, u0 % 2 = 1 ∧ u1 % 2 = 1 ∧ u2 % 2 = 1 ∧
      fusionSeed t + 1 = 2 ^ 7 * u0 ∧
      orbit (fusionSeed t) 7 + 1 = 2 ^ 2 * u1 ∧
      orbit (fusionSeed t) 9 + 1 = 2 ^ 4 * u2 := by
  refine ⟨455 + 131072 * t, 62193 + 17915904 * t, 4373 + 1259712 * t,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Nat.add_mod, Nat.mul_mod]
  · norm_num [Nat.add_mod, Nat.mul_mod]
  · norm_num [Nat.add_mod, Nat.mul_mod]
  · norm_num [fusionSeed]
    ring
  · rw [fusion_orbit_prefix t 7 (by decide)]
    norm_num [fusionState]
    ring
  · rw [fusion_orbit_prefix t 9 (by decide)]
    norm_num [fusionState]
    ring

theorem fusion_macro_terminals (t : ℕ) :
    valuation (fusionSeed t) 6 = 3 ∧ valuation (fusionSeed t) 8 = 4 ∧
      valuation (fusionSeed t) 12 = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [fusionWord] using fusion_valuation_word t (j := 6) (by decide)
  · simpa only [fusionWord] using fusion_valuation_word t (j := 8) (by decide)
  · simpa only [fusionWord] using fusion_valuation_word t (j := 12) (by decide)

/-- Strict E5/exterior/strict E5, matched to the physical macro types above. -/
theorem fusion_macro_E5_guards :
    4 * (3 : ℕ) ^ 7 > (5 * 2 ^ 2 - 1) * 2 ^ 7 ∧
      4 * (3 : ℕ) ^ 2 < (5 * 2 ^ 3 - 1) * 2 ^ 2 ∧
      4 * (3 : ℕ) ^ 4 > (5 * 2 ^ 2 - 1) * 2 ^ 4 := by norm_num

theorem fusion_no_descent (t : ℕ) {j : ℕ} (hj : j ≤ 13) :
    fusionSeed t ≤ orbit (fusionSeed t) j := by
  rw [fusion_orbit_prefix t j hj]
  interval_cases j
  all_goals norm_num [fusionState, fusionSeed]
  all_goals omega

theorem fusion_strict_no_descent (t : ℕ) {j : ℕ} (hjpos : 1 ≤ j) (hj : j ≤ 13) :
    fusionSeed t < orbit (fusionSeed t) j := by
  rw [fusion_orbit_prefix t j hj]
  interval_cases j
  all_goals norm_num [fusionState, fusionSeed]
  all_goals omega

theorem fusion_prefix_not_one_mod_sixteen (t : ℕ) {j : ℕ} (hj : j ≤ 13) :
    orbit (fusionSeed t) j % 16 ≠ 1 := by
  rw [fusion_orbit_prefix t j hj]
  interval_cases j <;>
    norm_num [fusionState, fusionSeed, Nat.add_mod, Nat.mul_mod]

private theorem fusion_dyadic_k_zero {x k q : ℕ}
    (hxmod : x % 16 ≠ 1) (hx : x = 1 + 4 ^ (k + 1) * q) : k = 0 := by
  by_contra hnot
  have he : k + 1 = (k - 1) + 2 := by omega
  have hh : x % 16 = 1 := by
    rw [hx, he, pow_add]
    norm_num [Nat.add_mod, Nat.mul_mod]
  exact hxmod hh

/-- Every admissible dyadic source at every prefix0..13 is at least the
ORIGINAL seed.  This does not exclude another type of coalescence. -/
theorem fusion_no_smaller_dyadic_source (t : ℕ) {j k q : ℕ}
    (hj : j ≤ 13) (hqpos : 0 < q) (hqodd : q % 2 = 1)
    (hshape : orbit (fusionSeed t) j = 1 + 4 ^ (k + 1) * q) :
    fusionSeed t ≤ 3 ^ k * q := by
  have hk := fusion_dyadic_k_zero (fusion_prefix_not_one_mod_sixteen t hj) hshape
  subst k
  simp only [pow_zero, one_mul]
  rw [fusion_orbit_prefix t j hj] at hshape
  interval_cases j
  all_goals norm_num [fusionState, fusionSeed] at hshape ⊢
  all_goals omega

private theorem fusion_sum_succ {j : ℕ} (hj : j < 13) :
    fusionPrefixSum j + fusionWord j = fusionPrefixSum (j + 1) := by
  interval_cases j <;> norm_num [fusionPrefixSum, fusionWord]

/-- The actual clock is derived from the actual valuation word. -/
theorem fusion_valuationSum_prefix (t : ℕ) :
    ∀ j : ℕ, j ≤ 13 → valuationSum (fusionSeed t) j = fusionPrefixSum j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    change valuationSum (fusionSeed t) j + valuation (fusionSeed t) j = _
    rw [ih (by omega), fusion_valuation_word t (by omega)]
    exact fusion_sum_succ (by omega)

theorem fusion_terminal_ratio (t : ℕ) :
    ratio (fusionSeed t) 13 = (1048576 / 1594323 : ℚ) := by
  unfold ratio
  rw [fusion_valuationSum_prefix t 13 (by decide)]
  norm_num [fusionPrefixSum]

/-- This is the physical additiveCost, derived through weighted_identity;
it is not introduced as an expected or freely chosen terminal result. -/
theorem fusion_terminal_cost (t : ℕ) :
    additiveCost (fusionSeed t) 13 = (2773331 / 1594323 : ℚ) := by
  have hid := weighted_identity (fusionSeed t) 13
  change ratio (fusionSeed t) 13 * (orbit (fusionSeed t) 13 : ℚ) =
    (fusionSeed t : ℚ) + additiveCost (fusionSeed t) 13 at hid
  rw [fusion_terminal_ratio, fusion_orbit_prefix t 13 (by decide)] at hid
  norm_num [fusionState, fusionSeed] at hid
  unfold fusionSeed
  linarith

theorem fusion_H5_gap (t : ℕ) :
    exteriorH5 (fusionSeed t) 13 - exteriorH5 (fusionSeed t) 0 =
      (44596 / 1594323 : ℚ) := by
  unfold exteriorH5
  rw [fusion_terminal_cost, fusion_terminal_ratio]
  simp only [additiveCost, Finset.sum_range_zero, zero_div, ratio_zero]
  ring

theorem fusion_H5_terminal_positive (t : ℕ) :
    exteriorH5 (fusionSeed t) 0 < exteriorH5 (fusionSeed t) 13 := by
  have hg := fusion_H5_gap t
  have hp : (0 : ℚ) < 44596 / 1594323 := by norm_num
  linarith

/-- Refutes exactly the three stated alternatives through the first
reentry macro's endpoint13.  No statement about arbitrary encounters or
later windows is made. -/
theorem fusion_first_reentry_rule_fails (t : ℕ) :
    ¬ ((∃ j ≤ 13, orbit (fusionSeed t) j < fusionSeed t) ∨
      (∃ j ≤ 13, ∃ k q : ℕ, 0 < q ∧ q % 2 = 1 ∧
        orbit (fusionSeed t) j = 1 + 4 ^ (k + 1) * q ∧
        3 ^ k * q < fusionSeed t) ∨
      exteriorH5 (fusionSeed t) 13 ≤ exteriorH5 (fusionSeed t) 0) := by
  intro h
  rcases h with hdesc | hgate | hH
  · obtain ⟨j, hj, hsmall⟩ := hdesc
    have hn := fusion_no_descent t hj
    omega
  · obtain ⟨j, hj, k, q, hqpos, hqodd, hshape, hsmall⟩ := hgate
    have hn := fusion_no_smaller_dyadic_source t hj hqpos hqodd hshape
    omega
  · have hp := fusion_H5_terminal_positive t
    linarith

end CollatzBandExit

-- NO_GLOBAL_COLLATZ_CLAIM; NO_DENSITY_THEOREM; NO_RHO_CERTIFICATE;
-- NO_ALMOST_ALL. The horizon remains13 as t varies between seeds.
