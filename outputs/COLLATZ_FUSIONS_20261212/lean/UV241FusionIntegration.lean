import UV241Exit
import UV241ArithmeticBridge
import FusionGateCounterexample
import ExteriorIntegration

set_option Elab.async false

namespace CollatzBandExit

/-- The exit certificate is founded in the ORIGINAL seed, with the two
encounter clocks retained. No convergence of every seed is asserted. -/
theorem uv241_budget_yields_smaller_source {n N b k q : ℕ}
    (hx : n + 5 = 16 * 8 ^ N * b) (hb : 0 < b) (hk : 1 ≤ k)
    (hqpos : 0 < q) (hqodd : q % 2 = 1)
    (hqfactor : 3 * 9 ^ N * b = 1 + 2 ^ (2 * k - 1) * q)
    (hbudget : debtZ k < coefficientZ N k * (b : ℤ)) : smallerSourceExit n := by
  have hlt := (uv241_source_lt_iff_integer_budget hk hx hqfactor).mpr hbudget
  have hpos : 0 < 3 ^ k * q := mul_pos (by positivity) hqpos
  have hodd : (3 ^ k * q) % 2 = 1 := by simp [Nat.mul_mod, Nat.pow_mod, hqodd]
  have hmeet := uv241_real_encounter hx hb hk hqfactor
  refine ⟨3 ^ k * q, 2 * N + k + 2, 1, hpos, hodd, hlt, ?_⟩
  simpa only [orbit_succ, orbit_zero] using hmeet

theorem uv241_reaches_one_of_smaller_sources {n N b k q : ℕ}
    (hsmaller : ∀ a < n, 0 < a → a % 2 = 1 → reachesOne a)
    (hx : n + 5 = 16 * 8 ^ N * b) (hb : 0 < b) (hk : 1 ≤ k)
    (hqpos : 0 < q) (hqodd : q % 2 = 1)
    (hqfactor : 3 * 9 ^ N * b = 1 + 2 ^ (2 * k - 1) * q)
    (hbudget : debtZ k < coefficientZ N k * (b : ℤ)) : reachesOne n :=
  reaches_one_of_smaller_source_exit hsmaller
    (uv241_budget_yields_smaller_source hx hb hk hqpos hqodd hqfactor hbudget)

/-- A hypothetical MINIMAL failure in this family cannot meet its source
budget. This restriction is not shown incompatible with every orbit. -/
theorem minimal_failure_forbids_uv241_budget {n N b k q : ℕ}
    (hsmaller : ∀ a < n, 0 < a → a % 2 = 1 → reachesOne a)
    (hfail : ¬ reachesOne n)
    (hx : n + 5 = 16 * 8 ^ N * b) (hb : 0 < b) (hk : 1 ≤ k)
    (hqpos : 0 < q) (hqodd : q % 2 = 1)
    (hqfactor : 3 * 9 ^ N * b = 1 + 2 ^ (2 * k - 1) * q) :
    coefficientZ N k * (b : ℤ) ≤ debtZ k := by
  by_contra hnot
  have hbgt : debtZ k < coefficientZ N k * (b : ℤ) := by omega
  exact minimal_failure_forbids_exits hsmaller hfail
    (uv241_budget_yields_smaller_source hx hb hk hqpos hqodd hqfactor hbgt)

theorem uv241_k1_founded_capture {n N b q : ℕ}
    (hx : n + 5 = 16 * 8 ^ N * b) (hb : 0 < b)
    (hqpos : 0 < q) (hqodd : q % 2 = 1)
    (hqfactor : 3 * 9 ^ N * b = 1 + 2 * q) (hN : N ≤ 10) :
    smallerSourceExit n := by
  have hz : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
  have hbudget : debtZ 1 < coefficientZ N 1 * (b : ℤ) := by
    rw [debtZ_one]
    exact (uv241_k1_budget_iff N (b : ℤ) hz).mpr hN
  exact uv241_budget_yields_smaller_source (k := 1) hx hb (by decide)
    hqpos hqodd (by simpa using hqfactor) hbudget

theorem uv241_k2_founded_capture {n N b q : ℕ}
    (hx : n + 5 = 16 * 8 ^ N * b) (hb : 0 < b)
    (hqpos : 0 < q) (hqodd : q % 2 = 1)
    (hqfactor : 3 * 9 ^ N * b = 1 + 8 * q) (hN : N ≤ 13) :
    smallerSourceExit n := by
  have hz : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
  have hbudget : debtZ 2 < coefficientZ N 2 * (b : ℤ) := by
    rw [debtZ_two]
    exact (uv241_k2_budget_iff N (b : ℤ) hz).mpr hN
  exact uv241_budget_yields_smaller_source (k := 2) hx hb (by decide)
    hqpos hqodd (by simpa using hqfactor) hbudget

/-- This is the exact bounded-horizon disjunction refuted by the E5 input.
It contains one specified dyadic probe, NOT every possible coalescence. -/
def firstReentryFusionClosure (n J : ℕ) : Prop :=
  (∃ j ≤ J, orbit n j < n) ∨
  (∃ j ≤ J, ∃ k q : ℕ, 0 < q ∧ q % 2 = 1 ∧
    orbit n j = 1 + 4 ^ (k + 1) * q ∧ 3 ^ k * q < n) ∨
  exteriorH5 n J ≤ exteriorH5 n 0

theorem fusion_family_avoids_first_closure (t : ℕ) :
    ¬ firstReentryFusionClosure (fusionSeed t) 13 :=
  fusion_first_reentry_rule_fails t

/-- A necessary condition for the CONSERVATIVE mixed guard, already
audited on paper in the repeated capture input. This depth is ell, not
the unrelated UV241 parameter k or a real terminal valuation. -/
theorem mixed_entry_guard_requires_three {n x ell : ℕ}
    (hentry : n ≤ x) (hell : 1 ≤ ell)
    (hgate : 2 ^ ell * (5 * x + 7) ≤ 2 * 3 ^ ell * (n + 1)) : 3 ≤ ell := by
  by_contra hnot
  have hle : ell ≤ 2 := by omega
  interval_cases ell <;> norm_num at hgate <;> omega

/-- The positive example meets a smaller source ABOVE its original seed. -/
theorem uv241_example_N10 :
    (15690529803 : ℕ) < 17179869179 ∧
      orbit 17179869179 23 = step 15690529803 ∧
      orbit 17179869179 23 = 23535794705 ∧
      17179869179 < orbit 17179869179 23 := by
  have hm := uv241_real_encounter (n := 17179869179) (N := 10)
    (b := 1) (k := 1) (q := 5230176601)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  change orbit 17179869179 23 = step 15690529803 at hm
  have hs : step 15690529803 = 23535794705 := by
    apply step_eq_of_odd_factor (k := 1) <;> norm_num
  refine ⟨by norm_num, hm, ?_, ?_⟩
  · exact hm.trans hs
  · rw [hm, hs]
    norm_num

/-- The next seed still has a real encounter, but THIS source is larger.
No later descent or alternative source is ruled out. -/
theorem uv241_example_N11 :
    (137438953467 : ℕ) < 141214768239 ∧
      orbit 137438953467 25 = step 141214768239 ∧
      orbit 137438953467 25 = 211822152359 := by
  have hm := uv241_real_encounter (n := 137438953467) (N := 11)
    (b := 1) (k := 1) (q := 47071589413)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  change orbit 137438953467 25 = step 141214768239 at hm
  have hs : step 141214768239 = 211822152359 := by
    apply step_eq_of_odd_factor (k := 1) <;> norm_num
  exact ⟨by norm_num, hm, hm.trans hs⟩

end CollatzBandExit
