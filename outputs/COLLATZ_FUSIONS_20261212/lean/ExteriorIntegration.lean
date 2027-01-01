import ActivationReduction
import CorridorResidence
import ValleyDescent
import SignedValleyCharge
import MixedExteriorCapture

set_option Elab.async false

namespace CollatzBandExit

/-- An actual descent gives a founded smaller source with its own clock. -/
theorem descent_state_yields_smaller_source {n k : ℕ}
    (hn : 0 < n) (ho : n % 2 = 1) (hd : orbit n k < n) :
    smallerSourceExit n := by
  exact ⟨orbit n k, k, 0, orbit_pos hn k, orbit_odd ho k, hd, rfl⟩

theorem residence_ceiling_yields_smaller_source {n p : ℕ}
    (hn : 3 ≤ n) (ho : n % 2 = 1) (hentry : n ≤ orbit n p)
    (hceiling : ∀ j ≤ 6, 9 * orbit n (p + j) + 8 ≤ 16 * n) :
    smallerSourceExit n := by
  obtain ⟨j, _hjpos, _hjle, hd⟩ := residence_ceiling_descent hn ho hentry hceiling
  exact descent_state_yields_smaller_source (by omega) ho hd

theorem valley_entry_yields_smaller_source {n q t : ℕ}
    (hn : 1 < n) (ho : n % 2 = 1) (ht : 1 ≤ t)
    (hd : 4 ^ (t + 1) ∣ 3 * orbit n q - 1)
    (hbudget : 3 ^ t * (3 * orbit n q - 1) < 2 * 4 ^ t * (n - 1)) :
    smallerSourceExit n :=
  descent_state_yields_smaller_source (by omega) ho
    (valley_historical_descent hn ht hd hbudget)

theorem valley_charge_excess_yields_smaller_source {n q r s : ℕ}
    (hn : 1 < n) (ho : n % 2 = 1) (hw : lowValleyWord n q r s)
    (hexcess : ratio n q * lowValleyCap n (orbit n q) s <
      exteriorCharge n q (1 + r + s)) : smallerSourceExit n :=
  descent_state_yields_smaller_source (by omega) ho
    (low_valley_cap_excess_descent hn hw hexcess).1

theorem mixed_capture_yields_smaller_source {n p m b u ell : ℕ}
    (hm : 1 ≤ m) (hx : orbit n p + 1 = 2 ^ m * u) (hu : u % 2 = 1)
    (hterminal : valuation (orbit n p) (m - 1) = b + 1)
    (hb : 3 ≤ b) (hbodd : b % 2 = 1) (hell : 1 ≤ ell) (hellem : ell ≤ m)
    (hdiv : 3 ^ ell ∣ 2 ^ b - 2)
    (hout : 4 * 3 ^ m < (5 * 2 ^ b - 1) * 2 ^ m)
    (hgate : 2 ^ ell * (5 * orbit n p + 7) ≤ 2 * 3 ^ ell * (n + 1)) :
    smallerSourceExit n := by
  obtain ⟨w, hpos, hodd, hlt, hmeet, _hones, _hlast⟩ :=
    mixed_exterior_capture hm hx hu hterminal hb hbodd hell hellem hdiv hout hgate
  exact ⟨w, p + m, ell, hpos, hodd, hlt, hmeet.symm⟩

/-- These necessary restrictions concern a HYPOTHETICAL minimal failure;
their simultaneous impossibility is not asserted or proved here. -/
theorem minimal_failure_orbit_survives {n : ℕ}
    (hn : 0 < n) (ho : n % 2 = 1)
    (hsmaller : ∀ a < n, 0 < a → a % 2 = 1 → reachesOne a)
    (hfail : ¬ reachesOne n) (k : ℕ) : n ≤ orbit n k := by
  by_contra hnot
  have hd : orbit n k < n := by omega
  exact minimal_failure_forbids_exits hsmaller hfail
    (descent_state_yields_smaller_source hn ho hd)

theorem minimal_failure_forces_upper_excursion {n p : ℕ}
    (hn : 3 ≤ n) (ho : n % 2 = 1)
    (hsmaller : ∀ a < n, 0 < a → a % 2 = 1 → reachesOne a)
    (hfail : ¬ reachesOne n) (hentry : residenceCorridorAt n p) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 6 ∧ 16 * n < 9 * orbit n (p + j) + 8 := by
  obtain ⟨j, hjpos, hjle, hd | hu⟩ := residence_exit_le_six hn ho hentry
  · have hs := minimal_failure_orbit_survives (by omega : 0 < n) ho hsmaller hfail (p + j)
    omega
  · exact ⟨j, hjpos, hjle, hu⟩

theorem minimal_failure_limits_two_reserve {n q t : ℕ}
    (hn : 1 < n) (ho : n % 2 = 1)
    (hsmaller : ∀ a < n, 0 < a → a % 2 = 1 → reachesOne a)
    (hfail : ¬ reachesOne n) (ht : 1 ≤ t)
    (hd : 4 ^ (t + 1) ∣ 3 * orbit n q - 1) :
    2 * 4 ^ t * (n - 1) ≤ 3 ^ t * (3 * orbit n q - 1) := by
  by_contra hnot
  have hbudget : 3 ^ t * (3 * orbit n q - 1) < 2 * 4 ^ t * (n - 1) := by omega
  exact minimal_failure_forbids_exits hsmaller hfail
    (valley_entry_yields_smaller_source hn ho ht hd hbudget)

theorem minimal_failure_bounds_low_valley_charge {n q r s : ℕ}
    (hn : 1 < n) (ho : n % 2 = 1)
    (hsmaller : ∀ a < n, 0 < a → a % 2 = 1 → reachesOne a)
    (hfail : ¬ reachesOne n) (hw : lowValleyWord n q r s) :
    exteriorCharge n q (1 + r + s) ≤ ratio n q * lowValleyCap n (orbit n q) s :=
  low_valley_charge_cap hn hw
    (minimal_failure_orbit_survives (by omega) ho hsmaller hfail _)

theorem minimal_failure_forbids_mixed_entry_guard {n p m b u ell : ℕ}
    (hsmaller : ∀ a < n, 0 < a → a % 2 = 1 → reachesOne a)
    (hfail : ¬ reachesOne n)
    (hm : 1 ≤ m) (hx : orbit n p + 1 = 2 ^ m * u) (hu : u % 2 = 1)
    (hterminal : valuation (orbit n p) (m - 1) = b + 1)
    (hb : 3 ≤ b) (hbodd : b % 2 = 1) (hell : 1 ≤ ell) (hellem : ell ≤ m)
    (hdiv : 3 ^ ell ∣ 2 ^ b - 2)
    (hout : 4 * 3 ^ m < (5 * 2 ^ b - 1) * 2 ^ m) :
    2 * 3 ^ ell * (n + 1) < 2 ^ ell * (5 * orbit n p + 7) := by
  by_contra hnot
  have hg : 2 ^ ell * (5 * orbit n p + 7) ≤ 2 * 3 ^ ell * (n + 1) := by omega
  exact minimal_failure_forbids_exits hsmaller hfail
    (mixed_capture_yields_smaller_source hm hx hu hterminal hb hbodd hell hellem hdiv hout hg)

end CollatzBandExit
