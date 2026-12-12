import ResidualCoverage
import AdditionalDescent

namespace CollatzBandExit

/-- The finite-return target; no assertion about later returns is built in. -/
def descendsWithinThree (n : ℕ) : Prop :=
  ∃ k, 1 ≤ k ∧ k ≤ 3 ∧ orbit n k < n

theorem orbit_32t_add_7_first_three (t : ℕ) :
    orbit (32 * t + 7) 1 = 48 * t + 11 ∧
    orbit (32 * t + 7) 2 = 72 * t + 17 ∧
    orbit (32 * t + 7) 3 = 54 * t + 13 := by
  have h1 : step (32 * t + 7) = 48 * t + 11 := by
    apply step_eq_of_odd_factor (k := 1)
    · ring
    · omega
  have h2 : step (48 * t + 11) = 72 * t + 17 := by
    apply step_eq_of_odd_factor (k := 1)
    · ring
    · omega
  have h3 : step (72 * t + 17) = 54 * t + 13 := by
    apply step_eq_of_odd_factor (k := 2)
    · ring
    · omega
  simp [orbit_succ, orbit_zero, h1, h2, h3]

theorem orbit_32t_add_15_first_three (t : ℕ) :
    orbit (32 * t + 15) 1 = 48 * t + 23 ∧
    orbit (32 * t + 15) 2 = 72 * t + 35 ∧
    orbit (32 * t + 15) 3 = 108 * t + 53 := by
  have h1 : step (32 * t + 15) = 48 * t + 23 := by
    apply step_eq_of_odd_factor (k := 1)
    · ring
    · omega
  have h2 : step (48 * t + 23) = 72 * t + 35 := by
    apply step_eq_of_odd_factor (k := 1)
    · ring
    · omega
  have h3 : step (72 * t + 35) = 108 * t + 53 := by
    apply step_eq_of_odd_factor (k := 1)
    · ring
    · omega
  simp [orbit_succ, orbit_zero, h1, h2, h3]

theorem orbit_32t_add_27_first_three (t : ℕ) :
    orbit (32 * t + 27) 1 = 48 * t + 41 ∧
    orbit (32 * t + 27) 2 = 36 * t + 31 ∧
    orbit (32 * t + 27) 3 = 54 * t + 47 := by
  have h1 : step (32 * t + 27) = 48 * t + 41 := by
    apply step_eq_of_odd_factor (k := 1)
    · ring
    · omega
  have h2 : step (48 * t + 41) = 36 * t + 31 := by
    apply step_eq_of_odd_factor (k := 2)
    · ring
    · omega
  have h3 : step (36 * t + 31) = 54 * t + 47 := by
    apply step_eq_of_odd_factor (k := 1)
    · ring
    · omega
  simp [orbit_succ, orbit_zero, h1, h2, h3]

theorem orbit_32t_add_31_first_three (t : ℕ) :
    orbit (32 * t + 31) 1 = 48 * t + 47 ∧
    orbit (32 * t + 31) 2 = 72 * t + 71 ∧
    orbit (32 * t + 31) 3 = 108 * t + 107 := by
  have h1 : step (32 * t + 31) = 48 * t + 47 := by
    apply step_eq_of_odd_factor (k := 1)
    · ring
    · omega
  have h2 : step (48 * t + 47) = 72 * t + 71 := by
    apply step_eq_of_odd_factor (k := 1)
    · ring
    · omega
  have h3 : step (72 * t + 71) = 108 * t + 107 := by
    apply step_eq_of_odd_factor (k := 1)
    · ring
    · omega
  simp [orbit_succ, orbit_zero, h1, h2, h3]

/-- Every member of the residual classes is strictly above its starting
value at each of the first three accelerated returns. -/
theorem residual_strict_growth_first_three {n k : ℕ}
    (hres : n % 32 ∈ expandedResidualOddResidues)
    (hk1 : 1 ≤ k) (hk3 : k ≤ 3) : n < orbit n k := by
  have hr : n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 27 ∨ n % 32 = 31 := by
    simpa only [expandedResidualOddResidues, Finset.mem_insert,
      Finset.mem_singleton] using hres
  rcases hr with hr | hr | hr | hr
  · have he : n = 32 * (n / 32) + 7 := by omega
    have h := orbit_32t_add_7_first_three (n / 32)
    rw [← he] at h
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl <;> omega
  · have he : n = 32 * (n / 32) + 15 := by omega
    have h := orbit_32t_add_15_first_three (n / 32)
    rw [← he] at h
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl <;> omega
  · have he : n = 32 * (n / 32) + 27 := by omega
    have h := orbit_32t_add_27_first_three (n / 32)
    rw [← he] at h
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl <;> omega
  · have he : n = 32 * (n / 32) + 31 := by omega
    have h := orbit_32t_add_31_first_three (n / 32)
    rw [← he] at h
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl <;> omega

theorem modularCovered_descendsWithinThree {n : ℕ} (hn1 : 1 < n)
    (hcover : modularCovered n) : descendsWithinThree n := by
  rcases hcover with h4 | h11
  · refine ⟨1, by omega, by omega, ?_⟩
    exact step_descent_of_mod4 h4 hn1
  · exact ⟨3, by omega, by omega, orbit_three_descent_of_mod32 h11⟩

theorem expandedModularCovered_descendsWithinThree {n : ℕ} (hn1 : 1 < n)
    (hcover : expandedModularCovered n) : descendsWithinThree n := by
  rcases hcover with hbase | h3 | h23
  · exact modularCovered_descendsWithinThree hn1 hbase
  · exact ⟨2, by omega, by omega, orbit_two_descent_of_mod16 h3⟩
  · exact ⟨3, by omega, by omega, orbit_three_descent_of_mod32_eq23 h23⟩

/-- Exact classification of odd starting values greater than one by
whether any of the first three accelerated returns is a strict descent.
The residual is an exact three-return frontier, not a counterexample
to eventual descent. -/
theorem descendsWithinThree_iff_expandedModularCovered {n : ℕ}
    (hn1 : 1 < n) (hodd : n % 2 = 1) :
    descendsWithinThree n ↔ expandedModularCovered n := by
  constructor
  · rintro ⟨k, hk1, hk3, hd⟩
    by_contra hnot
    have hres := (odd_not_expandedModularCovered_iff n).mp ⟨hodd, hnot⟩
    have hg := residual_strict_growth_first_three hres hk1 hk3
    omega
  · exact expandedModularCovered_descendsWithinThree hn1

end CollatzBandExit
