import ModularDescent

namespace CollatzBandExit

theorem step_16t_add_3 (t : ℕ) : step (16 * t + 3) = 24 * t + 5 := by
  apply step_eq_of_odd_factor (k := 1)
  · ring
  · omega

theorem step_24t_add_5_le (t : ℕ) : step (24 * t + 5) ≤ 9 * t + 2 := by
  have hd : 2 ^ 3 ∣ 3 * (24 * t + 5) + 1 := by
    refine ⟨9 * t + 2, ?_⟩
    ring
  have hb := step_le_of_pow_dvd hd
  norm_num at hb
  omega

/-- This single class modulo sixteen covers residues 3 and 19 modulo 32. -/
theorem orbit_16t_add_3_le (t : ℕ) :
    orbit (16 * t + 3) 2 ≤ 9 * t + 2 := by
  simp only [orbit_succ, orbit_zero, step_16t_add_3]
  exact step_24t_add_5_le t

theorem orbit_16t_add_3_descent (t : ℕ) :
    orbit (16 * t + 3) 2 < 16 * t + 3 := by
  have := orbit_16t_add_3_le t
  omega

theorem orbit_two_descent_of_mod16 {n : ℕ} (hn : n % 16 = 3) :
    orbit n 2 < n := by
  have he : n = 16 * (n / 16) + 3 := by omega
  rw [he]
  exact orbit_16t_add_3_descent _

theorem step_32t_add_23 (t : ℕ) : step (32 * t + 23) = 48 * t + 35 := by
  apply step_eq_of_odd_factor (k := 1)
  · ring
  · omega

theorem step_48t_add_35 (t : ℕ) : step (48 * t + 35) = 72 * t + 53 := by
  apply step_eq_of_odd_factor (k := 1)
  · ring
  · omega

theorem step_72t_add_53_le (t : ℕ) : step (72 * t + 53) ≤ 27 * t + 20 := by
  have hd : 2 ^ 3 ∣ 3 * (72 * t + 53) + 1 := by
    refine ⟨27 * t + 20, ?_⟩
    ring
  have hb := step_le_of_pow_dvd hd
  norm_num at hb
  omega

theorem orbit_32t_add_23_le (t : ℕ) :
    orbit (32 * t + 23) 3 ≤ 27 * t + 20 := by
  simp only [orbit_succ, orbit_zero, step_32t_add_23, step_48t_add_35]
  exact step_72t_add_53_le t

theorem orbit_32t_add_23_descent (t : ℕ) :
    orbit (32 * t + 23) 3 < 32 * t + 23 := by
  have := orbit_32t_add_23_le t
  omega

theorem orbit_three_descent_of_mod32_eq23 {n : ℕ} (hn : n % 32 = 23) :
    orbit n 3 < n := by
  have he : n = 32 * (n / 32) + 23 := by omega
  rw [he]
  exact orbit_32t_add_23_descent _

end CollatzBandExit
