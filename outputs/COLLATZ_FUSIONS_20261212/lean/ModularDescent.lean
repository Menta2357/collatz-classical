import Dynamics

namespace CollatzBandExit

/-- An odd quotient certifies the exact power removed by the actual map. -/
theorem step_eq_of_odd_factor {n k q : ℕ}
    (hf : 3 * n + 1 = 2 ^ k * q) (hq : q % 2 = 1) : step n = q := by
  have hqn : q ≠ 0 := by omega
  have hqv : padicValNat 2 q = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro hd
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  have hv : padicValNat 2 (3 * n + 1) = k := by
    rw [hf, padicValNat.mul (by positivity) hqn,
      padicValNat.prime_pow, hqv, Nat.add_zero]
  unfold step
  rw [hv, hf]
  exact Nat.mul_div_right q (by positivity)

/-- Any certified divisor gives an upper bound on the actual odd quotient. -/
theorem step_le_of_pow_dvd {n k : ℕ} (hd : 2 ^ k ∣ 3 * n + 1) :
    2 ^ k * step n ≤ 3 * n + 1 := by
  have hk : k ≤ padicValNat 2 (3 * n + 1) :=
    (padicValNat_dvd_iff_le (by omega : 3 * n + 1 ≠ 0)).mp hd
  have hp : 2 ^ k ≤ 2 ^ padicValNat 2 (3 * n + 1) := by
    exact Nat.pow_le_pow_right (by omega) hk
  calc
    _ ≤ 2 ^ padicValNat 2 (3 * n + 1) * step n := Nat.mul_le_mul_right _ hp
    _ = _ := step_factor n

theorem step_32t_add_11 (t : ℕ) : step (32 * t + 11) = 48 * t + 17 := by
  apply step_eq_of_odd_factor (k := 1)
  · ring
  · omega

theorem step_48t_add_17 (t : ℕ) : step (48 * t + 17) = 36 * t + 13 := by
  apply step_eq_of_odd_factor (k := 2)
  · ring
  · omega

theorem step_36t_add_13_le (t : ℕ) : step (36 * t + 13) ≤ 27 * t + 10 := by
  have hd : 2 ^ 2 ∣ 3 * (36 * t + 13) + 1 := by
    refine ⟨27 * t + 10, ?_⟩
    ring
  have hb := step_le_of_pow_dvd hd
  norm_num at hb
  omega

/-- Uniform three-return certificate for the entire infinite residue class. -/
theorem orbit_32t_add_11_le (t : ℕ) :
    orbit (32 * t + 11) 3 ≤ 27 * t + 10 := by
  simp only [orbit_succ, orbit_zero, step_32t_add_11, step_48t_add_17]
  exact step_36t_add_13_le t

theorem orbit_32t_add_11_descent (t : ℕ) :
    orbit (32 * t + 11) 3 < 32 * t + 11 := by
  have := orbit_32t_add_11_le t
  omega

theorem orbit_three_descent_of_mod32 {n : ℕ} (hn : n % 32 = 11) :
    orbit n 3 < n := by
  have he : n = 32 * (n / 32) + 11 := by omega
  rw [he]
  exact orbit_32t_add_11_descent _

/-- Affine certificate that retains the additive cost for later composition. -/
theorem orbit_three_affine_of_mod32 {n : ℕ} (hn : n % 32 = 11) :
    32 * orbit n 3 ≤ 27 * n + 23 := by
  have he : n = 32 * (n / 32) + 11 := by omega
  have hb := orbit_32t_add_11_le (n / 32)
  rw [← he] at hb
  omega

theorem step_affine_of_mod4 {n : ℕ} (hn : n % 4 = 1) :
    4 * step n ≤ 3 * n + 1 := by
  have hd : 2 ^ 2 ∣ 3 * n + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    omega
  exact step_le_of_pow_dvd hd

theorem step_descent_of_mod4 {n : ℕ} (hn : n % 4 = 1) (hn1 : 1 < n) :
    step n < n := by
  have := step_affine_of_mod4 hn
  omega

end CollatzBandExit
