import ModularDescent

namespace CollatzBandExit

/-- The extra valuation in the first return after a maximal valuation-one run. -/
def runCompensation (x L : ℕ) : ℕ := valuation x L - 1

theorem valuation_eq_one_of_mod_four {n : ℕ} (hn : n % 4 = 3) :
    padicValNat 2 (3 * n + 1) = 1 := by
  have hd : 2 ∣ 3 * n + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hlo := one_le_padicValNat_of_dvd (by omega : 0 < 3 * n + 1) hd
  have hhi : ¬ 2 ≤ padicValNat 2 (3 * n + 1) := by
    intro h
    have hfour : 2 ^ 2 ∣ 3 * n + 1 :=
      (padicValNat_dvd_iff_le (by omega : 3 * n + 1 ≠ 0)).mpr h
    have := Nat.mod_eq_zero_of_dvd hfour
    norm_num at this
    omega
  omega

theorem step_shift_of_mod_four {n : ℕ} (hn : n % 4 = 3) :
    2 * (step n + 1) = 3 * (n + 1) := by
  have hf := step_factor n
  rw [valuation_eq_one_of_mod_four hn] at hf
  norm_num at hf
  omega

private theorem four_dvd_prefix_product {L j u : ℕ} (hj : j < L) :
    4 ∣ 3 ^ j * 2 ^ (L + 1 - j) * u := by
  have he : L + 1 - j = (L - (j + 1)) + 2 := by omega
  refine ⟨3 ^ j * 2 ^ (L - (j + 1)) * u, ?_⟩
  rw [he, pow_add]
  norm_num
  ring

/-- Exact prefix of the REAL accelerated orbit. The `+ 1` is outside `orbit`. -/
theorem run_prefix {x L u : ℕ} (hx : x + 1 = 2 ^ (L + 1) * u)
    (_hu : u % 2 = 1) : ∀ j : ℕ, j ≤ L →
      orbit x j + 1 = 3 ^ j * 2 ^ (L + 1 - j) * u := by
  intro j
  induction j with
  | zero =>
    intro _
    simpa using hx
  | succ j ih =>
    intro hj
    have hp := ih (by omega)
    have hd : 4 ∣ orbit x j + 1 := by
      rw [hp]
      exact four_dvd_prefix_product (by omega)
    have hm : orbit x j % 4 = 3 := by
      have := Nat.mod_eq_zero_of_dvd hd
      omega
    have hs := step_shift_of_mod_four hm
    have he : L + 1 - j = (L + 1 - (j + 1)) + 1 := by omega
    have hf : 2 * (3 ^ (j + 1) * 2 ^ (L + 1 - (j + 1)) * u) =
        3 * (3 ^ j * 2 ^ (L + 1 - j) * u) := by
      rw [he, pow_succ, pow_succ]
      ring
    rw [hp] at hs
    simp only [orbit_succ]
    nlinarith

theorem run_valuation_one {x L u : ℕ} (hx : x + 1 = 2 ^ (L + 1) * u)
    (hu : u % 2 = 1) {j : ℕ} (hj : j < L) : valuation x j = 1 := by
  have hp := run_prefix hx hu j (by omega)
  have hd : 4 ∣ orbit x j + 1 := by
    rw [hp]
    exact four_dvd_prefix_product hj
  have hm : orbit x j % 4 = 3 := by
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  exact valuation_eq_one_of_mod_four hm

theorem run_prefix_strict_growth {x L u : ℕ}
    (hx : x + 1 = 2 ^ (L + 1) * u) (hu : u % 2 = 1)
    {j : ℕ} (hj : j < L) : orbit x j < orbit x (j + 1) := by
  have hf := step_factor (orbit x j)
  change 2 ^ valuation x j * orbit x (j + 1) = 3 * orbit x j + 1 at hf
  rw [run_valuation_one hx hu hj] at hf
  norm_num at hf
  change orbit x j < step (orbit x j)
  omega

theorem run_terminal_shift {x L u : ℕ} (hx : x + 1 = 2 ^ (L + 1) * u)
    (hu : u % 2 = 1) : orbit x L + 1 = 2 * (3 ^ L * u) := by
  have hp := run_prefix hx hu L (by omega)
  have he : L + 1 - L = 1 := by omega
  rw [he, pow_one] at hp
  nlinarith

theorem run_terminal_valuation_ge_two {x L u : ℕ}
    (hx : x + 1 = 2 ^ (L + 1) * u) (hu : u % 2 = 1) :
    2 ≤ valuation x L := by
  have hp := run_terminal_shift hx hu
  have ho : (3 ^ L * u) % 2 = 1 := by
    simp [Nat.mul_mod, Nat.pow_mod, hu]
  have hm : orbit x L % 4 = 1 := by omega
  have hd : 2 ^ 2 ∣ 3 * orbit x L + 1 := Nat.dvd_of_mod_eq_zero (by norm_num; omega)
  exact (padicValNat_dvd_iff_le (by omega : 3 * orbit x L + 1 ≠ 0)).mp hd

theorem run_compensation_pos {x L u : ℕ} (hx : x + 1 = 2 ^ (L + 1) * u)
    (hu : u % 2 = 1) : 1 ≤ runCompensation x L := by
  have := run_terminal_valuation_ge_two hx hu
  dsimp [runCompensation]
  omega

theorem run_terminal_valuation {x L u : ℕ} (hx : x + 1 = 2 ^ (L + 1) * u)
    (hu : u % 2 = 1) : valuation x L = runCompensation x L + 1 := by
  have := run_terminal_valuation_ge_two hx hu
  dsimp [runCompensation]
  omega

theorem run_prefix_valuationSum {x L u : ℕ} (hx : x + 1 = 2 ^ (L + 1) * u)
    (hu : u % 2 = 1) : ∀ j : ℕ, j ≤ L → valuationSum x j = j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    change valuationSum x j + valuation x j = j + 1
    rw [ih (by omega), run_valuation_one hx hu (by omega)]

theorem run_valuationSum {x L u : ℕ} (hx : x + 1 = 2 ^ (L + 1) * u)
    (hu : u % 2 = 1) :
    valuationSum x (L + 1) = L + 1 + runCompensation x L := by
  change valuationSum x L + valuation x L = _
  rw [run_prefix_valuationSum hx hu L (by omega), run_terminal_valuation hx hu]
  omega

/-- The compensating return, with no truncated subtraction in the identity. -/
theorem run_terminal_identity {x L u : ℕ} (hx : x + 1 = 2 ^ (L + 1) * u)
    (hu : u % 2 = 1) :
    2 ^ runCompensation x L * orbit x (L + 1) + 1 = 3 ^ (L + 1) * u := by
  have hp := run_terminal_shift hx hu
  have hf := step_factor (orbit x L)
  change 2 ^ valuation x L * orbit x (L + 1) = 3 * orbit x L + 1 at hf
  rw [run_terminal_valuation hx hu, pow_succ] at hf
  rw [pow_succ]
  nlinarith

/-- Exact macro-block identity for the actual orbit and its actual valuations. -/
theorem run_affine_identity {x L u : ℕ} (hx : x + 1 = 2 ^ (L + 1) * u)
    (hu : u % 2 = 1) :
    2 ^ (L + 1 + runCompensation x L) * orbit x (L + 1) + 2 ^ (L + 1) =
      3 ^ (L + 1) * (x + 1) := by
  rw [pow_add, hx]
  calc
    _ = 2 ^ (L + 1) * (2 ^ runCompensation x L * orbit x (L + 1) + 1) := by ring
    _ = 2 ^ (L + 1) * (3 ^ (L + 1) * u) := by rw [run_terminal_identity hx hu]
    _ = _ := by ring

/-- Every positive odd starting value has such a maximal-run factorization.
Oddness itself excludes zero. No uniqueness or recovery claim is made. -/
theorem exists_run_factorization {x : ℕ} (hx : x % 2 = 1) :
    ∃ L u : ℕ, u % 2 = 1 ∧ x + 1 = 2 ^ (L + 1) * u := by
  let s := padicValNat 2 (x + 1)
  let u := (x + 1) / 2 ^ s
  have hd : 2 ∣ x + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hs : 1 ≤ s := one_le_padicValNat_of_dvd (by omega : 0 < x + 1) hd
  have hf : 2 ^ s * u = x + 1 := Nat.mul_div_cancel' pow_padicValNat_dvd
  have hup : 0 < u := by
    by_contra h
    have hz : u = 0 := Nat.eq_zero_of_not_pos h
    rw [hz, mul_zero] at hf
    omega
  have huv : padicValNat 2 u = 0 := by
    dsimp [u, s]
    rw [padicValNat.div_pow pow_padicValNat_dvd, Nat.sub_self]
  have hnd : ¬ 2 ∣ u := by
    intro h
    have := one_le_padicValNat_of_dvd hup h
    omega
  have huo : u % 2 = 1 := by
    have := Nat.mod_lt u (by decide : 0 < 2)
    have := mt Nat.dvd_of_mod_eq_zero hnd
    omega
  refine ⟨s - 1, u, huo, ?_⟩
  have he : s - 1 + 1 = s := by omega
  rw [he]
  exact hf.symm

end CollatzBandExit
