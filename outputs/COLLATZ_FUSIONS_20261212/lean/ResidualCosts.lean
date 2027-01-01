import ResidualSurvival

namespace CollatzBandExit

/-- Affine recovery potential, valued in rationals rather than truncated naturals. -/
def recoveryPotential (x : ℕ) : ℚ := 5 * (x : ℚ) - 23

/-- Signed excess of an actual three-return block over the certified contraction. -/
def residualDebt (x : ℕ) : ℚ :=
  recoveryPotential (orbit x 3) - (27 / 32 : ℚ) * recoveryPotential x

theorem step_not_dvd_three (n : ℕ) : step n % 3 ≠ 0 := by
  intro h
  have hf := congrArg (fun z : ℕ => z % 3) (step_factor n)
  simp [Nat.mul_mod, Nat.add_mod, h] at hf

theorem orbit_not_dvd_three {n k : ℕ} (hk : 0 < k) : orbit n k % 3 ≠ 0 := by
  cases k with
  | zero => omega
  | succ k => exact step_not_dvd_three _

theorem residual_min {x : ℕ} (hx : x % 32 ∈ expandedResidualOddResidues) : 7 ≤ x := by
  simp only [expandedResidualOddResidues, Finset.mem_insert, Finset.mem_singleton] at hx
  omega

theorem residual_potential_pos {x : ℕ}
    (hx : x % 32 ∈ expandedResidualOddResidues) : 0 < recoveryPotential x := by
  have hxq : (7 : ℚ) ≤ x := by exact_mod_cast residual_min hx
  dsimp [recoveryPotential]
  linarith

theorem potential_three_32t_add_7 (t : ℕ) :
    recoveryPotential (orbit (32 * t + 7) 3) =
      (27 / 16 : ℚ) * recoveryPotential (32 * t + 7) + 87 / 4 := by
  rw [(orbit_32t_add_7_first_three t).2.2]
  simp only [recoveryPotential, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem potential_three_32t_add_15 (t : ℕ) :
    recoveryPotential (orbit (32 * t + 15) 3) =
      (27 / 8 : ℚ) * recoveryPotential (32 * t + 15) + 133 / 2 := by
  rw [(orbit_32t_add_15_first_three t).2.2]
  simp only [recoveryPotential, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem potential_three_32t_add_27 (t : ℕ) :
    recoveryPotential (orbit (32 * t + 27) 3) =
      (27 / 16 : ℚ) * recoveryPotential (32 * t + 27) + 23 := by
  rw [(orbit_32t_add_27_first_three t).2.2]
  simp only [recoveryPotential, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem potential_three_32t_add_31 (t : ℕ) :
    recoveryPotential (orbit (32 * t + 31) 3) =
      (27 / 8 : ℚ) * recoveryPotential (32 * t + 31) + 133 / 2 := by
  rw [(orbit_32t_add_31_first_three t).2.2]
  simp only [recoveryPotential, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem residualDebt_32t_add_7 (t : ℕ) :
    residualDebt (32 * t + 7) = 135 * (t : ℚ) + 255 / 8 := by
  unfold residualDebt
  rw [potential_three_32t_add_7]
  simp only [recoveryPotential, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem residualDebt_32t_add_15 (t : ℕ) :
    residualDebt (32 * t + 15) = 405 * (t : ℚ) + 1585 / 8 := by
  unfold residualDebt
  rw [potential_three_32t_add_15]
  simp only [recoveryPotential, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem residualDebt_32t_add_27 (t : ℕ) :
    residualDebt (32 * t + 27) = 135 * (t : ℚ) + 235 / 2 := by
  unfold residualDebt
  rw [potential_three_32t_add_27]
  simp only [recoveryPotential, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem residualDebt_32t_add_31 (t : ℕ) :
    residualDebt (32 * t + 31) = 405 * (t : ℚ) + 3205 / 8 := by
  unfold residualDebt
  rw [potential_three_32t_add_31]
  simp only [recoveryPotential, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem residualDebt_pos {x : ℕ} (hx : x % 32 ∈ expandedResidualOddResidues) :
    0 < residualDebt x := by
  have hg : (x : ℚ) < orbit x 3 := by
    exact_mod_cast residual_strict_growth_first_three hx (by omega : 1 ≤ 3) (by omega : 3 ≤ 3)
  have hp := residual_potential_pos hx
  dsimp [residualDebt, recoveryPotential] at *
  linarith

/-- The interruption charge is unbounded even within one fixed residue class. -/
theorem residualDebt_unbounded : ∀ M : ℕ, ∃ x : ℕ,
    x % 32 ∈ expandedResidualOddResidues ∧ (M : ℚ) < residualDebt x := by
  intro M
  refine ⟨32 * M + 31, ?_, ?_⟩
  · have hr : (32 * M + 31) % 32 = 31 := by omega
    simp [hr, expandedResidualOddResidues]
  · rw [residualDebt_32t_add_31]
    have hm : (0 : ℚ) ≤ M := Nat.cast_nonneg M
    linarith

theorem residual_mult_le_mod32_eq7 {x : ℕ} (hx : x % 32 = 7) :
    recoveryPotential (orbit x 3) ≤ (7 / 2 : ℚ) * recoveryPotential x := by
  have he : x = 32 * (x / 32) + 7 := by omega
  have hf := potential_three_32t_add_7 (x / 32)
  rw [← he] at hf
  have hxq : (7 : ℚ) ≤ x := by exact_mod_cast (show 7 ≤ x by omega)
  dsimp [recoveryPotential] at *
  linarith

theorem residual_mult_le_mod32_eq15 {x : ℕ} (hx : x % 32 = 15) :
    recoveryPotential (orbit x 3) ≤ (121 / 26 : ℚ) * recoveryPotential x := by
  have he : x = 32 * (x / 32) + 15 := by omega
  have hf := potential_three_32t_add_15 (x / 32)
  rw [← he] at hf
  have hxq : (15 : ℚ) ≤ x := by exact_mod_cast (show 15 ≤ x by omega)
  dsimp [recoveryPotential] at *
  linarith

theorem residual_mult_le_mod32_eq27 {x : ℕ} (hx : x % 32 = 27) :
    recoveryPotential (orbit x 3) ≤ (53 / 28 : ℚ) * recoveryPotential x := by
  have he : x = 32 * (x / 32) + 27 := by omega
  have hf := potential_three_32t_add_27 (x / 32)
  rw [← he] at hf
  have hxq : (27 : ℚ) ≤ x := by exact_mod_cast (show 27 ≤ x by omega)
  dsimp [recoveryPotential] at *
  linarith

theorem residual_mult_le_mod32_eq31 {x : ℕ} (hx : x % 32 = 31) :
    recoveryPotential (orbit x 3) ≤ (128 / 33 : ℚ) * recoveryPotential x := by
  have he : x = 32 * (x / 32) + 31 := by omega
  have hf := potential_three_32t_add_31 (x / 32)
  rw [← he] at hf
  have hxq : (31 : ℚ) ≤ x := by exact_mod_cast (show 31 ≤ x by omega)
  dsimp [recoveryPotential] at *
  linarith

theorem residual_mult_le {x : ℕ} (hx : x % 32 ∈ expandedResidualOddResidues) :
    recoveryPotential (orbit x 3) ≤ (121 / 26 : ℚ) * recoveryPotential x := by
  have hp := residual_potential_pos hx
  simp only [expandedResidualOddResidues, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with hx | hx | hx | hx
  · have := residual_mult_le_mod32_eq7 hx
    linarith
  · exact residual_mult_le_mod32_eq15 hx
  · have := residual_mult_le_mod32_eq27 hx
    linarith
  · have := residual_mult_le_mod32_eq31 hx
    linarith

/-- History excludes the small multiple-of-three extremum in this family. -/
theorem residual_mult_le_mod32_eq15_after_return {x : ℕ}
    (hx : x % 32 = 15) (h3 : x % 3 ≠ 0) :
    recoveryPotential (orbit x 3) ≤ (391 / 106 : ℚ) * recoveryPotential x := by
  have he : x = 32 * (x / 32) + 15 := by omega
  have hf := potential_three_32t_add_15 (x / 32)
  rw [← he] at hf
  have hxq : (47 : ℚ) ≤ x := by exact_mod_cast (show 47 ≤ x by omega)
  dsimp [recoveryPotential] at *
  linarith

theorem residual_mult_le_mod32_eq27_after_return {x : ℕ}
    (hx : x % 32 = 27) (h3 : x % 3 ≠ 0) :
    recoveryPotential (orbit x 3) ≤ (241 / 136 : ℚ) * recoveryPotential x := by
  have he : x = 32 * (x / 32) + 27 := by omega
  have hf := potential_three_32t_add_27 (x / 32)
  rw [← he] at hf
  have hxq : (59 : ℚ) ≤ x := by exact_mod_cast (show 59 ≤ x by omega)
  dsimp [recoveryPotential] at *
  linarith

/-- Sharper global envelope once the nondivisibility inherited from an actual
return is available. No assertion of eventual amortization is included. -/
theorem residual_mult_le_after_return {x : ℕ}
    (hx : x % 32 ∈ expandedResidualOddResidues) (h3 : x % 3 ≠ 0) :
    recoveryPotential (orbit x 3) ≤ (128 / 33 : ℚ) * recoveryPotential x := by
  have hp := residual_potential_pos hx
  simp only [expandedResidualOddResidues, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with hx | hx | hx | hx
  · have := residual_mult_le_mod32_eq7 hx
    linarith
  · have := residual_mult_le_mod32_eq15_after_return hx h3
    linarith
  · have := residual_mult_le_mod32_eq27_after_return hx h3
    linarith
  · exact residual_mult_le_mod32_eq31 hx

end CollatzBandExit
