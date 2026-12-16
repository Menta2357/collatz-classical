import ResidualCosts
import AdditionalDescent
import ResidualCoverage

/-! Deterministic physical block rule. The factors bound recoveryPotential;
they are not physical ratio increments. No survival or universal activation
is assumed in the block inequalities. -/
set_option Elab.async false
namespace CollatzBandExit

def orderBlockLength (x : ℕ) : ℕ :=
  if x % 4 = 1 then 1 else if x % 16 = 3 then 2 else 3

def orderResidual (x : ℕ) : Bool := decide (x % 32 ∈ expandedResidualOddResidues)

theorem order_block_bounds1_3 (x : ℕ) :
    1 ≤ orderBlockLength x ∧ orderBlockLength x ≤ 3 := by
  by_cases h4 : x % 4 = 1
  · simp [orderBlockLength, h4]
  · by_cases h16 : x % 16 = 3
    · simp [orderBlockLength, h4, h16]
    · simp [orderBlockLength, h4, h16]

theorem order_residual_eq_true_iff (x : ℕ) :
    orderResidual x = true ↔ x % 32 ∈ expandedResidualOddResidues := by
  simp [orderResidual]

theorem order_residual_eq_false_iff (x : ℕ) :
    orderResidual x = false ↔ x % 32 ∉ expandedResidualOddResidues := by
  simp [orderResidual]

theorem order_residual_forces_three {x : ℕ} (hr : orderResidual x = true) :
    orderBlockLength x = 3 := by
  have hm := (order_residual_eq_true_iff x).mp hr
  simp only [expandedResidualOddResidues, Finset.mem_insert, Finset.mem_singleton] at hm
  have h4 : x % 4 ≠ 1 := by omega
  have h16 : x % 16 ≠ 3 := by omega
  simp [orderBlockLength, h4, h16]

/-- The assigned length is fixed by the ENTRY residue, not selected from a
favorable endpoint after seeing the orbit. -/
theorem order_favorable_affine {x : ℕ} (ho : x % 2 = 1)
    (hr : orderResidual x = false) :
    32 * orbit x (orderBlockLength x) ≤ 27 * x + 23 := by
  by_cases h4 : x % 4 = 1
  · simp only [orderBlockLength, if_pos h4]
    change 32 * step x ≤ 27 * x + 23
    have hb := step_affine_of_mod4 h4
    omega
  · by_cases h16 : x % 16 = 3
    · simp only [orderBlockLength, if_neg h4, if_pos h16]
      have he : x = 16 * (x / 16) + 3 := by omega
      have hb := orbit_16t_add_3_le (x / 16)
      rw [← he] at hb
      omega
    · simp only [orderBlockLength, if_neg h4, if_neg h16]
      have hnot := (order_residual_eq_false_iff x).mp hr
      have hc : expandedModularCovered x := by
        by_contra hnc
        exact hnot ((odd_not_expandedModularCovered_iff x).mp ⟨ho, hnc⟩)
      rcases hc with (hc4 | hc11) | hc16 | hc23
      · exact False.elim (h4 hc4)
      · exact orbit_three_affine_of_mod32 hc11
      · exact False.elim (h16 hc16)
      · have he : x = 32 * (x / 32) + 23 := by omega
        have hb := orbit_32t_add_23_le (x / 32)
        rw [← he] at hb
        omega

theorem order_favorable_potential {x : ℕ} (ho : x % 2 = 1)
    (hr : orderResidual x = false) :
    recoveryPotential (orbit x (orderBlockLength x)) ≤
      (27 / 32 : ℚ) * recoveryPotential x := by
  have hnat := order_favorable_affine ho hr
  have hq : (32 : ℚ) * (orbit x (orderBlockLength x) : ℚ) ≤ 27 * (x : ℚ) + 23 := by
    exact_mod_cast hnat
  dsimp [recoveryPotential]
  linarith

/-- History excludes small multiples of3 at checkpoints after time1.
The potential is signed: no positivity assumption about it is hidden. -/
theorem order_physical_block_envelope {x : ℕ} (ho : x % 2 = 1)
    (hno3 : x % 3 ≠ 0) :
    recoveryPotential (orbit x (orderBlockLength x)) ≤
      (if orderResidual x then (128 / 33 : ℚ) else (27 / 32 : ℚ)) * recoveryPotential x := by
  by_cases hr : orderResidual x = true
  · have hm := (order_residual_eq_true_iff x).mp hr
    have hh := order_residual_forces_three hr
    simpa [hr, hh] using residual_mult_le_after_return hm hno3
  · have hf : orderResidual x = false := by
      cases h : orderResidual x <;> simp_all
    simpa [hf] using order_favorable_potential ho hf

end CollatzBandExit
