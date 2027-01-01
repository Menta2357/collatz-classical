import SevenBandRestriction
import PairedWindow
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
Historical seven-source window budget from the proven occupation bound.
The ratio test certifies a descent somewhere in the physical window; it
does not assert universal activation or a surviving endpoint in advance.
-/
namespace CollatzBandExit

def sevenWindowFactor (n : ℕ) : ℚ :=
  lowBandUpperA n ^ 3 * highBandUpperB n ^ 4

theorem sevenWindowFactor_pos {n : ℕ} (hn : 3 ≤ n) : 0 < sevenWindowFactor n :=
  mul_pos (pow_pos (lowBandUpperA_pos (by omega)) _)
    (pow_pos (highBandUpperB_pos hn) _)

theorem highBandUpperB_le_A {n : ℕ} (hn : 3 ≤ n) :
    highBandUpperB n ≤ lowBandUpperA n := by
  have hnq : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hnpos : (0 : ℚ) < (n : ℚ) := by linarith
  unfold highBandUpperB lowBandUpperA
  apply add_le_add_left
  apply (div_le_div_iff₀ (by linarith : (0 : ℚ) < 4 * (n : ℚ) - 1)
    (by positivity : (0 : ℚ) < 3 * (n : ℚ))).mpr
  nlinarith

/-- Counting low factors converts to an exact finite product identity. -/
theorem indicator_upper_product (A B : ℚ) (hB : B ≠ 0)
    (low : ℕ → Prop) [DecidablePred low] (h : ℕ) :
    (∏ j ∈ Finset.range h, if low j then A else B) =
      B ^ h * (A / B) ^ (∑ j ∈ Finset.range h, if low j then 1 else 0) := by
  have hpoint (j : ℕ) : (if low j then A else B) =
      B * (A / B) ^ (if low j then 1 else 0) := by
    by_cases hj : low j
    · simp only [hj, ite_true, pow_one]
      field_simp [hB]
    · simp only [hj, ite_false, pow_zero, mul_one]
  simp_rw [hpoint]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_range]
  rw [Finset.prod_pow_eq_pow_sum]

/-- Seven surviving sources have at most three A factors and at least four
B factors. The factor bound is independent of state injectivity. -/
theorem physical_seven_product_le {n p : ℕ}
    (hn : 3 ≤ n) (hnodd : n % 2 = 1)
    (hsurvive : ∀ j < 7, n ≤ orbit n (p + j)) :
    (∏ j ∈ Finset.range 7, physicalMassFactor (orbit n (p + j))) ≤
      sevenWindowFactor n := by
  classical
  have hnpos : 0 < n := by omega
  have hB := highBandUpperB_pos hn
  have hAB := highBandUpperB_le_A hn
  have hratio : (1 : ℚ) ≤ lowBandUpperA n / highBandUpperB n := by
    apply (le_div_iff₀ hB).mpr
    simpa using hAB
  have hcount := orbit_seven_low_band_count_le_three hn hnodd hsurvive
  calc
    (∏ j ∈ Finset.range 7, physicalMassFactor (orbit n (p + j))) ≤
        ∏ j ∈ Finset.range 7,
          if lowBandAt n (p + j) then lowBandUpperA n else highBandUpperB n := by
      apply Finset.prod_le_prod
      · intro j hj
        exact (physicalMassFactor_pos (orbit_pos hnpos (p + j))).le
      · intro j hj
        have hsurv := hsurvive j (Finset.mem_range.mp hj)
        by_cases hlow : lowBandAt n (p + j)
        · simpa only [hlow, ite_true] using physicalMassFactor_le_A hnpos hsurv
        · have hhigh : 4 * n - 2 < 3 * orbit n (p + j) := by
            by_contra hnot
            exact hlow ⟨hsurv, by omega⟩
          simpa only [hlow, ite_false] using physicalMassFactor_le_B hn hhigh
    _ = highBandUpperB n ^ 7 * (lowBandUpperA n / highBandUpperB n) ^
        (∑ j ∈ Finset.range 7, if lowBandAt n (p + j) then 1 else 0) :=
      indicator_upper_product _ _ (ne_of_gt hB) _ _
    _ ≤ highBandUpperB n ^ 7 * (lowBandUpperA n / highBandUpperB n) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hratio hcount)
        (pow_nonneg hB.le _)
    _ = sevenWindowFactor n := by
      unfold sevenWindowFactor
      field_simp [ne_of_gt hB]
      ring

/-- The exact product form of the full global mass n+C over a local window. -/
theorem weighted_mass_window_product {n : ℕ} (hn : 0 < n) (p h : ℕ) :
    (n : ℚ) + additiveCost n (p + h) = ((n : ℚ) + additiveCost n p) *
      (∏ j ∈ Finset.range h, physicalMassFactor (orbit n (p + j))) := by
  induction h with
  | zero => simp
  | succ h ih =>
      have hstep := weighted_mass_succ_factor (n := n) (k := p + h) hn
      have hindex : p + (h + 1) = (p + h) + 1 := by omega
      rw [hindex, hstep, ih, Finset.prod_range_succ]
      ring

/-- Original seed, old cost and all physical factors are retained in every
seven-source block. The final endpoint need not survive. -/
theorem survival_seven_window_cost_envelope {n p m : ℕ}
    (hn : 3 ≤ n) (hnodd : n % 2 = 1)
    (hsurvive : ∀ j < 7 * m, n ≤ orbit n (p + j)) :
    (n : ℚ) + additiveCost n (p + 7 * m) ≤
      ((n : ℚ) + additiveCost n p) * sevenWindowFactor n ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hp := ih (fun j hj => hsurvive j (by omega))
      have hnpos : 0 < n := by omega
      have hblock := physical_seven_product_le (p := p + 7 * m) hn hnodd
        (fun j hj => by
          have hs := hsurvive (7 * m + j) (by omega)
          simpa only [Nat.add_assoc] using hs)
      have hindex : p + 7 * (m + 1) = (p + 7 * m) + 7 := by omega
      calc
        (n : ℚ) + additiveCost n (p + 7 * (m + 1)) =
            ((n : ℚ) + additiveCost n (p + 7 * m)) *
              (∏ j ∈ Finset.range 7,
                physicalMassFactor (orbit n ((p + 7 * m) + j))) := by
          rw [hindex, weighted_mass_window_product hnpos]
        _ ≤ ((n : ℚ) + additiveCost n (p + 7 * m)) * sevenWindowFactor n :=
          mul_le_mul_of_nonneg_left hblock (weighted_mass_pos hnpos).le
        _ ≤ (((n : ℚ) + additiveCost n p) * sevenWindowFactor n ^ m) *
            sevenWindowFactor n :=
          mul_le_mul_of_nonneg_right hp (sevenWindowFactor_pos hn).le
        _ = ((n : ℚ) + additiveCost n p) * sevenWindowFactor n ^ (m + 1) := by
          rw [pow_succ]
          ring

/-- A sufficiently large actual ratio certifies a descent before or at the
window endpoint. No occurrence of this ratio inequality is asserted. -/
theorem seven_window_descent {n p m : ℕ}
    (hn : 3 ≤ n) (hnodd : n % 2 = 1)
    (hforce : ((n : ℚ) + additiveCost n p) * sevenWindowFactor n ^ m <
      (n : ℚ) * ratio n (p + 7 * m)) :
    ∃ j ≤ 7 * m, orbit n (p + j) < n := by
  by_contra hnot
  have hsurvive : ∀ j ≤ 7 * m, n ≤ orbit n (p + j) := by
    intro j hj
    by_contra hx
    have hl : orbit n (p + j) < n := by omega
    exact hnot ⟨j, hj, hl⟩
  have hc := survival_seven_window_cost_envelope (p := p) (m := m) hn hnodd
    (fun j hj => hsurvive j (by omega))
  have hx : (n : ℚ) ≤ (orbit n (p + 7 * m) : ℚ) := by
    exact_mod_cast hsurvive (7 * m) le_rfl
  have hscaled := mul_le_mul_of_nonneg_left hx (ratio_pos n (p + 7 * m)).le
  have hid := weighted_identity n (p + 7 * m)
  change ratio n (p + 7 * m) * (orbit n (p + 7 * m) : ℚ) =
    (n : ℚ) + additiveCost n (p + 7 * m) at hid
  nlinarith

end CollatzBandExit

#print axioms CollatzBandExit.physical_seven_product_le
#print axioms CollatzBandExit.weighted_mass_window_product
#print axioms CollatzBandExit.survival_seven_window_cost_envelope
#print axioms CollatzBandExit.seven_window_descent
