import LowBandSeparation
import AdaptiveWindow

/-!
A paired all-pattern window budget from physical low-band separation.
Every term uses the original seed n and the complete historical additive
cost. No state injectivity, G corridor, mixing or universal activation is
assumed. An observed ratio can certify an earlier descent in the window.
-/
namespace CollatzBandExit

def physicalMassFactor (x : ℕ) : ℚ := 1 + 1 / (3 * (x : ℚ))

def lowBandUpperA (n : ℕ) : ℚ := 1 + 1 / (3 * (n : ℚ))

def highBandUpperB (n : ℕ) : ℚ := 1 + 1 / (4 * (n : ℚ) - 1)

def pairedWindowFactor (n : ℕ) : ℚ := lowBandUpperA n * highBandUpperB n

theorem physicalMassFactor_pos {x : ℕ} (hx : 0 < x) :
    0 < physicalMassFactor x := by
  have hxq : (0 : ℚ) < (x : ℚ) := by exact_mod_cast hx
  unfold physicalMassFactor
  have hd : (0 : ℚ) < 3 * (x : ℚ) := by nlinarith
  have hf : (0 : ℚ) < 1 / (3 * (x : ℚ)) := one_div_pos.mpr hd
  linarith

theorem lowBandUpperA_pos {n : ℕ} (hn : 0 < n) : 0 < lowBandUpperA n :=
  physicalMassFactor_pos hn

theorem highBandUpperB_pos {n : ℕ} (hn : 3 ≤ n) : 0 < highBandUpperB n := by
  have hnq : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hd : (0 : ℚ) < 4 * (n : ℚ) - 1 := by linarith
  unfold highBandUpperB
  have hf : (0 : ℚ) < 1 / (4 * (n : ℚ) - 1) := one_div_pos.mpr hd
  linarith

theorem pairedWindowFactor_pos {n : ℕ} (hn : 3 ≤ n) :
    0 < pairedWindowFactor n :=
  mul_pos (lowBandUpperA_pos (by omega)) (highBandUpperB_pos hn)

theorem physicalMassFactor_le_A {n x : ℕ} (hn : 0 < n) (hx : n ≤ x) :
    physicalMassFactor x ≤ lowBandUpperA n := by
  have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hxq : (n : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx
  have hxpos : (0 : ℚ) < (x : ℚ) := hnq.trans_le hxq
  unfold physicalMassFactor lowBandUpperA
  apply add_le_add_left
  apply (div_le_div_iff₀ (by positivity : (0 : ℚ) < 3 * (x : ℚ))
    (by positivity : (0 : ℚ) < 3 * (n : ℚ))).mpr
  nlinarith

theorem physicalMassFactor_le_B {n x : ℕ} (hn : 3 ≤ n)
    (hhigh : 4 * n - 2 < 3 * x) :
    physicalMassFactor x ≤ highBandUpperB n := by
  have hnat : 4 * n ≤ 3 * x + 1 := by omega
  have hq : (4 : ℚ) * (n : ℚ) ≤ 3 * (x : ℚ) + 1 := by
    exact_mod_cast hnat
  have hnq : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hx : 0 < x := by omega
  have hxq : (0 : ℚ) < (x : ℚ) := by exact_mod_cast hx
  unfold physicalMassFactor highBandUpperB
  apply add_le_add_left
  apply (div_le_div_iff₀ (by positivity : (0 : ℚ) < 3 * (x : ℚ))
    (by linarith : (0 : ℚ) < 4 * (n : ℚ) - 1)).mpr
  nlinarith

/-- The global weighted mass is positive, retaining the original seed. -/
theorem weighted_mass_pos {n k : ℕ} (hn : 0 < n) :
    (0 : ℚ) < (n : ℚ) + additiveCost n k := by
  have hid := weighted_identity n k
  change ratio n k * (orbit n k : ℚ) = (n : ℚ) + additiveCost n k at hid
  rw [← hid]
  have hxq : (0 : ℚ) < (orbit n k : ℚ) := by exact_mod_cast orbit_pos hn k
  exact mul_pos (ratio_pos n k) hxq

/-- Exact one-step factorization of n+C, with the physical +1 still present. -/
theorem weighted_mass_succ_factor {n k : ℕ} (hn : 0 < n) :
    (n : ℚ) + additiveCost n (k + 1) =
      ((n : ℚ) + additiveCost n k) * physicalMassFactor (orbit n k) := by
  have hc : additiveCost n (k + 1) = additiveCost n k + ratio n k / 3 := by
    unfold additiveCost
    rw [Finset.sum_range_succ]
    ring
  have hid := weighted_identity n k
  change ratio n k * (orbit n k : ℚ) = (n : ℚ) + additiveCost n k at hid
  have hxq : (0 : ℚ) < (orbit n k : ℚ) := by exact_mod_cast orbit_pos hn k
  rw [hc]
  calc
    (n : ℚ) + (additiveCost n k + ratio n k / 3) =
        ((n : ℚ) + additiveCost n k) + ratio n k / 3 := by ring
    _ = (ratio n k * (orbit n k : ℚ)) + ratio n k / 3 := by rw [hid]
    _ = (ratio n k * (orbit n k : ℚ)) * physicalMassFactor (orbit n k) := by
      unfold physicalMassFactor
      field_simp [ne_of_gt hxq]
      ring
    _ = _ := by rw [hid]

/-- Of two consecutive surviving states at least one is above the low band;
its factor is bounded by B while the other is bounded by A. -/
theorem physical_pair_factor_le {n k : ℕ}
    (hn : 3 ≤ n) (hnodd : n % 2 = 1)
    (hfirst : n ≤ orbit n k) (hsecond : n ≤ orbit n (k + 1)) :
    physicalMassFactor (orbit n k) * physicalMassFactor (orbit n (k + 1)) ≤
      pairedWindowFactor n := by
  have hnpos : 0 < n := by omega
  have hxA := physicalMassFactor_le_A hnpos hfirst
  have hyA := physicalMassFactor_le_A hnpos hsecond
  have hxpos := physicalMassFactor_pos (orbit_pos hnpos k)
  have hypos := physicalMassFactor_pos (orbit_pos hnpos (k + 1))
  unfold pairedWindowFactor
  by_cases hhigh : 4 * n - 2 < 3 * orbit n k
  · have hxB := physicalMassFactor_le_B hn hhigh
    calc
      _ ≤ highBandUpperB n * lowBandUpperA n :=
        mul_le_mul hxB hyA hypos.le (highBandUpperB_pos hn).le
      _ = _ := by ring
  · have hsep := orbit_low_band_not_consecutive hn hnodd k
    have hhighnext : 4 * n - 2 < 3 * orbit n (k + 1) := by
      by_contra hnot
      exact hsep ⟨⟨hfirst, by omega⟩, ⟨hsecond, by omega⟩⟩
    have hyB := physicalMassFactor_le_B hn hhighnext
    exact mul_le_mul hxA hyB hypos.le (lowBandUpperA_pos hnpos).le

/-- Paired cost envelope on a surviving physical prefix. No source
injectivity or condition on individual valuations is required. -/
theorem survival_paired_window_cost_envelope {n p m : ℕ}
    (hn : 3 ≤ n) (hnodd : n % 2 = 1)
    (hsurvive : ∀ j < 2 * m, n ≤ orbit n (p + j)) :
    (n : ℚ) + additiveCost n (p + 2 * m) ≤
      ((n : ℚ) + additiveCost n p) * pairedWindowFactor n ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hp := ih (fun j hj => hsurvive j (by omega))
      have hnpos : 0 < n := by omega
      have hx : n ≤ orbit n (p + 2 * m) := hsurvive (2 * m) (by omega)
      have hy : n ≤ orbit n ((p + 2 * m) + 1) := by
        have hs := hsurvive (2 * m + 1) (by omega)
        simpa only [Nat.add_assoc] using hs
      have hpair := physical_pair_factor_le hn hnodd hx hy
      have hzero := weighted_mass_succ_factor (n := n) (k := p + 2 * m) hnpos
      have hone := weighted_mass_succ_factor (n := n) (k := (p + 2 * m) + 1) hnpos
      have hindex : p + 2 * (m + 1) = ((p + 2 * m) + 1) + 1 := by omega
      calc
        (n : ℚ) + additiveCost n (p + 2 * (m + 1)) =
            ((n : ℚ) + additiveCost n (p + 2 * m)) *
              (physicalMassFactor (orbit n (p + 2 * m)) *
                physicalMassFactor (orbit n ((p + 2 * m) + 1))) := by
          rw [hindex, hone, hzero]
          ring
        _ ≤ ((n : ℚ) + additiveCost n (p + 2 * m)) * pairedWindowFactor n :=
          mul_le_mul_of_nonneg_left hpair (weighted_mass_pos hnpos).le
        _ ≤ (((n : ℚ) + additiveCost n p) * pairedWindowFactor n ^ m) *
            pairedWindowFactor n :=
          mul_le_mul_of_nonneg_right hp (pairedWindowFactor_pos hn).le
        _ = ((n : ℚ) + additiveCost n p) * pairedWindowFactor n ^ (m + 1) := by
          rw [pow_succ]
          ring

/-- A ratio exceeding the paired envelope forces an actual descent before
or at the window endpoint. It does not assume a surviving prefix. -/
theorem paired_window_descent {n p m : ℕ}
    (hn : 3 ≤ n) (hnodd : n % 2 = 1)
    (hforce : ((n : ℚ) + additiveCost n p) * pairedWindowFactor n ^ m <
      (n : ℚ) * ratio n (p + 2 * m)) :
    ∃ j ≤ 2 * m, orbit n (p + j) < n := by
  by_contra hnot
  have hsurvive : ∀ j ≤ 2 * m, n ≤ orbit n (p + j) := by
    intro j hj
    by_contra hx
    have hl : orbit n (p + j) < n := by omega
    exact hnot ⟨j, hj, hl⟩
  have hc := survival_paired_window_cost_envelope (p := p) (m := m) hn hnodd
    (fun j hj => hsurvive j (by omega))
  have hx : (n : ℚ) ≤ (orbit n (p + 2 * m) : ℚ) := by
    exact_mod_cast hsurvive (2 * m) le_rfl
  have hscaled := mul_le_mul_of_nonneg_left hx (ratio_pos n (p + 2 * m)).le
  have hid := weighted_identity n (p + 2 * m)
  change ratio n (p + 2 * m) * (orbit n (p + 2 * m) : ℚ) =
    (n : ℚ) + additiveCost n (p + 2 * m) at hid
  nlinarith

end CollatzBandExit

#print axioms CollatzBandExit.weighted_mass_succ_factor
#print axioms CollatzBandExit.physical_pair_factor_le
#print axioms CollatzBandExit.survival_paired_window_cost_envelope
#print axioms CollatzBandExit.paired_window_descent
