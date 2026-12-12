import EpisodeComposition

set_option Elab.async false

namespace CollatzBandExit

/-- An explicit physical word, not an assertion of first-return coverage. -/
def lowValleyWord (n q r s : ℕ) : Prop :=
  1 ≤ r ∧ valuation n q = 1 ∧
    (∀ i < r, valuation n (q + 1 + i) = 2) ∧
    (∀ i < s, valuation n (q + 1 + r + i) = 1)

/-- The historical H5 scale retains the original seed and the old cost. -/
def exteriorH5 (n k : ℕ) : ℚ :=
  (n : ℚ) + additiveCost n k + 5 * ratio n k

/-- SIGNED change in H5. It is not another contribution to C. -/
def exteriorCharge (n q h : ℕ) : ℚ := exteriorH5 n (q + h) - exteriorH5 n q

def lowValleyCap (n x s : ℕ) : ℚ :=
  2 * (3 * (x : ℚ) - 1) / (3 * ((n : ℚ) - 1)) *
    (1 + 2 * (2 / 3 : ℚ) ^ s) - 16 / 3

theorem exteriorH5_identity (n k : ℕ) :
    exteriorH5 n k = ratio n k * ((orbit n k : ℚ) + 5) := by
  have h := weighted_identity n k
  change ratio n k * (orbit n k : ℚ) = (n : ℚ) + additiveCost n k at h
  unfold exteriorH5
  nlinarith

theorem exteriorCharge_historical (n q h : ℕ) :
    exteriorCharge n q h = additiveCost n (q + h) - additiveCost n q +
      5 * (ratio n (q + h) - ratio n q) := by
  unfold exteriorCharge exteriorH5
  ring

private theorem constant_valuation_ratio (n p h a : ℕ)
    (hv : ∀ i < h, valuation n (p + i) = a) :
    ratio n (p + h) = ratio n p * ((2 : ℚ) ^ a / 3) ^ h := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hi := ih (fun i hi => hv i (by omega))
    have he : p + (h + 1) = (p + h) + 1 := by omega
    rw [he, ratio_succ, hv h (by omega), hi, pow_succ]
    ring

private theorem consecutive_twos_shift (n p h : ℕ)
    (hv : ∀ i < h, valuation n (p + i) = 2) :
    (4 / 3 : ℚ) ^ h * ((orbit n (p + h) : ℚ) - 1) =
      (orbit n p : ℚ) - 1 := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hi := ih (fun i hi => hv i (by omega))
    have hf := orbit_factor n (p + h)
    rw [hv h (by omega)] at hf
    norm_num at hf
    change 4 * (orbit n ((p + h) + 1) : ℚ) =
      3 * (orbit n (p + h) : ℚ) + 1 at hf
    have hs : (4 / 3 : ℚ) * ((orbit n ((p + h) + 1) : ℚ) - 1) =
        (orbit n (p + h) : ℚ) - 1 := by linarith
    rw [show p + (h + 1) = (p + h) + 1 by omega, pow_succ]
    calc
      _ = (4 / 3 : ℚ) ^ h *
          ((4 / 3 : ℚ) * ((orbit n ((p + h) + 1) : ℚ) - 1)) := by ring
      _ = _ := by rw [hs, hi]

private theorem consecutive_ones_shift (n p h : ℕ)
    (hv : ∀ i < h, valuation n (p + i) = 1) :
    (2 / 3 : ℚ) ^ h * ((orbit n (p + h) : ℚ) + 1) =
      (orbit n p : ℚ) + 1 := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hi := ih (fun i hi => hv i (by omega))
    have hf := orbit_factor n (p + h)
    rw [hv h (by omega)] at hf
    norm_num at hf
    change 2 * (orbit n ((p + h) + 1) : ℚ) =
      3 * (orbit n (p + h) : ℚ) + 1 at hf
    have hs : (2 / 3 : ℚ) * ((orbit n ((p + h) + 1) : ℚ) + 1) =
        (orbit n (p + h) : ℚ) + 1 := by linarith
    rw [show p + (h + 1) = (p + h) + 1 by omega, pow_succ]
    calc
      _ = (2 / 3 : ℚ) ^ h *
          ((2 / 3 : ℚ) * ((orbit n ((p + h) + 1) : ℚ) + 1)) := by ring
      _ = _ := by rw [hs, hi]

theorem low_valley_physical_shift {n q r s : ℕ} (hw : lowValleyWord n q r s) :
    (4 / 3 : ℚ) ^ r * ((orbit n (q + 1 + r) : ℚ) - 1) =
      (3 * (orbit n q : ℚ) - 1) / 2 := by
  have h := consecutive_twos_shift n (q + 1) r hw.2.2.1
  have hf := orbit_factor n q
  rw [hw.2.1] at hf
  norm_num at hf
  change 2 * (orbit n (q + 1) : ℚ) = 3 * (orbit n q : ℚ) + 1 at hf
  linarith

theorem low_valley_charge_exact {n q r s : ℕ} (hw : lowValleyWord n q r s) :
    exteriorCharge n q (1 + r + s) = ratio n q *
      ((4 / 3 : ℚ) ^ (r + 1) * (1 + 2 * (2 / 3 : ℚ) ^ s) - 16 / 3) := by
  have hz := low_valley_physical_shift hw
  have hy := consecutive_ones_shift n (q + 1 + r) s hw.2.2.2
  have hfirst : ratio n (q + 1) = (2 / 3 : ℚ) * ratio n q := by
    rw [ratio_succ, hw.2.1]
    norm_num
  have htwos := constant_valuation_ratio n (q + 1) r 2 hw.2.2.1
  have hones := constant_valuation_ratio n (q + 1 + r) s 1 hw.2.2.2
  norm_num at htwos hones
  have hr : ratio n (q + 1 + r + s) = ratio n q *
      ((2 / 3 : ℚ) * (4 / 3 : ℚ) ^ r * (2 / 3 : ℚ) ^ s) := by
    rw [hones, htwos, hfirst]
    ring
  have ha : ((2 / 3 : ℚ) * (4 / 3 : ℚ) ^ r * (2 / 3 : ℚ) ^ s) *
      ((orbit n (q + 1 + r + s) : ℚ) + 5) - ((orbit n q : ℚ) + 5) =
      (4 / 3 : ℚ) ^ (r + 1) * (1 + 2 * (2 / 3 : ℚ) ^ s) - 16 / 3 := by
    calc
      _ = (2 / 3 : ℚ) * (4 / 3 : ℚ) ^ r *
            ((2 / 3 : ℚ) ^ s * ((orbit n (q + 1 + r + s) : ℚ) + 1)) +
          (8 / 3 : ℚ) * (4 / 3 : ℚ) ^ r * (2 / 3 : ℚ) ^ s -
          (orbit n q : ℚ) - 5 := by ring
      _ = (2 / 3 : ℚ) * (4 / 3 : ℚ) ^ r *
            ((orbit n (q + 1 + r) : ℚ) + 1) +
          (8 / 3 : ℚ) * (4 / 3 : ℚ) ^ r * (2 / 3 : ℚ) ^ s -
          (orbit n q : ℚ) - 5 := by rw [hy]
      _ = (2 / 3 : ℚ) * ((4 / 3 : ℚ) ^ r *
            ((orbit n (q + 1 + r) : ℚ) - 1)) +
          (4 / 3 : ℚ) * (4 / 3 : ℚ) ^ r +
          (8 / 3 : ℚ) * (4 / 3 : ℚ) ^ r * (2 / 3 : ℚ) ^ s -
          (orbit n q : ℚ) - 5 := by ring
      _ = _ := by rw [hz, pow_succ]; ring
  unfold exteriorCharge
  rw [exteriorH5_identity, exteriorH5_identity,
    show q + (1 + r + s) = q + 1 + r + s by omega, hr]
  calc
    _ = ratio n q *
        ((((2 / 3 : ℚ) * (4 / 3 : ℚ) ^ r * (2 / 3 : ℚ) ^ s) *
          ((orbit n (q + 1 + r + s) : ℚ) + 5)) -
          ((orbit n q : ℚ) + 5)) := by ring
    _ = _ := by rw [ha]

/-- The cap is valid only under survival at the actual valley. It may be
negative and is never truncated to a nonnegative charge. -/
theorem low_valley_charge_cap {n q r s : ℕ} (hn : 1 < n)
    (hw : lowValleyWord n q r s) (hsurvive : n ≤ orbit n (q + 1 + r)) :
    exteriorCharge n q (1 + r + s) ≤ ratio n q * lowValleyCap n (orbit n q) s := by
  have hnq : (1 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hs : (n : ℚ) ≤ (orbit n (q + 1 + r) : ℚ) := by exact_mod_cast hsurvive
  have hz := low_valley_physical_shift hw
  have hpow : (0 : ℚ) ≤ (4 / 3 : ℚ) ^ r := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hs hpow
  have hden : (0 : ℚ) < 3 * ((n : ℚ) - 1) := by linarith
  have hp : (4 / 3 : ℚ) ^ (r + 1) ≤
      2 * (3 * (orbit n q : ℚ) - 1) / (3 * ((n : ℚ) - 1)) := by
    apply (le_div_iff₀ hden).mpr
    rw [pow_succ]
    nlinarith
  have hfactor : (0 : ℚ) ≤ 1 + 2 * (2 / 3 : ℚ) ^ s := by positivity
  have hh := mul_le_mul_of_nonneg_right hp hfactor
  rw [low_valley_charge_exact hw]
  apply mul_le_mul_of_nonneg_left _ (ratio_pos n q).le
  unfold lowValleyCap
  linarith

/-- Exceeding the guarded cap detects an actual interior descent, even
when a later reentry has risen above the original seed again. -/
theorem low_valley_cap_excess_descent {n q r s : ℕ} (hn : 1 < n)
    (hw : lowValleyWord n q r s)
    (hexcess : ratio n q * lowValleyCap n (orbit n q) s <
      exteriorCharge n q (1 + r + s)) :
    orbit n (q + 1 + r) < n ∧ 0 < margin n (q + 1 + r) := by
  have hd : orbit n (q + 1 + r) < n := by
    by_contra hnot
    have hc := low_valley_charge_cap hn hw (by omega)
    linarith
  exact ⟨hd, (descent_iff_margin_pos n _).mp hd⟩

/-- Componentwise finite caps retain EVERY unbounded/high-alphabet charge.
No completeness or disjointness of an orbital partition is asserted here. -/
theorem mixed_signed_charge_sum_le {ι : Type*} (S : Finset ι)
    (low : ι → Prop) [DecidablePred low] (charge cap : ι → ℚ)
    (hc : ∀ i ∈ S, low i → charge i ≤ cap i) :
    (∑ i ∈ S, charge i) ≤ ∑ i ∈ S, if low i then cap i else charge i := by
  apply Finset.sum_le_sum
  intro i hi
  by_cases hl : low i
  · simpa only [hl, ite_true] using hc i hi hl
  · simp only [hl, ite_false, le_refl]

end CollatzBandExit
