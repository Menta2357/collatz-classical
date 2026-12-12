import DescentBridge
import Dynamics

namespace CollatzBandExit

/-- Restarting the actual Syracuse orbit preserves every subsequent state. -/
theorem orbit_shift (n p h : ℕ) :
    orbit n (p + h) = orbit (orbit n p) h := by
  induction h with
  | zero => simp
  | succ h ih => simpa only [Nat.add_succ, orbit_succ] using congrArg step ih

/-- Restarting preserves the actual 2-adic valuations, not just a model law. -/
theorem valuation_shift (n p h : ℕ) :
    valuation n (p + h) = valuation (orbit n p) h := by
  simp only [valuation, orbit_shift]

theorem valuationSum_shift (n p h : ℕ) :
    valuationSum n (p + h) = valuationSum n p + valuationSum (orbit n p) h := by
  induction h with
  | zero => simp [valuationSum]
  | succ h ih =>
    change valuationSum n (p + h) + valuation n (p + h) =
      valuationSum n p + (valuationSum (orbit n p) h + valuation (orbit n p) h)
    rw [ih, valuation_shift]
    omega

/-- The exact ratio of a concatenated episode is the product of local ratios. -/
theorem ratio_shift (n p h : ℕ) :
    ratio n (p + h) = ratio n p * ratio (orbit n p) h := by
  simp only [ratio, valuationSum_shift, pow_add]
  ring

/-- Local affine costs must be rescaled by the complete preceding ratio.
This retains both the actual history and every additive `+1` contribution. -/
theorem additiveCost_shift (n p h : ℕ) :
    additiveCost n (p + h) =
      additiveCost n p + ratio n p * additiveCost (orbit n p) h := by
  have hglobal := weighted_identity n (p + h)
  have hprefix := weighted_identity n p
  have hlocal := weighted_identity (orbit n p) h
  change ratio n (p + h) * (orbit n (p + h) : ℚ) =
    (n : ℚ) + additiveCost n (p + h) at hglobal
  change ratio n p * (orbit n p : ℚ) =
    (n : ℚ) + additiveCost n p at hprefix
  change ratio (orbit n p) h * (orbit (orbit n p) h : ℚ) =
    (orbit n p : ℚ) + additiveCost (orbit n p) h at hlocal
  rw [ratio_shift, orbit_shift] at hglobal
  apply add_left_cancel (a := (n : ℚ))
  calc
    (n : ℚ) + additiveCost n (p + h) =
      ratio n p * ratio (orbit n p) h * (orbit (orbit n p) h : ℚ) := hglobal.symm
    _ = ratio n p * (ratio (orbit n p) h * (orbit (orbit n p) h : ℚ)) := by ring
    _ = ratio n p * ((orbit n p : ℚ) + additiveCost (orbit n p) h) := by rw [hlocal]
    _ = ratio n p * (orbit n p : ℚ) + ratio n p * additiveCost (orbit n p) h := by ring
    _ = (n : ℚ) + additiveCost n p + ratio n p * additiveCost (orbit n p) h := by
      rw [hprefix]
    _ = (n : ℚ) + (additiveCost n p + ratio n p * additiveCost (orbit n p) h) := by ring

/-- Composition of the descent margin keeps the *original* starting value
`n` as the comparison level, not the intermediate state `orbit n p`. -/
theorem margin_shift (n p h : ℕ) :
    margin n (p + h) = margin n p + ratio n p *
      ((n : ℚ) * (ratio (orbit n p) h - 1) - additiveCost (orbit n p) h) := by
  unfold margin
  rw [ratio_shift, additiveCost_shift]
  ring

end CollatzBandExit
