import Dynamics

/-!
Physical separation in the low band at the ORIGINAL comparison level n.
The integer condition 3*x <= 4*n-2 avoids rounded real bounds.  No mixing,
convergence, state nonrepetition or activation of a macro guard is assumed.
-/
namespace CollatzBandExit

/-- A surviving low-band source must have valuation one and its next state
is strictly above the low band. -/
theorem low_band_separation {n v : ℕ}
    (hn : 3 ≤ n) (hvodd : v % 2 = 1)
    (hentry : n ≤ v) (hlow : 3 * v ≤ 4 * n - 2)
    (hsurvive : n ≤ step v) :
    valuation v 0 = 1 ∧ 4 * n - 2 < 3 * step v := by
  have hapos := valuation_pos hvodd 0
  have hf : 2 ^ valuation v 0 * step v = 3 * v + 1 := by
    simpa only [valuation, orbit_zero] using step_factor v
  have ha : valuation v 0 = 1 := by
    by_contra hnot
    have hge : 2 ≤ valuation v 0 := by omega
    have hpow : (4 : ℕ) ≤ 2 ^ valuation v 0 := by
      have hp := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) hge
      norm_num at hp
      exact hp
    have hprod : 4 * n ≤ 2 ^ valuation v 0 * step v :=
      Nat.mul_le_mul hpow hsurvive
    omega
  have hstep : 2 * step v = 3 * v + 1 := by
    simpa only [ha, pow_one] using hf
  exact ⟨ha, by omega⟩

/-- Consecutive membership in this integer low band is impossible. A next
state below n is outside the band and requires no global survival premise. -/
theorem low_band_not_consecutive {n v : ℕ}
    (hn : 3 ≤ n) (hvodd : v % 2 = 1)
    (hentry : n ≤ v) (hlow : 3 * v ≤ 4 * n - 2) :
    ¬ (n ≤ step v ∧ 3 * step v ≤ 4 * n - 2) := by
  rintro ⟨hsurvive, hnext⟩
  have hsep := (low_band_separation hn hvodd hentry hlow hsurvive).2
  omega

/-- The original seed n is retained when the source is a later orbit state. -/
theorem orbit_low_band_separation {n k : ℕ}
    (hn : 3 ≤ n) (hnodd : n % 2 = 1)
    (hentry : n ≤ orbit n k)
    (hlow : 3 * orbit n k ≤ 4 * n - 2)
    (hsurvive : n ≤ orbit n (k + 1)) :
    valuation n k = 1 ∧ 4 * n - 2 < 3 * orbit n (k + 1) := by
  have hsep := low_band_separation hn (orbit_odd hnodd k) hentry hlow
    (show n ≤ step (orbit n k) by simpa only [orbit_succ] using hsurvive)
  constructor
  · simpa only [valuation, orbit_zero] using hsep.1
  · simpa only [orbit_succ] using hsep.2

def lowBandAt (n k : ℕ) : Prop :=
  n ≤ orbit n k ∧ 3 * orbit n k ≤ 4 * n - 2

instance lowBandAt_decidable (n k : ℕ) : Decidable (lowBandAt n k) := by
  unfold lowBandAt
  infer_instance

theorem orbit_low_band_not_consecutive {n : ℕ}
    (hn : 3 ≤ n) (hnodd : n % 2 = 1) (k : ℕ) :
    ¬ (lowBandAt n k ∧ lowBandAt n (k + 1)) := by
  rintro ⟨hcurrent, hnext⟩
  exact low_band_not_consecutive hn (orbit_odd hnodd k)
    hcurrent.1 hcurrent.2 (by simpa only [orbit_succ] using hnext)

/-- Generic finite occupation bound for natural zero/one indicators with no
adjacent ones. It has no dynamics or state nonrepetition hypothesis. -/
theorem nonadjacent_indicator_sum_le (b : ℕ → ℕ) (m : ℕ)
    (hbound : ∀ j < m, b j ≤ 1)
    (hpairs : ∀ j, j + 1 < m → b j + b (j + 1) ≤ 1) :
    ∑ j ∈ Finset.range m, b j ≤ (m + 1) / 2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
      cases m with
      | zero => simp
      | succ k =>
          cases k with
          | zero => simpa using hbound 0 (by omega)
          | succ k =>
              have hk := ih k (by omega)
                (fun j hj => hbound j (by omega))
                (fun j hj => hpairs j (by omega))
              have hlast := hpairs k (by omega)
              simp only [Finset.sum_range_succ]
              omega

/-- Every m-state window, including reentries, contains at most ceil(m/2)
low-band states. All levels refer to the original seed n. -/
theorem orbit_low_band_indicator_count_le {n : ℕ}
    (hn : 3 ≤ n) (hnodd : n % 2 = 1) (p m : ℕ) :
    (∑ j ∈ Finset.range m, if lowBandAt n (p + j) then 1 else 0) ≤ (m + 1) / 2 := by
  classical
  apply nonadjacent_indicator_sum_le
  · intro j hj
    split_ifs <;> omega
  · intro j hj
    have hsep := orbit_low_band_not_consecutive hn hnodd (p + j)
    have hindex : p + (j + 1) = (p + j) + 1 := by omega
    rw [hindex]
    split_ifs with hleft hright hright
    · exact False.elim (hsep ⟨hleft, hright⟩)
    · omega
    · omega
    · omega

end CollatzBandExit

#print axioms CollatzBandExit.low_band_separation
#print axioms CollatzBandExit.low_band_not_consecutive
#print axioms CollatzBandExit.orbit_low_band_separation
#print axioms CollatzBandExit.orbit_low_band_not_consecutive
#print axioms CollatzBandExit.nonadjacent_indicator_sum_le
#print axioms CollatzBandExit.orbit_low_band_indicator_count_le
