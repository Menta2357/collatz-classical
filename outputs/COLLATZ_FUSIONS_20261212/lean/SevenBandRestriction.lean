import LowBandSeparation
import PairedWindow

/-!
Seven-state temporal restriction at the original comparison level n.
The intermediate survival hypothesis in the two-step lemma is explicit.
No state injectivity, convergence, mixing or successful G corridor is used.
-/
namespace CollatzBandExit

/-- Two low states two returns apart, with their intermediate state surviving,
force the actual valuation word (1,2) and its complete affine identity. -/
theorem low_band_distance_two_word {n k : ℕ}
    (hn : 3 ≤ n) (hnodd : n % 2 = 1)
    (hfirst : lowBandAt n k)
    (hmiddle : n ≤ orbit n (k + 1))
    (hlast : lowBandAt n (k + 2)) :
    valuation n k = 1 ∧ valuation n (k + 1) = 2 ∧
      8 * orbit n (k + 2) = 9 * orbit n k + 5 := by
  have ha := (orbit_low_band_separation hn hnodd hfirst.1 hfirst.2 hmiddle).1
  have hf : 2 ^ valuation n k * orbit n (k + 1) = 3 * orbit n k + 1 := by
    simpa only [valuation, orbit_succ] using step_factor (orbit n k)
  have hfirststep : 2 * orbit n (k + 1) = 3 * orbit n k + 1 := by
    simpa only [ha, pow_one] using hf
  have hs : 2 ^ valuation n (k + 1) * orbit n (k + 2) =
      3 * orbit n (k + 1) + 1 := by
    have h := step_factor (orbit n (k + 1))
    simpa only [valuation, orbit_succ, Nat.add_assoc] using h
  have hapos := valuation_pos hnodd (k + 1)
  have hfirstupper : 3 * orbit n k + 2 ≤ 4 * n := by
    have := hfirst.2
    omega
  have hlastupper : 3 * orbit n (k + 2) + 2 ≤ 4 * n := by
    have := hlast.2
    omega
  have hb : valuation n (k + 1) = 2 := by
    by_contra hnot
    by_cases hone : valuation n (k + 1) = 1
    · have hsone : 2 * orbit n (k + 2) = 3 * orbit n (k + 1) + 1 := by
        simpa only [hone, pow_one] using hs
      have hstart := hfirst.1
      nlinarith
    · have hge : 3 ≤ valuation n (k + 1) := by omega
      have hpow : (8 : ℕ) ≤ 2 ^ valuation n (k + 1) := by
        have hp := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) hge
        norm_num at hp
        exact hp
      have hmul := Nat.mul_le_mul_right (orbit n (k + 2)) hpow
      have hscaled : 8 * orbit n (k + 2) ≤ 3 * orbit n (k + 1) + 1 := by
        nlinarith
      have hend := hlast.1
      nlinarith
  have hstwice : 4 * orbit n (k + 2) = 3 * orbit n (k + 1) + 1 := by
    simpa only [hb, show (2 : ℕ) ^ 2 = 4 by norm_num] using hs
  exact ⟨ha, hb, by nlinarith⟩

/-- Four alternating low states would force three expanding (1,2) pairs and
leave the band. Survival includes every intermediate state. -/
theorem no_four_alternating_low_states {n p : ℕ}
    (hn : 3 ≤ n) (hnodd : n % 2 = 1)
    (hsurvive : ∀ j < 7, n ≤ orbit n (p + j)) :
    ¬ (lowBandAt n p ∧ lowBandAt n (p + 2) ∧
      lowBandAt n (p + 4) ∧ lowBandAt n (p + 6)) := by
  rintro ⟨hzero, htwo, hfour, hsix⟩
  have h02 := low_band_distance_two_word hn hnodd hzero
    (hsurvive 1 (by decide)) htwo
  have h24 := low_band_distance_two_word (k := p + 2) hn hnodd htwo
    (by simpa only [Nat.add_assoc] using hsurvive 3 (by decide))
    (by simpa only [Nat.add_assoc] using hfour)
  have h46 := low_band_distance_two_word (k := p + 4) hn hnodd hfour
    (by simpa only [Nat.add_assoc] using hsurvive 5 (by decide))
    (by simpa only [Nat.add_assoc] using hsix)
  have he02 : 8 * orbit n (p + 2) = 9 * orbit n p + 5 := h02.2.2
  have he24 : 8 * orbit n (p + 4) = 9 * orbit n (p + 2) + 5 := by
    simpa only [Nat.add_assoc] using h24.2.2
  have he46 : 8 * orbit n (p + 6) = 9 * orbit n (p + 4) + 5 := by
    simpa only [Nat.add_assoc] using h46.2.2
  have hwhole : 512 * orbit n (p + 6) = 729 * orbit n p + 1085 := by
    nlinarith
  have hstart := hzero.1
  have hupper : 3 * orbit n (p + 6) + 2 ≤ 4 * n := by
    have := hsix.2
    omega
  nlinarith

/-- Pure finite zero/one combinatorics: no adjacent ones plus exclusion of
the only four-one pattern in seven positions bounds occupation by three. -/
theorem seven_indicator_sum_le_three (b : ℕ → ℕ)
    (hbound : ∀ j < 7, b j ≤ 1)
    (hpairs : ∀ j < 6, b j + b (j + 1) ≤ 1)
    (hpattern : ¬ (b 0 = 1 ∧ b 2 = 1 ∧ b 4 = 1 ∧ b 6 = 1)) :
    ∑ j ∈ Finset.range 7, b j ≤ 3 := by
  have hb0 := hbound 0 (by decide)
  have hb1 := hbound 1 (by decide)
  have hb2 := hbound 2 (by decide)
  have hb3 := hbound 3 (by decide)
  have hb4 := hbound 4 (by decide)
  have hb5 := hbound 5 (by decide)
  have hb6 := hbound 6 (by decide)
  have hp0 := hpairs 0 (by decide)
  have hp1 := hpairs 1 (by decide)
  have hp2 := hpairs 2 (by decide)
  have hp3 := hpairs 3 (by decide)
  have hp4 := hpairs 4 (by decide)
  have hp5 := hpairs 5 (by decide)
  norm_num at hp0 hp1 hp2 hp3 hp4 hp5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at *
  by_contra hnot
  apply hpattern
  omega

/-- Every seven-state surviving window has at most three low-band sources.
The terminal after these seven sources is unrestricted. -/
theorem orbit_seven_low_band_count_le_three {n p : ℕ}
    (hn : 3 ≤ n) (hnodd : n % 2 = 1)
    (hsurvive : ∀ j < 7, n ≤ orbit n (p + j)) :
    (∑ j ∈ Finset.range 7, if lowBandAt n (p + j) then 1 else 0) ≤ 3 := by
  classical
  apply seven_indicator_sum_le_three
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
  · rintro ⟨hzero, htwo, hfour, hsix⟩
    have hz : lowBandAt n p := by
      by_contra hnot
      simp [hnot] at hzero
    have ht : lowBandAt n (p + 2) := by
      by_contra hnot
      simp [hnot] at htwo
    have hf : lowBandAt n (p + 4) := by
      by_contra hnot
      simp [hnot] at hfour
    have hs : lowBandAt n (p + 6) := by
      by_contra hnot
      simp [hnot] at hsix
    exact no_four_alternating_low_states hn hnodd hsurvive ⟨hz, ht, hf, hs⟩

/-- Pure combinatorics for arbitrary window lengths. The exact natural bound
(3*M+6)/7 is ceil(3*M/7), retaining the short-window boundary correction. -/
theorem seven_block_indicator_sum_le (b : ℕ → ℕ) (M : ℕ)
    (hbound : ∀ j < M, b j ≤ 1)
    (hpairs : ∀ j, j + 1 < M → b j + b (j + 1) ≤ 1)
    (hseven : ∀ a, a + 7 ≤ M → (∑ j ∈ Finset.range 7, b (a + j)) ≤ 3) :
    (∑ j ∈ Finset.range M, b j) ≤ (3 * M + 6) / 7 := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
      by_cases hsmall : M < 7
      · have hshort := nonadjacent_indicator_sum_le b M hbound hpairs
        omega
      · let k := M - 7
        have hk : k < M := by dsimp [k]; omega
        have hlen : M = k + 7 := by dsimp [k]; omega
        have hprefix := ih k hk
          (fun j hj => hbound j (by omega))
          (fun j hj => hpairs j (by omega))
          (fun a ha => hseven a (by omega))
        have htail := hseven k (by omega)
        rw [hlen, Finset.sum_range_add]
        omega

/-- The original-seed low-band occupation is at most ceil(3*M/7) throughout
a surviving physical window. No source injectivity is needed. -/
theorem orbit_low_band_count_le_three_sevenths {n p M : ℕ}
    (hn : 3 ≤ n) (hnodd : n % 2 = 1)
    (hsurvive : ∀ j < M, n ≤ orbit n (p + j)) :
    (∑ j ∈ Finset.range M, if lowBandAt n (p + j) then 1 else 0) ≤
      (3 * M + 6) / 7 := by
  classical
  apply seven_block_indicator_sum_le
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
  · intro a ha
    have hlocal := orbit_seven_low_band_count_le_three (p := p + a) hn hnodd
      (fun j hj => by
        have hs := hsurvive (a + j) (by omega)
        simpa only [Nat.add_assoc] using hs)
    simpa only [Nat.add_assoc] using hlocal

end CollatzBandExit

#print axioms CollatzBandExit.low_band_distance_two_word
#print axioms CollatzBandExit.no_four_alternating_low_states
#print axioms CollatzBandExit.seven_indicator_sum_le_three
#print axioms CollatzBandExit.orbit_seven_low_band_count_le_three
#print axioms CollatzBandExit.seven_block_indicator_sum_le
#print axioms CollatzBandExit.orbit_low_band_count_le_three_sevenths
