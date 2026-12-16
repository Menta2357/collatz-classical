import RunRecovery

/-!
A dyadic checkpoint guard yields an actual coalescing source.  The prefix
of valuation-two returns and the final valuation are exact.  The source
comparison retains the original seed and, in its historical form, the
complete cost accumulated before the checkpoint.

This is a general local bridge.  It does not assert an E5 entrance or
reentry, occurrence of the dyadic shape, or universal convergence.
-/

namespace CollatzBandExit

private theorem dyadic_step_sixteen (t : ℕ) :
    step (16 * t + 1) = 12 * t + 1 := by
  apply step_eq_of_odd_factor (k := 2)
  · ring
  · omega

private theorem dyadic_valuation_sixteen (t : ℕ) :
    padicValNat 2 (3 * (16 * t + 1) + 1) = 2 := by
  have hf : 3 * (16 * t + 1) + 1 = 2 ^ 2 * (12 * t + 1) := by ring
  have hqv : padicValNat 2 (12 * t + 1) = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro hd
    have hm := Nat.mod_eq_zero_of_dvd hd
    omega
  rw [hf, padicValNat.mul (by norm_num) (by omega),
    padicValNat.prime_pow, hqv]

private theorem dyadic_prefix_factor {k i q : ℕ} (hi : i < k) :
    1 + 4 ^ (k + 1 - i) * 3 ^ i * q =
      16 * (4 ^ (k - (i + 1)) * 3 ^ i * q) + 1 := by
  have he : k + 1 - i = (k - (i + 1)) + 2 := by omega
  rw [he, pow_add]
  norm_num
  ring

/-- A real prefix with exactly the stated valuation-two transitions.
The prefix formula itself does not need the terminal cofactor to be odd. -/
theorem dyadic_two_prefix {x k q : ℕ}
    (hx : x = 1 + 4 ^ (k + 1) * q) :
    ∀ i : ℕ, i ≤ k →
      orbit x i = 1 + 4 ^ (k + 1 - i) * 3 ^ i * q := by
  intro i
  induction i with
  | zero =>
    intro _
    simpa using hx
  | succ i ih =>
    intro hi
    have hp := ih (by omega)
    have hcur : orbit x i =
        16 * (4 ^ (k - (i + 1)) * 3 ^ i * q) + 1 :=
      hp.trans (dyadic_prefix_factor (by omega))
    rw [orbit_succ, hcur, dyadic_step_sixteen]
    have he : k + 1 - (i + 1) = (k - (i + 1)) + 1 := by omega
    rw [he, pow_succ, pow_succ]
    ring

theorem dyadic_two_valuation {x k q : ℕ}
    (hx : x = 1 + 4 ^ (k + 1) * q) {i : ℕ} (hi : i < k) :
    valuation x i = 2 := by
  have hp := dyadic_two_prefix hx i (by omega)
  have hcur : orbit x i =
      16 * (4 ^ (k - (i + 1)) * 3 ^ i * q) + 1 :=
    hp.trans (dyadic_prefix_factor hi)
  unfold valuation
  rw [hcur]
  exact dyadic_valuation_sixteen _

theorem dyadic_two_endpoint {x k q : ℕ}
    (hx : x = 1 + 4 ^ (k + 1) * q) :
    orbit x k = 4 * (3 ^ k * q) + 1 := by
  have hp := dyadic_two_prefix hx k (by omega)
  have he : k + 1 - k = 1 := by omega
  rw [he, pow_one] at hp
  simpa [Nat.mul_assoc, Nat.add_comm] using hp

/-- Exact terminal valuation; the last return is not replaced by another two. -/
theorem dyadic_coalescence_terminal_valuation (m : ℕ) :
    padicValNat 2 (3 * (4 * m + 1) + 1) =
      2 + padicValNat 2 (3 * m + 1) := by
  have hf : 3 * (4 * m + 1) + 1 = 2 ^ 2 * (3 * m + 1) := by ring
  rw [hf, padicValNat.mul (by norm_num) (by omega), padicValNat.prime_pow]

/-- The familiar fibre identity, valid for the core map.  The physical
source theorem below separately certifies an odd, positive source. -/
theorem dyadic_coalescence_step (m : ℕ) :
    step (4 * m + 1) = step m := by
  apply step_eq_of_odd_factor (k := 2 + padicValNat 2 (3 * m + 1))
  · have hf := step_factor m
    rw [pow_add]
    norm_num
    nlinarith
  · exact step_odd m

theorem dyadic_coalescence_local {x k q : ℕ}
    (hx : x = 1 + 4 ^ (k + 1) * q) :
    orbit x (k + 1) = step (3 ^ k * q) := by
  rw [orbit_succ, dyadic_two_endpoint hx, dyadic_coalescence_step]

/-- The encounter remains on the orbit of the original seed and uses the
full accelerated clock p+k+1. -/
theorem dyadic_coalescence_real {n p k q : ℕ}
    (hx : orbit n p = 1 + 4 ^ (k + 1) * q) :
    orbit n (p + k + 1) = step (3 ^ k * q) := by
  rw [show p + k + 1 = p + (k + 1) by omega, orbit_shift]
  exact dyadic_coalescence_local hx

theorem dyadic_source_lt_of_height_guard {x n k q : ℕ}
    (hx : x = 1 + 4 ^ (k + 1) * q)
    (hheight : 3 ^ k * (x - 1) < 4 ^ (k + 1) * n) :
    3 ^ k * q < n := by
  have hsub : x - 1 = 4 ^ (k + 1) * q := by omega
  rw [hsub] at hheight
  have hm : 4 ^ (k + 1) * (3 ^ k * q) < 4 ^ (k + 1) * n := by
    nlinarith
  exact Nat.lt_of_mul_lt_mul_left hm

/-- The old cost and ratio are preserved explicitly.  The historical
guard is a sufficient source comparison, not an occurrence theorem. -/
theorem dyadic_source_lt_of_historical_guard {n p k q : ℕ}
    (hx : orbit n p = 1 + 4 ^ (k + 1) * q)
    (hhistory : (3 : ℚ) ^ k *
        ((n : ℚ) + additiveCost n p - ratio n p) <
      (4 : ℚ) ^ (k + 1) * (n : ℚ) * ratio n p) :
    3 ^ k * q < n := by
  have hid := weighted_identity n p
  change ratio n p * (orbit n p : ℚ) = (n : ℚ) + additiveCost n p at hid
  have hshape : (orbit n p : ℚ) = 1 + (4 : ℚ) ^ (k + 1) * (q : ℚ) := by
    exact_mod_cast hx
  have hh : ((3 : ℚ) ^ k * ((4 : ℚ) ^ (k + 1) * (q : ℚ))) * ratio n p <
      ((4 : ℚ) ^ (k + 1) * (n : ℚ)) * ratio n p := by
    calc
      _ = (3 : ℚ) ^ k * ((n : ℚ) + additiveCost n p - ratio n p) := by
        rw [← hid, hshape]
        ring
      _ < _ := hhistory
  have hu := (mul_lt_mul_right (ratio_pos n p)).mp hh
  have hs : (4 : ℚ) ^ (k + 1) * ((3 : ℚ) ^ k * (q : ℚ)) <
      (4 : ℚ) ^ (k + 1) * (n : ℚ) := by
    nlinarith
  have hsmall := (mul_lt_mul_left (by positivity : 0 < (4 : ℚ) ^ (k + 1))).mp hs
  exact_mod_cast hsmall

/-- A fully physical smaller source, with the original seed in the guard.
No assertion about the convergence of that source is imported here. -/
theorem dyadic_coalescence_with_smaller_source {n p k q : ℕ}
    (hx : orbit n p = 1 + 4 ^ (k + 1) * q)
    (hqpos : 0 < q) (hqodd : q % 2 = 1)
    (hheight : 3 ^ k * (orbit n p - 1) < 4 ^ (k + 1) * n) :
    0 < 3 ^ k * q ∧ (3 ^ k * q) % 2 = 1 ∧ 3 ^ k * q < n ∧
      orbit n (p + k + 1) = step (3 ^ k * q) := by
  refine ⟨mul_pos (by positivity) hqpos, ?_,
    dyadic_source_lt_of_height_guard hx hheight, dyadic_coalescence_real hx⟩
  simp [Nat.mul_mod, Nat.pow_mod, hqodd]

theorem dyadic_historical_coalescence_with_smaller_source {n p k q : ℕ}
    (hx : orbit n p = 1 + 4 ^ (k + 1) * q)
    (hqpos : 0 < q) (hqodd : q % 2 = 1)
    (hhistory : (3 : ℚ) ^ k *
        ((n : ℚ) + additiveCost n p - ratio n p) <
      (4 : ℚ) ^ (k + 1) * (n : ℚ) * ratio n p) :
    0 < 3 ^ k * q ∧ (3 ^ k * q) % 2 = 1 ∧ 3 ^ k * q < n ∧
      orbit n (p + k + 1) = step (3 ^ k * q) := by
  refine ⟨mul_pos (by positivity) hqpos, ?_,
    dyadic_source_lt_of_historical_guard hx hhistory, dyadic_coalescence_real hx⟩
  simp [Nat.mul_mod, Nat.pow_mod, hqodd]

end CollatzBandExit

-- NO_GLOBAL_COLLATZ_CLAIM; NO_DENSITY_THEOREM; NO_RHO_CERTIFICATE;
-- NO_ALMOST_ALL. No E5 coverage or guard occurrence is asserted.
