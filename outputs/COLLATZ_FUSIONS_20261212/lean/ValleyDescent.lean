import ExitDelay

/-!
An entry divisibility guard forces the actual word `1,2^t` and its valley.
The descent comparison and the final additive budget retain the ORIGINAL n
and its historical checkpoint q. No future reentry, G corridor, frequency,
minimal-real-threshold existence, or universal activation is assumed.
-/

set_option Elab.async false

namespace CollatzBandExit

private theorem valley_step_eight (v : ℕ) : step (8 * v + 1) = 6 * v + 1 := by
  apply step_eq_of_odd_factor (k := 2)
  · ring
  · omega

private theorem valley_first_return {x t u : ℕ}
    (hx : 3 * x = 1 + 4 ^ (t + 1) * u) :
    orbit x 1 = 1 + 2 * 4 ^ t * u := by
  apply step_eq_of_odd_factor (k := 1)
  · rw [pow_succ] at hx
    norm_num
    nlinarith
  · simp [Nat.add_mod, Nat.mul_mod]

private theorem valley_first_valuation {x t u : ℕ}
    (hx : 3 * x = 1 + 4 ^ (t + 1) * u) : valuation x 0 = 1 := by
  have hf : 3 * x + 1 = 2 ^ 1 * (1 + 2 * 4 ^ t * u) := by
    rw [pow_succ] at hx
    norm_num
    nlinarith
  have ho : (1 + 2 * 4 ^ t * u) % 2 = 1 := by
    simp [Nat.add_mod, Nat.mul_mod]
  have hv : padicValNat 2 (1 + 2 * 4 ^ t * u) = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro hd
    have hm := Nat.mod_eq_zero_of_dvd hd
    omega
  change padicValNat 2 (3 * x + 1) = 1
  rw [hf, padicValNat.mul (by positivity) (by positivity),
    padicValNat.prime_pow, hv, Nat.add_zero]

/-- Literal states of the forced prefix. The cofactor u need not be odd:
extra divisibility only allows the valuation-two prefix to continue longer. -/
theorem valley_prefix_of_entry_factor {x t u : ℕ}
    (hx : 3 * x = 1 + 4 ^ (t + 1) * u) :
    ∀ j : ℕ, j ≤ t →
      orbit x (1 + j) = 1 + 2 * 4 ^ (t - j) * 3 ^ j * u := by
  intro j
  induction j with
  | zero =>
    intro _
    simpa only [Nat.add_zero, Nat.sub_zero, pow_zero, mul_one] using valley_first_return hx
  | succ j ih =>
    intro hj
    have hp := ih (by omega)
    have he : t - j = (t - (j + 1)) + 1 := by omega
    have hcur : orbit x (1 + j) = 8 * (4 ^ (t - (j + 1)) * 3 ^ j * u) + 1 := by
      rw [hp, he, pow_succ]
      ring
    rw [show 1 + (j + 1) = (1 + j) + 1 by omega, orbit_succ, hcur, valley_step_eight]
    rw [pow_succ]
    ring

/-- The valuation word is certified on the actual orbit, not inferred
from an accidental equality of endpoints. -/
theorem valley_word_of_entry_factor {x t u : ℕ}
    (hx : 3 * x = 1 + 4 ^ (t + 1) * u) :
    valuation x 0 = 1 ∧ ∀ j < t, valuation x (1 + j) = 2 := by
  refine ⟨valley_first_valuation hx, ?_⟩
  intro j hj
  have hp := valley_prefix_of_entry_factor hx j (by omega)
  have he : t - j = (t - (j + 1)) + 1 := by omega
  have hcur : orbit x (1 + j) = 8 * (4 ^ (t - (j + 1)) * 3 ^ j * u) + 1 := by
    rw [hp, he, pow_succ]
    ring
  have hm : orbit x (1 + j) % 8 = 1 := by
    rw [hcur]
    simp [Nat.add_mod, Nat.mul_mod]
  exact valuation_eq_two_of_mod_eight hm

/-- The integer valley identity, with all natural subtractions justified
by the exact state and entry identities. -/
theorem valley_identity_of_entry_factor {x t u j : ℕ}
    (hx : 3 * x = 1 + 4 ^ (t + 1) * u) (hj : j ≤ t) :
    2 * 4 ^ j * (orbit x (1 + j) - 1) = 3 ^ j * (3 * x - 1) := by
  have hp := valley_prefix_of_entry_factor hx j hj
  have hs : orbit x (1 + j) - 1 = 2 * 4 ^ (t - j) * 3 ^ j * u := by omega
  have hxsub : 3 * x - 1 = 4 ^ (t + 1) * u := by omega
  have hpow : 4 ^ j * 4 ^ (t - j) = 4 ^ t := by
    rw [← pow_add, show j + (t - j) = t by omega]
  rw [hs, hxsub]
  calc
    2 * 4 ^ j * (2 * 4 ^ (t - j) * 3 ^ j * u) =
        (4 ^ j * 4 ^ (t - j)) * 4 * 3 ^ j * u := by ring
    _ = 4 ^ t * 4 * 3 ^ j * u := by rw [hpow]
    _ = 3 ^ j * (4 ^ (t + 1) * u) := by rw [pow_succ]; ring

/-- A strict arithmetic entry budget forces descent at its explicit
intermediate valley. No reentry after that valley is required. -/
theorem valley_descent_of_entry_factor {x n t u : ℕ}
    (hn : 1 < n) (hx : 3 * x = 1 + 4 ^ (t + 1) * u)
    (hbudget : 3 ^ t * (3 * x - 1) < 2 * 4 ^ t * (n - 1)) :
    orbit x (1 + t) < n := by
  have hi := valley_identity_of_entry_factor hx (j := t) (by omega)
  have hp : 2 * 4 ^ t * (orbit x (1 + t) - 1) < 2 * 4 ^ t * (n - 1) := by
    rw [hi]
    exact hbudget
  have hs : orbit x (1 + t) - 1 < n - 1 := Nat.lt_of_mul_lt_mul_left hp
  have hz := valley_prefix_of_entry_factor hx t (by omega)
  omega

private theorem valley_factor_of_entry_dvd {x t : ℕ} (hxpos : 0 < x)
    (hd : 4 ^ (t + 1) ∣ 3 * x - 1) :
    ∃ u : ℕ, 0 < u ∧ 3 * x = 1 + 4 ^ (t + 1) * u := by
  obtain ⟨u, hu⟩ := hd
  refine ⟨u, ?_, ?_⟩
  · by_contra hnot
    have hz : u = 0 := by omega
    rw [hz, mul_zero] at hu
    omega
  · omega

/-- Direct physical-word and integer-valley contract from the entry divisor.
This exposes the actual valuation guarantees without requiring a caller to
reconstruct the positive cofactor or assume a later first reentry. -/
theorem valley_physical_prefix_of_entry_dvd {x t : ℕ} (hxpos : 0 < x)
    (hd : 4 ^ (t + 1) ∣ 3 * x - 1) :
    (valuation x 0 = 1 ∧ ∀ j < t, valuation x (1 + j) = 2) ∧
      ∀ j ≤ t, 2 * 4 ^ j * (orbit x (1 + j) - 1) = 3 ^ j * (3 * x - 1) := by
  obtain ⟨u, _hupos, hx⟩ := valley_factor_of_entry_dvd hxpos hd
  refine ⟨valley_word_of_entry_factor hx, ?_⟩
  intro j hj
  exact valley_identity_of_entry_factor hx hj

/-- Divisibility is an input-state guard. Positivity prevents truncated
subtraction at x=0 from creating a spurious factorization. -/
theorem valley_descent_of_entry_dvd {x n t : ℕ}
    (hn : 1 < n) (hxpos : 0 < x)
    (hd : 4 ^ (t + 1) ∣ 3 * x - 1)
    (hbudget : 3 ^ t * (3 * x - 1) < 2 * 4 ^ t * (n - 1)) :
    orbit x (1 + t) < n := by
  obtain ⟨u, _hupos, hx⟩ := valley_factor_of_entry_dvd hxpos hd
  exact valley_descent_of_entry_factor hn hx hbudget

/-- At a real historical checkpoint, the endpoint remains at q+1+t and
the comparison level is the ORIGINAL n. For t>=1, the divisibility guard
also entails the original X entry residue; no future itinerary is assumed. -/
theorem valley_historical_descent {n q t : ℕ}
    (hn : 1 < n) (_ht : 1 ≤ t)
    (hd : 4 ^ (t + 1) ∣ 3 * orbit n q - 1)
    (hbudget : 3 ^ t * (3 * orbit n q - 1) < 2 * 4 ^ t * (n - 1)) :
    orbit n (q + 1 + t) < n := by
  rw [show q + 1 + t = q + (1 + t) by omega, orbit_shift]
  exact valley_descent_of_entry_dvd hn (orbit_pos (by omega : 0 < n) q) hd hbudget

/-- The same certified valley pays every additive contribution accumulated
from n, including the entire prefix before q. -/
theorem valley_historical_paid_margin {n q t : ℕ}
    (hn : 1 < n) (ht : 1 ≤ t)
    (hd : 4 ^ (t + 1) ∣ 3 * orbit n q - 1)
    (hbudget : 3 ^ t * (3 * orbit n q - 1) < 2 * 4 ^ t * (n - 1)) :
    additiveCost n (q + 1 + t) <
      (n : ℚ) * (ratio n (q + 1 + t) - 1) := by
  have hh := valley_historical_descent hn ht hd hbudget
  have hm := (descent_iff_margin_pos n (q + 1 + t)).mp hh
  unfold margin at hm
  linarith

end CollatzBandExit

#print axioms CollatzBandExit.valley_prefix_of_entry_factor
#print axioms CollatzBandExit.valley_word_of_entry_factor
#print axioms CollatzBandExit.valley_identity_of_entry_factor
#print axioms CollatzBandExit.valley_descent_of_entry_factor
#print axioms CollatzBandExit.valley_physical_prefix_of_entry_dvd
#print axioms CollatzBandExit.valley_descent_of_entry_dvd
#print axioms CollatzBandExit.valley_historical_descent
#print axioms CollatzBandExit.valley_historical_paid_margin
