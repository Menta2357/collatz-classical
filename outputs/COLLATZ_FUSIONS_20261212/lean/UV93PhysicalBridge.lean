import WeightedMarkBridge
import RunCompression

/-!
The original UV93 arithmetic guards imply the PHYSICAL renewal contract.
All returns below are returns of `orbit`, with their actual exact valuations.
The historical corollaries retain the original seed, checkpoint, ratio and cost.
No channel capture, infinite survival exclusion, or universal payment is asserted.
-/

namespace CollatzBandExit

private theorem uv93_exact_valuation_of_odd_factor {n k q : ℕ}
    (hf : 3 * n + 1 = 2 ^ k * q) (hq : q % 2 = 1) :
    padicValNat 2 (3 * n + 1) = k := by
  have hqn : q ≠ 0 := by omega
  have hqv : padicValNat 2 q = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro hd
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  rw [hf, padicValNat.mul (by positivity) hqn,
    padicValNat.prime_pow, hqv, Nat.add_zero]

/-- The original entry guard gives the actual first pair `(1,2)`, including
the `+1` needed to retain the exact subsequent run factorization. -/
theorem uv93_initial_pair {x u : ℕ}
    (hx : x + 1 = 4 * u) (hu : u % 4 = 3) :
    valuation x 0 = 1 ∧ valuation x 1 = 2 ∧
      2 * (orbit x 2 + 1) = 9 * u + 1 := by
  have hx4 : x % 4 = 3 := by omega
  have hv0 : valuation x 0 = 1 := valuation_eq_one_of_mod_four hx4
  have hs := step_shift_of_mod_four hx4
  have hx1 : orbit x 1 + 1 = 6 * u := by
    change 2 * (orbit x 1 + 1) = 3 * (x + 1) at hs
    omega
  let w := (9 * u - 1) / 2
  have hw : w % 2 = 1 := by
    dsimp [w]
    omega
  have hf : 3 * orbit x 1 + 1 = 2 ^ 2 * w := by
    dsimp [w]
    omega
  have hv1 : valuation x 1 = 2 := uv93_exact_valuation_of_odd_factor hf hw
  have hx2 : orbit x 2 = w := step_eq_of_odd_factor hf hw
  refine ⟨hv0, hv1, ?_⟩
  rw [hx2]
  dsimp [w]
  omega

/-- UV93's guards are sufficient for the complete actual renewal, including
both frontier residues and the exact terminal parameter `9^L*q`. -/
theorem uv93_physical_guard_complete {x u q L : ℕ}
    (hx : x + 1 = 4 * u) (hu : u % 4 = 3)
    (hfactor : 9 * u + 1 = 2 ^ (2 * L + 3) * q) (hq : q % 4 = 3) :
    completeRenewal x L ∧ orbit x (2 * L + 2) + 1 = 4 * (9 ^ L * q) := by
  have hp := uv93_initial_pair hx hu
  have hq2 : q % 2 = 1 := by omega
  have hx2 : orbit x 2 + 1 = 2 ^ (2 * L + 2) * q := by
    have he : 2 * L + 3 = (2 * L + 2) + 1 := by omega
    rw [he, pow_succ] at hfactor
    nlinarith [hp.2.2]
  have hr : orbit x 2 + 1 = 2 ^ ((2 * L + 1) + 1) * q := by
    simpa only [show (2 * L + 1) + 1 = 2 * L + 2 by omega] using hx2
  have hones : ∀ i < 2 * L, valuation x (i + 2) = 1 := by
    intro i hi
    have hv := run_valuation_one hr hq2 (j := i) (by omega)
    rw [← valuation_shift] at hv
    simpa only [Nat.add_comm] using hv
  have hend : orbit x (2 * L + 2) + 1 = 4 * (9 ^ L * q) := by
    have hpr := run_prefix hr hq2 (2 * L) (by omega)
    have he : (2 * L + 1) + 1 - 2 * L = 2 := by omega
    rw [← orbit_shift, he, pow_mul] at hpr
    norm_num at hpr
    simpa only [Nat.add_comm, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hpr
  have hterminal : orbit x (2 * L + 2) % 16 = 11 := by
    have hmod : (9 ^ L * q) % 4 = 3 := by
      simp [Nat.mul_mod, Nat.pow_mod, hq]
    omega
  exact ⟨⟨⟨hp.1, hp.2.1, hones⟩, by omega, hterminal⟩, hend⟩

/-- Direct formulation with the original UV93 seed `x = 4*u-1`.
The residue hypotheses imply positivity; no natural subtraction is discarded. -/
theorem uv93_completeRenewal_of_original {x u q L : ℕ}
    (hx : x = 4 * u - 1) (hu : u % 4 = 3)
    (hfactor : 9 * u + 1 = 2 ^ (2 * L + 3) * q) (hq : q % 4 = 3) :
    completeRenewal x L := by
  have hx' : x + 1 = 4 * u := by omega
  exact (uv93_physical_guard_complete hx' hu hfactor hq).1

/-- The original guards applied at an actual historical checkpoint give
the audited slack identity without resetting any preceding cost. -/
theorem uv93_original_historical_slack {n p u q L : ℕ}
    (hx : orbit n p + 1 = 4 * u) (hu : u % 4 = 3)
    (hfactor : 9 * u + 1 = 2 ^ (2 * L + 3) * q) (hq : q % 4 = 3) :
    5 * (ratio n p - ratio n (p + (2 * L + 2))) -
        (additiveCost n (p + (2 * L + 2)) - additiveCost n p) =
      (32 / 9 : ℚ) * ratio n p * (1 - (4 / 9 : ℚ) ^ L) := by
  exact renewal_block_slack (uv93_physical_guard_complete hx hu hfactor hq).1.1

/-- Original UV93 arithmetic data, expressed without natural subtraction. -/
def uv93OriginalGuard (x L : ℕ) : Prop :=
  ∃ u q : ℕ, x + 1 = 4 * u ∧ u % 4 = 3 ∧
    9 * u + 1 = 2 ^ (2 * L + 3) * q ∧ q % 4 = 3

theorem uv93_original_guard_complete {x L : ℕ} (h : uv93OriginalGuard x L) :
    completeRenewal x L := by
  obtain ⟨u, q, hx, hu, hf, hq⟩ := h
  exact (uv93_physical_guard_complete hx hu hf hq).1

/-- Every guard concerns an actual state of the SAME orbit. The clock equation
is a premise; no existence of such a chain is smuggled into this definition. -/
def uv93OriginalChain (n : ℕ) (times lengths : ℕ → ℕ) (r : ℕ) : Prop :=
  ∀ j < r, times (j + 1) = times j + (2 * lengths j + 2) ∧
    uv93OriginalGuard (orbit n (times j)) (lengths j)

theorem uv93_original_chain_physical {n : ℕ} {times lengths : ℕ → ℕ} {r : ℕ}
    (h : uv93OriginalChain n times lengths r) : renewalChain n times lengths r := by
  intro j hj
  exact ⟨(h j hj).1, (uv93_original_guard_complete (h j hj).2).1⟩

/-- The original UV93 guards now feed the audited UV237 cost bounds.
Both sides keep the cost and scale from the original seed before the phase. -/
theorem uv93_original_chain_historical_cost_bounds
    (n : ℕ) (times lengths : ℕ → ℕ) (r : ℕ)
    (h : uv93OriginalChain n times lengths r) :
    additiveCost n (times 0) + 5 * (ratio n (times 0) - ratio n (times r)) -
        16 * positiveLengthMarkMass n times lengths r ≤ additiveCost n (times r) ∧
      additiveCost n (times r) ≤ additiveCost n (times 0) +
        5 * (ratio n (times 0) - ratio n (times r)) -
          (80 / 9 : ℚ) * positiveLengthMarkMass n times lengths r := by
  exact renewal_chain_historical_cost_bounds n times lengths r
    (uv93_original_chain_physical h)

/-- Conditional payment is still checked against the ORIGINAL seed `n`.
The theorem does not claim that its strict payment premise ever occurs. -/
theorem uv93_original_chain_exterior_recovers_original
    (n : ℕ) (times lengths : ℕ → ℕ) (r exterior : ℕ)
    (h : uv93OriginalChain n times lengths r)
    (hpaid : (n : ℚ) + additiveCost n (times 0) +
        5 * (ratio n (times 0) - ratio n (times r)) -
        (80 / 9 : ℚ) * positiveLengthMarkMass n times lengths r +
        ratio n (times r) * additiveCost (orbit n (times r)) exterior <
      (n : ℚ) * ratio n (times r) * ratio (orbit n (times r)) exterior) :
    orbit n (times r + exterior) < n := by
  exact renewal_chain_exterior_recovers_original n times lengths r exterior
    (uv93_original_chain_physical h) hpaid

end CollatzBandExit

#print axioms CollatzBandExit.uv93_initial_pair
#print axioms CollatzBandExit.uv93_physical_guard_complete
#print axioms CollatzBandExit.uv93_completeRenewal_of_original
#print axioms CollatzBandExit.uv93_original_historical_slack
#print axioms CollatzBandExit.uv93_original_guard_complete
#print axioms CollatzBandExit.uv93_original_chain_physical
#print axioms CollatzBandExit.uv93_original_chain_historical_cost_bounds
#print axioms CollatzBandExit.uv93_original_chain_exterior_recovers_original
