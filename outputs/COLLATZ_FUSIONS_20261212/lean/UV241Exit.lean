import UV93PhysicalBridge
import FixedSeedRuns
import DyadicCoalescence

/-!
UV241's actual finite family: N complete zero renewals, then a non-closing
pair (1,2), and a dyadic encounter with another source. The seed cofactor b
is not an E5 terminal extra. All clocks and the ledger retain the original n.
No first crossing, instantaneous payment, induction premise or coverage is
asserted by this file.
-/

set_option Elab.async false

namespace CollatzBandExit

private theorem uv241_expansive_shape {n N b : ℕ}
    (hx : n + 5 = 16 * 8 ^ N * b) : n + 5 = 2 * 8 ^ (N + 1) * b := by
  rw [hx, pow_succ]
  ring

private theorem uv241_boundary_mod16 {n N b j : ℕ}
    (hx : n + 5 = 16 * 8 ^ N * b) (hbpos : 0 < b) (hj : j ≤ N) :
    orbit n (2 * j) % 16 = 11 :=
  expansive_chain_prefix_mod16 (uv241_expansive_shape hx) hbpos (by omega)

/-- Boundary formula up to and INCLUDING the entry of the exit pair. -/
theorem uv241_boundary_formula {n N b j : ℕ}
    (hx : n + 5 = 16 * 8 ^ N * b) (hbpos : 0 < b) (hj : j ≤ N) :
    orbit n (2 * j) + 5 = 16 * 9 ^ j * 8 ^ (N - j) * b := by
  have hp := expansive_chain_prefix (uv241_expansive_shape hx) hbpos j (by omega)
  calc
    orbit n (2 * j) + 5 = 2 * 9 ^ j * 8 ^ ((N + 1) - j) * b := hp
    _ = 16 * 9 ^ j * 8 ^ (N - j) * b := by
      rw [show N + 1 - j = (N - j) + 1 by omega, pow_succ]
      ring

/-- Includes j=N, the marked state of the pair which FAILS UV93 closure. -/
theorem uv241_intermediate_formula {n N b j : ℕ}
    (hx : n + 5 = 16 * 8 ^ N * b) (hbpos : 0 < b) (hj : j ≤ N) :
    orbit n (2 * j + 1) + 7 = 24 * 9 ^ j * 8 ^ (N - j) * b := by
  have hp := uv241_boundary_formula hx hbpos hj
  have hm := uv241_boundary_mod16 hx hbpos hj
  have hs := step_shift_of_mod_four (show orbit n (2 * j) % 4 = 3 by omega)
  change 2 * (orbit n (2 * j + 1) + 1) = 3 * (orbit n (2 * j) + 1) at hs
  nlinarith

/-- Exactly the first N displayed intervals are complete zero renewals.
The following pair is deliberately not included in this count. -/
theorem uv241_first_N_complete {n N b j : ℕ}
    (hx : n + 5 = 16 * 8 ^ N * b) (hbpos : 0 < b) (hj : j < N) :
    completeRenewal (orbit n (2 * j)) 0 := by
  have hm := uv241_boundary_mod16 hx hbpos (by omega : j ≤ N)
  have hn := uv241_boundary_mod16 hx hbpos (j := j + 1) (by omega)
  have hw := (one_macro_iff (show orbit n (2 * j) % 2 = 1 by omega)).mp hm
  refine ⟨⟨hw.1, hw.2, ?_⟩, hm, ?_⟩
  · intro i hi
    omega
  · change orbit (orbit n (2 * j)) 2 % 16 = 11
    rw [← orbit_shift, show 2 * j + 2 = 2 * (j + 1) by omega]
    exact hn

private theorem uv241_exit_endpoint {n N b : ℕ}
    (hx : n + 5 = 16 * 8 ^ N * b) (hbpos : 0 < b) :
    orbit n (2 * N + 2) + 5 = 18 * 9 ^ N * b := by
  have hp := expansive_chain_prefix (uv241_expansive_shape hx) hbpos (N + 1) le_rfl
  calc
    orbit n (2 * N + 2) + 5 = 2 * 9 ^ (N + 1) * b := by
      simpa only [show 2 * (N + 1) = 2 * N + 2 by omega,
        Nat.sub_self, pow_zero, mul_one] using hp
    _ = 18 * 9 ^ N * b := by rw [pow_succ]; ring

/-- The exit still has literal values1,2, but it is not a complete UV93
renewal of ANY length. The third valuation is at least two. -/
theorem uv241_exit_pair_not_complete {n N b : ℕ}
    (hx : n + 5 = 16 * 8 ^ N * b) (hbpos : 0 < b) (hbodd : b % 2 = 1) :
    valuation (orbit n (2 * N)) 0 = 1 ∧
      valuation (orbit n (2 * N)) 1 = 2 ∧
      ∀ L : ℕ, ¬ completeRenewal (orbit n (2 * N)) L := by
  have hm := uv241_boundary_mod16 hx hbpos (j := N) le_rfl
  have hw := (one_macro_iff (show orbit n (2 * N) % 2 = 1 by omega)).mp hm
  have he := uv241_exit_endpoint hx hbpos
  have ho : (9 ^ N * b) % 2 = 1 := by simp [Nat.mul_mod, Nat.pow_mod, hbodd]
  have he' : orbit n (2 * N + 2) + 5 = 18 * (9 ^ N * b) := by
    calc
      _ = 18 * 9 ^ N * b := he
      _ = _ := by ring
  have hout : orbit n (2 * N + 2) % 4 = 1 := by omega
  have hmod : (3 * orbit n (2 * N + 2) + 1) % 4 = 0 := by omega
  have hd : 2 ^ 2 ∣ 3 * orbit n (2 * N + 2) + 1 := Nat.dvd_of_mod_eq_zero hmod
  have hv : 2 ≤ valuation (orbit n (2 * N)) 2 := by
    change 2 ≤ padicValNat 2 (3 * orbit (orbit n (2 * N)) 2 + 1)
    rw [← orbit_shift]
    exact (padicValNat_dvd_iff_le (by omega : 3 * orbit n (2 * N + 2) + 1 ≠ 0)).mp hd
  refine ⟨hw.1, hw.2, ?_⟩
  intro L hc
  by_cases hL : L = 0
  · have ht := hc.2.2
    rw [hL] at ht
    change orbit (orbit n (2 * N)) 2 % 16 = 11 at ht
    rw [← orbit_shift] at ht
    omega
  · have hvone := hc.1.2.2 0 (by omega)
    norm_num at hvone
    omega

private theorem uv241_eight_power {k : ℕ} (hk : 1 ≤ k) :
    8 * 2 ^ (2 * k - 1) = 4 ^ (k + 1) := by
  calc
    8 * 2 ^ (2 * k - 1) = 2 ^ (2 * k - 1) * 2 ^ 3 := by norm_num; ring
    _ = 2 ^ ((2 * k - 1) + 3) := (pow_add _ _ _).symm
    _ = 4 ^ (k + 1) := by
      rw [show (2 * k - 1) + 3 = 2 * (k + 1) by omega, pow_mul]
      norm_num

/-- This probe is OUTSIDE the N complete renewals. q odd supplies the exact
even shifted valuation2k+2; it is not a terminal valuation assumption. -/
theorem uv241_exit_probe_shape {n N b k q : ℕ}
    (hx : n + 5 = 16 * 8 ^ N * b) (hbpos : 0 < b) (hk : 1 ≤ k)
    (hqfactor : 3 * 9 ^ N * b = 1 + 2 ^ (2 * k - 1) * q) :
    orbit n (2 * N + 1) = 1 + 4 ^ (k + 1) * q := by
  have hp := uv241_intermediate_formula hx hbpos (j := N) le_rfl
  simp only [Nat.sub_self, pow_zero, mul_one] at hp
  have he : 24 * 9 ^ N * b = 8 + 4 ^ (k + 1) * q := by
    calc
      24 * 9 ^ N * b = 8 * (3 * 9 ^ N * b) := by ring
      _ = 8 * (1 + 2 ^ (2 * k - 1) * q) := by rw [hqfactor]
      _ = 8 + (8 * 2 ^ (2 * k - 1)) * q := by ring
      _ = 8 + 4 ^ (k + 1) * q := by rw [uv241_eight_power hk]
  omega

/-- Same original orbit; source3^k*q has its OWN one-return clock. -/
theorem uv241_real_encounter {n N b k q : ℕ}
    (hx : n + 5 = 16 * 8 ^ N * b) (hbpos : 0 < b) (hk : 1 ≤ k)
    (hqfactor : 3 * 9 ^ N * b = 1 + 2 ^ (2 * k - 1) * q) :
    orbit n (2 * N + k + 2) = step (3 ^ k * q) := by
  have hs := uv241_exit_probe_shape hx hbpos hk hqfactor
  have he := dyadic_coalescence_real (p := 2 * N + 1) hs
  simpa only [show (2 * N + 1) + k + 1 = 2 * N + k + 2 by omega] using he

private theorem uv241_sixteen_power {k : ℕ} (hk : 1 ≤ k) :
    2 ^ (2 * k - 1) * 16 = 2 ^ (2 * k + 3) := by
  calc
    2 ^ (2 * k - 1) * 16 = 2 ^ (2 * k - 1) * 2 ^ 4 := by norm_num
    _ = 2 ^ ((2 * k - 1) + 4) := (pow_add _ _ _).symm
    _ = 2 ^ (2 * k + 3) := by congr 1; omega

/-- Exact strict source comparison, stated without any signed subtraction
or truncated natural coefficient A. -/
theorem uv241_source_lt_iff_crossed {n N b k q : ℕ}
    (hx : n + 5 = 16 * 8 ^ N * b) (hk : 1 ≤ k)
    (hqfactor : 3 * 9 ^ N * b = 1 + 2 ^ (2 * k - 1) * q) :
    3 ^ k * q < n ↔
      3 ^ (k + 1) * 9 ^ N * b + 5 * 2 ^ (2 * k - 1) <
        2 ^ (2 * k + 3) * 8 ^ N * b + 3 ^ k := by
  have hs : 2 ^ (2 * k - 1) * (3 ^ k * q) + 3 ^ k =
      3 ^ (k + 1) * 9 ^ N * b := by
    calc
      _ = 3 ^ k * (1 + 2 ^ (2 * k - 1) * q) := by ring
      _ = 3 ^ k * (3 * 9 ^ N * b) := by rw [hqfactor]
      _ = 3 ^ (k + 1) * 9 ^ N * b := by rw [pow_succ]; ring
  have hn : 2 ^ (2 * k - 1) * n + 5 * 2 ^ (2 * k - 1) =
      2 ^ (2 * k + 3) * 8 ^ N * b := by
    calc
      _ = 2 ^ (2 * k - 1) * (n + 5) := by ring
      _ = 2 ^ (2 * k - 1) * (16 * 8 ^ N * b) := by rw [hx]
      _ = (2 ^ (2 * k - 1) * 16) * 8 ^ N * b := by ring
      _ = _ := by rw [uv241_sixteen_power hk]
  constructor
  · intro hlt
    have hp := Nat.mul_lt_mul_of_pos_left hlt (show 0 < 2 ^ (2 * k - 1) by positivity)
    omega
  · intro hcross
    have hp : 2 ^ (2 * k - 1) * (3 ^ k * q) < 2 ^ (2 * k - 1) * n := by omega
    exact Nat.lt_of_mul_lt_mul_left hp

/-- A positive odd smaller source and the physical encounter certificate.
Convergence of that source is NOT an assumption or a conclusion here. -/
theorem uv241_smaller_source_certificate {n N b k q : ℕ}
    (hx : n + 5 = 16 * 8 ^ N * b) (hbpos : 0 < b) (hk : 1 ≤ k)
    (hqpos : 0 < q) (hqodd : q % 2 = 1)
    (hqfactor : 3 * 9 ^ N * b = 1 + 2 ^ (2 * k - 1) * q)
    (hcross : 3 ^ (k + 1) * 9 ^ N * b + 5 * 2 ^ (2 * k - 1) <
      2 ^ (2 * k + 3) * 8 ^ N * b + 3 ^ k) :
    0 < 3 ^ k * q ∧ (3 ^ k * q) % 2 = 1 ∧ 3 ^ k * q < n ∧
      orbit n (2 * N + k + 2) = step (3 ^ k * q) := by
  refine ⟨mul_pos (by positivity) hqpos, ?_,
    (uv241_source_lt_iff_crossed hx hk hqfactor).mpr hcross,
    uv241_real_encounter hx hbpos hk hqfactor⟩
  simp [Nat.mul_mod, Nat.pow_mod, hqodd]

/-- Global ledger at all physical pair boundaries through the exit pair.
The count N+1 here is a count of literal pairs, not complete UV93 renewals. -/
theorem uv241_pair_prefix_ledger {n N b j : ℕ}
    (hx : n + 5 = 16 * 8 ^ N * b) (hbpos : 0 < b) (hj : j ≤ N + 1) :
    ratio n (2 * j) = (8 / 9 : ℚ) ^ j ∧
      additiveCost n (2 * j) = 5 * (1 - (8 / 9 : ℚ) ^ j) :=
  ⟨expansive_chain_ratio (uv241_expansive_shape hx) hbpos j hj,
    expansive_chain_additiveCost (uv241_expansive_shape hx) hbpos j hj⟩

end CollatzBandExit

#print axioms CollatzBandExit.uv241_boundary_formula
#print axioms CollatzBandExit.uv241_intermediate_formula
#print axioms CollatzBandExit.uv241_first_N_complete
#print axioms CollatzBandExit.uv241_exit_pair_not_complete
#print axioms CollatzBandExit.uv241_exit_probe_shape
#print axioms CollatzBandExit.uv241_real_encounter
#print axioms CollatzBandExit.uv241_source_lt_iff_crossed
#print axioms CollatzBandExit.uv241_smaller_source_certificate
#print axioms CollatzBandExit.uv241_pair_prefix_ledger
