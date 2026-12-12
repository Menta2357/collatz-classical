import ConsecutiveLink
import ActivationReduction

/-! Exact ternary inverse ladders on the actual accelerated map.
No source is claimed to be the minimum of a complete inverse fibre except
for the separately proved two-return statement. No activation is universal. -/
set_option Elab.async false
set_option maxRecDepth 10000
namespace CollatzBandExit

private theorem ladder_exact_valuation {x a y : ℕ}
    (hf : 3 * x + 1 = 2 ^ a * y) (hy : y % 2 = 1) :
    padicValNat 2 (3 * x + 1) = a := by
  have hn : y ≠ 0 := by omega
  have hv : padicValNat 2 y = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro h
    have := Nat.mod_eq_zero_of_dvd h
    omega
  rw [hf, padicValNat.mul (by positivity) hn, padicValNat.prime_pow, hv,
    Nat.add_zero]

/-- The odd cofactor belongs to the same terminal, not a sampled new seed. -/
theorem ternary_ladder_cofactor {Y j q : ℕ}
    (hf : 3 ^ j * q = 2 * Y + 1) : 0 < q ∧ q % 2 = 1 := by
  constructor
  · by_contra h
    have hq : q = 0 := by omega
    rw [hq, mul_zero] at hf
    omega
  · have h := congrArg (fun z : ℕ => z % 2) hf
    simpa [Nat.mul_mod, Nat.pow_mod, Nat.add_mod] using h

/-- Every admissible depth gives a positive odd source with the EXACT word
one^(j-1),two and the terminal Y. Includes the boundary j=1,Y=1. -/
theorem ternary_ladder_real_word {x Y j q : ℕ}
    (hj : 1 ≤ j) (hy : Y % 2 = 1)
    (hx : x + 1 = 2 ^ j * q) (hf : 3 ^ j * q = 2 * Y + 1) :
    0 < x ∧ x % 2 = 1 ∧ orbit x j = Y ∧
      (∀ i < j - 1, valuation x i = 1) ∧ valuation x (j - 1) = 2 := by
  obtain ⟨hqpos, hqodd⟩ := ternary_ladder_cofactor hf
  have he : j - 1 + 1 = j := by omega
  have hx' : x + 1 = 2 ^ (j - 1 + 1) * q := by simpa only [he] using hx
  have hp := run_terminal_shift hx' hqodd
  have h3 : 3 * (3 ^ (j - 1) * q) = 2 * Y + 1 := by
    calc
      _ = 3 ^ (j - 1 + 1) * q := by rw [pow_succ]; ring
      _ = 2 * Y + 1 := by rw [he]; exact hf
  have hterminal : 3 * orbit x (j - 1) + 1 = 2 ^ 2 * Y := by
    norm_num
    nlinarith
  have hs : step (orbit x (j - 1)) = Y := step_eq_of_odd_factor hterminal hy
  have htwo : 2 ≤ 2 ^ j := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) hj
  have hxp : 0 < x := by nlinarith
  have hxo : x % 2 = 1 := by
    have hp2 : (2 ^ j : ℕ) % 2 = 0 := by
      rw [← he, pow_succ]
      simp [Nat.mul_mod]
    have hmod := congrArg (fun z : ℕ => z % 2) hx
    simp [Nat.add_mod, Nat.mul_mod, hp2] at hmod
    omega
  refine ⟨hxp, hxo, ?_, ?_, ?_⟩
  · rw [← he, orbit_succ]
    exact hs
  · intro i hi
    exact run_valuation_one hx' hqodd hi
  · exact ladder_exact_valuation hterminal hy

theorem ternary_ladder_exists {Y j q : ℕ}
    (hj : 1 ≤ j) (hy : Y % 2 = 1) (hf : 3 ^ j * q = 2 * Y + 1) :
    ∃ x : ℕ, x + 1 = 2 ^ j * q ∧ 0 < x ∧ x % 2 = 1 ∧
      orbit x j = Y ∧ (∀ i < j - 1, valuation x i = 1) ∧
      valuation x (j - 1) = 2 := by
  have hq := (ternary_ladder_cofactor hf).1
  have hp : 0 < 2 ^ j * q := mul_pos (by positivity) hq
  have hx : (2 ^ j * q - 1) + 1 = 2 ^ j * q := by omega
  exact ⟨2 ^ j * q - 1, hx, ternary_ladder_real_word hj hy hx hf⟩

/-- Consecutive admissible rungs decrease, without claiming absolute
minimality among inverse words of other shapes. -/
theorem ternary_ladder_consecutive_sources {x z j q : ℕ}
    (hx : x + 1 = 2 ^ j * (3 * q))
    (hz : z + 1 = 2 ^ (j + 1) * q) :
    3 * (z + 1) = 2 * (x + 1) ∧ z < x := by
  have h : 3 * (z + 1) = 2 * (x + 1) := by rw [hx, hz, pow_succ]; ring
  exact ⟨h, by omega⟩

theorem ternary_ladder_source_identity {x Y j q : ℕ}
    (hx : x + 1 = 2 ^ j * q) (hf : 3 ^ j * q = 2 * Y + 1) :
    3 ^ j * (x + 1) = 2 ^ j * (2 * Y + 1) := by
  rw [hx, ← hf]
  ring

/-- Exact strict comparison with the original seed, including equality. -/
theorem ternary_ladder_height_iff {N x Y j q : ℕ}
    (hx : x + 1 = 2 ^ j * q) (hf : 3 ^ j * q = 2 * Y + 1) :
    x < N ↔ 2 ^ j * (2 * Y + 1) < 3 ^ j * (N + 1) := by
  rw [← ternary_ladder_source_identity hx hf]
  constructor
  · intro h
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  · intro h
    have hh := (Nat.mul_lt_mul_left (by positivity : 0 < (3 : ℕ) ^ j)).mp h
    omega

/-- Terminal-clock historical guard. The ledger belongs to the ORIGINAL N.
Taking p+1 as checkpoint gives the event notation of UV256. -/
theorem ternary_ladder_historical_guard {N p x Y j q : ℕ}
    (hy : orbit N p = Y)
    (hx : x + 1 = 2 ^ j * q) (hf : 3 ^ j * q = 2 * Y + 1) :
    x < N ↔ (2 : ℚ) ^ j * (2 * ((N : ℚ) + additiveCost N p) + ratio N p) <
      (3 : ℚ) ^ j * ratio N p * ((N : ℚ) + 1) := by
  have hs := ternary_ladder_source_identity hx hf
  have hsq : (3 : ℚ) ^ j * ((x : ℚ) + 1) =
      (2 : ℚ) ^ j * (2 * (Y : ℚ) + 1) := by exact_mod_cast hs
  have hid := weighted_identity N p
  change ratio N p * (orbit N p : ℚ) = (N : ℚ) + additiveCost N p at hid
  rw [hy] at hid
  have he : (2 : ℚ) ^ j * (2 * ((N : ℚ) + additiveCost N p) + ratio N p) =
      ((3 : ℚ) ^ j * ratio N p) * ((x : ℚ) + 1) := by
    rw [← hid]
    calc
      _ = ratio N p * ((2 : ℚ) ^ j * (2 * (Y : ℚ) + 1)) := by ring
      _ = ratio N p * ((3 : ℚ) ^ j * ((x : ℚ) + 1)) := by rw [← hsq]
      _ = _ := by ring
  rw [he]
  have hg : (0 : ℚ) < (3 : ℚ) ^ j * ratio N p := mul_pos (by positivity) (ratio_pos N p)
  constructor
  · intro h
    have hq : (x : ℚ) + 1 < (N : ℚ) + 1 := by exact_mod_cast (show x + 1 < N + 1 by omega)
    exact mul_lt_mul_of_pos_left hq hg
  · intro h
    have hq := (mul_lt_mul_left hg).mp h
    have hnq : (x : ℚ) < N := by linarith
    exact_mod_cast hnq

theorem ternary_ladder_smaller_source {N p x Y j q : ℕ}
    (hj : 1 ≤ j) (hyo : Y % 2 = 1) (hy : orbit N p = Y)
    (hx : x + 1 = 2 ^ j * q) (hf : 3 ^ j * q = 2 * Y + 1)
    (hguard : 2 ^ j * (2 * Y + 1) < 3 ^ j * (N + 1)) :
    smallerSourceExit N := by
  obtain ⟨hp, ho, hm, _, _⟩ := ternary_ladder_real_word hj hyo hx hf
  exact ⟨x, p, j, hp, ho, (ternary_ladder_height_iff hx hf).mpr hguard, hy.trans hm.symm⟩

private theorem ladder_terminal_even_exponent {v Y : ℕ}
    (hy : Y % 3 = 1) (hv : step v = Y) :
    padicValNat 2 (3 * v + 1) % 2 = 0 := by
  have hf := step_factor v
  rw [hv] at hf
  have hm := congrArg (fun z : ℕ => z % 3) hf
  dsimp only at hm
  rw [Nat.mul_mod, two_pow_mod_three] at hm
  by_cases h : padicValNat 2 (3 * v + 1) % 2 = 0
  · exact h
  · simp [h, hy] at hm

/-- Exhaustive one-return bound when Y is one modulo three. -/
theorem ternary_fibre_one_lower {v Y : ℕ}
    (hv : v % 2 = 1) (hy : Y % 3 = 1) (hm : step v = Y) :
    4 * Y ≤ 3 * v + 1 := by
  have ha := ladder_terminal_even_exponent hy hm
  have hp : 1 ≤ padicValNat 2 (3 * v + 1) := by
    simpa [valuation] using valuation_pos hv 0
  have hpa : 2 ≤ padicValNat 2 (3 * v + 1) := by omega
  have hf := step_factor v
  rw [hm] at hf
  have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) hpa
  norm_num at hpow
  nlinarith

/-- Exhaustive bound on ALL odd two-return sources, not just the ladder.
No UV255 artifact or classification is imported. -/
theorem ternary_fibre_two_lower {w Y : ℕ}
    (hw : w % 2 = 1) (hy : Y % 3 = 1) (hm : step (step w) = Y) :
    8 * Y ≤ 9 * w + 5 := by
  have hlast := ternary_fibre_one_lower (step_odd w) hy hm
  have ha : 1 ≤ padicValNat 2 (3 * w + 1) := by
    simpa [valuation] using valuation_pos hw 0
  have hf := step_factor w
  have hp := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) ha
  norm_num at hp
  have hfirst : 2 * step w ≤ 3 * w + 1 := by nlinarith
  omega

/-- For an admissible two-rung source this bound is attained and is the
minimum over the entire odd inverse fibre. -/
theorem ternary_fibre_two_minimum {x Y q : ℕ}
    (hyo : Y % 2 = 1) (hy : Y % 3 = 1)
    (hx : x + 1 = 4 * q) (hf : 9 * q = 2 * Y + 1) :
    orbit x 2 = Y ∧ ∀ w : ℕ, w % 2 = 1 → orbit w 2 = Y → x ≤ w := by
  have hh := ternary_ladder_real_word (j := 2) (by decide) hyo hx hf
  refine ⟨hh.2.2.1, ?_⟩
  intro w hw hm
  have hl : 8 * Y ≤ 9 * w + 5 := ternary_fibre_two_lower hw hy hm
  nlinarith

end CollatzBandExit
