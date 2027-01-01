import TernaryInverseLadder
import LowBandCapture

/-! Physical UV258 source at a checkpoint of exact type 1113.
The source clock s+4 and the original checkpoint clock 4 are distinct.
The historical guard retains the original seed and the complete ledger.
No occurrence or universal activation is asserted. -/
set_option Elab.async false
set_option maxRecDepth 10000
namespace CollatzBandExit

private theorem uv258_exact_valuation {x a y : ℕ}
    (hf : 3 * x + 1 = 2 ^ a * y) (hy : y % 2 = 1) :
    padicValNat 2 (3 * x + 1) = a := by
  have hn : y ≠ 0 := by omega
  have hv : padicValNat 2 y = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro hd
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  rw [hf, padicValNat.mul (by positivity) hn, padicValNat.prime_pow, hv,
    Nat.add_zero]

/-- The source is positive odd and realizes precisely 1^(s+2),2,1.
All valuations are physical, including the last odd bit. -/
theorem uv258_physical_source {X u s v z : ℕ}
    (hs : 1 ≤ s) (hXu : X + 1 = 16 * u) (hu : u % 8 = 5)
    (hdiv : 3 ^ s * v = u) (hz : z + 1 = 2 ^ (s + 3) * v) :
    0 < z ∧ z % 2 = 1 ∧ orbit z (s + 4) = orbit X 4 ∧
      (∀ i < s + 2, valuation z i = 1) ∧
      valuation z (s + 2) = 2 ∧ valuation z (s + 3) = 1 := by
  let t := u / 8
  have hut : u = 8 * t + 5 := by dsimp [t]; omega
  have hX : X = 128 * t + 79 := by omega
  have haodd : (108 * t + 67) % 2 = 1 := by omega
  have hfactor : 3 ^ (s + 3) * v = 2 * (108 * t + 67) + 1 := by
    calc
      _ = 27 * (3 ^ s * v) := by rw [pow_add]; norm_num; ring
      _ = 2 * (108 * t + 67) + 1 := by rw [hdiv, hut]; ring
  obtain ⟨hzpos, hzodd, hza, hones, htwo⟩ :=
    ternary_ladder_real_word (by omega : 1 ≤ s + 3) haodd hz hfactor
  have hlastfactor : 3 * (108 * t + 67) + 1 = 2 ^ 1 * (162 * t + 101) := by ring
  have hlastodd : (162 * t + 101) % 2 = 1 := by omega
  have hlast : step (108 * t + 67) = 162 * t + 101 :=
    step_eq_of_odd_factor hlastfactor hlastodd
  have hchart := (lowBand_macro42_encounter_chart t).1
  refine ⟨hzpos, hzodd, ?_, ?_, ?_, ?_⟩
  · rw [show s + 4 = (s + 3) + 1 by omega, orbit_succ, hza, hlast, hX, hchart]
  · intro i hi
    apply hones i
    omega
  · simpa only [show s + 3 - 1 = s + 2 by omega] using htwo
  · change padicValNat 2 (3 * orbit z (s + 3) + 1) = 1
    rw [hza]
    exact uv258_exact_valuation hlastfactor hlastodd

/-- Original checkpoint identity, with the s-1 exponent justified by s≥1. -/
theorem uv258_source_identity {X u s v z : ℕ}
    (hs : 1 ≤ s) (hXu : X + 1 = 16 * u)
    (hdiv : 3 ^ s * v = u) (hz : z + 1 = 2 ^ (s + 3) * v) :
    3 ^ s * (z + 1) = 2 ^ (s - 1) * (X + 1) := by
  have he : s + 3 = (s - 1) + 4 := by omega
  calc
    _ = 2 ^ (s + 3) * (3 ^ s * v) := by rw [hz]; ring
    _ = 2 ^ (s + 3) * u := by rw [hdiv]
    _ = 2 ^ (s - 1) * (16 * u) := by rw [he, pow_add]; norm_num; ring
    _ = _ := by rw [hXu]

/-- Exact source comparison, with the equality boundary kept outside capture. -/
theorem uv258_source_height_iff {N X s z : ℕ}
    (hnet : 3 ^ s * (z + 1) = 2 ^ (s - 1) * (X + 1)) :
    z < N ↔ 2 ^ (s - 1) * (X + 1) < 3 ^ s * (N + 1) := by
  rw [← hnet]
  constructor
  · intro h
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  · intro h
    have hh := (Nat.mul_lt_mul_left (by positivity : 0 < (3 : ℕ) ^ s)).mp h
    omega

/-- Exact H guard at the ORIGINAL origin N, without restarting its costs. -/
theorem uv258_historical_guard {N p X s z : ℕ}
    (hx : orbit N p = X)
    (hnet : 3 ^ s * (z + 1) = 2 ^ (s - 1) * (X + 1)) :
    z < N ↔ (2 : ℚ) ^ (s - 1) *
        ((N : ℚ) + additiveCost N p + ratio N p) <
      (3 : ℚ) ^ s * ratio N p * ((N : ℚ) + 1) := by
  have hq : (3 : ℚ) ^ s * ((z : ℚ) + 1) =
      (2 : ℚ) ^ (s - 1) * ((X : ℚ) + 1) := by exact_mod_cast hnet
  have hid := weighted_identity N p
  change ratio N p * (orbit N p : ℚ) = (N : ℚ) + additiveCost N p at hid
  rw [hx] at hid
  have he : (2 : ℚ) ^ (s - 1) * ((N : ℚ) + additiveCost N p + ratio N p) =
      ((3 : ℚ) ^ s * ratio N p) * ((z : ℚ) + 1) := by
    rw [← hid]
    calc
      _ = ratio N p * ((2 : ℚ) ^ (s - 1) * ((X : ℚ) + 1)) := by ring
      _ = ratio N p * ((3 : ℚ) ^ s * ((z : ℚ) + 1)) := by rw [← hq]
      _ = _ := by ring
  rw [he]
  have hg : (0 : ℚ) < (3 : ℚ) ^ s * ratio N p :=
    mul_pos (by positivity) (ratio_pos N p)
  constructor
  · intro h
    have hh : (z : ℚ) + 1 < (N : ℚ) + 1 := by
      exact_mod_cast (show z + 1 < N + 1 by omega)
    exact mul_lt_mul_of_pos_left hh hg
  · intro h
    have hh := (mul_lt_mul_left hg).mp h
    have hn : (z : ℚ) < N := by linarith
    exact_mod_cast hn

end CollatzBandExit
