import ActivationReduction
import EpisodeComposition

/-! Actual low-band reentry capture. No coverage or occurrence assertion.
The original seed n is never replaced by its checkpoint. -/
set_option Elab.async false
set_option maxRecDepth 10000
namespace CollatzBandExit

private theorem lb_exact_valuation {x a y : ℕ}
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

/-- All bits, including the final odd bit, are retained. -/
theorem lowBand_macro42_shape {x : ℕ}
    (h0 : valuation x 0 = 1) (h1 : valuation x 1 = 1)
    (h2 : valuation x 2 = 1) (h3 : valuation x 3 = 3) :
    ∃ q : ℕ, x = 128 * q + 79 := by
  have f0 := step_factor x
  have f1 := step_factor (orbit x 1)
  have f2 := step_factor (orbit x 2)
  have f3 := step_factor (orbit x 3)
  change 2 ^ valuation x 0 * orbit x 1 = 3 * x + 1 at f0
  change 2 ^ valuation x 1 * orbit x 2 = 3 * orbit x 1 + 1 at f1
  change 2 ^ valuation x 2 * orbit x 3 = 3 * orbit x 2 + 1 at f2
  change 2 ^ valuation x 3 * orbit x 4 = 3 * orbit x 3 + 1 at f3
  rw [h0] at f0
  rw [h1] at f1
  rw [h2] at f2
  rw [h3] at f3
  norm_num only [Nat.reducePow] at f0 f1 f2 f3
  have ho := step_odd (orbit x 3)
  change orbit x 4 % 2 = 1 at ho
  have ha : 64 * orbit x 4 = 81 * x + 65 := by omega
  clear f0 f1 f2 f3 h0 h1 h2 h3
  have hb : 128 * (orbit x 4 / 2) = 81 * x + 1 := by omega
  have hm : (x + 49) % 128 = 0 := by
    calc
      (x + 49) % 128 = (128 * (31 * x) + (x + 49)) % 128 := by omega
      _ = (49 * (81 * x + 1)) % 128 := by congr 1; ring
      _ = (49 * (128 * (orbit x 4 / 2))) % 128 := by rw [hb]
      _ = 0 := by omega
  clear ha hb ho
  exact ⟨x / 128, by omega⟩

/-- Physical macro42 and physical alternative word121 share the endpoint. -/
theorem lowBand_macro42_encounter_chart (q : ℕ) :
    orbit (128 * q + 79) 4 = 162 * q + 101 ∧
    orbit (96 * q + 59) 3 = 162 * q + 101 ∧
    valuation (96 * q + 59) 0 = 1 ∧
    valuation (96 * q + 59) 1 = 2 ∧
    valuation (96 * q + 59) 2 = 1 := by
  have a0 : step (128 * q + 79) = 192 * q + 119 := by
    apply step_eq_of_odd_factor (k := 1) <;> first | (solve | ring) | (norm_num [Nat.add_mod, Nat.mul_mod])
  have a1 : step (192 * q + 119) = 288 * q + 179 := by
    apply step_eq_of_odd_factor (k := 1) <;> first | (solve | ring) | (norm_num [Nat.add_mod, Nat.mul_mod])
  have a2 : step (288 * q + 179) = 432 * q + 269 := by
    apply step_eq_of_odd_factor (k := 1) <;> first | (solve | ring) | (norm_num [Nat.add_mod, Nat.mul_mod])
  have a3 : step (432 * q + 269) = 162 * q + 101 := by
    apply step_eq_of_odd_factor (k := 3) <;> first | (solve | ring) | (norm_num [Nat.add_mod, Nat.mul_mod])
  have b0 : step (96 * q + 59) = 144 * q + 89 := by
    apply step_eq_of_odd_factor (k := 1) <;> first | (solve | ring) | (norm_num [Nat.add_mod, Nat.mul_mod])
  have b1 : step (144 * q + 89) = 108 * q + 67 := by
    apply step_eq_of_odd_factor (k := 2) <;> first | (solve | ring) | (norm_num [Nat.add_mod, Nat.mul_mod])
  have b2 : step (108 * q + 67) = 162 * q + 101 := by
    apply step_eq_of_odd_factor (k := 1) <;> first | (solve | ring) | (norm_num [Nat.add_mod, Nat.mul_mod])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [orbit_succ, orbit_zero, a0, a1, a2, a3]
  · simp only [orbit_succ, orbit_zero, b0, b1, b2]
  · change padicValNat 2 (3 * (96 * q + 59) + 1) = 1
    apply lb_exact_valuation (y := 144 * q + 89) <;> first | (solve | ring) | (norm_num [Nat.add_mod, Nat.mul_mod])
  · simp only [valuation, orbit_succ, orbit_zero, b0]
    apply lb_exact_valuation (y := 108 * q + 67) <;> first | (solve | ring) | (norm_num [Nat.add_mod, Nat.mul_mod])
  · simp only [valuation, orbit_succ, orbit_zero, b0, b1]
    apply lb_exact_valuation (y := 162 * q + 101) <;> first | (solve | ring) | (norm_num [Nat.add_mod, Nat.mul_mod])

/-- Actual checkpoint reentry plus an origin-relative height guard gives a
smaller source. Its own three-return clock is separate from p+4. -/
theorem lowBand_reentry_smaller_source {n p : ℕ}
    (hheight : 3 * orbit n p ≤ 4 * n - 2)
    (h0 : valuation n p = 1) (h1 : valuation n (p + 1) = 1)
    (h2 : valuation n (p + 2) = 1) (h3 : valuation n (p + 3) = 3) :
    ∃ z : ℕ, 0 < z ∧ z % 2 = 1 ∧ z < n ∧
      4 * z + 1 = 3 * orbit n p ∧
      orbit z 3 = orbit n (p + 4) ∧
      valuation z 0 = 1 ∧ valuation z 1 = 2 ∧ valuation z 2 = 1 := by
  have v0 : valuation (orbit n p) 0 = 1 := by simpa [valuation_shift] using h0
  have v1 : valuation (orbit n p) 1 = 1 := by simpa [valuation_shift] using h1
  have v2 : valuation (orbit n p) 2 = 1 := by simpa [valuation_shift] using h2
  have v3 : valuation (orbit n p) 3 = 3 := by simpa [valuation_shift] using h3
  obtain ⟨q, hq⟩ := lowBand_macro42_shape v0 v1 v2 v3
  obtain ⟨ha, hb, hv0, hv1, hv2⟩ := lowBand_macro42_encounter_chart q
  refine ⟨96 * q + 59, by omega, by omega, ?_, ?_, ?_, hv0, hv1, hv2⟩
  · rw [hq] at hheight
    omega
  · rw [hq]
    omega
  · rw [orbit_shift, hq, ha, hb]

/-- The convergence consequence retains the explicit smaller-source premise. -/
theorem lowBand_reentry_founded {n p : ℕ}
    (hheight : 3 * orbit n p ≤ 4 * n - 2)
    (h0 : valuation n p = 1) (h1 : valuation n (p + 1) = 1)
    (h2 : valuation n (p + 2) = 1) (h3 : valuation n (p + 3) = 3)
    (hsmaller : ∀ a < n, 0 < a → a % 2 = 1 → reachesOne a) :
    reachesOne n := by
  obtain ⟨z, hz, ho, hlt, _, hm, _⟩ :=
    lowBand_reentry_smaller_source hheight h0 h1 h2 h3
  apply reaches_one_of_smaller_source_exit hsmaller
  exact ⟨z, p + 4, 3, hz, ho, hlt, hm.symm⟩

private theorem lb_excursion_core {n a b c y : ℕ}
    (f0 : 2 * a = 3 * n + 1) (f1 : 2 * b = 3 * a + 1)
    (f2 : 4 * c = 3 * b + 1) (f3 : 4 * y = 3 * c + 1)
    (ho : y % 2 = 1) :
    n ≤ y ∧ 3 * y ≤ 4 * n - 2 ∧ 64 * y = 81 * n + 73 ∧ n % 128 = 71 := by
  have ha : 64 * y = 81 * n + 73 := by omega
  clear f0 f1 f2 f3
  have hb : 128 * (y / 2) = 81 * n + 9 := by
    have hh := Nat.mod_add_div y 2
    rw [ho] at hh
    nlinarith
  have hm : (n + 441) % 128 = 0 := by
    calc
      (n + 441) % 128 = (128 * (31 * n) + (n + 441)) % 128 := by
        clear ha hb ho
        omega
      _ = (49 * (81 * n + 9)) % 128 := by congr 1; ring
      _ = (49 * (128 * (y / 2))) % 128 := by rw [hb]
      _ = 0 := by
        exact Nat.mod_eq_zero_of_dvd ⟨49 * (y / 2), by ring⟩
  have hr : n % 128 = 71 := by
    clear ha hb ho
    omega
  have hn : 71 ≤ n := by
    calc
      71 = n % 128 := hr.symm
      _ ≤ n := Nat.mod_le _ _
  clear hb hm ho
  refine ⟨?_, ?_, ha, hr⟩
  · nlinarith
  · have hh : 3 * y + 2 ≤ 4 * n := by nlinarith
    omega

/-- The actual prefix1122 itself forces the low band, with final odd bit. -/
theorem lowBand_excursion1122_forces_band {n : ℕ}
    (h0 : valuation n 0 = 1) (h1 : valuation n 1 = 1)
    (h2 : valuation n 2 = 2) (h3 : valuation n 3 = 2) :
    n ≤ orbit n 4 ∧ 3 * orbit n 4 ≤ 4 * n - 2 ∧
      64 * orbit n 4 = 81 * n + 73 ∧ n % 128 = 71 := by
  have f0 := step_factor n
  have f1 := step_factor (orbit n 1)
  have f2 := step_factor (orbit n 2)
  have f3 := step_factor (orbit n 3)
  change 2 ^ valuation n 0 * orbit n 1 = 3 * n + 1 at f0
  change 2 ^ valuation n 1 * orbit n 2 = 3 * orbit n 1 + 1 at f1
  change 2 ^ valuation n 2 * orbit n 3 = 3 * orbit n 2 + 1 at f2
  change 2 ^ valuation n 3 * orbit n 4 = 3 * orbit n 3 + 1 at f3
  rw [h0] at f0
  rw [h1] at f1
  rw [h2] at f2
  rw [h3] at f3
  norm_num only [Nat.reducePow] at f0 f1 f2 f3
  have ho := step_odd (orbit n 3)
  change orbit n 4 % 2 = 1 at ho
  exact lb_excursion_core f0 f1 f2 f3 ho

/-- A concrete meeting above the original seed, with a smaller source. -/
theorem lowBand_example3399 :
    orbit 3399 8 = 5447 ∧ orbit 3227 3 = 5447 ∧
      3227 < (3399 : ℕ) ∧ 3399 < (5447 : ℕ) := by
  have s0 : step 3399 = 5099 := by
    apply step_eq_of_odd_factor (k := 1) <;> norm_num
  have s1 : step 5099 = 7649 := by
    apply step_eq_of_odd_factor (k := 1) <;> norm_num
  have s2 : step 7649 = 5737 := by
    apply step_eq_of_odd_factor (k := 2) <;> norm_num
  have s3 : step 5737 = 4303 := by
    apply step_eq_of_odd_factor (k := 2) <;> norm_num
  have hp : orbit 3399 4 = 4303 := by
    simp only [orbit_succ, orbit_zero, s0, s1, s2, s3]
  have hc := lowBand_macro42_encounter_chart 33
  norm_num only [Nat.reduceMul, Nat.reduceAdd] at hc
  refine ⟨?_, hc.2.1, by norm_num, by norm_num⟩
  rw [show (8 : ℕ) = 4 + 4 by norm_num, orbit_shift, hp]
  exact hc.1

end CollatzBandExit
