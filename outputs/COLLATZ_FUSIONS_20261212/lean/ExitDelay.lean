import RunCompression
import EpisodeComposition

namespace CollatzBandExit

/-- Exact terminal valuation, proved from divisibility and its next boundary. -/
theorem valuation_eq_two_of_mod_eight {x : ℕ} (hx : x % 8 = 1) :
    padicValNat 2 (3 * x + 1) = 2 := by
  have hd : 2 ^ 2 ∣ 3 * x + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    norm_num
    omega
  have hlo := (padicValNat_dvd_iff_le (by omega : 3 * x + 1 ≠ 0)).mp hd
  have hhi : ¬ 3 ≤ padicValNat 2 (3 * x + 1) := by
    intro h
    have he := (padicValNat_dvd_iff_le (by omega : 3 * x + 1 ≠ 0)).mpr h
    have hm := Nat.mod_eq_zero_of_dvd he
    norm_num at hm
    omega
  omega

/-- The UV239 tail has exactly H valuations one, then valuation two.
This local statement does not assert its CRT attachment to every finite history. -/
theorem exitDelay_terminal_two {v H d : ℕ}
    (hv : v + 1 = 2 ^ (H + 1) * d) (hd : d % 2 = 1)
    (hterminal : (3 ^ (H + 1) * d) % 4 = 3) :
    valuation v H = 2 := by
  have hs := run_terminal_shift hv hd
  have hm : (3 ^ H * d) % 4 = 1 := by
    rw [pow_succ] at hterminal
    have hm4 := Nat.mod_lt (3 ^ H * d) (by decide : 0 < 4)
    have hrewrite : 3 ^ H * 3 * d = 3 * (3 ^ H * d) := by ring
    rw [hrewrite, Nat.mul_mod] at hterminal
    norm_num at hterminal
    omega
  have hx8 : orbit v H % 8 = 1 := by omega
  exact valuation_eq_two_of_mod_eight hx8

theorem exitDelay_prefix_ge {v H d : ℕ}
    (hv : v + 1 = 2 ^ (H + 1) * d) (hd : d % 2 = 1) :
    ∀ j, j ≤ H → v ≤ orbit v j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    exact (ih (by omega)).trans (run_prefix_strict_growth hv hd (by omega)).le

/-- Even the final exact-two return stays above the tail's entry:
its last pair is (1,2), so 8z'=9z+5. -/
theorem exitDelay_final_gt {v H d : ℕ} (hH : 1 ≤ H)
    (hv : v + 1 = 2 ^ (H + 1) * d) (hd : d % 2 = 1)
    (hterminal : (3 ^ (H + 1) * d) % 4 = 3) :
    v < orbit v (H + 1) := by
  have hp := exitDelay_prefix_ge hv hd (H - 1) (by omega)
  have hstep := step_factor (orbit v (H - 1))
  change 2 ^ valuation v (H - 1) * orbit v (H - 1 + 1) =
    3 * orbit v (H - 1) + 1 at hstep
  rw [run_valuation_one hv hd (by omega)] at hstep
  have he : H - 1 + 1 = H := by omega
  rw [he] at hstep
  have hlast := step_factor (orbit v H)
  change 2 ^ valuation v H * orbit v (H + 1) = 3 * orbit v H + 1 at hlast
  rw [exitDelay_terminal_two hv hd hterminal] at hlast
  norm_num only [Nat.reducePow] at hstep hlast
  omega

/-- Delay at an actual historical checkpoint. The original seed is retained. -/
theorem exitDelay_above_original {n p H d : ℕ} (hH : 1 ≤ H)
    (hv : orbit n p + 1 = 2 ^ (H + 1) * d) (hd : d % 2 = 1)
    (hterminal : (3 ^ (H + 1) * d) % 4 = 3)
    (hdebt : n < orbit n p) :
    ∀ j, j ≤ H + 1 → n < orbit n (p + j) := by
  intro j hj
  rw [orbit_shift]
  by_cases hle : j ≤ H
  · exact hdebt.trans_le (exitDelay_prefix_ge hv hd j hle)
  · have he : j = H + 1 := by omega
    rw [he]
    exact hdebt.trans (exitDelay_final_gt hH hv hd hterminal)

/-- The same physical delay has a strictly negative global recovery margin.
No cost is discarded when the checkpoint changes. -/
theorem exitDelay_global_margin_neg {n p H d : ℕ} (hH : 1 ≤ H)
    (hv : orbit n p + 1 = 2 ^ (H + 1) * d) (hd : d % 2 = 1)
    (hterminal : (3 ^ (H + 1) * d) % 4 = 3)
    (hdebt : n < orbit n p) {j : ℕ} (hj : j ≤ H + 1) :
    (n : ℚ) * (ratio n (p + j) - 1) < additiveCost n (p + j) := by
  have hh := exitDelay_above_original hH hv hd hterminal hdebt j hj
  have hq : (n : ℚ) < orbit n (p + j) := by exact_mod_cast hh
  have hg := ratio_pos n (p + j)
  have hm : margin n (p + j) < 0 := by
    rw [margin_identity]
    exact mul_neg_of_pos_of_neg hg (sub_neg.mpr hq)
  unfold margin at hm
  linarith

private theorem three_pow_mod_four (k : ℕ) : 3 ^ k % 4 = 1 ∨ 3 ^ k % 4 = 3 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> simp [h]

/-- Arbitrarily long physical tails exist, including their exact terminal
valuation and every prefix. The seed depends on H; no infinite counterorbit
or arbitrary-history CRT theorem is asserted here. -/
theorem exists_exitDelay_tail (H : ℕ) (hH : 1 ≤ H) :
    ∃ v : ℕ, 0 < v ∧ v % 2 = 1 ∧
      (∀ j, j < H → valuation v j = 1) ∧ valuation v H = 2 ∧
      (∀ j, j ≤ H + 1 → v ≤ orbit v j) ∧ v < orbit v (H + 1) := by
  let d := 3 ^ (H + 2)
  let v := 2 ^ (H + 1) * d - 1
  have hd : d % 2 = 1 := by simp [d, Nat.pow_mod]
  have hp : 2 ≤ 2 ^ (H + 1) := by
    have h := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ H + 1)
    simpa using h
  have hdp : 1 ≤ d := by
    have hpos : 0 < d := by dsimp [d]; positivity
    omega
  have hprod : 2 ≤ 2 ^ (H + 1) * d := by nlinarith
  have hv : v + 1 = 2 ^ (H + 1) * d := by dsimp [v]; omega
  have hodd : v % 2 = 1 := by
    have he : v + 1 = 2 * (2 ^ H * d) := by rw [hv, pow_succ]; ring
    omega
  have ht : (3 ^ (H + 1) * d) % 4 = 3 := by
    have he : H + 2 = H + 1 + 1 := by omega
    have hdval : d = 3 ^ (H + 1) * 3 := by
      dsimp [d]
      rw [he, pow_succ]
    rw [hdval]
    rcases three_pow_mod_four (H + 1) with h | h <;> norm_num [Nat.mul_mod, h]
  refine ⟨v, by dsimp [v]; omega, hodd, ?_, exitDelay_terminal_two hv hd ht, ?_,
    exitDelay_final_gt hH hv hd ht⟩
  · intro j hj
    exact run_valuation_one hv hd hj
  · intro j hj
    by_cases hle : j ≤ H
    · exact exitDelay_prefix_ge hv hd j hle
    · have he : j = H + 1 := by omega
      rw [he]
      exact (exitDelay_final_gt hH hv hd ht).le

end CollatzBandExit
