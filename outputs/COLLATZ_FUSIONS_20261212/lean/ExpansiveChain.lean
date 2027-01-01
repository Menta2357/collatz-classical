import RunRecovery

namespace CollatzBandExit

theorem step_16t_add_11 (t : ℕ) : step (16 * t + 11) = 24 * t + 17 := by
  apply step_eq_of_odd_factor (k := 1)
  · ring
  · omega

theorem step_24t_add_17 (t : ℕ) : step (24 * t + 17) = 18 * t + 13 := by
  apply step_eq_of_odd_factor (k := 2)
  · ring
  · omega

/-- One real macro with m=2 and b=1, not a freely assigned valuation word. -/
theorem two_one_macro_exact (t : ℕ) :
    orbit (16 * t + 11) 1 = 24 * t + 17 ∧
    orbit (16 * t + 11) 2 = 18 * t + 13 := by
  simp [orbit_succ, orbit_zero, step_16t_add_11, step_24t_add_17]

theorem two_one_macro_terminal_valuation (t : ℕ) :
    valuation (16 * t + 11) 1 = 2 := by
  change padicValNat 2 (3 * orbit (16 * t + 11) 1 + 1) = 2
  rw [(two_one_macro_exact t).1]
  have hf : 3 * (24 * t + 17) + 1 = 2 ^ 2 * (18 * t + 13) := by ring
  have hv : padicValNat 2 (18 * t + 13) = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro hd
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  rw [hf, padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow, hv]

theorem two_one_macro_shape (t : ℕ) :
    (4 * t + 3) % 2 = 1 ∧
    (16 * t + 11) + 1 = 2 ^ (1 + 1) * (4 * t + 3) ∧
    runCompensation (16 * t + 11) 1 = 1 := by
  refine ⟨by omega, by ring, ?_⟩
  unfold runCompensation
  rw [two_one_macro_terminal_valuation]

theorem two_one_macro_shift_of_mod16 {x : ℕ} (hx : x % 16 = 11) :
    8 * (orbit x 2 + 5) = 9 * (x + 5) := by
  have he : x = 16 * (x / 16) + 11 := by omega
  rw [he, (two_one_macro_exact (x / 16)).2]
  ring

theorem two_one_macro_grows_of_mod16 {x : ℕ} (hx : x % 16 = 11) :
    x < orbit x 2 := by
  have he : x = 16 * (x / 16) + 11 := by omega
  have hb := (two_one_macro_exact (x / 16)).2
  rw [← he] at hb
  omega

/-- Exact finite family: all displayed states belong to the SAME actual
orbit.  R is finite and the starting seed may depend on R. -/
theorem expansive_chain_prefix {n R u : ℕ}
    (hx : n + 5 = 2 * 8 ^ R * u) (_hu : 0 < u) :
    ∀ j : ℕ, j ≤ R →
      orbit n (2 * j) + 5 = 2 * 9 ^ j * 8 ^ (R - j) * u := by
  intro j
  induction j with
  | zero =>
    intro _
    simpa using hx
  | succ j ih =>
    intro hj
    have hp := ih (by omega)
    have he : R - j = (R - (j + 1)) + 1 := by omega
    have hd : 16 ∣ orbit n (2 * j) + 5 := by
      refine ⟨9 ^ j * 8 ^ (R - (j + 1)) * u, ?_⟩
      rw [hp, he, pow_succ]
      ring
    have hm : orbit n (2 * j) % 16 = 11 := by
      have := Nat.mod_eq_zero_of_dvd hd
      omega
    have hs := two_one_macro_shift_of_mod16 hm
    rw [← orbit_shift, hp] at hs
    have ht : 2 * j + 2 = 2 * (j + 1) := by omega
    rw [ht] at hs
    have hf :
        8 * (2 * 9 ^ (j + 1) * 8 ^ (R - (j + 1)) * u) =
          9 * (2 * 9 ^ j * 8 ^ (R - j) * u) := by
      rw [he, pow_succ, pow_succ]
      ring
    omega

theorem expansive_chain_prefix_mod16 {n R u j : ℕ}
    (hx : n + 5 = 2 * 8 ^ R * u) (hu : 0 < u) (hj : j < R) :
    orbit n (2 * j) % 16 = 11 := by
  have hp := expansive_chain_prefix hx hu j (by omega)
  have he : R - j = (R - (j + 1)) + 1 := by omega
  have hd : 16 ∣ orbit n (2 * j) + 5 := by
    refine ⟨9 ^ j * 8 ^ (R - (j + 1)) * u, ?_⟩
    rw [hp, he, pow_succ]
    ring
  have := Nat.mod_eq_zero_of_dvd hd
  omega

theorem expansive_chain_checkpoint_growth {n R u j : ℕ}
    (hx : n + 5 = 2 * 8 ^ R * u) (hu : 0 < u) (hj : j < R) :
    orbit n (2 * j) < orbit n (2 * (j + 1)) := by
  have hm := expansive_chain_prefix_mod16 hx hu hj
  have hg := two_one_macro_grows_of_mod16 hm
  rw [← orbit_shift] at hg
  have ht : 2 * j + 2 = 2 * (j + 1) := by omega
  rwa [ht] at hg

theorem expansive_chain_checkpoint_ge_start {n R u : ℕ}
    (hx : n + 5 = 2 * 8 ^ R * u) (hu : 0 < u) :
    ∀ j : ℕ, j ≤ R → n ≤ orbit n (2 * j) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hp := ih (by omega)
    have hg := expansive_chain_checkpoint_growth hx hu (by omega : j < R)
    omega

theorem expansive_chain_endpoint_grows {n R u : ℕ}
    (hx : n + 5 = 2 * 8 ^ R * u) (hu : 0 < u) (hR : 1 ≤ R) :
    n < orbit n (2 * R) := by
  have hp := expansive_chain_checkpoint_ge_start hx hu (R - 1) (by omega)
  have hg := expansive_chain_checkpoint_growth hx hu (by omega : R - 1 < R)
  have he : R - 1 + 1 = R := by omega
  rw [he] at hg
  omega

/-- Arbitrarily many EXPANSIVE macros can occur consecutively.  This is
forall finite R, exists seed n; it is NOT existence of one positive seed
realizing the pattern forever, nor a counterexample to eventual descent. -/
theorem arbitrarily_many_expansive_macros (R : ℕ) (hR : 1 ≤ R) :
    ∃ n : ℕ, 0 < n ∧ n % 2 = 1 ∧
      (∀ j < R, orbit n (2 * j) % 16 = 11) ∧
      (∀ j < R, orbit n (2 * j) < orbit n (2 * (j + 1))) ∧
      n < orbit n (2 * R) := by
  have hp : 8 ≤ 8 ^ R := by
    calc
      8 = 8 ^ (1 : ℕ) := by norm_num
      _ ≤ 8 ^ R := Nat.pow_le_pow_right (by omega) hR
  let n := 2 * 8 ^ R - 5
  have hx : n + 5 = 2 * 8 ^ R * 1 := by
    dsimp [n]
    omega
  have hn : 0 < n := by omega
  have hodd : n % 2 = 1 := by omega
  refine ⟨n, hn, hodd, ?_, ?_, expansive_chain_endpoint_grows hx (by decide) hR⟩
  · intro j hj
    exact expansive_chain_prefix_mod16 hx (by decide) hj
  · intro j hj
    exact expansive_chain_checkpoint_growth hx (by decide) hj

theorem two_one_macro_ratio_of_mod16 {x : ℕ} (hx : x % 16 = 11) :
    ratio x 2 = (8 / 9 : ℚ) := by
  have he : x = 16 * (x / 16) + 11 := by omega
  have hs := two_one_macro_shape (x / 16)
  have hr := run_ratio hs.2.1 hs.1
  rw [hs.2.2] at hr
  norm_num at hr
  rw [he]
  exact hr

theorem two_one_macro_additiveCost_of_mod16 {x : ℕ} (hx : x % 16 = 11) :
    additiveCost x 2 = (5 / 9 : ℚ) := by
  have he : x = 16 * (x / 16) + 11 := by omega
  have hs := two_one_macro_shape (x / 16)
  have hc := run_additiveCost hs.2.1 hs.1
  norm_num at hc
  rw [he]
  exact hc

/-- Ratios are composed along the same finite actual orbit prefix. -/
theorem expansive_chain_ratio {n R u : ℕ}
    (hx : n + 5 = 2 * 8 ^ R * u) (hu : 0 < u) :
    ∀ j : ℕ, j ≤ R → ratio n (2 * j) = (8 / 9 : ℚ) ^ j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hp := ih (by omega)
    have hm := expansive_chain_prefix_mod16 hx hu (by omega : j < R)
    have ht : 2 * (j + 1) = 2 * j + 2 := by omega
    rw [ht, ratio_shift, hp, two_one_macro_ratio_of_mod16 hm, pow_succ]

/-- The weighted additive cost remains bounded even across arbitrarily
long finite expansive chains.  Bounded cost alone does not force the
multiplicative ratio to reach the recovery threshold. -/
theorem expansive_chain_additiveCost {n R u : ℕ}
    (hx : n + 5 = 2 * 8 ^ R * u) (hu : 0 < u) :
    ∀ j : ℕ, j ≤ R →
      additiveCost n (2 * j) = 5 * (1 - (8 / 9 : ℚ) ^ j) := by
  intro j
  induction j with
  | zero => intro _; simp [additiveCost]
  | succ j ih =>
    intro hj
    have hp := ih (by omega)
    have hm := expansive_chain_prefix_mod16 hx hu (by omega : j < R)
    have hr := expansive_chain_ratio hx hu j (by omega)
    have ht : 2 * (j + 1) = 2 * j + 2 := by omega
    rw [ht, additiveCost_shift, hp, hr, two_one_macro_additiveCost_of_mod16 hm,
      pow_succ]
    ring

theorem expansive_chain_additiveCost_lt_five {n R u j : ℕ}
    (hx : n + 5 = 2 * 8 ^ R * u) (hu : 0 < u) (hj : j ≤ R) :
    additiveCost n (2 * j) < 5 := by
  rw [expansive_chain_additiveCost hx hu j hj]
  have hp : (0 : ℚ) < (8 / 9 : ℚ) ^ j := by positivity
  linarith

end CollatzBandExit

#print axioms CollatzBandExit.expansive_chain_prefix
#print axioms CollatzBandExit.arbitrarily_many_expansive_macros
#print axioms CollatzBandExit.expansive_chain_ratio
#print axioms CollatzBandExit.expansive_chain_additiveCost
#print axioms CollatzBandExit.expansive_chain_additiveCost_lt_five
