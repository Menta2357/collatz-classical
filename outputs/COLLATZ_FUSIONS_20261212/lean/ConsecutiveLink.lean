import RunRecovery

namespace CollatzBandExit

/-- The next cofactor is linked to the ACTUAL terminal state and valuation.
The next factorization is explicit; no independent cofactor is sampled. -/
theorem consecutive_cofactor_link {x L u K v : ℕ}
    (hx : x + 1 = 2 ^ (L + 1) * u) (hu : u % 2 = 1)
    (hy : orbit x (L + 1) + 1 = 2 ^ (K + 1) * v) :
    3 ^ (L + 1) * u + 2 ^ runCompensation x L =
      2 ^ (runCompensation x L + (K + 1)) * v + 1 := by
  have ht := run_terminal_identity hx hu
  calc
    _ = (2 ^ runCompensation x L * orbit x (L + 1) + 1) +
        2 ^ runCompensation x L := by rw [ht]
    _ = 2 ^ runCompensation x L * (orbit x (L + 1) + 1) + 1 := by ring
    _ = 2 ^ runCompensation x L * (2 ^ (K + 1) * v) + 1 := by rw [hy]
    _ = _ := by
      rw [pow_add (2 : ℕ) (runCompensation x L) (K + 1)]
      ring

theorem two_pow_mod_three (k : ℕ) :
    2 ^ k % 3 = if k % 2 = 0 then 1 else 2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k % 2 = 0
    · have hs : (k + 1) % 2 = 1 := by omega
      simp [pow_succ, Nat.mul_mod, ih, hk, hs]
    · have hs : (k + 1) % 2 = 0 := by omega
      simp [pow_succ, Nat.mul_mod, ih, hk, hs]

/-- Compensation parity determines which nonzero mod-three state is reached. -/
theorem consecutive_next_state_mod_three {x L u : ℕ}
    (hx : x + 1 = 2 ^ (L + 1) * u) (hu : u % 2 = 1) :
    orbit x (L + 1) % 3 =
      if runCompensation x L % 2 = 0 then 2 else 1 := by
  have ht := run_terminal_identity hx hu
  have hm := congrArg (fun z : ℕ => z % 3) ht
  have hthree : 3 ^ (L + 1) % 3 = 0 := by simp [pow_succ, Nat.mul_mod]
  simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, hthree, Nat.zero_mul] at hm
  rw [two_pow_mod_three] at hm
  have hy := Nat.mod_lt (orbit x (L + 1)) (by decide : 0 < 3)
  by_cases hb : runCompensation x L % 2 = 0
  · simp [hb] at hm ⊢
    omega
  · simp [hb] at hm ⊢
    omega

/-- Exact mod-three restriction on the next cofactor. This is a structural
compatibility constraint, not a frequency or compensation theorem. -/
theorem consecutive_next_cofactor_div_three_iff {x L u K v : ℕ}
    (hx : x + 1 = 2 ^ (L + 1) * u) (hu : u % 2 = 1)
    (hy : orbit x (L + 1) + 1 = 2 ^ (K + 1) * v) :
    v % 3 = 0 ↔ runCompensation x L % 2 = 0 := by
  have hs := consecutive_next_state_mod_three hx hu
  have hm := congrArg (fun z : ℕ => z % 3) hy
  simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] at hm
  rw [two_pow_mod_three] at hm
  have hv := Nat.mod_lt v (by decide : 0 < 3)
  by_cases hb : runCompensation x L % 2 = 0
  · simp only [if_pos hb] at hs
    rw [hs] at hm
    simp only [hb, iff_true]
    by_cases hk : (K + 1) % 2 = 0 <;> simp [hk] at hm <;> omega
  · simp only [if_neg hb] at hs
    rw [hs] at hm
    simp only [hb, iff_false]
    by_cases hk : (K + 1) % 2 = 0 <;> simp [hk] at hm <;> omega

/-- If compensation is odd, next cofactor is 2 mod3 for even next length,
and 1 mod3 for odd next length: the Nat form of (-1)^(m_next+1). -/
theorem consecutive_next_cofactor_mod_three_of_odd {x L u K v : ℕ}
    (hx : x + 1 = 2 ^ (L + 1) * u) (hu : u % 2 = 1)
    (hy : orbit x (L + 1) + 1 = 2 ^ (K + 1) * v)
    (hb : runCompensation x L % 2 = 1) :
    v % 3 = if (K + 1) % 2 = 0 then 2 else 1 := by
  have hs := consecutive_next_state_mod_three hx hu
  have hb0 : ¬ runCompensation x L % 2 = 0 := by omega
  simp only [if_neg hb0] at hs
  have hm := congrArg (fun z : ℕ => z % 3) hy
  simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] at hm
  rw [two_pow_mod_three, hs] at hm
  have hv := Nat.mod_lt v (by decide : 0 < 3)
  by_cases hk : (K + 1) % 2 = 0
  · simp [hk] at hm ⊢
    omega
  · simp [hk] at hm ⊢
    omega

end CollatzBandExit
