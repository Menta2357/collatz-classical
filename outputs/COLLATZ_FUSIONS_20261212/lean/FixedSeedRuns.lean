import ExpansiveChain

namespace CollatzBandExit

/-- A finite prefix of actual (valuation 1, valuation 2) macros. -/
def twoOnePrefix (x r : ℕ) : Prop :=
  ∀ j < r, orbit x (2 * j) % 16 = 11

/-- Exact maximum length of this particular uninterrupted pattern. -/
def twoOneMax (x : ℕ) : ℕ := (padicValNat 2 (x + 5) - 1) / 3

/-- The residue criterion is EXACTLY the real valuation word (1,2). -/
theorem one_macro_iff {x : ℕ} (hodd : x % 2 = 1) :
    x % 16 = 11 ↔ valuation x 0 = 1 ∧ valuation x 1 = 2 := by
  constructor
  · intro hx
    constructor
    · change padicValNat 2 (3 * x + 1) = 1
      exact valuation_eq_one_of_mod_four (by omega)
    · have he : x = 16 * (x / 16) + 11 := by omega
      have hv := two_one_macro_terminal_valuation (x / 16)
      rwa [← he] at hv
  · rintro ⟨h0, h1⟩
    have hf0 := step_factor x
    change 2 ^ valuation x 0 * orbit x 1 = 3 * x + 1 at hf0
    rw [h0] at hf0
    change 2 * orbit x 1 = 3 * x + 1 at hf0
    have hf1 := step_factor (orbit x 1)
    change 2 ^ valuation x 1 * orbit x 2 = 3 * orbit x 1 + 1 at hf1
    rw [h1] at hf1
    change 4 * orbit x 2 = 3 * orbit x 1 + 1 at hf1
    have hcombined : 8 * orbit x 2 = 9 * x + 5 := by omega
    have ho := orbit_odd hodd 2
    omega

/-- The entire residue-defined prefix coincides with the literal valuation
word (1,2) repeated r times, preserving every actual orbit index. -/
theorem twoOnePrefix_iff_valuations {x r : ℕ} (hx : x % 2 = 1) :
    twoOnePrefix x r ↔
      ∀ j < r, valuation x (2 * j) = 1 ∧ valuation x (2 * j + 1) = 2 := by
  constructor
  · intro hp j hj
    have hs0 : valuation x (2 * j) = valuation (orbit x (2 * j)) 0 := by
      simpa only [Nat.add_zero] using valuation_shift x (2 * j) 0
    rw [hs0, valuation_shift x (2 * j) 1]
    exact (one_macro_iff (orbit_odd hx (2 * j))).mp (hp j hj)
  · intro hp j hj
    apply (one_macro_iff (orbit_odd hx (2 * j))).mpr
    have hs0 : valuation x (2 * j) = valuation (orbit x (2 * j)) 0 := by
      simpa only [Nat.add_zero] using valuation_shift x (2 * j) 0
    have hv := hp j hj
    rwa [hs0, valuation_shift x (2 * j) 1] at hv

/-- Each actual expansive macro consumes exactly three units of the
2-adic valuation of x+5. This potential is local to this pattern. -/
theorem two_one_potential_valuation_drop {x : ℕ} (hx : x % 16 = 11) :
    padicValNat 2 (x + 5) = 3 + padicValNat 2 (orbit x 2 + 5) := by
  have hf := two_one_macro_shift_of_mod16 hx
  have hv := congrArg (padicValNat 2) hf
  have h8 : padicValNat 2 8 = 3 := by
    change padicValNat 2 (2 ^ 3) = 3
    exact padicValNat.prime_pow 3
  have h9 : padicValNat 2 9 = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    decide
  rw [padicValNat.mul (p := 2) (a := 8) (b := orbit x 2 + 5)
      (by decide) (by omega),
    padicValNat.mul (p := 2) (a := 9) (b := x + 5)
      (by decide) (by omega), h8, h9] at hv
  simpa only [Nat.zero_add] using hv.symm

/-- Telescoping along the same actual orbit, with no reset between macros. -/
theorem twoOnePrefix_valuation {x r : ℕ} (hp : twoOnePrefix x r) :
    padicValNat 2 (x + 5) =
      3 * r + padicValNat 2 (orbit x (2 * r) + 5) := by
  revert hp
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hp
    have hp0 : twoOnePrefix x r := by
      intro j hj
      exact hp j (by omega)
    have hi := ih hp0
    have hs := two_one_potential_valuation_drop (hp r (by omega))
    rw [← orbit_shift] at hs
    have ht : 2 * r + 2 = 2 * (r + 1) := by omega
    rw [ht] at hs
    omega

private theorem two_one_power_identity (r : ℕ) :
    2 ^ (3 * r + 1) = 2 * 8 ^ r := by
  rw [pow_add, pow_mul]
  norm_num [Nat.mul_comm]

private theorem shifted_odd_valuation_pos {x : ℕ} (hx : x % 2 = 1) :
    1 ≤ padicValNat 2 (x + 5) := by
  have hd : 2 ∣ x + 5 := Nat.dvd_of_mod_eq_zero (by omega)
  exact one_le_padicValNat_of_dvd (by omega) hd

/-- Exact characterization for a FIXED odd seed. Oddness is essential also
for r=0: the prefix is empty while the divisor is still 2. -/
theorem twoOnePrefix_iff_dvd {x r : ℕ} (hx : x % 2 = 1) :
    twoOnePrefix x r ↔ 2 ^ (3 * r + 1) ∣ x + 5 := by
  constructor
  · intro hp
    have hv := twoOnePrefix_valuation hp
    have he := shifted_odd_valuation_pos (orbit_odd hx (2 * r))
    apply (padicValNat_dvd_iff_le (by omega : x + 5 ≠ 0)).mpr
    omega
  · rintro ⟨u, hu⟩
    have hshape : x + 5 = 2 * 8 ^ r * u := by
      rw [← two_one_power_identity]
      exact hu
    have hup : 0 < u := by
      apply Nat.pos_of_ne_zero
      intro hz
      rw [hz, mul_zero] at hu
      omega
    intro j hj
    exact expansive_chain_prefix_mod16 hshape hup hj

theorem twoOnePrefix_iff_le_max {x r : ℕ} (hx : x % 2 = 1) :
    twoOnePrefix x r ↔ r ≤ twoOneMax x := by
  rw [twoOnePrefix_iff_dvd hx, padicValNat_dvd_iff_le (by omega : x + 5 ≠ 0)]
  have hv := shifted_odd_valuation_pos hx
  dsimp [twoOneMax]
  omega

theorem twoOnePrefix_bound {x r : ℕ} (hx : x % 2 = 1) (hp : twoOnePrefix x r) :
    r ≤ (padicValNat 2 (x + 5) - 1) / 3 :=
  (twoOnePrefix_iff_le_max hx).mp hp

theorem twoOnePrefix_max {x : ℕ} (hx : x % 2 = 1) :
    twoOnePrefix x (twoOneMax x) :=
  (twoOnePrefix_iff_le_max hx).mpr (by omega)

theorem twoOnePrefix_not_succmax {x : ℕ} (hx : x % 2 = 1) :
    ¬ twoOnePrefix x (twoOneMax x + 1) := by
  intro hp
  have := (twoOnePrefix_iff_le_max hx).mp hp
  omega

/-- The seed-dependent maximum is an actual exit from this residue pattern,
not a claim of descent below x or of no later reentry. -/
theorem twoOneMax_exit {x : ℕ} (hx : x % 2 = 1) :
    orbit x (2 * twoOneMax x) % 16 ≠ 11 := by
  intro hlast
  have hp := twoOnePrefix_max hx
  apply twoOnePrefix_not_succmax hx
  intro j hj
  by_cases hlt : j < twoOneMax x
  · exact hp j hlt
  · have he : j = twoOneMax x := by omega
    simpa only [he] using hlast

end CollatzBandExit
