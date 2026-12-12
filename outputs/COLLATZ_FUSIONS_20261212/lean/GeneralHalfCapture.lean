import MixedExteriorCapture
import EpisodeComposition

/-! General previous-half capture at one REAL maximal-one macro.
The last original valuation is b+1; the source's last valuation is b-1.
Neither this module nor its actual-word hypotheses assert universal activation.
-/
set_option Elab.async false
namespace CollatzBandExit

private theorem gh_exact_valuation {x a y : ℕ}
    (hf : 3 * x + 1 = 2 ^ a * y) (hy : y % 2 = 1) :
    padicValNat 2 (3 * x + 1) = a := by
  have hn : y ≠ 0 := by omega
  have hv : padicValNat 2 y = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro hd
    have hm := Nat.mod_eq_zero_of_dvd hd
    omega
  rw [hf, padicValNat.mul (by positivity) hn,
    padicValNat.prime_pow, hv, Nat.add_zero]

private theorem gh_two_power {m : ℕ} (hm : 1 ≤ m) :
    2 ^ m = 2 * 2 ^ (m - 1) := by
  calc
    2 ^ m = 2 ^ ((m - 1) + 1) := by congr 1; omega
    _ = 2 * 2 ^ (m - 1) := by rw [pow_succ]; ring

private theorem gh_four_power {m : ℕ} (hm : 2 ≤ m) :
    2 ^ m = 4 * 2 ^ (m - 2) := by
  conv_lhs => rw [show m = (m - 2) + 2 by omega, pow_add]
  norm_num
  ring

private theorem gh_seed_mod_four {x m u : ℕ}
    (hm : 2 ≤ m) (hx : x + 1 = 2 ^ m * u) : x % 4 = 3 := by
  have hf : x + 1 = 4 * (2 ^ (m - 2) * u) := by
    rw [hx, gh_four_power hm]
    ring
  omega

private theorem gh_mod_core {p t : ℕ} (h : 4 * t + 1 = 3 * p) : p % 4 = 3 := by omega

private theorem gh_source_core {s v q : ℕ}
    (hs : s + 1 = 2 * q) (hv : 2 * v + 1 = 3 * q) :
    3 * s + 1 = 4 * v := by omega

private theorem gh_final_core {v z : ℕ} (h : 2 * z + 1 = 3 * (2 * v + 1)) :
    3 * v + 1 = z := by omega

/-- All source valuations and the encounter use the actual map, including
empty prefix m=2 and terminal b-1=1 when b=2. -/
theorem general_half_word_and_encounter {x a m b u : ℕ}
    (hm : 2 ≤ m) (hx : x + 1 = 2 ^ m * u) (hu : u % 2 = 1)
    (hb : 2 ≤ b) (hterminal : valuation x (m - 1) = b + 1)
    (ha : 2 * a + 1 = x) :
    0 < a ∧ a % 2 = 1 ∧ a < x ∧
      (∀ i < m - 2, valuation a i = 1) ∧
      valuation a (m - 2) = 2 ∧
      valuation a (m - 1) = b - 1 ∧ orbit a m = orbit x m := by
  have hmod := gh_seed_mod_four hm hx
  have haodd : a % 2 = 1 := by omega
  have hap : 0 < a := by omega
  have hal : a < x := by omega
  have haf : a + 1 = 2 ^ (m - 1) * u := by
    rw [gh_two_power (by omega : 1 ≤ m)] at hx
    nlinarith
  have har : a + 1 = 2 ^ ((m - 2) + 1) * u := by
    simpa only [show (m - 2) + 1 = m - 1 by omega] using haf
  have hs := run_terminal_shift har hu
  have hf := mixed_macro_terminal_factor (by omega : 1 ≤ m) hx hu hterminal
  have hp3 : 3 ^ m * u = 3 * (3 ^ (m - 1) * u) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    ring
  have hprod : (3 ^ (m - 1) * u) % 4 = 3 := by
    apply gh_mod_core (t := 2 ^ (b - 2) * orbit x m)
    calc
      4 * (2 ^ (b - 2) * orbit x m) + 1 = 2 ^ b * orbit x m + 1 := by
        rw [gh_four_power hb]
        ring
      _ = 3 ^ m * u := hf
      _ = _ := hp3
  let v := (3 ^ (m - 1) * u) / 2
  have hv : 2 * v + 1 = 3 ^ (m - 1) * u := by dsimp [v]; omega
  have hvodd : v % 2 = 1 := by dsimp [v]; omega
  have hpstep : 3 ^ (m - 1) * u = 3 * (3 ^ (m - 2) * u) := by
    conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]
    ring
  have hsf : 3 * orbit a (m - 2) + 1 = 2 ^ 2 * v := by
    norm_num
    exact gh_source_core hs (hv.trans hpstep)
  have hstep : step (orbit a (m - 2)) = v :=
    step_eq_of_odd_factor hsf hvodd
  have hav : orbit a (m - 1) = v := by
    calc
      orbit a (m - 1) = orbit a ((m - 2) + 1) := by congr 1; omega
      _ = step (orbit a (m - 2)) := rfl
      _ = v := hstep
  have hyodd : orbit x m % 2 = 1 := orbit_odd (by omega) m
  have hlast : 3 * v + 1 = 2 ^ (b - 1) * orbit x m := by
    apply gh_final_core
    calc
      2 * (2 ^ (b - 1) * orbit x m) + 1 = 2 ^ b * orbit x m + 1 := by
        rw [gh_two_power (by omega : 1 ≤ b)]
        ring
      _ = 3 ^ m * u := hf
      _ = 3 * (2 * v + 1) := by rw [hp3, hv]
  have hlaststep : step v = orbit x m := step_eq_of_odd_factor hlast hyodd
  refine ⟨hap, haodd, hal, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact run_valuation_one har hu hi
  · unfold valuation
    exact gh_exact_valuation hsf hvodd
  · unfold valuation
    rw [hav]
    exact gh_exact_valuation hlast hyodd
  · calc
      orbit a m = orbit a ((m - 1) + 1) := by congr 1; omega
      _ = step (orbit a (m - 1)) := rfl
      _ = step v := by rw [hav]
      _ = orbit x m := hlaststep

/-- A concrete positive odd source below the macro's input exists. The
source is a=(x-1)/2, specified without truncated subtraction. -/
theorem general_half_capture {x m b u : ℕ}
    (hm : 2 ≤ m) (hx : x + 1 = 2 ^ m * u) (hu : u % 2 = 1)
    (hb : 2 ≤ b) (hterminal : valuation x (m - 1) = b + 1) :
    ∃ a : ℕ, 2 * a + 1 = x ∧ 0 < a ∧ a % 2 = 1 ∧ a < x ∧
      (∀ i < m - 2, valuation a i = 1) ∧
      valuation a (m - 2) = 2 ∧
      valuation a (m - 1) = b - 1 ∧ orbit a m = orbit x m := by
  have hxmod := gh_seed_mod_four hm hx
  let a := x / 2
  have ha : 2 * a + 1 = x := by dsimp [a]; omega
  exact ⟨a, ha, general_half_word_and_encounter hm hx hu hb hterminal ha⟩

/-- Late encounters compare to the ORIGINAL seed, not the macro's input. -/
theorem general_half_height_iff {N x a : ℕ} (ha : 2 * a + 1 = x) :
    a < N ↔ x < 2 * N + 1 := by omega

/-- Equal odd-return clocks do not mean equal microstep clocks: the half
source uses one fewer division by two. -/
theorem general_half_valuation_sums {x a m b u : ℕ}
    (hm : 2 ≤ m) (hx : x + 1 = 2 ^ m * u) (hu : u % 2 = 1)
    (hb : 2 ≤ b) (hterminal : valuation x (m - 1) = b + 1)
    (ha : 2 * a + 1 = x) :
    valuationSum a m = m + b - 1 ∧ valuationSum x m = m + b := by
  obtain ⟨_, _, _, _, ha2, hab, _⟩ :=
    general_half_word_and_encounter hm hx hu hb hterminal ha
  have haf : a + 1 = 2 ^ (m - 1) * u := by
    rw [gh_two_power (by omega : 1 ≤ m)] at hx
    nlinarith
  have har : a + 1 = 2 ^ ((m - 2) + 1) * u := by
    simpa only [show (m - 2) + 1 = m - 1 by omega] using haf
  have hxr : x + 1 = 2 ^ ((m - 1) + 1) * u := by
    simpa only [show (m - 1) + 1 = m by omega] using hx
  have hsa := run_prefix_valuationSum har hu (m - 2) le_rfl
  have hsx := run_prefix_valuationSum hxr hu (m - 1) le_rfl
  have hsa1 : valuationSum a (m - 1) = m := by
    calc
      valuationSum a (m - 1) = valuationSum a ((m - 2) + 1) := by congr 1; omega
      _ = valuationSum a (m - 2) + valuation a (m - 2) := rfl
      _ = (m - 2) + 2 := by rw [hsa, ha2]
      _ = m := by omega
  constructor
  · calc
      valuationSum a m = valuationSum a ((m - 1) + 1) := by congr 1; omega
      _ = valuationSum a (m - 1) + valuation a (m - 1) := rfl
      _ = m + (b - 1) := by rw [hsa1, hab]
      _ = m + b - 1 := by omega
  · calc
      valuationSum x m = valuationSum x ((m - 1) + 1) := by congr 1; omega
      _ = valuationSum x (m - 1) + valuation x (m - 1) := rfl
      _ = (m - 1) + (b + 1) := by rw [hsx, hterminal]
      _ = m + b := by omega

private theorem gh_four_two_lt_three {m : ℕ} (hm : 4 ≤ m) :
    4 * 2 ^ m < 3 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ, pow_succ]
    have hp : 0 < (2 : ℕ) ^ m := by positivity
    nlinarith

private theorem gh_boundary_core {X Y A D u : ℕ}
    (hx : X + 1 = D * u) (hy : 2 * Y + 1 = A * u)
    (hc : 4 * D < A) (hu : 0 < u) : 2 * X + 1 < Y := by
  have hprod := Nat.mul_lt_mul_of_pos_right hc hu
  nlinarith

/-- Beyond m=3, the initial b=1 boundary is too high even for the improved
half-source gate. This does NOT rule out a later checkpoint or another source. -/
theorem general_b1_first_boundary_above_half_gate {x m u : ℕ}
    (hm : 4 ≤ m) (hx : x + 1 = 2 ^ m * u) (hu : u % 2 = 1)
    (hterminal : valuation x (m - 1) = 2) :
    2 * x + 1 < orbit x m := by
  have hf := mixed_macro_terminal_factor (b := 1)
    (by omega : 1 ≤ m) hx hu hterminal
  change 2 * orbit x m + 1 = 3 ^ m * u at hf
  exact gh_boundary_core hx hf (gh_four_two_lt_three hm) (by omega)

end CollatzBandExit
