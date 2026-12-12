import CoalescenceTransfer

set_option Elab.async false

/-!
Mixed ancestral capture at an actual exterior macro.  A macro is certified
by its maximal valuation-one factorization and its ACTUAL terminal valuation.
The intermediate word is derived from that physical factorization.

The inverse depth is an explicit positive integer with two divisibility
guards.  No assertion about nu3, LTE, or universal guard occurrence is made.
The historical theorem retains the original seed, ratio and preceding cost.
-/

namespace CollatzBandExit

private theorem mixed_exact_valuation {x a y : ℕ}
    (hf : 3 * x + 1 = 2 ^ a * y) (hy : y % 2 = 1) :
    padicValNat 2 (3 * x + 1) = a := by
  have hyn : y ≠ 0 := by omega
  have hyv : padicValNat 2 y = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro hd
    have hm := Nat.mod_eq_zero_of_dvd hd
    omega
  rw [hf, padicValNat.mul (by positivity) hyn,
    padicValNat.prime_pow, hyv, Nat.add_zero]

/-- The full physical prefix follows from the maximal-run factorization. -/
theorem mixed_macro_prefix {x m u : ℕ}
    (hm : 1 ≤ m) (hx : x + 1 = 2 ^ m * u) (hu : u % 2 = 1)
    {i : ℕ} (hi : i < m - 1) : valuation x i = 1 := by
  have he : m - 1 + 1 = m := by omega
  have hr : x + 1 = 2 ^ (m - 1 + 1) * u := by simpa only [he] using hx
  exact run_valuation_one hr hu hi

theorem mixed_macro_terminal_factor {x m b u : ℕ}
    (hm : 1 ≤ m) (hx : x + 1 = 2 ^ m * u) (hu : u % 2 = 1)
    (hterminal : valuation x (m - 1) = b + 1) :
    2 ^ b * orbit x m + 1 = 3 ^ m * u := by
  have he : m - 1 + 1 = m := by omega
  have hr : x + 1 = 2 ^ (m - 1 + 1) * u := by simpa only [he] using hx
  have hv := run_terminal_valuation hr hu
  have hc : runCompensation x (m - 1) = b := by omega
  simpa only [he, hc] using run_terminal_identity hr hu

theorem mixed_macro_affine {x m b u : ℕ}
    (hm : 1 ≤ m) (hx : x + 1 = 2 ^ m * u) (hu : u % 2 = 1)
    (hterminal : valuation x (m - 1) = b + 1) :
    2 ^ (m + b) * orbit x m + 2 ^ m = 3 ^ m * (x + 1) := by
  have he : m - 1 + 1 = m := by omega
  have hr : x + 1 = 2 ^ (m - 1 + 1) * u := by simpa only [he] using hx
  have hv := run_terminal_valuation hr hu
  have hc : runCompensation x (m - 1) = b := by omega
  simpa only [he, hc] using run_affine_identity hr hu

/-- A subtraction-free version of the strict exterior condition. -/
theorem mixed_exterior_integer_iff (m b : ℕ) :
    4 * 3 ^ m < (5 * 2 ^ b - 1) * 2 ^ m ↔
      4 * 3 ^ m + 2 ^ m < 5 * 2 ^ (m + b) := by
  have hp : 0 < (2 : ℕ) ^ b := by positivity
  have hs : (5 * 2 ^ b - 1) + 1 = 5 * 2 ^ b := by omega
  have he : (5 * 2 ^ b - 1) * 2 ^ m + 2 ^ m = 5 * 2 ^ (m + b) := by
    calc
      _ = ((5 * 2 ^ b - 1) + 1) * 2 ^ m := by ring
      _ = (5 * 2 ^ b) * 2 ^ m := by rw [hs]
      _ = _ := by rw [pow_add]; ring
  omega

/-- The actual macro and a certified depth force the mixed inverse residue.
The parameter condition avoids evaluating a valuation at zero. -/
theorem mixed_macro_forces_divisibility {x m b u ell : ℕ}
    (hm : 1 ≤ m) (hx : x + 1 = 2 ^ m * u) (hu : u % 2 = 1)
    (hterminal : valuation x (m - 1) = b + 1)
    (hb : 3 ≤ b) (hell : ell ≤ m)
    (hdiv : 3 ^ ell ∣ 2 ^ b - 2) :
    3 ^ ell ∣ 2 * orbit x m + 1 := by
  have hf := mixed_macro_terminal_factor hm hx hu hterminal
  have hpow : 2 ≤ (2 : ℕ) ^ b := by
    have hp := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) (show 1 ≤ b by omega)
    simpa using hp
  have hsub : (2 ^ b - 2) + 2 = 2 ^ b := by omega
  have hmul : 2 ^ b * (2 * orbit x m + 1) =
      2 * (3 ^ m * u) + (2 ^ b - 2) := by nlinarith
  have hd3 : 3 ^ ell ∣ 3 ^ m := by
    refine ⟨3 ^ (m - ell), ?_⟩
    rw [← pow_add]
    congr 1
    omega
  obtain ⟨v, hv⟩ := hd3
  have hbig : 3 ^ ell ∣ 2 * (3 ^ m * u) := by
    refine ⟨2 * v * u, ?_⟩
    rw [hv]
    ring
  have hsum := dvd_add hbig hdiv
  rw [← hmul] at hsum
  have hcop : Nat.Coprime (3 ^ ell) (2 ^ b) :=
    ((by decide : Nat.Coprime 3 2).pow_left ell).pow_right b
  exact hcop.dvd_mul_left.mp hsum

/-- Strict exterior E5 yields the entry-only endpoint envelope. -/
theorem mixed_exterior_endpoint_bound {x m b u : ℕ}
    (hm : 1 ≤ m) (hx : x + 1 = 2 ^ m * u) (hu : u % 2 = 1)
    (hterminal : valuation x (m - 1) = b + 1)
    (hout : 4 * 3 ^ m < (5 * 2 ^ b - 1) * 2 ^ m) :
    2 * (2 * orbit x m + 1) < 5 * x + 7 := by
  have ha := mixed_macro_affine hm hx hu hterminal
  have he := (mixed_exterior_integer_iff m b).mp hout
  have hscaled := Nat.mul_lt_mul_of_pos_right he (by omega : 0 < x + 1)
  have hp : 0 < (2 : ℕ) ^ m := by positivity
  have hsmall : 4 * orbit x m < 5 * (x + 1) := by
    by_contra hnot
    have hge : 5 * (x + 1) ≤ 4 * orbit x m := by omega
    have hbad := Nat.mul_le_mul_left (2 ^ (m + b)) hge
    nlinarith
  omega

/-- A genuine mixed inverse path, including every valuation and its last2.
The integral identity characterizes its source without truncated division. -/
theorem mixed_inverse_real {y ell : ℕ}
    (hy : y % 2 = 1) (hell : 1 ≤ ell) (hdiv : 3 ^ ell ∣ 2 * y + 1) :
    ∃ w : ℕ, 0 < w ∧ w % 2 = 1 ∧
      3 ^ ell * (w + 1) = 2 ^ ell * (2 * y + 1) ∧
      orbit w ell = y ∧
      (∀ i < ell - 1, valuation w i = 1) ∧ valuation w (ell - 1) = 2 := by
  obtain ⟨v, hv⟩ := hdiv
  have hvpos : 0 < v := by
    by_contra hnot
    have hz : v = 0 := by omega
    rw [hz, mul_zero] at hv
    omega
  have hvodd : v % 2 = 1 := by
    have hh := congrArg (fun z : ℕ => z % 2) hv
    simpa [Nat.add_mod, Nat.mul_mod, Nat.pow_mod] using hh.symm
  have hp2 : 2 ≤ (2 : ℕ) ^ ell := by
    have hp := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) hell
    simpa using hp
  have hprod : 2 ≤ 2 ^ ell * v := by
    have h := Nat.mul_le_mul hp2 (show 1 ≤ v by omega)
    simpa using h
  let w := 2 ^ ell * v - 1
  have hwpos : 0 < w := by dsimp [w]; omega
  have hshape : w + 1 = 2 ^ ell * v := by dsimp [w]; omega
  have hmod : (2 ^ ell * v) % 2 = 0 := by
    simp [Nat.mul_mod, Nat.pow_mod, Nat.ne_of_gt (show 0 < ell by omega)]
  have hwodd : w % 2 = 1 := by
    have hh := congrArg (fun z : ℕ => z % 2) hshape
    omega
  have he : ell - 1 + 1 = ell := by omega
  have hr : w + 1 = 2 ^ (ell - 1 + 1) * v := by simpa only [he] using hshape
  have hterminal := run_terminal_shift hr hvodd
  have hp3 : (3 : ℕ) ^ ell = 3 ^ (ell - 1) * 3 := by
    calc
      (3 : ℕ) ^ ell = 3 ^ (ell - 1 + 1) :=
        congrArg (fun t : ℕ => (3 : ℕ) ^ t) he.symm
      _ = _ := by rw [pow_succ]
  have hf : 3 * orbit w (ell - 1) + 1 = 2 ^ 2 * y := by
    rw [hp3] at hv
    norm_num
    nlinarith
  have hlast : valuation w (ell - 1) = 2 := mixed_exact_valuation hf hy
  have hmeet : orbit w ell = y := by
    have hh : orbit w (ell - 1 + 1) = y := by
      rw [orbit_succ]
      exact step_eq_of_odd_factor hf hy
    simpa only [he] using hh
  refine ⟨w, hwpos, hwodd, ?_, hmeet, ?_, hlast⟩
  · rw [hshape, hv]
    ring
  · intro i hi
    exact run_valuation_one hr hvodd hi

/-- The structural entry guard makes the REAL inverse source smaller than
the ORIGINAL n.  A complete physical macro is required, not just an affine law. -/
theorem mixed_exterior_capture {n p m b u ell : ℕ}
    (hm : 1 ≤ m) (hx : orbit n p + 1 = 2 ^ m * u) (hu : u % 2 = 1)
    (hterminal : valuation (orbit n p) (m - 1) = b + 1)
    (hb : 3 ≤ b) (_hbodd : b % 2 = 1)
    (hell : 1 ≤ ell) (hellem : ell ≤ m)
    (hdiv : 3 ^ ell ∣ 2 ^ b - 2)
    (hout : 4 * 3 ^ m < (5 * 2 ^ b - 1) * 2 ^ m)
    (hgate : 2 ^ ell * (5 * orbit n p + 7) ≤ 2 * 3 ^ ell * (n + 1)) :
    ∃ w : ℕ, 0 < w ∧ w % 2 = 1 ∧ w < n ∧
      orbit w ell = orbit n (p + m) ∧
      (∀ i < ell - 1, valuation w i = 1) ∧ valuation w (ell - 1) = 2 := by
  have hy : orbit (orbit n p) m % 2 = 1 := by
    have he : m - 1 + 1 = m := by omega
    have hh : orbit (orbit n p) (m - 1 + 1) % 2 = 1 := by
      rw [orbit_succ]
      exact step_odd _
    simpa only [he] using hh
  have hd := mixed_macro_forces_divisibility hm hx hu hterminal hb hellem hdiv
  obtain ⟨w, hwp, hwo, hid, hmeet, hones, hlast⟩ := mixed_inverse_real hy hell hd
  have hend := mixed_exterior_endpoint_bound hm hx hu hterminal hout
  have hlt : 2 * 3 ^ ell * (w + 1) < 2 * 3 ^ ell * (n + 1) := by
    calc
      _ = 2 ^ ell * (2 * (2 * orbit (orbit n p) m + 1)) := by
        rw [show 2 * 3 ^ ell * (w + 1) = 2 * (3 ^ ell * (w + 1)) by ring, hid]
        ring
      _ < 2 ^ ell * (5 * orbit n p + 7) :=
        Nat.mul_lt_mul_of_pos_left hend (by positivity)
      _ ≤ _ := hgate
  have hsmall : w < n := by
    have hh := Nat.lt_of_mul_lt_mul_left hlt
    omega
  refine ⟨w, hwp, hwo, hsmall, ?_, hones, hlast⟩
  rw [orbit_shift]
  exact hmeet

/-- Historical form of the entry guard, preserving Cp and its actual scale. -/
theorem mixed_exterior_historical_capture {n p m b u ell : ℕ}
    (hm : 1 ≤ m) (hx : orbit n p + 1 = 2 ^ m * u) (hu : u % 2 = 1)
    (hterminal : valuation (orbit n p) (m - 1) = b + 1)
    (hb : 3 ≤ b) (hbodd : b % 2 = 1)
    (hell : 1 ≤ ell) (hellem : ell ≤ m)
    (hdiv : 3 ^ ell ∣ 2 ^ b - 2)
    (hout : 4 * 3 ^ m < (5 * 2 ^ b - 1) * 2 ^ m)
    (hhistory : (2 : ℚ) ^ ell *
        (5 * ((n : ℚ) + additiveCost n p) + 7 * ratio n p) ≤
      2 * (3 : ℚ) ^ ell * ((n : ℚ) + 1) * ratio n p) :
    ∃ w : ℕ, 0 < w ∧ w % 2 = 1 ∧ w < n ∧
      orbit w ell = orbit n (p + m) ∧
      (∀ i < ell - 1, valuation w i = 1) ∧ valuation w (ell - 1) = 2 := by
  have hid := weighted_identity n p
  change ratio n p * (orbit n p : ℚ) = (n : ℚ) + additiveCost n p at hid
  have hscaled : ((2 : ℚ) ^ ell * (5 * (orbit n p : ℚ) + 7)) * ratio n p ≤
      (2 * (3 : ℚ) ^ ell * ((n : ℚ) + 1)) * ratio n p := by
    calc
      _ = (2 : ℚ) ^ ell *
          (5 * ((n : ℚ) + additiveCost n p) + 7 * ratio n p) := by
        rw [← hid]
        ring
      _ ≤ _ := hhistory
  have hq := (mul_le_mul_right (ratio_pos n p)).mp hscaled
  have hgate : 2 ^ ell * (5 * orbit n p + 7) ≤ 2 * 3 ^ ell * (n + 1) := by
    exact_mod_cast hq
  exact mixed_exterior_capture hm hx hu hterminal hb hbodd hell hellem hdiv hout hgate

private theorem mixed_two_pow_le_three_pow (d : ℕ) : (2 : ℕ) ^ d ≤ 3 ^ d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    simp only [pow_succ]
    exact Nat.mul_le_mul ih (by decide : 2 ≤ 3)

/-- A cheap symbolic activation domain after the actual initial(1,2) macro. -/
theorem mixed_entry_guard_after_initial_two {n x ell : ℕ}
    (hn : 3 ≤ n) (hfirst : 8 * x = 9 * n + 5) (hell : 3 ≤ ell) :
    2 ^ ell * (5 * x + 7) ≤ 2 * 3 ^ ell * (n + 1) := by
  let d := ell - 3
  have he : ell = 3 + d := by dsimp [d]; omega
  have hbase : 8 * (5 * x + 7) ≤ 54 * (n + 1) := by omega
  have hp := mixed_two_pow_le_three_pow d
  calc
    2 ^ ell * (5 * x + 7) = 2 ^ d * (8 * (5 * x + 7)) := by
      rw [he, pow_add]
      norm_num
      ring
    _ ≤ 2 ^ d * (54 * (n + 1)) := Nat.mul_le_mul_left _ hbase
    _ ≤ 3 ^ d * (54 * (n + 1)) := Nat.mul_le_mul_right _ hp
    _ = 2 * 3 ^ ell * (n + 1) := by
      rw [he, pow_add]
      norm_num
      ring

/-- The guard is derived here, rather than assumed, for an initial physical
macro(2,1) followed by the stated exterior and a depth at least3. -/
theorem mixed_exterior_capture_after_initial_two {n m b u0 u ell : ℕ}
    (hn : 3 ≤ n) (hnshape : n + 1 = 2 ^ 2 * u0) (hu0 : u0 % 2 = 1)
    (hnterminal : valuation n 1 = 2)
    (hm : 1 ≤ m) (hx : orbit n 2 + 1 = 2 ^ m * u) (hu : u % 2 = 1)
    (hterminal : valuation (orbit n 2) (m - 1) = b + 1)
    (hb : 3 ≤ b) (hbodd : b % 2 = 1)
    (hell : 3 ≤ ell) (hellem : ell ≤ m)
    (hdiv : 3 ^ ell ∣ 2 ^ b - 2)
    (hout : 4 * 3 ^ m < (5 * 2 ^ b - 1) * 2 ^ m) :
    ∃ w : ℕ, 0 < w ∧ w % 2 = 1 ∧ w < n ∧
      orbit w ell = orbit n (2 + m) ∧
      (∀ i < ell - 1, valuation w i = 1) ∧ valuation w (ell - 1) = 2 := by
  have hf := mixed_macro_affine (m := 2) (b := 1) (by decide) hnshape hu0 hnterminal
  change 8 * orbit n 2 + 4 = 9 * (n + 1) at hf
  have hfirst : 8 * orbit n 2 = 9 * n + 5 := by omega
  have hg := mixed_entry_guard_after_initial_two hn hfirst hell
  exact mixed_exterior_capture hm hx hu hterminal hb hbodd (by omega) hellem hdiv hout hg

end CollatzBandExit

-- NO_GLOBAL_COLLATZ_CLAIM; NO_DENSITY_THEOREM; NO_RHO_CERTIFICATE;
-- NO_ALMOST_ALL. nu3/LTE and the generalized(s,1)corollary remain on paper.
