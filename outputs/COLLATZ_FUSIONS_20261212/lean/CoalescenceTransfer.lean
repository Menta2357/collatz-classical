import DyadicCoalescence

/-!
Logical propagation through an actual encounter.  The dyadic application
uses an explicit induction premise for smaller positive odd sources.
Neither theorem asserts that a suitable encounter or guard occurs for
every starting value.
-/

namespace CollatzBandExit

private theorem transfer_step_one : step 1 = 1 := by
  apply step_eq_of_odd_factor (k := 2)
  · norm_num
  · norm_num

private theorem transfer_orbit_one (k : ℕ) : orbit 1 k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [orbit_succ, ih, transfer_step_one]

/-- If two actual trajectories meet, reaching one transfers from the
second source to the first, with both encounter clocks retained. -/
theorem coalescence_transfers_reaches_one {n m r s : ℕ}
    (hmeet : orbit n r = orbit m s)
    (hm : ∃ k : ℕ, orbit m k = 1) :
    ∃ t : ℕ, orbit n t = 1 := by
  obtain ⟨k, hk⟩ := hm
  refine ⟨r + k, ?_⟩
  calc
    orbit n (r + k) = orbit (orbit n r) k := orbit_shift n r k
    _ = orbit (orbit m s) k := by rw [hmeet]
    _ = orbit m (s + k) := (orbit_shift m s k).symm
    _ = orbit m (k + s) := by rw [Nat.add_comm s k]
    _ = orbit (orbit m k) s := orbit_shift m k s
    _ = 1 := by rw [hk, transfer_orbit_one]

/-- A conditional inductive step, restricted to positive odd smaller
sources.  The source comparison is with the original n, not its later
checkpoint.  The induction premise is retained explicitly. -/
theorem dyadic_reaches_one_of_smaller_sources {n p k q : ℕ}
    (hsmaller : ∀ a : ℕ, a < n → 0 < a → a % 2 = 1 →
      ∃ t : ℕ, orbit a t = 1)
    (hx : orbit n p = 1 + 4 ^ (k + 1) * q)
    (hqpos : 0 < q) (hqodd : q % 2 = 1)
    (hheight : 3 ^ k * (orbit n p - 1) < 4 ^ (k + 1) * n) :
    ∃ t : ℕ, orbit n t = 1 := by
  obtain ⟨hpos, hodd, hlt, hmeet⟩ :=
    dyadic_coalescence_with_smaller_source hx hqpos hqodd hheight
  have hm := hsmaller (3 ^ k * q) hlt hpos hodd
  apply coalescence_transfers_reaches_one
    (m := 3 ^ k * q) (r := p + k + 1) (s := 1)
  · simpa only [orbit_succ, orbit_zero] using hmeet
  · exact hm

end CollatzBandExit

-- NO_GLOBAL_COLLATZ_CLAIM; no universal guard occurrence is asserted.
