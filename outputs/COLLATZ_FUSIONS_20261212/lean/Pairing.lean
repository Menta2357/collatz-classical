import Common

/-! A uniform prefix-sum estimate from the adjacent-pair constraint. -/

namespace CollatzBandExit

open scoped BigOperators

/-- Pair every term above `3/4` with its successor. A final unpaired
term is at most `1`; no positivity hypothesis is required. -/
theorem pairing_sum_bound (K : ℕ) (f : ℕ → ℚ)
    (hupper : ∀ i < K, f i ≤ 1)
    (hpair : ∀ i, i + 1 < K → (3 : ℚ) / 4 < f i →
      f i + f (i + 1) ≤ (5 : ℚ) / 3) :
    ∑ i ∈ Finset.range K, f i ≤ (5 : ℚ) * K / 6 + 1 / 6 := by
  induction K using Nat.strong_induction_on generalizing f with
  | h K ih =>
    cases K with
    | zero => norm_num
    | succ k =>
      cases k with
      | zero =>
        norm_num
        exact hupper 0 (by omega)
      | succ l =>
        by_cases hhigh : (3 : ℚ) / 4 < f 0
        · have htail := ih l (by omega) (fun i => f (i + 2))
            (by intro i hi; exact hupper (i + 2) (by omega))
            (by
              intro i hi hh
              have hp := hpair (i + 2) (by omega) hh
              simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp)
          have hp := hpair 0 (by omega) hhigh
          rw [Finset.sum_range_succ', Finset.sum_range_succ']
          simp only [Nat.zero_add, Nat.add_zero, Nat.succ_eq_add_one,
            Nat.cast_add, Nat.cast_one] at *
          have hshift : (∑ x ∈ Finset.range l, f (x + 1 + 1)) =
              ∑ x ∈ Finset.range l, f (x + 2) := rfl
          rw [hshift]
          linarith
        · have htail := ih (l + 1) (by omega) (fun i => f (i + 1))
            (by intro i hi; exact hupper (i + 1) (by omega))
            (by
              intro i hi hh
              have hp := hpair (i + 1) (by omega) hh
              simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp)
          rw [Finset.sum_range_succ']
          simp only [Nat.zero_add, Nat.add_zero, Nat.succ_eq_add_one,
            Nat.cast_add, Nat.cast_one] at *
          push_neg at hhigh
          linarith

end CollatzBandExit
