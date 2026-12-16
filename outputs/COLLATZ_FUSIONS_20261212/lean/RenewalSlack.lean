import EpisodeComposition

/-!
Physical renewal identities on the actual accelerated orbit.  This file
does not assert that a positive orbit enters, remains in, or exits a channel.
The valuation word is an explicit physical premise, not an abstract law.
-/

namespace CollatzBandExit

/-- The complete valuation word `(1,2)(1,1)^L` at the stated actual seed.
The terminal residue guard of historical UV93 is not inferred by this name. -/
def renewalValuations (x L : ℕ) : Prop :=
  valuation x 0 = 1 ∧ valuation x 1 = 2 ∧
    ∀ i < 2 * L, valuation x (i + 2) = 1

/-- Additional frontier guard, if an application needs renewal of UV93 type. -/
def completeRenewal (x L : ℕ) : Prop :=
  renewalValuations x L ∧ x % 16 = 11 ∧ orbit x (2 * L + 2) % 16 = 11

theorem renewal_cost_succ (x k : ℕ) :
    additiveCost x (k + 1) = additiveCost x k + ratio x k / 3 := by
  unfold additiveCost
  rw [Finset.sum_range_succ]
  ring

/-- A physical additive contribution, charged at its original historical scale. -/
def renewalSelectedWeight (n p : ℕ) : ℚ :=
  additiveCost n (p + 2) - additiveCost n (p + 1)

theorem renewal_selected_weight {n p : ℕ} (h : valuation n p = 1) :
    renewalSelectedWeight n p = (2 / 9 : ℚ) * ratio n p := by
  unfold renewalSelectedWeight
  have hg : ratio n (p + 1) = (2 / 3 : ℚ) * ratio n p := by
    rw [ratio_succ, h]
    norm_num
  rw [show p + 2 = (p + 1) + 1 by omega, renewal_cost_succ, hg]
  ring

theorem renewal_selected_weight_pos {n p : ℕ} (h : valuation n p = 1) :
    0 < renewalSelectedWeight n p := by
  rw [renewal_selected_weight h]
  exact mul_pos (by norm_num) (ratio_pos n p)

private theorem renewal_ones_pair_ratio {x k : ℕ}
    (h0 : valuation x k = 1) (h1 : valuation x (k + 1) = 1) :
    ratio x (k + 2) = (4 / 9 : ℚ) * ratio x k := by
  rw [show k + 2 = (k + 1) + 1 by omega, ratio_succ, h1,
    ratio_succ, h0]
  norm_num
  ring

private theorem renewal_ones_pair_cost {x k : ℕ}
    (h0 : valuation x k = 1) :
    additiveCost x (k + 2) = additiveCost x k + (5 / 9 : ℚ) * ratio x k := by
  rw [show k + 2 = (k + 1) + 1 by omega, renewal_cost_succ,
    renewal_cost_succ, ratio_succ, h0]
  norm_num
  ring

private theorem renewal_ratio_cost {x L : ℕ} (h : renewalValuations x L) :
    ratio x (2 * L + 2) = (8 / 9 : ℚ) * (4 / 9 : ℚ) ^ L ∧
      additiveCost x (2 * L + 2) = (13 / 9 : ℚ) - ratio x (2 * L + 2) := by
  induction L with
  | zero =>
    have hr1 : ratio x 1 = (2 / 3 : ℚ) := by
      rw [show (1 : ℕ) = 0 + 1 by decide, ratio_succ, h.1, ratio_zero]
      norm_num
    have hr2 : ratio x 2 = (8 / 9 : ℚ) := by
      rw [show (2 : ℕ) = 1 + 1 by decide, ratio_succ, h.2.1, hr1]
      norm_num
    have hc1 : additiveCost x 1 = (1 / 3 : ℚ) := by
      rw [show (1 : ℕ) = 0 + 1 by decide, renewal_cost_succ]
      simp [additiveCost]
    have hc2 : additiveCost x 2 = (5 / 9 : ℚ) := by
      rw [show (2 : ℕ) = 1 + 1 by decide, renewal_cost_succ, hc1, hr1]
      norm_num
    simpa only [Nat.mul_zero, zero_add, pow_zero, mul_one] using
      And.intro hr2 (by rw [hc2, hr2]; norm_num :
        additiveCost x 2 = (13 / 9 : ℚ) - ratio x 2)
  | succ L ih =>
    have hs : renewalValuations x L := by
      refine ⟨h.1, h.2.1, ?_⟩
      intro i hi
      exact h.2.2 i (by omega)
    have hi := ih hs
    have hv0 : valuation x (2 * L + 2) = 1 := h.2.2 (2 * L) (by omega)
    have hv1 : valuation x ((2 * L + 2) + 1) = 1 := by
      simpa only [show 2 * L + 1 + 2 = 2 * L + 2 + 1 by omega] using
        h.2.2 (2 * L + 1) (by omega)
    have he : 2 * (L + 1) + 2 = (2 * L + 2) + 2 := by omega
    have hg := renewal_ones_pair_ratio hv0 hv1
    have hc := renewal_ones_pair_cost hv0
    rw [he]
    constructor
    · rw [hg, hi.1, pow_succ]
      ring
    · rw [hc, hi.2, hg]
      ring

theorem renewal_ratio {x L : ℕ} (h : renewalValuations x L) :
    ratio x (2 * L + 2) = (8 / 9 : ℚ) * (4 / 9 : ℚ) ^ L :=
  (renewal_ratio_cost h).1

theorem renewal_additiveCost {x L : ℕ} (h : renewalValuations x L) :
    additiveCost x (2 * L + 2) = (13 / 9 : ℚ) - ratio x (2 * L + 2) :=
  (renewal_ratio_cost h).2

/-- One renewal inserted after any actual prefix, retaining its preceding cost. -/
theorem renewal_block_slack {n p L : ℕ}
    (h : renewalValuations (orbit n p) L) :
    5 * (ratio n p - ratio n (p + (2 * L + 2))) -
        (additiveCost n (p + (2 * L + 2)) - additiveCost n p) =
      (32 / 9 : ℚ) * ratio n p * (1 - (4 / 9 : ℚ) ^ L) := by
  rw [ratio_shift, additiveCost_shift, renewal_additiveCost h, renewal_ratio h]
  ring

theorem renewal_selected_weight_of_local {n p L : ℕ}
    (h : renewalValuations (orbit n p) L) :
    renewalSelectedWeight n p = (2 / 9 : ℚ) * ratio n p := by
  apply renewal_selected_weight
  have hv := h.1
  simpa only [← valuation_shift, Nat.add_zero] using hv

/-- All intervals are chronological and each carries its actual valuation word.
No existence, maximality, or coverage of such a chain is asserted. -/
def renewalChain (n : ℕ) (times lengths : ℕ → ℕ) (r : ℕ) : Prop :=
  ∀ j < r, times (j + 1) = times j + (2 * lengths j + 2) ∧
    renewalValuations (orbit n (times j)) (lengths j)

/-- Exact UV234 slack at arbitrary historical checkpoints of the same seed. -/
theorem renewal_chain_slack (n : ℕ) (times lengths : ℕ → ℕ) (r : ℕ)
    (h : renewalChain n times lengths r) :
    5 * (ratio n (times 0) - ratio n (times r)) -
        (additiveCost n (times r) - additiveCost n (times 0)) =
      ∑ j ∈ Finset.range r,
        (32 / 9 : ℚ) * ratio n (times j) * (1 - (4 / 9 : ℚ) ^ lengths j) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpre : renewalChain n times lengths r := by
      intro j hj
      exact h j (by omega)
    have hp := ih hpre
    have hr := h r (by omega)
    have hs := renewal_block_slack hr.2
    rw [← hr.1] at hs
    simp only [Finset.sum_range_succ]
    linarith

/-- UV237 identity with PHYSICAL selected-return contributions in the global
historical scale; zero-length marks contribute zero automatically. -/
theorem renewal_chain_weighted_slack (n : ℕ) (times lengths : ℕ → ℕ) (r : ℕ)
    (h : renewalChain n times lengths r) :
    5 * (ratio n (times 0) - ratio n (times r)) -
        (additiveCost n (times r) - additiveCost n (times 0)) =
      16 * ∑ j ∈ Finset.range r,
        renewalSelectedWeight n (times j) * (1 - (4 / 9 : ℚ) ^ lengths j) := by
  rw [renewal_chain_slack n times lengths r h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [renewal_selected_weight_of_local (h j (Finset.mem_range.mp hj)).2]
  ring

end CollatzBandExit
