import Q27EvenDescent

namespace Q27AffineCount

open TerrasClock (orbit oddCount)

theorem offset (a b R : Nat) (odd : b % 2 = 1) :
    ∃ d < 2 ^ R, 2 ^ R ∣ a + b * d := by
  induction R with
  | zero => exact ⟨0, by decide, by simp⟩
  | succ R ih =>
    obtain ⟨d, below, divisible⟩ := ih
    obtain ⟨q, factor⟩ := divisible
    have twice : 2 ^ (R + 1) = 2 ^ R * 2 := Nat.pow_succ 2 R
    have divideEven {x w : Nat} (eq : x = 2 ^ R * w) (even : w % 2 = 0) :
        2 ^ (R + 1) ∣ x := by
      refine ⟨w / 2, ?_⟩
      rw [eq, twice, Nat.mul_assoc]
      congr 1
      omega
    rcases Nat.mod_two_eq_zero_or_one q with even | oddQuotient
    · exact ⟨d, by rw [twice]; omega, divideEven factor even⟩
    · have shifted : a + b * (d + 2 ^ R) = 2 ^ R * (q + b) := by
        rw [Nat.mul_add, ← Nat.add_assoc, factor, Nat.mul_add, Nat.mul_comm b (2 ^ R)]
      exact ⟨d + 2 ^ R, by rw [twice]; omega, divideEven shifted (by omega)⟩

theorem parameters (a b start K R : Nat) (odd : b % 2 = 1) :
    ∃ pick : Fin K → Nat, Function.Injective pick ∧ ∀ j,
      start ≤ pick j ∧ pick j < start + K * 2 ^ R ∧ 2 ^ R ∣ a + b * pick j := by
  obtain ⟨d, below, first⟩ := offset (a + b * start) b R odd
  let pick (j : Fin K) := start + d + j.val * 2 ^ R
  have increasing : StrictMono pick := by
    intro i j ij
    change start + d + i.val * 2 ^ R < start + d + j.val * 2 ^ R
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right ij (Nat.pow_pos (by decide))) _
  refine ⟨pick, increasing.injective, ?_⟩
  intro j
  change start ≤ start + d + j.val * 2 ^ R ∧
    start + d + j.val * 2 ^ R < start + K * 2 ^ R ∧
    2 ^ R ∣ a + b * (start + d + j.val * 2 ^ R)
  have nextBlock : (j.val + 1) * 2 ^ R ≤ K * 2 ^ R :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt j.isLt)
  rw [Nat.add_mul, Nat.one_mul] at nextBlock
  refine ⟨by omega, by omega, ?_⟩
  have book : a + b * (start + d + j.val * 2 ^ R) =
      ((a + b * start) + b * d) + (b * j.val) * 2 ^ R := by
    simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  rw [book]
  exact dvd_add first ⟨b * j.val, Nat.mul_comm _ _⟩

theorem descendingParameters (a b start K R N s : Nat) (seed : Nat → Nat)
    (odd : b % 2 = 1)
    (orbital : ∀ u, start ≤ u → u < start + K * 2 ^ R →
      0 < seed u ∧ orbit (seed u) s = a + b * u ∧ a + b * u < 2 ^ R * N) :
    ∃ pick : Fin K → Nat, Function.Injective pick ∧ ∀ j,
      start ≤ pick j ∧ pick j < start + K * 2 ^ R ∧
      2 ^ R ∣ a + b * pick j ∧
      0 < orbit (seed (pick j)) (s + R) ∧ orbit (seed (pick j)) (s + R) < N ∧
      oddCount (orbit (seed (pick j)) s) R = 0 := by
  obtain ⟨pick, injective, selected⟩ := parameters a b start K R odd
  refine ⟨pick, injective, ?_⟩
  intro j
  obtain ⟨lo, hi, divisible⟩ := selected j
  obtain ⟨pos, identity, bound⟩ := orbital (pick j) lo hi
  have headDivides : 2 ^ R ∣ orbit (seed (pick j)) s := by rwa [identity]
  have headBound : orbit (seed (pick j)) s < 2 ^ R * N := by rwa [identity]
  exact ⟨lo, hi, divisible, Q27EvenDescent.descent pos headDivides headBound⟩

end Q27AffineCount
