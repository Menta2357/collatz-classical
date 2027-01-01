import Mer507Core
import Mer504

namespace Q27EvenDescent

open TerrasClock (orbit orbit_add oddCount)
open Mer389 (Least)
open CollatzCharacterBridge.CoberturaInverted (Converges)

theorem descent {z s R N : Nat} (pos : 0 < z)
    (divisible : 2 ^ R ∣ orbit z s) (bound : orbit z s < 2 ^ R * N) :
    0 < orbit z (s + R) ∧ orbit z (s + R) < N ∧ oddCount (orbit z s) R = 0 := by
  obtain ⟨w, hw⟩ := divisible
  obtain ⟨hit, zero⟩ := Mer507.evenPrefix w R
  have terminal : orbit z (s + R) = w := by
    rw [orbit_add, hw, hit]
  have small : w < N := by
    rw [hw] at bound
    exact Nat.lt_of_mul_lt_mul_left bound
  refine ⟨Mer504.positive pos _, ?_, ?_⟩
  · rw [terminal]
    exact small
  · rw [hw]
    exact zero

theorem converges {z s R N : Nat} (least : Least N) (pos : 0 < z)
    (divisible : 2 ^ R ∣ orbit z s) (bound : orbit z s < 2 ^ R * N) : Converges z := by
  have small := (descent pos divisible bound).2.1
  exact Mer504.pullback (i := N) (m := 1) (s := s + R) least pos (by simp)
    (by simpa only [Nat.pow_one] using small)

end Q27EvenDescent
