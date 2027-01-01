import Q27OrbitalInstance
import Q27AffineCount
import Mer534

namespace Q27OrbitalBound

open TerrasClock (orbit oddCount)
open CollatzCharacterBridge.CoberturaInverted (Y cylinder)
open Mer272R (A B)
open Q27OrbitalInstance (V0 prefix688 affineA affineB)

set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
set_option exponentiation.threshold 2048

abbrev parameter (u : Nat) : Nat := 134338 + 2 ^ 18 * u

private theorem indexShift (u : Nat) : B (parameter u) = B 134338 + (81 * 2 ^ 867) * u := by
  have highShift : Mer273.high (parameter u) = Mer273.high 134338 + 2 ^ 237 * u := by
    unfold Mer273.high parameter
    rw [Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc (2 ^ 219) (2 ^ 18) u, ← Nat.pow_add]
  have apShift : Power263.ap (Mer273.high (parameter u)) =
      Power263.ap (Mer273.high 134338) + (81 * 2 ^ 406) * u := by
    rw [highShift]
    unfold Power263.ap
    rw [Nat.mul_add, ← Nat.add_assoc]
    congr 1
    calc
      _ = (81 * (2 ^ 169 * 2 ^ 237)) * u := by ac_rfl
      _ = _ := by rw [← Nat.pow_add]
  unfold B Mer273.J
  rw [apShift]
  unfold Pivot259.j
  rw [Nat.mul_add, ← Nat.add_assoc]
  congr 1
  calc
    _ = (81 * (2 ^ 461 * 2 ^ 406)) * u := by ac_rfl
    _ = _ := by rw [← Nat.pow_add]

private theorem prefixAt (u : Nat) : oddCount (Y (B (parameter u))) 867 = 688 := by
  have scaled : 27 * ((81 * 2 ^ 867) * u) = 2 ^ 867 * (3 ^ 7 * u) := by
    calc
      _ = 2 ^ 867 * ((27 * 81) * u) := by ac_rfl
      _ = _ := rfl
  have input : Y (B (parameter u)) = Y (B 134338) + 2 ^ 867 * (3 ^ 7 * u) := by
    rw [indexShift]
    unfold Y
    rw [Nat.mul_add, scaled]
    ac_rfl
  rw [input]
  exact (cylinder (Y (B 134338)) 867 (3 ^ 7 * u)).2.1.trans prefix688

theorem bound (u k : Nat) (inside : B (parameter u) < 2 ^ (k + 1)) :
    V0 + 3 ^ 695 * u < 2 ^ (k + 230) := by
  have base : 2 ^ 867 ≤ B 134338 := by decide +kernel
  have lower : 2 ^ 867 ≤ B (parameter u) := by
    rw [indexShift]
    exact Nat.le_trans base (Nat.le_add_right _ _)
  have room : 867 ≤ k := by
    by_contra no
    have hi : 2 ^ (k + 1) ≤ 2 ^ (867 : Nat) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.not_lt_of_ge (Nat.le_trans hi lower)) inside
  have powRoom : 2 ^ 867 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) room
  have input : Y (B (parameter u)) + 2 ^ 867 - 1 < 55 * 2 ^ k := by
    rw [Nat.pow_succ] at inside
    unfold Y
    omega
  have book := Mer534.affine (Y (B (parameter u))) 867
  have endpoint : orbit (Y (B (parameter u))) 867 = V0 + 3 ^ 695 * u := affineB u
  rw [prefixAt u, endpoint] at book
  have constant : 55 * 3 ^ 688 ≤ 2 ^ 1097 := by decide +kernel
  have clocks : 1097 + k = 867 + (k + 230) := by omega
  have scaled : 2 ^ 867 * (V0 + 3 ^ 695 * u) < 2 ^ 867 * 2 ^ (k + 230) := by
    calc
      _ ≤ 3 ^ 688 * (Y (B (parameter u)) + 2 ^ 867 - 1) := book
      _ < 3 ^ 688 * (55 * 2 ^ k) := Nat.mul_lt_mul_of_pos_left input (Nat.pow_pos (by decide))
      _ = (55 * 3 ^ 688) * 2 ^ k := by ac_rfl
      _ ≤ 2 ^ 1097 * 2 ^ k := Nat.mul_le_mul_right _ constant
      _ = 2 ^ (1097 + k) := (Nat.pow_add 2 1097 k).symm
      _ = 2 ^ (867 + (k + 230)) := congrArg (fun n : Nat => (2 : Nat) ^ n) clocks
      _ = _ := Nat.pow_add 2 867 (k + 230)
  exact Nat.lt_of_mul_lt_mul_left scaled

theorem descendInterval (start K k L N : Nat) (level : L ≤ k) (threshold : 2 ^ L ≤ N)
    (inside : ∀ u, start ≤ u → u < start + K * 2 ^ (k - L + 230) →
      B (parameter u) < 2 ^ (k + 1)) :
    let R := k - L + 230
    ∃ pick : Fin K → Nat, Function.Injective pick ∧ ∀ j,
      start ≤ pick j ∧ pick j < start + K * 2 ^ R ∧
      2 ^ R ∣ V0 + 3 ^ 695 * pick j ∧
      0 < orbit (Y (A (parameter (pick j)))) (417 + R) ∧
      orbit (Y (A (parameter (pick j)))) (417 + R) < N ∧
      oddCount (orbit (Y (A (parameter (pick j)))) 417) R = 0 := by
  let R := k - L + 230
  have exponent : R + L = k + 230 := by dsimp [R]; omega
  have scaledN : 2 ^ (k + 230) ≤ 2 ^ R * N := by
    rw [← exponent, Nat.pow_add]
    exact Nat.mul_le_mul_left _ threshold
  refine Q27AffineCount.descendingParameters V0 (3 ^ 695) start K R N 417
    (fun u => Y (A (parameter u))) (by decide +kernel) ?_
  intro u lo hi
  have positive : 0 < Y (A (parameter u)) := by
    change 0 < 27 * A (parameter u) + 20
    exact Nat.lt_of_lt_of_le (by decide : 0 < 20) (Nat.le_add_left _ _)
  exact ⟨positive, affineA u, Nat.lt_of_lt_of_le (bound u k (inside u lo hi)) scaledN⟩

end Q27OrbitalBound
