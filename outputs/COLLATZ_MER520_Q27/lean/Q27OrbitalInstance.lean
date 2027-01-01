import Mer272R

namespace Q27OrbitalInstance

open TerrasClock (orbit orbit_add oddCount)
open CollatzCharacterBridge.CoberturaInverted (Y cylinder)
open Mer272R (A B)

set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
set_option exponentiation.threshold 2048

def V0 : Nat := orbit (Y (A 134338)) 417

private theorem inputB (u : Nat) :
    Y (B (134338 + 2 ^ 18 * u)) = Y (B 134338) + 2 ^ 867 * (3 ^ 7 * u) := by
  have highShift : Mer273.high (134338 + 2 ^ 18 * u) =
      Mer273.high 134338 + 2 ^ 237 * u := by
    unfold Mer273.high
    rw [Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc (2 ^ 219) (2 ^ 18) u, ← Nat.pow_add]
  have apShift : Power263.ap (Mer273.high (134338 + 2 ^ 18 * u)) =
      Power263.ap (Mer273.high 134338) + (81 * 2 ^ 406) * u := by
    rw [highShift]
    unfold Power263.ap
    rw [Nat.mul_add, ← Nat.add_assoc]
    congr 1
    calc
      _ = (81 * (2 ^ 169 * 2 ^ 237)) * u := by ac_rfl
      _ = _ := by rw [← Nat.pow_add]
  have bShift : B (134338 + 2 ^ 18 * u) = B 134338 + (81 * 2 ^ 867) * u := by
    unfold B Mer273.J
    rw [apShift]
    unfold Pivot259.j
    rw [Nat.mul_add, ← Nat.add_assoc]
    congr 1
    calc
      _ = (81 * (2 ^ 461 * 2 ^ 406)) * u := by ac_rfl
      _ = _ := by rw [← Nat.pow_add]
  have scaled : 27 * ((81 * 2 ^ 867) * u) = 2 ^ 867 * (3 ^ 7 * u) := by
    calc
      _ = 2 ^ 867 * ((27 * 81) * u) := by ac_rfl
      _ = _ := rfl
  rw [bShift]
  unfold Y
  rw [Nat.mul_add, scaled]
  ac_rfl

private theorem contact (t : Nat) : orbit (Y (B t)) 867 = orbit (Y (A t)) 417 := by
  have hy : orbit (Y (B t)) 450 = Y (A t) := Mer273.yContact (Mer273.high t)
  rw [show (867 : Nat) = 450 + 417 by decide, orbit_add, hy]

theorem prefix688 : oddCount (Y (B 134338)) 867 = 688 := by
  decide +kernel

theorem affineB (u : Nat) : orbit (Y (B (134338 + 2 ^ 18 * u))) 867 = V0 + 3 ^ 695 * u := by
  rw [inputB, V0, ← contact 134338]
  have lifted := (cylinder (Y (B 134338)) 867 (3 ^ 7 * u)).1
  rw [prefix688, ← Nat.mul_assoc (3 ^ 688) (3 ^ 7) u, ← Nat.pow_add] at lifted
  exact lifted

theorem affineA (u : Nat) : orbit (Y (A (134338 + 2 ^ 18 * u))) 417 = V0 + 3 ^ 695 * u :=
  (contact (134338 + 2 ^ 18 * u)).symm.trans (affineB u)

end Q27OrbitalInstance
