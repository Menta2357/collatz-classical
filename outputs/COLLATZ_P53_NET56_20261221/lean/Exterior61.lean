import OddLabel61
import LabelsOdd

namespace Nexo61OddLabel
open TerrasClock CollatzCharacterBridge.CoberturaInverted

def Exterior61 : Prop :=
  ∀ a : Nat, a % 2 = 1 → a % 32 ≠ 13 → a % 110592 ≠ 61 → Converges (Y a)

theorem collatzIffExterior61 : LabelsOdd.Collatz ↔ Exterior61 := by
  constructor
  · intro h a _ _ _
    exact h (Y a) (by unfold Y; omega)
  · intro hex
    apply LabelsOdd.allPositive_of_oddY
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      by_cases thirteen : i % 32 = 13
      · let q := i / 32
        have eq : i = 13+32*q := by unfold q; omega
        have smaller : 7+18*q<i := by omega
        have hc := ih (7+18*q) smaller (by omega)
        rw [eq]
        exact (converges_shift (Y (13+32*q)) 4).mp
          (by rwa [(LabelsOdd.phase13_book q).1])
      by_cases hit : i % 110592 = 61
      · let t := i / 110592
        have eq : i = a t := by unfold a t; omega
        have lt : b t < i := by rw [eq]; unfold a b; omega
        have odd : b t % 2 = 1 := by unfold b; omega
        have reached := (converges_shift (Y (b t)) 8).mpr (ih (b t) lt odd)
        rw [(source t).1] at reached
        rw [eq]
        exact (converges_shift (Y (a t)) 12).mp (by rwa [(origin t).1])
      · exact hex i hi thirteen hit
end Nexo61OddLabel
