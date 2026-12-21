import Exterior61
namespace Nexo61OddLabel
open TerrasClock CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
set_option maxHeartbeats 6000000

def a87 (t : Nat) := 87 + 110592*t
def b87 (t : Nat) := 21 + 27648*t

theorem origin87 (t : Nat) : Path (Y (a87 t)) 12 (47+59049*t) 4 623 "OEOEOEEEEOEE" := by
  have book : Path 2369 12 47 4 623 "OEOEOEEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (a87 t) = 2369+2985984*t by unfold Y a87; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) t

theorem source87 (t : Nat) : Path (Y (b87 t)) 10 (47+59049*t) 4 581 "OOEOEEEEEO" := by
  have book : Path 587 10 47 4 581 "OOEOEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (b87 t) = 587+746496*t by unfold Y b87; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) t

def Exterior61and87 : Prop :=
  ∀ a : Nat, a % 2 = 1 → a % 32 ≠ 13 → a % 110592 ≠ 61 → a % 110592 ≠ 87 → Converges (Y a)

theorem collatzIffExterior61and87 : LabelsOdd.Collatz ↔ Exterior61and87 := by
  constructor
  · intro h a _ _ _ _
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
      by_cases hit87 : i % 110592 = 87
      · let t := i / 110592
        have eq : i = a87 t := by unfold a87 t; omega
        have lt : b87 t < i := by rw [eq]; unfold a87 b87; omega
        have odd : b87 t % 2 = 1 := by unfold b87; omega
        have reached := (converges_shift (Y (b87 t)) 10).mpr (ih (b87 t) lt odd)
        rw [(source87 t).1] at reached
        rw [eq]
        exact (converges_shift (Y (a87 t)) 12).mp (by rwa [(origin87 t).1])
      · exact hex i hi thirteen hit hit87
end Nexo61OddLabel
