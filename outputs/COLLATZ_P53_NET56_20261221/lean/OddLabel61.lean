import P53Bridge73
namespace Nexo61OddLabel
open TerrasClock CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
set_option maxHeartbeats 6000000

def a (t : Nat) := 61 + 110592*t
def b (t : Nat) := 3 + 6912*t
def common (t : Nat) := 11 + 19683*t

theorem origin (t : Nat) : Path (Y (a t)) 12 (common t) 3 47 "OOEEEOEEEEEE" := by
  have book : Path 1667 12 11 3 47 "OOEEEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (a t) = 1667+2985984*t by unfold Y a; omega,
      show common t = 11+19683*t by unfold common; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) t

theorem source (t : Nat) : Path (Y (b t)) 8 (common t) 3 89 "OEEEOOEE" := by
  have book : Path 101 8 11 3 89 "OEEEOOEE" := by unfold Path; decide +kernel
  rw [show Y (b t) = 101+186624*t by unfold Y b; omega,
      show common t = 11+19683*t by unfold common; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) t

theorem wholeFamilyUnderOddLabelIH (t : Nat)
    (ih : ∀ j, j<a t → j%2=1 → Converges (Y j)) :
    Transfer (a t) := by
  intro _
  have small : b t<a t := by unfold a b; omega
  have odd : b t%2=1 := by unfold b; omega
  have reached := (converges_shift (Y (b t)) 8).mpr (ih (b t) small odd)
  rw [(source t).1] at reached
  exact (converges_shift (Y (a t)) 12).mp (by rwa [(origin t).1])
end Nexo61OddLabel
