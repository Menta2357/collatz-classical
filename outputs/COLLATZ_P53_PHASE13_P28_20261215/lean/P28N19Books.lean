import PhaseSeven

namespace P28N19
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

-- Write s = t + 1. This larger domain does not require the original 110 bits.
def a (t : Nat) := 36893488147031682743 + 36893488147419103232*t
def j (t : Nat) := 9223372036757920685 + 9223372036854775808*t
def v (t : Nat) := 369768517786189873 + 369768517790072832*t

theorem leftJ (t : Nat) :
    Path (X (j t)) 37 (77998046720524427+77998046721343488*t) 18 89899874671 "OEOOOEOEOOEEOOOEEOEOOEEEEEEOEOEOEOOEE" := by
  have base : Path 27670116110273762057 37 77998046720524427 18 89899874671 "OEOOOEOEOOEEOOOEEOEOOEEEEEEOEOEOEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (j t) = 27670116110273762057+27670116110564327424*t by unfold X j; omega]
  exact liftAffine (z:=201326592) base (by decide) (by decide) t

theorem leftV (t : Nat) :
    Path (X (v t)) 7 (77998046720524427+77998046721343488*t) 2 67 "OEEEEEO" := by
  have base : Path 1109305553358569621 7 77998046720524427 2 67 "OEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (v t) = 1109305553358569621+1109305553370218496*t by unfold X v; omega]
  exact liftAffine (z:=8666449635704832) base (by decide) (by decide) t

theorem rightJ (t : Nat) :
    Path (Y (j t)) 63 (450283905886268909+450283905890997363*t) 34 12355295228104268437 "OOEEOOOOOEEEOOOEOOEOEOEEOOEOEEEOOEEEOOOOEOEOEOOOOEEEEOEOOEEEOEO" := by
  have base : Path 249031044992463858515 63 450283905886268909 34 12355295228104268437 "OOEEOOOOOEEEOOOEOOEOEOEEOOEOEEEOOEEEOOOOEOEOEOOOOEEEEOEOOEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (j t) = 249031044992463858515+249031044995078946816*t by unfold Y j; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem rightV (t : Nat) :
    Path (Y (v t)) 33 (450283905886268909+450283905890997363*t) 18 4283077129 "OOOOOOEEOOEEOEEOEOOEEOOEOOEOEEOEE" := by
  have base : Path 9983749980227126591 33 450283905886268909 18 4283077129 "OOOOOOEEOOEEOEEOEOOEEOOEOOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (v t) = 9983749980227126591+9983749980331966464*t by unfold Y v; omega]
  exact liftAffine (z:=1162261467) base (by decide) (by decide) t

theorem in19 (t : Nat) :
    Path (3*a t - 1) 2 (X (j t)) 0 0 "EE" := by
  have base : Path 110680464441095048228 2 27670116110273762057 0 0 "EE" := by
    unfold Path
    decide +kernel
  rw [show 3*a t - 1 = 110680464441095048228+110680464442257309696*t by unfold a; omega,
      show X (j t) = 27670116110273762057+27670116110564327424*t by unfold X j; omega]
  exact liftAffine (z:=27670116110564327424) base (by decide) (by decide) t

theorem out20 (t : Nat) :
    Path (9*a t - 1) 2 (Y (j t)) 1 2 "EO" := by
  have base : Path 332041393323285144686 2 249031044992463858515 1 2 "EO" := by
    unfold Path
    decide +kernel
  rw [show 9*a t - 1 = 332041393323285144686+332041393326771929088*t by unfold a; omega,
      show Y (j t) = 249031044992463858515+249031044995078946816*t by unfold Y j; omega]
  exact liftAffine (z:=83010348331692982272) base (by decide) (by decide) t

theorem out21 (t : Nat) :
    Path (27*a t - 1) 2 (Y (j t)) 0 0 "EE" := by
  have base : Path 996124179969855434060 2 249031044992463858515 0 0 "EE" := by
    unfold Path
    decide +kernel
  rw [show 27*a t - 1 = 996124179969855434060+996124179980315787264*t by unfold a; omega,
      show Y (j t) = 249031044992463858515+249031044995078946816*t by unfold Y j; omega]
  exact liftAffine (z:=249031044995078946816) base (by decide) (by decide) t

end P28N19
