import PhaseSeven

namespace Phase13
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem p00 (t : Nat) :
    Path (X (13+2048*t)) 4 (71+10368*t) 3 29 "OEOO" := by
  have base : Path 41 4 71 3 29 "OEOO" := by
    unfold Path
    decide +kernel
  rw [show X (13+2048*t)=41+6144*t by unfold X; omega]
  exact liftAffine (z:=384) base (by decide) (by decide) t

theorem p01 (t : Nat) :
    Path (X (1345+196608*t)) 9 (71+10368*t) 2 19 "OEEEOEEEE" := by
  have base : Path 4037 9 71 2 19 "OEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (1345+196608*t)=4037+589824*t by unfold X; omega]
  exact liftAffine (z:=1152) base (by decide) (by decide) t

theorem p02 (t : Nat) :
    Path (Y (1345+196608*t)) 6 (137963+20155392*t) 5 227 "OOOOEO" := by
  have base : Path 36335 6 137963 5 227 "OOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1345+196608*t)=36335+5308416*t by unfold Y; omega]
  exact liftAffine (z:=82944) base (by decide) (by decide) t

theorem p03 (t : Nat) :
    Path (X (24223+3538944*t)) 7 (137963+20155392*t) 5 211 "OOOOOEE" := by
  have base : Path 72671 7 137963 5 211 "OOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (24223+3538944*t)=72671+10616832*t by unfold X; omega]
  exact liftAffine (z:=82944) base (by decide) (by decide) t

theorem p04 (t : Nat) :
    Path (Y (24223+3538944*t)) 17 (3638+531441*t) 6 44047 "OEOOEEEEOEEEEOOEE" := by
  have base : Path 654041 17 3638 6 44047 "OEOOEEEEOEEEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (24223+3538944*t)=654041+95551488*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem p05 (t : Nat) :
    Path (X (2269+331776*t)) 12 (3638+531441*t) 7 9965 "OEOOEEOEOOEO" := by
  have base : Path 6809 12 3638 7 9965 "OEOOEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (2269+331776*t)=6809+995328*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem p06 (t : Nat) :
    Path (Y (2269+331776*t)) 12 (404+59049*t) 3 143 "OOEEEEEOEEEE" := by
  have base : Path 61283 12 404 3 143 "OOEEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2269+331776*t)=61283+8957952*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem p07 (t : Nat) :
    Path (X (93+13824*t)) 9 (404+59049*t) 6 1999 "OEOOEEOOO" := by
  have base : Path 281 9 404 6 1999 "OEOOEEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (93+13824*t)=281+41472*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem p08 (t : Nat) :
    Path (Y (93+13824*t)) 8 (89+13122*t) 2 5 "OOEEEEEE" := by
  have base : Path 2531 8 89 2 5 "OOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (93+13824*t)=2531+373248*t by unfold Y; omega]
  exact liftAffine (z:=1458) base (by decide) (by decide) t

theorem p09 (t : Nat) :
    Path (Y (13+2048*t)) 10 (89+13122*t) 5 983 "OOEEOEOEEO" := by
  have base : Path 371 10 89 5 983 "OOEEOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (13+2048*t)=371+55296*t by unfold Y; omega]
  exact liftAffine (z:=54) base (by decide) (by decide) t

end Phase13
