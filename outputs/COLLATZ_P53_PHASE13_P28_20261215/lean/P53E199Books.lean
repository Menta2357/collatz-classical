import P53E199Core

namespace P53E199

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)

set_option maxHeartbeats 3000000

theorem O0 (t : Nat) :
    Path (X (199+256*t)) 8 (190+243*t) 4 121 "OOOEEEOE" := by
  have base : Path 599 8 190 4 121 "OOOEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (199+256*t)=599+768*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem O1 (t : Nat) :
    Path (X (99+128*t)) 7 (190+243*t) 4 101 "OOEOEOE" := by
  have base : Path 299 7 190 4 101 "OOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (99+128*t)=299+384*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem O2 (t : Nat) :
    Path (Y (99+128*t)) 7 (569+729*t) 3 121 "OEEEOEO" := by
  have base : Path 2693 7 569 3 121 "OEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (99+128*t)=2693+3456*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem O3 (t : Nat) :
    Path (Y (199+256*t)) 8 (569+729*t) 3 53 "OEOEEOEE" := by
  have base : Path 5393 8 569 3 53 "OEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (199+256*t)=5393+6912*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem E0 (t : Nat) :
    Path (X (2503+6912*t)) 8 (2377+6561*t) 4 121 "OOOEEEOE" := by
  have base : Path 7511 8 2377 4 121 "OOOEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (2503+6912*t)=7511+20736*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem E1 (t : Nat) :
    Path (X (53413+147456*t)) 14 (2377+6561*t) 5 6205 "OEOEEEEOOEEEOE" := by
  have base : Path 160241 14 2377 5 6205 "OEOEEEEOOEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (53413+147456*t)=160241+442368*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem E2 (t : Nat) :
    Path (Y (480723+1327104*t)) 14 (7130+19683*t) 2 2051 "OEEEEEEEEEEOEE" := by
  have base : Path 12979541 14 7130 2 2051 "OEEEEEEEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (480723+1327104*t)=12979541+35831808*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem E3 (t : Nat) :
    Path (Y (2503+6912*t)) 8 (7130+19683*t) 3 53 "OEOEEOEE" := by
  have base : Path 67601 8 7130 3 53 "OEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2503+6912*t)=67601+186624*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

end P53E199
