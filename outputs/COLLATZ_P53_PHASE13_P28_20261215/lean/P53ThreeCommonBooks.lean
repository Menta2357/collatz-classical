import P53ThreeRows

namespace P53Three

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem C00P00 (t : Nat) :
    Path (X (2731+4096*t)) 12 (1460+2187*t) 6 6005 "OOEEEOEOEOEO" := by
  have base : Path 8195 12 1460 6 6005 "OOEEEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (2731+4096*t)=8195+12288*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem C00P01 (t : Nat) :
    Path (X (1365+2048*t)) 11 (1460+2187*t) 6 3367 "OEOEOEOEOEO" := by
  have base : Path 4097 11 1460 6 3367 "OEOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1365+2048*t)=4097+6144*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem C00P02 (t : Nat) :
    Path (Y (1365+2048*t)) 11 (4376+6561*t) 5 1423 "OOEOEEOEEEO" := by
  have base : Path 36875 11 4376 5 1423 "OOEOEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1365+2048*t)=36875+55296*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem C00P03 (t : Nat) :
    Path (Y (2731+4096*t)) 12 (4376+6561*t) 5 1145 "OEEOOEOEEOEE" := by
  have base : Path 73757 12 4376 5 1145 "OEEOOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2731+4096*t)=73757+110592*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem C01P00 (t : Nat) :
    Path (X (683+4096*t)) 12 (122+729*t) 5 1319 "OOEEEOEOEOEE" := by
  have base : Path 2051 12 122 5 1319 "OOEEEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (683+4096*t)=2051+12288*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem C01P01 (t : Nat) :
    Path (X (341+2048*t)) 11 (122+729*t) 5 781 "OEOEOEOEOEE" := by
  have base : Path 1025 11 122 5 781 "OEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (341+2048*t)=1025+6144*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem C01P02 (t : Nat) :
    Path (Y (341+2048*t)) 11 (365+2187*t) 4 133 "OOEOEEOEEEE" := by
  have base : Path 9227 11 365 4 133 "OOEOEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (341+2048*t)=9227+55296*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem C01P03 (t : Nat) :
    Path (X (121+729*t)) 0 (365+2187*t) 0 0 "" := by
  have base : Path 365 0 365 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show X (121+729*t)=365+2187*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem C01P04 (t : Nat) :
    Path (Y (121+729*t)) 0 (3287+19683*t) 0 0 "" := by
  have base : Path 3287 0 3287 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (121+729*t)=3287+19683*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem C01P05 (t : Nat) :
    Path (Y (683+4096*t)) 12 (3287+19683*t) 6 5483 "OEEOOEOEEOEO" := by
  have base : Path 18461 12 3287 6 5483 "OEEOOEOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (683+4096*t)=18461+110592*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

end P53Three
