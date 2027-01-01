import P53FlexAffine

namespace P53Flex

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem N209P00 (t : Nat) :
    Path (X (7293269+33554432*t)) 11 (2596091+11943936*t) 5 781 "OEOEOEOEOEE" := by
  have base : Path 21879809 11 2596091 5 781 "OEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (7293269+33554432*t)=21879809+100663296*t by unfold X; omega]
  exact liftAffine (z:=49152) base (by decide) (by decide) t

theorem N209P01 (t : Nat) :
    Path (X (865363+3981312*t)) 0 (2596091+11943936*t) 0 0 "" := by
  have base : Path 2596091 0 2596091 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show X (865363+3981312*t)=2596091+11943936*t by unfold X; omega]
  exact liftAffine (z:=11943936) base (by decide) (by decide) t

theorem N209P02 (t : Nat) :
    Path (Y (865363+3981312*t)) 10 (205355+944784*t) 2 131 "OEEEEEEOEE" := by
  have base : Path 23364821 10 205355 2 131 "OEEEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (865363+3981312*t)=23364821+107495424*t by unfold Y; omega]
  exact liftAffine (z:=104976) base (by decide) (by decide) t

theorem N209P03 (t : Nat) :
    Path (X (68451+314928*t)) 0 (205355+944784*t) 0 0 "" := by
  have base : Path 205355 0 205355 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show X (68451+314928*t)=205355+944784*t by unfold X; omega]
  exact liftAffine (z:=944784) base (by decide) (by decide) t

theorem N209P04 (t : Nat) :
    Path (Y (68451+314928*t)) 0 (1848197+8503056*t) 0 0 "" := by
  have base : Path 1848197 0 1848197 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (68451+314928*t)=1848197+8503056*t by unfold Y; omega]
  exact liftAffine (z:=8503056) base (by decide) (by decide) t

theorem N209P05 (t : Nat) :
    Path (Y (7293269+33554432*t)) 21 (1848197+8503056*t) 9 7470655 "OOEOEEOEEEEEEEEOOOOEO" := by
  have base : Path 196918283 21 1848197 9 7470655 "OOEOEEOEEEEEEEEOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (7293269+33554432*t)=196918283+905969664*t by unfold Y; omega]
  exact liftAffine (z:=432) base (by decide) (by decide) t

end P53Flex
