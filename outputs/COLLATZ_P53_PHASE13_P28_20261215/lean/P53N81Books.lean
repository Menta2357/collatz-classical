import P53FlexAffine

namespace P53Flex

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem N81BP00 (t : Nat) :
    Path (X (3098965+33554432*t)) 11 (1103099+11943936*t) 5 781 "OEOEOEOEOEE" := by
  have base : Path 9296897 11 1103099 5 781 "OEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (3098965+33554432*t)=9296897+100663296*t by unfold X; omega]
  exact liftAffine (z:=49152) base (by decide) (by decide) t

theorem N81BP01 (t : Nat) :
    Path (X (367699+3981312*t)) 0 (1103099+11943936*t) 0 0 "" := by
  have base : Path 1103099 0 1103099 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show X (367699+3981312*t)=1103099+11943936*t by unfold X; omega]
  exact liftAffine (z:=11943936) base (by decide) (by decide) t

theorem N81BP02 (t : Nat) :
    Path (Y (367699+3981312*t)) 10 (87257+944784*t) 2 131 "OEEEEEEOEE" := by
  have base : Path 9927893 10 87257 2 131 "OEEEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (367699+3981312*t)=9927893+107495424*t by unfold Y; omega]
  exact liftAffine (z:=104976) base (by decide) (by decide) t

theorem N81BP03 (t : Nat) :
    Path (X (29085+314928*t)) 0 (87257+944784*t) 0 0 "" := by
  have base : Path 87257 0 87257 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show X (29085+314928*t)=87257+944784*t by unfold X; omega]
  exact liftAffine (z:=944784) base (by decide) (by decide) t

theorem N81BP04 (t : Nat) :
    Path (Y (29085+314928*t)) 0 (785315+8503056*t) 0 0 "" := by
  have base : Path 785315 0 785315 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (29085+314928*t)=785315+8503056*t by unfold Y; omega]
  exact liftAffine (z:=8503056) base (by decide) (by decide) t

theorem N81BP05 (t : Nat) :
    Path (Y (3098965+33554432*t)) 21 (785315+8503056*t) 9 7470655 "OOEOEEOEEEEEEEEOOOOEO" := by
  have base : Path 83672075 21 785315 9 7470655 "OOEOEEOEEEEEEEEOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (3098965+33554432*t)=83672075+905969664*t by unfold Y; omega]
  exact liftAffine (z:=432) base (by decide) (by decide) t

theorem N81A0P00 (t : Nat) :
    Path (X (36653397+536870912*t)) 11 (13047035+191102976*t) 5 781 "OEOEOEOEOEE" := by
  have base : Path 109960193 11 13047035 5 781 "OEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (36653397+536870912*t)=109960193+1610612736*t by unfold X; omega]
  exact liftAffine (z:=786432) base (by decide) (by decide) t

theorem N81A0P01 (t : Nat) :
    Path (X (4349011+63700992*t)) 0 (13047035+191102976*t) 0 0 "" := by
  have base : Path 13047035 0 13047035 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show X (4349011+63700992*t)=13047035+191102976*t by unfold X; omega]
  exact liftAffine (z:=191102976) base (by decide) (by decide) t

theorem N81A0P02 (t : Nat) :
    Path (Y (4349011+63700992*t)) 18 (979634+14348907*t) 7 381017 "OEEEEEEOEEOEOOOOEE" := by
  have base : Path 117423317 18 979634 7 381017 "OEEEEEEOEEOEOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (4349011+63700992*t)=117423317+1719926784*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem N81A0P03 (t : Nat) :
    Path (X (193507+2834352*t)) 4 (979634+14348907*t) 3 23 "OOEO" := by
  have base : Path 580523 4 979634 3 23 "OOEO" := by
    unfold Path
    decide +kernel
  rw [show X (193507+2834352*t)=580523+8503056*t by unfold X; omega]
  exact liftAffine (z:=531441) base (by decide) (by decide) t

theorem N81A0P04 (t : Nat) :
    Path (Y (193507+2834352*t)) 0 (5224709+76527504*t) 0 0 "" := by
  have base : Path 5224709 0 5224709 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (193507+2834352*t)=5224709+76527504*t by unfold Y; omega]
  exact liftAffine (z:=76527504) base (by decide) (by decide) t

theorem N81A0P05 (t : Nat) :
    Path (Y (36653397+536870912*t)) 25 (5224709+76527504*t) 11 77721655 "OOEOEEOEEEEEEEEOOOOEOOOEE" := by
  have base : Path 989641739 25 5224709 11 77721655 "OOEOEEOEEEEEEEEOOOOEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (36653397+536870912*t)=989641739+14495514624*t by unfold Y; omega]
  exact liftAffine (z:=432) base (by decide) (by decide) t

theorem N81A1P00 (t : Nat) :
    Path (X (338643285+536870912*t)) 11 (120542459+191102976*t) 5 781 "OEOEOEOEOEE" := by
  have base : Path 1015929857 11 120542459 5 781 "OEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (338643285+536870912*t)=1015929857+1610612736*t by unfold X; omega]
  exact liftAffine (z:=786432) base (by decide) (by decide) t

theorem N81A1P01 (t : Nat) :
    Path (X (40180819+63700992*t)) 0 (120542459+191102976*t) 0 0 "" := by
  have base : Path 120542459 0 120542459 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show X (40180819+63700992*t)=120542459+191102976*t by unfold X; omega]
  exact liftAffine (z:=191102976) base (by decide) (by decide) t

theorem N81A1P02 (t : Nat) :
    Path (Y (40180819+63700992*t)) 13 (10726985+17006112*t) 4 8347 "OEEEEEEOEEOEO" := by
  have base : Path 1084882133 13 10726985 4 8347 "OEEEEEEOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (40180819+63700992*t)=1084882133+1719926784*t by unfold Y; omega]
  exact liftAffine (z:=209952) base (by decide) (by decide) t

theorem N81A1P03 (t : Nat) :
    Path (X (40180821+63700992*t)) 13 (10726985+17006112*t) 6 4135 "OEOEOEOEEOOEE" := by
  have base : Path 120542465 13 10726985 6 4135 "OEOEOEOEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (40180821+63700992*t)=120542465+191102976*t by unfold X; omega]
  exact liftAffine (z:=23328) base (by decide) (by decide) t

theorem N81A1P04 (t : Nat) :
    Path (Y (40180821+63700992*t)) 16 (36203573+57395628*t) 7 17159 "OOEOEEOEOEOEEOEE" := by
  have base : Path 1084882187 16 36203573 7 17159 "OOEOEEOEOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (40180821+63700992*t)=1084882187+1719926784*t by unfold Y; omega]
  exact liftAffine (z:=26244) base (by decide) (by decide) t

theorem N81A1P05 (t : Nat) :
    Path (Y (338643285+536870912*t)) 27 (36203573+57395628*t) 12 300273829 "OOEOEEOEEEEEEEEOOOOEOOOEEEO" := by
  have base : Path 9143368715 27 36203573 12 300273829 "OOEOEEOEEEEEEEEOOOOEOOOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (338643285+536870912*t)=9143368715+14495514624*t by unfold Y; omega]
  exact liftAffine (z:=108) base (by decide) (by decide) t

theorem N81A2P00 (t : Nat) :
    Path (X (271534421+1073741824*t)) 11 (96654587+382205952*t) 5 781 "OEOEOEOEOEE" := by
  have base : Path 814603265 11 96654587 5 781 "OEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (271534421+1073741824*t)=814603265+3221225472*t by unfold X; omega]
  exact liftAffine (z:=1572864) base (by decide) (by decide) t

theorem N81A2P01 (t : Nat) :
    Path (X (32218195+127401984*t)) 0 (96654587+382205952*t) 0 0 "" := by
  have base : Path 96654587 0 96654587 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show X (32218195+127401984*t)=96654587+382205952*t by unfold X; omega]
  exact liftAffine (z:=382205952) base (by decide) (by decide) t

theorem N81A2P02 (t : Nat) :
    Path (Y (32218195+127401984*t)) 10 (7645529+30233088*t) 2 131 "OEEEEEEOEE" := by
  have base : Path 869891285 10 7645529 2 131 "OEEEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (32218195+127401984*t)=869891285+3439853568*t by unfold Y; omega]
  exact liftAffine (z:=3359232) base (by decide) (by decide) t

theorem N81A2P03 (t : Nat) :
    Path (X (4027273+15925248*t)) 7 (7645529+30233088*t) 4 211 "OEEOOEO" := by
  have base : Path 12081821 7 7645529 4 211 "OEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (4027273+15925248*t)=12081821+47775744*t by unfold X; omega]
  exact liftAffine (z:=373248) base (by decide) (by decide) t

theorem N81A2P04 (t : Nat) :
    Path (Y (4027273+15925248*t)) 16 (3628640+14348907*t) 7 63923 "OOOEOEEEEOEEEOEO" := by
  have base : Path 108736391 16 3628640 7 63923 "OOOEOEEEEOEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (4027273+15925248*t)=108736391+429981696*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem N81A2P05 (t : Nat) :
    Path (Y (271534421+1073741824*t)) 30 (3628640+14348907*t) 12 367382693 "OOEOEEOEEEEEEEEOOOOEOOOEEEEOEE" := by
  have base : Path 7331429387 30 3628640 12 367382693 "OOEOEEOEEEEEEEEOOOOEOOOEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (271534421+1073741824*t)=7331429387+28991029248*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem N81A3P00 (t : Nat) :
    Path (X (75265689941+137438953472*t)) 23 (42914564822+78364164096*t) 13 27744301 "OEOEOEOEOEEOOEOOEOOOOEE" := by
  have base : Path 225797069825 23 42914564822 13 27744301 "OEOEOEOEOEEOOEOOEOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (75265689941+137438953472*t)=225797069825+412316860416*t by unfold X; omega]
  exact liftAffine (z:=49152) base (by decide) (by decide) t

theorem N81A3P01 (t : Nat) :
    Path (X (8476951075+15479341056*t)) 4 (42914564822+78364164096*t) 3 23 "OOEO" := by
  have base : Path 25430853227 4 42914564822 3 23 "OOEO" := by
    unfold Path
    decide +kernel
  rw [show X (8476951075+15479341056*t)=25430853227+46438023168*t by unfold X; omega]
  exact liftAffine (z:=2902376448) base (by decide) (by decide) t

theorem N81A3P02 (t : Nat) :
    Path (Y (8476951075+15479341056*t)) 11 (1005810113+1836660096*t) 2 19 "OEEEOEEEEEE" := by
  have base : Path 228877679045 11 1005810113 2 19 "OEEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (8476951075+15479341056*t)=228877679045+417942208512*t by unfold Y; omega]
  exact liftAffine (z:=204073344) base (by decide) (by decide) t

theorem N81A3P03 (t : Nat) :
    Path (X (335270037+612220032*t)) 0 (1005810113+1836660096*t) 0 0 "" := by
  have base : Path 1005810113 0 1005810113 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show X (335270037+612220032*t)=1005810113+1836660096*t by unfold X; omega]
  exact liftAffine (z:=1836660096) base (by decide) (by decide) t

theorem N81A3P04 (t : Nat) :
    Path (Y (335270037+612220032*t)) 0 (9052291019+16529940864*t) 0 0 "" := by
  have base : Path 9052291019 0 9052291019 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (335270037+612220032*t)=9052291019+16529940864*t by unfold Y; omega]
  exact liftAffine (z:=16529940864) base (by decide) (by decide) t

theorem N81A3P05 (t : Nat) :
    Path (Y (75265689941+137438953472*t)) 30 (9052291019+16529940864*t) 14 2736018893 "OOEOEEOEEEEEEEEOOOOEOOOEEOOOEE" := by
  have base : Path 2032173628427 30 9052291019 14 2736018893 "OOEOEEOEEEEEEEEOOOOEOOOEEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (75265689941+137438953472*t)=2032173628427+3710851743744*t by unfold Y; omega]
  exact liftAffine (z:=3456) base (by decide) (by decide) t

end P53Flex
