import P53N17Local

namespace P53N1

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Three (IH U)
open P53Flex (a)
open P53N17 (Local pay)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem row0mod4P00 (t : Nat) :
    Path (X (477525+16777216*t)) 24 (408415+14348907*t) 14 95291527 "OEOEOEOEOEEOOEOOEOOEOOOE" := by
  have base : Path 1432577 24 408415 14 95291527 "OEOEOEOEOEEOOEOOEOOEOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (477525+16777216*t)=1432577+50331648*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem row0mod4P01 (t : Nat) :
    Path (X (56659+1990656*t)) 13 (408415+14348907*t) 9 39023 "OOEOOEOOEOOOE" := by
  have base : Path 169979 13 408415 9 39023 "OOEOOEOOEOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (56659+1990656*t)=169979+5971968*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row0mod4P02 (t : Nat) :
    Path (Y (56659+1990656*t)) 13 (45380+1594323*t) 5 8401 "OEEEEEEOOOOEE" := by
  have base : Path 1529813 13 45380 5 8401 "OEEEEEEOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (56659+1990656*t)=1529813+53747712*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row0mod4P03 (t : Nat) :
    Path (X (50361+1769472*t)) 16 (45380+1594323*t) 9 217625 "OEEOEOEEOOOOOOEE" := by
  have base : Path 151085 16 45380 9 217625 "OEEOEOEEOOOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (50361+1769472*t)=151085+5308416*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row0mod4P04 (t : Nat) :
    Path (Y (50361+1769472*t)) 16 (5042+177147*t) 5 9131 "OOOEEEEEOEEEEOEE" := by
  have base : Path 1359767 16 5042 5 9131 "OOOEEEEEOEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (50361+1769472*t)=1359767+47775744*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row0mod4P05 (t : Nat) :
    Path (X (50347+1769472*t)) 16 (5042+177147*t) 7 101471 "OOEEEOEOEEEEOOEO" := by
  have base : Path 151043 16 5042 7 101471 "OOEEEOEOEEEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (50347+1769472*t)=151043+5308416*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row0mod4P06 (t : Nat) :
    Path (Y (50347+1769472*t)) 16 (15122+531441*t) 6 40811 "OEEOOEOEEEEOEEEO" := by
  have base : Path 1359389 16 15122 6 40811 "OEEOOEOEEEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (50347+1769472*t)=1359389+47775744*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row0mod4P07 (t : Nat) :
    Path (X (12585+442368*t)) 14 (15122+531441*t) 8 35171 "OEEOOOOEEOEOEO" := by
  have base : Path 37757 14 15122 8 35171 "OEEOOOOEEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (12585+442368*t)=37757+1327104*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row0mod4P08 (t : Nat) :
    Path (Y (12585+442368*t)) 14 (33067439+1162261467*t) 13 2050331 "OOOEOOOOOOOOOO" := by
  have base : Path 339815 14 33067439 13 2050331 "OOOEOOOOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (12585+442368*t)=339815+11943936*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row0mod4P09 (t : Nat) :
    Path (X (67123+2359296*t)) 18 (33067439+1162261467*t) 16 69474725 "OOEOOOOEOOOOOOOOOO" := by
  have base : Path 201371 18 33067439 16 69474725 "OOEOOOOEOOOOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (67123+2359296*t)=201371+7077888*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row0mod4P10 (t : Nat) :
    Path (Y (67123+2359296*t)) 18 (560+19683*t) 4 1019 "OEEEEOOEEOEEEEEEEE" := by
  have base : Path 1812341 18 560 4 1019 "OEEEEOOEEOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (67123+2359296*t)=1812341+63700992*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row0mod4P11 (t : Nat) :
    Path (X (12573+442368*t)) 14 (560+19683*t) 5 8837 "OEOOEEEOEEEEEO" := by
  have base : Path 37721 14 560 5 8837 "OEOOEEEOEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (12573+442368*t)=37721+1327104*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row0mod4P12 (t : Nat) :
    Path (Y (12573+442368*t)) 14 (45319+1594323*t) 7 39679 "OOEEEEOEEOOOOE" := by
  have base : Path 339491 14 45319 7 39679 "OOEEEEOEEOOOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (12573+442368*t)=339491+11943936*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row0mod4P13 (t : Nat) :
    Path (X (5587+196608*t)) 16 (45319+1594323*t) 11 510823 "OOEOOEOEOEOOOOOE" := by
  have base : Path 16763 16 45319 11 510823 "OOEOOEOEOEOOOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (5587+196608*t)=16763+589824*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row0mod4P14 (t : Nat) :
    Path (Y (5587+196608*t)) 16 (188+6561*t) 4 100379 "OEEEEEEEEEEOEEOO" := by
  have base : Path 150869 16 188 4 100379 "OEEEEEEEEEEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (5587+196608*t)=150869+5308416*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row0mod4P15 (t : Nat) :
    Path (X (3147+110592*t)) 12 (188+6561*t) 4 5165 "OOEEEEEEEEOO" := by
  have base : Path 9443 12 188 4 5165 "OOEEEEEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (3147+110592*t)=9443+331776*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row0mod4P16 (t : Nat) :
    Path (Y (3147+110592*t)) 12 (408422+14348907*t) 9 58025 "OEEOOOOOOOEO" := by
  have base : Path 84989 12 408422 9 58025 "OEEOOOOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (3147+110592*t)=84989+2985984*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row0mod4P17 (t : Nat) :
    Path (Y (477525+16777216*t)) 24 (408422+14348907*t) 12 211669157 "OOEOEEOEEEEEEEEOOOOOOOEO" := by
  have base : Path 12893195 24 408422 12 211669157 "OOEOEEOEEEEEEEEOOOOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (477525+16777216*t)=12893195+452984832*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row0mod4 (t : Nat) (ih : Local (477525+16777216*t)) :
    Transfer (477525+16777216*t) := by
  intro hx
  have step0 := (P53Three.meeting (row0mod4P00 t) (row0mod4P01 t)).mp hx
  have step1 := (P53Three.meeting (row0mod4P02 t) (row0mod4P03 t)).mp
    ((pay t ih 56659 1990656 (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row0mod4P04 t) (row0mod4P05 t)).mp
    ((pay t ih 50361 1769472 (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (row0mod4P06 t) (row0mod4P07 t)).mp
    ((pay t ih 50347 1769472 (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (row0mod4P08 t) (row0mod4P09 t)).mp
    ((pay t ih 12585 442368 (by decide) (by decide) (by decide)) step3)
  have step5 := (P53Three.meeting (row0mod4P10 t) (row0mod4P11 t)).mp
    ((pay t ih 67123 2359296 (by decide) (by decide) (by decide)) step4)
  have step6 := (P53Three.meeting (row0mod4P12 t) (row0mod4P13 t)).mp
    ((pay t ih 12573 442368 (by decide) (by decide) (by decide)) step5)
  have step7 := (P53Three.meeting (row0mod4P14 t) (row0mod4P15 t)).mp
    ((pay t ih 5587 196608 (by decide) (by decide) (by decide)) step6)
  exact (P53Three.meeting (row0mod4P16 t) (row0mod4P17 t)).mp
    ((pay t ih 3147 110592 (by decide) (by decide) (by decide)) step7)

theorem row2mod4P00 (t : Nat) :
    Path (X (8866133+16777216*t)) 24 (22748606+43046721*t) 15 294263189 "OEOEOEOEOEEOOEOOEOOEOOOO" := by
  have base : Path 26598401 24 22748606 15 294263189 "OEOEOEOEOEEOOEOOEOOEOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (8866133+16777216*t)=26598401+50331648*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem row2mod4P01 (t : Nat) :
    Path (X (1051987+1990656*t)) 13 (22748606+43046721*t) 10 121165 "OOEOOEOOEOOOO" := by
  have base : Path 3155963 13 22748606 10 121165 "OOEOOEOOEOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (1051987+1990656*t)=3155963+5971968*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row2mod4P02 (t : Nat) :
    Path (Y (1051987+1990656*t)) 13 (2527625+4782969*t) 6 29299 "OEEEEEEOOOOEO" := by
  have base : Path 28403669 13 2527625 6 29299 "OEEEEEEOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1051987+1990656*t)=28403669+53747712*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row2mod4P03 (t : Nat) :
    Path (Y (8866133+16777216*t)) 24 (2527625+4782969*t) 11 67760183 "OOEOEEOEEEEEEEEOOOOOOOEE" := by
  have base : Path 239385611 24 2527625 11 67760183 "OOEOEEOEEEEEEEEOOOOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (8866133+16777216*t)=239385611+452984832*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row2mod4 (t : Nat) (ih : Local (8866133+16777216*t)) :
    Transfer (8866133+16777216*t) := by
  intro hx
  have step0 := (P53Three.meeting (row2mod4P00 t) (row2mod4P01 t)).mp hx
  exact (P53Three.meeting (row2mod4P02 t) (row2mod4P03 t)).mp
    ((pay t ih 1051987 1990656 (by decide) (by decide) (by decide)) step0)

theorem row1mod8P00 (t : Nat) :
    Path (X (4671829+33554432*t)) 25 (1997821+14348907*t) 14 99485831 "OEOEOEOEOEEOOEOOEOOEOOEOE" := by
  have base : Path 14015489 25 1997821 14 99485831 "OEOEOEOEOEEOOEOOEOOEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (4671829+33554432*t)=14015489+100663296*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem row1mod8P01 (t : Nat) :
    Path (X (554323+3981312*t)) 14 (1997821+14348907*t) 9 41071 "OOEOOEOOEOOEOE" := by
  have base : Path 1662971 14 1997821 9 41071 "OOEOOEOOEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (554323+3981312*t)=1662971+11943936*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row1mod8P02 (t : Nat) :
    Path (Y (554323+3981312*t)) 14 (1997824+14348907*t) 7 85849 "OEEEEEEOOOOOOE" := by
  have base : Path 14966741 14 1997824 7 85849 "OEEEEEEOOOOOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (554323+3981312*t)=14966741+107495424*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row1mod8P03 (t : Nat) :
    Path (X (492729+3538944*t)) 17 (1997824+14348907*t) 11 2040545 "OEEOEOEEOOOOOOOOE" := by
  have base : Path 1478189 17 1997824 11 2040545 "OEEOEOEEOOOOOOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (492729+3538944*t)=1478189+10616832*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row1mod8P04 (t : Nat) :
    Path (Y (492729+3538944*t)) 17 (221980+1594323*t) 7 164099 "OOOEEEEEOEEEEOOOE" := by
  have base : Path 13303703 17 221980 7 164099 "OOOEEEEEOEEEEOOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (492729+3538944*t)=13303703+95551488*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row1mod8P05 (t : Nat) :
    Path (X (12991+93312*t)) 7 (221980+1594323*t) 6 665 "OOOOOOE" := by
  have base : Path 38975 7 221980 6 665 "OOOOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (12991+93312*t)=38975+279936*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row1mod8P06 (t : Nat) :
    Path (Y (12991+93312*t)) 7 (221977+1594323*t) 4 119 "OEOOEOE" := by
  have base : Path 350777 7 221977 4 119 "OEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (12991+93312*t)=350777+2519424*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem row1mod8P07 (t : Nat) :
    Path (X (207867+1492992*t)) 11 (221977+1594323*t) 6 2309 "OOEEOEOOEOE" := by
  have base : Path 623603 11 221977 6 2309 "OOEEOEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (207867+1492992*t)=623603+4478976*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row1mod8P08 (t : Nat) :
    Path (Y (207867+1492992*t)) 11 (24664+177147*t) 2 11 "OEEOEEEEEEE" := by
  have base : Path 5612429 11 24664 2 11 "OEEOEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (207867+1492992*t)=5612429+40310784*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem row1mod8P09 (t : Nat) :
    Path (X (109483+786432*t)) 18 (24664+177147*t) 9 618583 "OOEEEOEOOEEEEOOOOE" := by
  have base : Path 328451 18 24664 9 618583 "OOEEEOEOOEEEEOOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (109483+786432*t)=328451+2359296*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row1mod8P10 (t : Nat) :
    Path (Y (109483+786432*t)) 18 (24662+177147*t) 7 89921 "OEEOOEOEOEEEEEOOEE" := by
  have base : Path 2956061 18 24662 7 89921 "OEEOOEOEOEEEEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (109483+786432*t)=2956061+21233664*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row1mod8P11 (t : Nat) :
    Path (X (10263+73728*t)) 13 (24662+177147*t) 8 11353 "OOOEOEOOEOOEE" := by
  have base : Path 30791 13 24662 8 11353 "OOOEOEOOEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (10263+73728*t)=30791+221184*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row1mod8P12 (t : Nat) :
    Path (Y (10263+73728*t)) 13 (221950+1594323*t) 8 23519 "OEOEOEOOOOEOE" := by
  have base : Path 277121 13 221950 8 23519 "OEOEOEOOOOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (10263+73728*t)=277121+1990656*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row1mod8P13 (t : Nat) :
    Path (X (54739+393216*t)) 17 (221950+1594323*t) 11 527207 "OOEOOEOEOEOOOOEOE" := by
  have base : Path 164219 17 221950 11 527207 "OOEOOEOEOEOOOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (54739+393216*t)=164219+1179648*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row1mod8P14 (t : Nat) :
    Path (Y (54739+393216*t)) 17 (305+2187*t) 3 71689 "OEEEEEEEEEEOEEEEO" := by
  have base : Path 1477973 17 305 3 71689 "OEEEEEEEEEEOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (54739+393216*t)=1477973+10616832*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row1mod8P15 (t : Nat) :
    Path (X (30795+221184*t)) 13 (305+2187*t) 3 4111 "OOEEEEEEEEEEO" := by
  have base : Path 92387 13 305 3 4111 "OOEEEEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (30795+221184*t)=92387+663552*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row1mod8P16 (t : Nat) :
    Path (Y (30795+221184*t)) 13 (5993473+43046721*t) 10 173051 "OEEOOOOOOOOOE" := by
  have base : Path 831485 13 5993473 10 173051 "OEEOOOOOOOOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (30795+221184*t)=831485+5971968*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row1mod8P17 (t : Nat) :
    Path (Y (4671829+33554432*t)) 25 (5993473+43046721*t) 13 630813167 "OOEOEEOEEEEEEEEOOOOOOOOOE" := by
  have base : Path 126139403 25 5993473 13 630813167 "OOEOEEOEEEEEEEEOOOOOOOOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (4671829+33554432*t)=126139403+905969664*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row1mod8 (t : Nat) (ih : Local (4671829+33554432*t)) :
    Transfer (4671829+33554432*t) := by
  intro hx
  have step0 := (P53Three.meeting (row1mod8P00 t) (row1mod8P01 t)).mp hx
  have step1 := (P53Three.meeting (row1mod8P02 t) (row1mod8P03 t)).mp
    ((pay t ih 554323 3981312 (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row1mod8P04 t) (row1mod8P05 t)).mp
    ((pay t ih 492729 3538944 (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (row1mod8P06 t) (row1mod8P07 t)).mp
    ((pay t ih 12991 93312 (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (row1mod8P08 t) (row1mod8P09 t)).mp
    ((pay t ih 207867 1492992 (by decide) (by decide) (by decide)) step3)
  have step5 := (P53Three.meeting (row1mod8P10 t) (row1mod8P11 t)).mp
    ((pay t ih 109483 786432 (by decide) (by decide) (by decide)) step4)
  have step6 := (P53Three.meeting (row1mod8P12 t) (row1mod8P13 t)).mp
    ((pay t ih 10263 73728 (by decide) (by decide) (by decide)) step5)
  have step7 := (P53Three.meeting (row1mod8P14 t) (row1mod8P15 t)).mp
    ((pay t ih 54739 393216 (by decide) (by decide) (by decide)) step6)
  exact (P53Three.meeting (row1mod8P16 t) (row1mod8P17 t)).mp
    ((pay t ih 30795 221184 (by decide) (by decide) (by decide)) step7)

theorem row3mod8P00 (t : Nat) :
    Path (X (13060437+33554432*t)) 25 (5585048+14348907*t) 14 107874439 "OEOEOEOEOEEOOEOOEOOEOOEEO" := by
  have base : Path 39181313 25 5585048 14 107874439 "OEOEOEOEOEEOOEOOEOOEOOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (13060437+33554432*t)=39181313+100663296*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem row3mod8P01 (t : Nat) :
    Path (X (1549651+3981312*t)) 14 (5585048+14348907*t) 9 45167 "OOEOOEOOEOOEEO" := by
  have base : Path 4648955 14 5585048 9 45167 "OOEOOEOOEOOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (1549651+3981312*t)=4648955+11943936*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row3mod8P02 (t : Nat) :
    Path (Y (1549651+3981312*t)) 14 (5585051+14348907*t) 7 89945 "OEEEEEEOOOOOEO" := by
  have base : Path 41840597 14 5585051 7 89945 "OEEEEEEOOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1549651+3981312*t)=41840597+107495424*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row3mod8P03 (t : Nat) :
    Path (Y (13060437+33554432*t)) 25 (5585051+14348907*t) 12 207474853 "OOEOEEOEEEEEEEEOOOOOOOOEE" := by
  have base : Path 352631819 25 5585051 12 207474853 "OOEOEEOEEEEEEEEOOOOOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (13060437+33554432*t)=352631819+905969664*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row3mod8 (t : Nat) (ih : Local (13060437+33554432*t)) :
    Transfer (13060437+33554432*t) := by
  intro hx
  have step0 := (P53Three.meeting (row3mod8P00 t) (row3mod8P01 t)).mp hx
  exact (P53Three.meeting (row3mod8P02 t) (row3mod8P03 t)).mp
    ((pay t ih 1549651 3981312 (by decide) (by decide) (by decide)) step0)

theorem row5mod8P00 (t : Nat) :
    Path (X (21449045+33554432*t)) 25 (27516824+43046721*t) 15 315234709 "OEOEOEOEOEEOOEOOEOOEOOEOO" := by
  have base : Path 64347137 25 27516824 15 315234709 "OEOEOEOEOEEOOEOOEOOEOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (21449045+33554432*t)=64347137+100663296*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem row5mod8P01 (t : Nat) :
    Path (X (2544979+3981312*t)) 14 (27516824+43046721*t) 10 131405 "OOEOOEOOEOOEOO" := by
  have base : Path 7634939 14 27516824 10 131405 "OOEOOEOOEOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (2544979+3981312*t)=7634939+11943936*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row5mod8P02 (t : Nat) :
    Path (Y (2544979+3981312*t)) 14 (27516833+43046721*t) 8 265739 "OEEEEEEOOOOOOO" := by
  have base : Path 68714453 14 27516833 8 265739 "OEEEEEEOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (2544979+3981312*t)=68714453+107495424*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row5mod8P03 (t : Nat) :
    Path (X (2262201+3538944*t)) 17 (27516833+43046721*t) 12 6187171 "OEEOEOEEOOOOOOOOO" := by
  have base : Path 6786605 17 27516833 12 6187171 "OEEOEOEEOOOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (2262201+3538944*t)=6786605+10616832*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row5mod8P04 (t : Nat) :
    Path (Y (2262201+3538944*t)) 17 (3057425+4782969*t) 8 557833 "OOOEEEEEOEEEEOOOO" := by
  have base : Path 61079447 17 3057425 8 557833 "OOOEEEEEOEEEEOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (2262201+3538944*t)=61079447+95551488*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row5mod8P05 (t : Nat) :
    Path (X (377031+589824*t)) 16 (3057425+4782969*t) 11 1318835 "OOOEEEOEEOOOOOOO" := by
  have base : Path 1131095 16 3057425 11 1318835 "OOOEEEOEEOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (377031+589824*t)=1131095+1769472*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row5mod8P06 (t : Nat) :
    Path (Y (377031+589824*t)) 16 (1019137+1594323*t) 8 120655 "OEOEEOEEOEOOEOOE" := by
  have base : Path 10179857 16 1019137 8 120655 "OEOEEOEEOEOOEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (377031+589824*t)=10179857+15925248*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row5mod8P07 (t : Nat) :
    Path (X (1272481+1990656*t)) 13 (1019137+1594323*t) 7 18089 "OEEEOOEOOEOOE" := by
  have base : Path 3817445 13 1019137 7 18089 "OEEEOOEOOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (1272481+1990656*t)=3817445+5971968*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row5mod8P08 (t : Nat) :
    Path (Y (1272481+1990656*t)) 13 (1019135+1594323*t) 5 1219 "OOOOEEEEEEOEE" := by
  have base : Path 34357007 13 1019135 5 1219 "OOOOEEEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1272481+1990656*t)=34357007+53747712*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row5mod8P09 (t : Nat) :
    Path (X (565545+884736*t)) 15 (1019135+1594323*t) 9 109609 "OEEOOOOEEOEOOEO" := by
  have base : Path 1696637 15 1019135 9 109609 "OEEOOOOEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (565545+884736*t)=1696637+2654208*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row5mod8P10 (t : Nat) :
    Path (Y (565545+884736*t)) 15 (742947137+1162261467*t) 13 2070811 "OOOEOOOOOOOOEOO" := by
  have base : Path 15269735 15 742947137 13 2070811 "OOOEOOOOOOOOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (565545+884736*t)=15269735+23887872*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row5mod8P11 (t : Nat) :
    Path (X (3016243+4718592*t)) 19 (742947137+1162261467*t) 16 69802405 "OOEOOOOEOOOOOOOOEOO" := by
  have base : Path 9048731 19 742947137 16 69802405 "OOEOOOOEOOOOOOOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (3016243+4718592*t)=9048731+14155776*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row5mod8P12 (t : Nat) :
    Path (Y (3016243+4718592*t)) 19 (339713+531441*t) 7 1272697 "OEEEEOOEEOEEEEEEOOO" := by
  have base : Path 81438581 19 339713 7 1272697 "OEEEEOOEEOEEEEEEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (3016243+4718592*t)=81438581+127401984*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row5mod8P13 (t : Nat) :
    Path (X (502699+786432*t)) 18 (339713+531441*t) 10 1986821 "OOEEEOEOOEEEEOOOOO" := by
  have base : Path 1508099 18 339713 10 1986821 "OOEEEOEOOEEEEOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (502699+786432*t)=1508099+2359296*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row5mod8P14 (t : Nat) :
    Path (Y (502699+786432*t)) 18 (339707+531441*t) 8 400835 "OEEOOEOEOEEEEEOOEO" := by
  have base : Path 13572893 18 339707 8 400835 "OEEOOEOEOEEEEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (502699+786432*t)=13572893+21233664*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row5mod8P15 (t : Nat) :
    Path (X (47127+73728*t)) 13 (339707+531441*t) 9 38155 "OOOEOEOOEOOEO" := by
  have base : Path 141383 13 339707 9 38155 "OOOEOEOOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (47127+73728*t)=141383+221184*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row5mod8P16 (t : Nat) :
    Path (Y (47127+73728*t)) 13 (3057335+4782969*t) 9 74653 "OEOEOEOOOOEOO" := by
  have base : Path 1272449 13 3057335 9 74653 "OEOEOEOOOOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (47127+73728*t)=1272449+1990656*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row5mod8P17 (t : Nat) :
    Path (X (251347+393216*t)) 17 (3057335+4782969*t) 12 1647157 "OOEOOEOEOEOOOOEOO" := by
  have base : Path 754043 17 3057335 12 1647157 "OOEOOEOEOEOOOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (251347+393216*t)=754043+1179648*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row5mod8P18 (t : Nat) :
    Path (Y (251347+393216*t)) 17 (466+729*t) 2 2051 "OEEEEEEEEEEOEEEEE" := by
  have base : Path 6786389 17 466 2 2051 "OEEEEEEEEEEOEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (251347+393216*t)=6786389+10616832*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row5mod8P19 (t : Nat) :
    Path (X (141387+221184*t)) 13 (466+729*t) 2 5 "OOEEEEEEEEEEE" := by
  have base : Path 424163 13 466 2 5 "OOEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (141387+221184*t)=424163+663552*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row5mod8P20 (t : Nat) :
    Path (Y (141387+221184*t)) 13 (82550501+129140163*t) 11 523249 "OEEOOOOOOOOOO" := by
  have base : Path 3817469 13 82550501 11 523249 "OEEOOOOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (141387+221184*t)=3817469+5971968*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row5mod8P21 (t : Nat) :
    Path (Y (21449045+33554432*t)) 25 (82550501+129140163*t) 14 1909216717 "OOEOEEOEEEEEEEEOOOOOOOOOO" := by
  have base : Path 579124235 25 82550501 14 1909216717 "OOEOEEOEEEEEEEEOOOOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (21449045+33554432*t)=579124235+905969664*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row5mod8 (t : Nat) (ih : Local (21449045+33554432*t)) :
    Transfer (21449045+33554432*t) := by
  intro hx
  have step0 := (P53Three.meeting (row5mod8P00 t) (row5mod8P01 t)).mp hx
  have step1 := (P53Three.meeting (row5mod8P02 t) (row5mod8P03 t)).mp
    ((pay t ih 2544979 3981312 (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row5mod8P04 t) (row5mod8P05 t)).mp
    ((pay t ih 2262201 3538944 (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (row5mod8P06 t) (row5mod8P07 t)).mp
    ((pay t ih 377031 589824 (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (row5mod8P08 t) (row5mod8P09 t)).mp
    ((pay t ih 1272481 1990656 (by decide) (by decide) (by decide)) step3)
  have step5 := (P53Three.meeting (row5mod8P10 t) (row5mod8P11 t)).mp
    ((pay t ih 565545 884736 (by decide) (by decide) (by decide)) step4)
  have step6 := (P53Three.meeting (row5mod8P12 t) (row5mod8P13 t)).mp
    ((pay t ih 3016243 4718592 (by decide) (by decide) (by decide)) step5)
  have step7 := (P53Three.meeting (row5mod8P14 t) (row5mod8P15 t)).mp
    ((pay t ih 502699 786432 (by decide) (by decide) (by decide)) step6)
  have step8 := (P53Three.meeting (row5mod8P16 t) (row5mod8P17 t)).mp
    ((pay t ih 47127 73728 (by decide) (by decide) (by decide)) step7)
  have step9 := (P53Three.meeting (row5mod8P18 t) (row5mod8P19 t)).mp
    ((pay t ih 251347 393216 (by decide) (by decide) (by decide)) step8)
  exact (P53Three.meeting (row5mod8P20 t) (row5mod8P21 t)).mp
    ((pay t ih 141387 221184 (by decide) (by decide) (by decide)) step9)

theorem row7mod8P00 (t : Nat) :
    Path (X (29837653+33554432*t)) 25 (4253167+4782969*t) 13 30365741 "OEOEOEOEOEEOOEOOEOOEOOEEE" := by
  have base : Path 89512961 25 4253167 13 30365741 "OEOEOEOEOEEOOEOOEOOEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (29837653+33554432*t)=89512961+100663296*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem row7mod8P01 (t : Nat) :
    Path (X (3540307+3981312*t)) 14 (4253167+4782969*t) 8 12325 "OOEOOEOOEOOEEE" := by
  have base : Path 10620923 14 4253167 8 12325 "OOEOOEOOEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (3540307+3981312*t)=10620923+11943936*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row7mod8P02 (t : Nat) :
    Path (Y (3540307+3981312*t)) 14 (4253168+4782969*t) 6 27251 "OEEEEEEOOOOOEE" := by
  have base : Path 95588309 14 4253168 6 27251 "OEEEEEEOOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3540307+3981312*t)=95588309+107495424*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row7mod8P03 (t : Nat) :
    Path (X (3146937+3538944*t)) 17 (4253168+4782969*t) 10 669259 "OEEOEOEEOOOOOOOEE" := by
  have base : Path 9440813 17 4253168 10 669259 "OEEOEOEEOOOOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (3146937+3538944*t)=9440813+10616832*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row7mod8P04 (t : Nat) :
    Path (Y (3146937+3538944*t)) 17 (472574+531441*t) 6 43777 "OOOEEEEEOEEEEOOEE" := by
  have base : Path 84967319 17 472574 6 43777 "OOOEEEEEOEEEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3146937+3538944*t)=84967319+95551488*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row7mod8P05 (t : Nat) :
    Path (X (36877+41472*t)) 9 (472574+531441*t) 7 3517 "OEOOOOOEO" := by
  have base : Path 110633 9 472574 7 3517 "OEOOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (36877+41472*t)=110633+124416*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row7mod8P06 (t : Nat) :
    Path (Y (36877+41472*t)) 9 (157523+177147*t) 4 157 "OOEEOEOEE" := by
  have base : Path 995699 9 157523 4 157 "OOEEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (36877+41472*t)=995699+1119744*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row7mod8P07 (t : Nat) :
    Path (X (4195861+4718592*t)) 19 (157523+177147*t) 8 273439 "OEOEOEEEOEEOEOOEOEE" := by
  have base : Path 12587585 19 157523 8 273439 "OEOEOEEEOEEOEOOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (4195861+4718592*t)=12587585+14155776*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row7mod8P08 (t : Nat) :
    Path (Y (4195861+4718592*t)) 19 (52508+59049*t) 5 265423 "OOEOEEEEEEOEEEEEEEO" := by
  have base : Path 113288267 19 52508 5 265423 "OOEOEEEEEEOEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (4195861+4718592*t)=113288267+127401984*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row7mod8P09 (t : Nat) :
    Path (X (786717+884736*t)) 15 (52508+59049*t) 6 30607 "OEOOEEEOEEEEOEO" := by
  have base : Path 2360153 15 52508 6 30607 "OEOOEEEOEEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (786717+884736*t)=2360153+2654208*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row7mod8P10 (t : Nat) :
    Path (Y (786717+884736*t)) 15 (472564+531441*t) 6 11861 "OOEEEEOEEOOOEEE" := by
  have base : Path 21241379 15 472564 6 11861 "OOEEEEOEEOOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (786717+884736*t)=21241379+23887872*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row7mod8P11 (t : Nat) :
    Path (X (349651+393216*t)) 17 (472564+531441*t) 10 164813 "OOEOOEOEOEOOOOEEE" := by
  have base : Path 1048955 17 472564 10 164813 "OOEOOEOEOEOOOOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (349651+393216*t)=1048955+1179648*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row7mod8P12 (t : Nat) :
    Path (Y (349651+393216*t)) 17 (1945+2187*t) 3 38921 "OEEEEEEEEEEOEEEOE" := by
  have base : Path 9440597 17 1945 3 38921 "OEEEEEEEEEEOEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (349651+393216*t)=9440597+10616832*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row7mod8P13 (t : Nat) :
    Path (X (196683+221184*t)) 13 (1945+2187*t) 3 2063 "OOEEEEEEEEEOE" := by
  have base : Path 590051 13 1945 3 2063 "OOEEEEEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (196683+221184*t)=590051+663552*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row7mod8P14 (t : Nat) :
    Path (Y (196683+221184*t)) 13 (38278514+43046721*t) 10 175099 "OEEOOOOOOOOEO" := by
  have base : Path 5310461 13 38278514 10 175099 "OEEOOOOOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (196683+221184*t)=5310461+5971968*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row7mod8P15 (t : Nat) :
    Path (Y (29837653+33554432*t)) 25 (38278514+43046721*t) 13 639201775 "OOEOEEOEEEEEEEEOOOOOOOOEO" := by
  have base : Path 805616651 25 38278514 13 639201775 "OOEOEEOEEEEEEEEOOOOOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (29837653+33554432*t)=805616651+905969664*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row7mod8 (t : Nat) (ih : Local (29837653+33554432*t)) :
    Transfer (29837653+33554432*t) := by
  intro hx
  have step0 := (P53Three.meeting (row7mod8P00 t) (row7mod8P01 t)).mp hx
  have step1 := (P53Three.meeting (row7mod8P02 t) (row7mod8P03 t)).mp
    ((pay t ih 3540307 3981312 (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row7mod8P04 t) (row7mod8P05 t)).mp
    ((pay t ih 3146937 3538944 (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (row7mod8P06 t) (row7mod8P07 t)).mp
    ((pay t ih 36877 41472 (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (row7mod8P08 t) (row7mod8P09 t)).mp
    ((pay t ih 4195861 4718592 (by decide) (by decide) (by decide)) step3)
  have step5 := (P53Three.meeting (row7mod8P10 t) (row7mod8P11 t)).mp
    ((pay t ih 786717 884736 (by decide) (by decide) (by decide)) step4)
  have step6 := (P53Three.meeting (row7mod8P12 t) (row7mod8P13 t)).mp
    ((pay t ih 349651 393216 (by decide) (by decide) (by decide)) step5)
  exact (P53Three.meeting (row7mod8P14 t) (row7mod8P15 t)).mp
    ((pay t ih 196683 221184 (by decide) (by decide) (by decide)) step6)


end P53N1
