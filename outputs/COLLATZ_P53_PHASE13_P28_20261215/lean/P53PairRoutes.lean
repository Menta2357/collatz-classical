import P53PairCore

namespace P53Pair

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)


set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem row1mod3P00 (t : Nat) :
    Path (X (3123+6144*t)) 7 (53378+104976*t) 6 925 "OOEOOOO" := by
  have base : Path 9371 7 53378 6 925 "OOEOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (3123+6144*t)=9371+18432*t by unfold X; omega]
  exact liftAffine (z:=144) base (by decide) (by decide) t

theorem row1mod3P01 (t : Nat) :
    Path (X (1349605+2654208*t)) 11 (53378+104976*t) 3 85 "OEOEEEOEEEE" := by
  have base : Path 4048817 11 53378 3 85 "OEOEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (1349605+2654208*t)=4048817+7962624*t by unfold X; omega]
  exact liftAffine (z:=3888) base (by decide) (by decide) t

theorem row1mod3P02 (t : Nat) :
    Path (Y (1349605+2654208*t)) 14 (540452+1062882*t) 5 2303 "OOEOOEEEEEEOEE" := by
  have base : Path 36439355 14 540452 5 2303 "OOEOOEEEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1349605+2654208*t)=36439355+71663616*t by unfold Y; omega]
  exact liftAffine (z:=4374) base (by decide) (by decide) t

theorem row1mod3P03 (t : Nat) :
    Path (X (168699+331776*t)) 11 (540452+1062882*t) 7 7183 "OOEEOEOOOEO" := by
  have base : Path 506099 11 540452 7 7183 "OOEEOEOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (168699+331776*t)=506099+995328*t by unfold X; omega]
  exact liftAffine (z:=486) base (by decide) (by decide) t

theorem row1mod3P04 (t : Nat) :
    Path (Y (168699+331776*t)) 11 (60050+118098*t) 3 289 "OEEOEEEEOEE" := by
  have base : Path 4554893 11 60050 3 289 "OEEOEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (168699+331776*t)=4554893+8957952*t by unfold Y; omega]
  exact liftAffine (z:=4374) base (by decide) (by decide) t

theorem row1mod3P05 (t : Nat) :
    Path (X (224929+442368*t)) 13 (60050+118098*t) 6 8419 "OEEEOOEOOEEEO" := by
  have base : Path 674789 13 60050 6 8419 "OEEEOOEOOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (224929+442368*t)=674789+1327104*t by unfold X; omega]
  exact liftAffine (z:=162) base (by decide) (by decide) t

theorem row1mod3P06 (t : Nat) :
    Path (Y (224929+442368*t)) 12 (120098+236196*t) 4 65 "OOOOEEEEEEEE" := by
  have base : Path 6073103 12 120098 4 65 "OOOOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (224929+442368*t)=6073103+11943936*t by unfold Y; omega]
  exact liftAffine (z:=2916) base (by decide) (by decide) t

theorem row1mod3P07 (t : Nat) :
    Path (X (24991+49152*t)) 12 (120098+236196*t) 8 10433 "OOOOOEEOEOEO" := by
  have base : Path 74975 12 120098 8 10433 "OOOOOEEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (24991+49152*t)=74975+147456*t by unfold X; omega]
  exact liftAffine (z:=36) base (by decide) (by decide) t

theorem row1mod3P08 (t : Nat) :
    Path (Y (24991+49152*t)) 10 (17792+34992*t) 3 29 "OEOOEEEEEE" := by
  have base : Path 674777 10 17792 3 29 "OEOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (24991+49152*t)=674777+1327104*t by unfold Y; omega]
  exact liftAffine (z:=1296) base (by decide) (by decide) t

theorem row1mod3P09 (t : Nat) :
    Path (Y (3123+6144*t)) 7 (17792+34992*t) 3 169 "OEEEEOO" := by
  have base : Path 84341 7 17792 3 169 "OEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (3123+6144*t)=84341+165888*t by unfold Y; omega]
  exact liftAffine (z:=1296) base (by decide) (by decide) t

theorem row1mod3 (t : Nat) (ih : Local (3123+6144*t)) :
    Transfer (3123+6144*t) := by
  intro hx
  have hi : Inside (3123+6144*t) := by unfold Inside; omega
  have step0 := (P53Three.meeting (row1mod3P00 t) (row1mod3P01 t)).mp hx
  have step1 := (P53Three.meeting (row1mod3P02 t) (row1mod3P03 t)).mp
    ((pay t ih hi 1349605 2654208 (by decide) (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row1mod3P04 t) (row1mod3P05 t)).mp
    ((pay t ih hi 168699 331776 (by decide) (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (row1mod3P06 t) (row1mod3P07 t)).mp
    ((pay t ih hi 224929 442368 (by decide) (by decide) (by decide) (by decide)) step2)
  exact (P53Three.meeting (row1mod3P08 t) (row1mod3P09 t)).mp
    ((pay t ih hi 24991 49152 (by decide) (by decide) (by decide) (by decide)) step3)

theorem row0mod9P00 (t : Nat) :
    Path (X (1075+18432*t)) 9 (13790+236196*t) 7 3031 "OOEOOOOEO" := by
  have base : Path 3227 9 13790 7 3031 "OOEOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1075+18432*t)=3227+55296*t by unfold X; omega]
  exact liftAffine (z:=108) base (by decide) (by decide) t

theorem row0mod9P01 (t : Nat) :
    Path (X (137737+2359296*t)) 16 (13790+236196*t) 7 44609 "OEEOOEOEEEEOOOEE" := by
  have base : Path 413213 16 13790 7 44609 "OEEOOEOEEEEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (137737+2359296*t)=413213+7077888*t by unfold X; omega]
  exact liftAffine (z:=108) base (by decide) (by decide) t

theorem row0mod9P02 (t : Nat) :
    Path (Y (137737+2359296*t)) 17 (20684+354294*t) 6 1297 "OOOEOEEOOEEEEEEEE" := by
  have base : Path 3718919 17 20684 6 1297 "OOOEOEEOOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (137737+2359296*t)=3718919+63700992*t by unfold Y; omega]
  exact liftAffine (z:=486) base (by decide) (by decide) t

theorem row0mod9P03 (t : Nat) :
    Path (X (77473+1327104*t)) 13 (20684+354294*t) 6 8419 "OEEEOOEOOEEEO" := by
  have base : Path 232421 13 20684 6 8419 "OEEEOOEOOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (77473+1327104*t)=232421+3981312*t by unfold X; omega]
  exact liftAffine (z:=486) base (by decide) (by decide) t

theorem row0mod9P04 (t : Nat) :
    Path (Y (77473+1327104*t)) 12 (41366+708588*t) 4 65 "OOOOEEEEEEEE" := by
  have base : Path 2091791 12 41366 4 65 "OOOOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (77473+1327104*t)=2091791+35831808*t by unfold Y; omega]
  exact liftAffine (z:=8748) base (by decide) (by decide) t

theorem row0mod9P05 (t : Nat) :
    Path (X (8607+147456*t)) 12 (41366+708588*t) 8 10433 "OOOOOEEOEOEO" := by
  have base : Path 25823 12 41366 8 10433 "OOOOOEEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (8607+147456*t)=25823+442368*t by unfold X; omega]
  exact liftAffine (z:=108) base (by decide) (by decide) t

theorem row0mod9P06 (t : Nat) :
    Path (Y (8607+147456*t)) 10 (6128+104976*t) 3 29 "OEOOEEEEEE" := by
  have base : Path 232409 10 6128 3 29 "OEOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (8607+147456*t)=232409+3981312*t by unfold Y; omega]
  exact liftAffine (z:=3888) base (by decide) (by decide) t

theorem row0mod9P07 (t : Nat) :
    Path (Y (1075+18432*t)) 7 (6128+104976*t) 3 169 "OEEEEOO" := by
  have base : Path 29045 7 6128 3 169 "OEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (1075+18432*t)=29045+497664*t by unfold Y; omega]
  exact liftAffine (z:=3888) base (by decide) (by decide) t

theorem row0mod9 (t : Nat) (ih : Local (1075+18432*t)) :
    Transfer (1075+18432*t) := by
  intro hx
  have hi : Inside (1075+18432*t) := by unfold Inside; omega
  have step0 := (P53Three.meeting (row0mod9P00 t) (row0mod9P01 t)).mp hx
  have step1 := (P53Three.meeting (row0mod9P02 t) (row0mod9P03 t)).mp
    ((pay t ih hi 137737 2359296 (by decide) (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row0mod9P04 t) (row0mod9P05 t)).mp
    ((pay t ih hi 77473 1327104 (by decide) (by decide) (by decide) (by decide)) step1)
  exact (P53Three.meeting (row0mod9P06 t) (row0mod9P07 t)).mp
    ((pay t ih hi 8607 147456 (by decide) (by decide) (by decide) (by decide)) step2)

theorem row3mod9P00 (t : Nat) :
    Path (X (7219+18432*t)) 9 (92522+236196*t) 7 3031 "OOEOOOOEO" := by
  have base : Path 21659 9 92522 7 3031 "OOEOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (7219+18432*t)=21659+55296*t by unfold X; omega]
  exact liftAffine (z:=108) base (by decide) (by decide) t

theorem row3mod9P01 (t : Nat) :
    Path (X (924169+2359296*t)) 16 (92522+236196*t) 7 44609 "OEEOOEOEEEEOOOEE" := by
  have base : Path 2772509 16 92522 7 44609 "OEEOOEOEEEEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (924169+2359296*t)=2772509+7077888*t by unfold X; omega]
  exact liftAffine (z:=108) base (by decide) (by decide) t

theorem row3mod9P02 (t : Nat) :
    Path (Y (924169+2359296*t)) 17 (138782+354294*t) 6 1297 "OOOEOEEOOEEEEEEEE" := by
  have base : Path 24952583 17 138782 6 1297 "OOOEOEEOOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (924169+2359296*t)=24952583+63700992*t by unfold Y; omega]
  exact liftAffine (z:=486) base (by decide) (by decide) t

theorem row3mod9P03 (t : Nat) :
    Path (X (519841+1327104*t)) 13 (138782+354294*t) 6 8419 "OEEEOOEOOEEEO" := by
  have base : Path 1559525 13 138782 6 8419 "OEEEOOEOOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (519841+1327104*t)=1559525+3981312*t by unfold X; omega]
  exact liftAffine (z:=486) base (by decide) (by decide) t

theorem row3mod9P04 (t : Nat) :
    Path (Y (519841+1327104*t)) 12 (277562+708588*t) 4 65 "OOOOEEEEEEEE" := by
  have base : Path 14035727 12 277562 4 65 "OOOOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (519841+1327104*t)=14035727+35831808*t by unfold Y; omega]
  exact liftAffine (z:=8748) base (by decide) (by decide) t

theorem row3mod9P05 (t : Nat) :
    Path (X (57759+147456*t)) 12 (277562+708588*t) 8 10433 "OOOOOEEOEOEO" := by
  have base : Path 173279 12 277562 8 10433 "OOOOOEEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (57759+147456*t)=173279+442368*t by unfold X; omega]
  exact liftAffine (z:=108) base (by decide) (by decide) t

theorem row3mod9P06 (t : Nat) :
    Path (Y (57759+147456*t)) 10 (41120+104976*t) 3 29 "OEOOEEEEEE" := by
  have base : Path 1559513 10 41120 3 29 "OEOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (57759+147456*t)=1559513+3981312*t by unfold Y; omega]
  exact liftAffine (z:=3888) base (by decide) (by decide) t

theorem row3mod9P07 (t : Nat) :
    Path (Y (7219+18432*t)) 7 (41120+104976*t) 3 169 "OEEEEOO" := by
  have base : Path 194933 7 41120 3 169 "OEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (7219+18432*t)=194933+497664*t by unfold Y; omega]
  exact liftAffine (z:=3888) base (by decide) (by decide) t

theorem row3mod9 (t : Nat) (ih : Local (7219+18432*t)) :
    Transfer (7219+18432*t) := by
  intro hx
  have hi : Inside (7219+18432*t) := by unfold Inside; omega
  have step0 := (P53Three.meeting (row3mod9P00 t) (row3mod9P01 t)).mp hx
  have step1 := (P53Three.meeting (row3mod9P02 t) (row3mod9P03 t)).mp
    ((pay t ih hi 924169 2359296 (by decide) (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row3mod9P04 t) (row3mod9P05 t)).mp
    ((pay t ih hi 519841 1327104 (by decide) (by decide) (by decide) (by decide)) step1)
  exact (P53Three.meeting (row3mod9P06 t) (row3mod9P07 t)).mp
    ((pay t ih hi 57759 147456 (by decide) (by decide) (by decide) (by decide)) step2)

theorem row6mod27P00 (t : Nat) :
    Path (X (13363+55296*t)) 9 (171254+708588*t) 7 3031 "OOEOOOOEO" := by
  have base : Path 40091 9 171254 7 3031 "OOEOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (13363+55296*t)=40091+165888*t by unfold X; omega]
  exact liftAffine (z:=324) base (by decide) (by decide) t

theorem row6mod27P01 (t : Nat) :
    Path (X (1710601+7077888*t)) 16 (171254+708588*t) 7 44609 "OEEOOEOEEEEOOOEE" := by
  have base : Path 5131805 16 171254 7 44609 "OEEOOEOEEEEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (1710601+7077888*t)=5131805+21233664*t by unfold X; omega]
  exact liftAffine (z:=324) base (by decide) (by decide) t

theorem row6mod27P02 (t : Nat) :
    Path (Y (1710601+7077888*t)) 17 (256880+1062882*t) 6 1297 "OOOEOEEOOEEEEEEEE" := by
  have base : Path 46186247 17 256880 6 1297 "OOOEOEEOOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1710601+7077888*t)=46186247+191102976*t by unfold Y; omega]
  exact liftAffine (z:=1458) base (by decide) (by decide) t

theorem row6mod27P03 (t : Nat) :
    Path (X (962209+3981312*t)) 13 (256880+1062882*t) 6 8419 "OEEEOOEOOEEEO" := by
  have base : Path 2886629 13 256880 6 8419 "OEEEOOEOOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (962209+3981312*t)=2886629+11943936*t by unfold X; omega]
  exact liftAffine (z:=1458) base (by decide) (by decide) t

theorem row6mod27P04 (t : Nat) :
    Path (Y (962209+3981312*t)) 12 (513758+2125764*t) 4 65 "OOOOEEEEEEEE" := by
  have base : Path 25979663 12 513758 4 65 "OOOOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (962209+3981312*t)=25979663+107495424*t by unfold Y; omega]
  exact liftAffine (z:=26244) base (by decide) (by decide) t

theorem row6mod27P05 (t : Nat) :
    Path (X (106911+442368*t)) 12 (513758+2125764*t) 8 10433 "OOOOOEEOEOEO" := by
  have base : Path 320735 12 513758 8 10433 "OOOOOEEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (106911+442368*t)=320735+1327104*t by unfold X; omega]
  exact liftAffine (z:=324) base (by decide) (by decide) t

theorem row6mod27P06 (t : Nat) :
    Path (Y (106911+442368*t)) 10 (76112+314928*t) 3 29 "OEOOEEEEEE" := by
  have base : Path 2886617 10 76112 3 29 "OEOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (106911+442368*t)=2886617+11943936*t by unfold Y; omega]
  exact liftAffine (z:=11664) base (by decide) (by decide) t

theorem row6mod27P07 (t : Nat) :
    Path (Y (13363+55296*t)) 7 (76112+314928*t) 3 169 "OEEEEOO" := by
  have base : Path 360821 7 76112 3 169 "OEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (13363+55296*t)=360821+1492992*t by unfold Y; omega]
  exact liftAffine (z:=11664) base (by decide) (by decide) t

theorem row6mod27 (t : Nat) (ih : Local (13363+55296*t)) :
    Transfer (13363+55296*t) := by
  intro hx
  have hi : Inside (13363+55296*t) := by unfold Inside; omega
  have step0 := (P53Three.meeting (row6mod27P00 t) (row6mod27P01 t)).mp hx
  have step1 := (P53Three.meeting (row6mod27P02 t) (row6mod27P03 t)).mp
    ((pay t ih hi 1710601 7077888 (by decide) (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row6mod27P04 t) (row6mod27P05 t)).mp
    ((pay t ih hi 962209 3981312 (by decide) (by decide) (by decide) (by decide)) step1)
  exact (P53Three.meeting (row6mod27P06 t) (row6mod27P07 t)).mp
    ((pay t ih hi 106911 442368 (by decide) (by decide) (by decide) (by decide)) step2)

theorem row15mod27P00 (t : Nat) :
    Path (X (31795+55296*t)) 9 (407450+708588*t) 7 3031 "OOEOOOOEO" := by
  have base : Path 95387 9 407450 7 3031 "OOEOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (31795+55296*t)=95387+165888*t by unfold X; omega]
  exact liftAffine (z:=324) base (by decide) (by decide) t

theorem row15mod27P01 (t : Nat) :
    Path (X (4069897+7077888*t)) 16 (407450+708588*t) 7 44609 "OEEOOEOEEEEOOOEE" := by
  have base : Path 12209693 16 407450 7 44609 "OEEOOEOEEEEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (4069897+7077888*t)=12209693+21233664*t by unfold X; omega]
  exact liftAffine (z:=324) base (by decide) (by decide) t

theorem row15mod27P02 (t : Nat) :
    Path (Y (4069897+7077888*t)) 17 (611174+1062882*t) 6 1297 "OOOEOEEOOEEEEEEEE" := by
  have base : Path 109887239 17 611174 6 1297 "OOOEOEEOOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (4069897+7077888*t)=109887239+191102976*t by unfold Y; omega]
  exact liftAffine (z:=1458) base (by decide) (by decide) t

theorem row15mod27P03 (t : Nat) :
    Path (X (2289313+3981312*t)) 13 (611174+1062882*t) 6 8419 "OEEEOOEOOEEEO" := by
  have base : Path 6867941 13 611174 6 8419 "OEEEOOEOOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (2289313+3981312*t)=6867941+11943936*t by unfold X; omega]
  exact liftAffine (z:=1458) base (by decide) (by decide) t

theorem row15mod27P04 (t : Nat) :
    Path (Y (2289313+3981312*t)) 12 (1222346+2125764*t) 4 65 "OOOOEEEEEEEE" := by
  have base : Path 61811471 12 1222346 4 65 "OOOOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2289313+3981312*t)=61811471+107495424*t by unfold Y; omega]
  exact liftAffine (z:=26244) base (by decide) (by decide) t

theorem row15mod27P05 (t : Nat) :
    Path (X (254367+442368*t)) 12 (1222346+2125764*t) 8 10433 "OOOOOEEOEOEO" := by
  have base : Path 763103 12 1222346 8 10433 "OOOOOEEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (254367+442368*t)=763103+1327104*t by unfold X; omega]
  exact liftAffine (z:=324) base (by decide) (by decide) t

theorem row15mod27P06 (t : Nat) :
    Path (Y (254367+442368*t)) 10 (181088+314928*t) 3 29 "OEOOEEEEEE" := by
  have base : Path 6867929 10 181088 3 29 "OEOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (254367+442368*t)=6867929+11943936*t by unfold Y; omega]
  exact liftAffine (z:=11664) base (by decide) (by decide) t

theorem row15mod27P07 (t : Nat) :
    Path (Y (31795+55296*t)) 7 (181088+314928*t) 3 169 "OEEEEOO" := by
  have base : Path 858485 7 181088 3 169 "OEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (31795+55296*t)=858485+1492992*t by unfold Y; omega]
  exact liftAffine (z:=11664) base (by decide) (by decide) t

theorem row15mod27 (t : Nat) (ih : Local (31795+55296*t)) :
    Transfer (31795+55296*t) := by
  intro hx
  have hi : Inside (31795+55296*t) := by unfold Inside; omega
  have step0 := (P53Three.meeting (row15mod27P00 t) (row15mod27P01 t)).mp hx
  have step1 := (P53Three.meeting (row15mod27P02 t) (row15mod27P03 t)).mp
    ((pay t ih hi 4069897 7077888 (by decide) (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row15mod27P04 t) (row15mod27P05 t)).mp
    ((pay t ih hi 2289313 3981312 (by decide) (by decide) (by decide) (by decide)) step1)
  exact (P53Three.meeting (row15mod27P06 t) (row15mod27P07 t)).mp
    ((pay t ih hi 254367 442368 (by decide) (by decide) (by decide) (by decide)) step2)

theorem row24mod27P00 (t : Nat) :
    Path (X (50227+55296*t)) 0 (150683+165888*t) 0 0 "" := by
  have base : Path 150683 0 150683 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show X (50227+55296*t)=150683+165888*t by unfold X; omega]
  exact liftAffine (z:=165888) base (by decide) (by decide) t

theorem row24mod27P01 (t : Nat) :
    Path (X (1428697+1572864*t)) 8 (150683+165888*t) 2 11 "OEEOEEEE" := by
  have base : Path 4286093 8 150683 2 11 "OEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (1428697+1572864*t)=4286093+4718592*t by unfold X; omega]
  exact liftAffine (z:=18432) base (by decide) (by decide) t

theorem row24mod27P02 (t : Nat) :
    Path (Y (1428697+1572864*t)) 15 (2574560+2834352*t) 7 9187 "OOOEEOEOEOEEOEE" := by
  have base : Path 38574839 15 2574560 7 9187 "OOOEEOEOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1428697+1572864*t)=38574839+42467328*t by unfold Y; omega]
  exact liftAffine (z:=1296) base (by decide) (by decide) t

theorem row24mod27P03 (t : Nat) :
    Path (X (1017109+1119744*t)) 5 (2574560+2834352*t) 3 37 "OEOEO" := by
  have base : Path 3051329 5 2574560 3 37 "OEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1017109+1119744*t)=3051329+3359232*t by unfold X; omega]
  exact liftAffine (z:=104976) base (by decide) (by decide) t

theorem row24mod27P04 (t : Nat) :
    Path (Y (1017109+1119744*t)) 8 (2896379+3188646*t) 3 23 "OOEOEEEE" := by
  have base : Path 27461963 8 2896379 3 23 "OOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1017109+1119744*t)=27461963+30233088*t by unfold Y; omega]
  exact liftAffine (z:=118098) base (by decide) (by decide) t

theorem row24mod27P05 (t : Nat) :
    Path (X (1607283+1769472*t)) 15 (2896379+3188646*t) 9 53839 "OOEOOOEOEOEOEEO" := by
  have base : Path 4821851 15 2896379 9 53839 "OOEOOOEOEOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (1607283+1769472*t)=4821851+5308416*t by unfold X; omega]
  exact liftAffine (z:=162) base (by decide) (by decide) t

theorem row24mod27P06 (t : Nat) :
    Path (Y (1607283+1769472*t)) 14 (71516+78732*t) 3 8297 "OEEEEOEEEEEEEO" := by
  have base : Path 43396661 14 71516 3 8297 "OEEEEOEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1607283+1769472*t)=43396661+47775744*t by unfold Y; omega]
  exact liftAffine (z:=2916) base (by decide) (by decide) t

theorem row24mod27P07 (t : Nat) :
    Path (Y (50227+55296*t)) 9 (71516+78732*t) 3 169 "OEEEEOOEE" := by
  have base : Path 1356149 9 71516 3 169 "OEEEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (50227+55296*t)=1356149+1492992*t by unfold Y; omega]
  exact liftAffine (z:=2916) base (by decide) (by decide) t

theorem row24mod27 (t : Nat) (ih : Local (50227+55296*t)) :
    Transfer (50227+55296*t) := by
  intro hx
  have hi : Inside (50227+55296*t) := by unfold Inside; omega
  have step0 := (P53Three.meeting (row24mod27P00 t) (row24mod27P01 t)).mp hx
  have step1 := (P53Three.meeting (row24mod27P02 t) (row24mod27P03 t)).mp
    ((pay t ih hi 1428697 1572864 (by decide) (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row24mod27P04 t) (row24mod27P05 t)).mp
    ((pay t ih hi 1017109 1119744 (by decide) (by decide) (by decide) (by decide)) step1)
  exact (P53Three.meeting (row24mod27P06 t) (row24mod27P07 t)).mp
    ((pay t ih hi 1607283 1769472 (by decide) (by decide) (by decide) (by decide)) step2)

theorem row2mod9P00 (t : Nat) :
    Path (X (5171+18432*t)) 9 (66278+236196*t) 7 3031 "OOEOOOOEO" := by
  have base : Path 15515 9 66278 7 3031 "OOEOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (5171+18432*t)=15515+55296*t by unfold X; omega]
  exact liftAffine (z:=108) base (by decide) (by decide) t

theorem row2mod9P01 (t : Nat) :
    Path (X (1765387+6291456*t)) 19 (66278+236196*t) 8 634621 "OOEEEEOEEEOEEOOOOEE" := by
  have base : Path 5296163 19 66278 8 634621 "OOEEEEOEEEOEEOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (1765387+6291456*t)=5296163+18874368*t by unfold X; omega]
  exact liftAffine (z:=36) base (by decide) (by decide) t

theorem row2mod9P02 (t : Nat) :
    Path (Y (1765387+6291456*t)) 21 (149123+531441*t) 8 455587 "OEEOOOEEOEEEEOEOEEOEE" := by
  have base : Path 47665469 21 149123 8 455587 "OEEOOOEEOEEEEOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1765387+6291456*t)=47665469+169869312*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row2mod9P03 (t : Nat) :
    Path (X (3530713+12582912*t)) 22 (149123+531441*t) 10 11861483 "OEEOEEEEEEOOOEOOEOEOEO" := by
  have base : Path 10592141 22 149123 10 11861483 "OEEOEEEEEEOOOEOOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (3530713+12582912*t)=10592141+37748736*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row2mod9P04 (t : Nat) :
    Path (Y (3530713+12582912*t)) 22 (1342082+4782969*t) 10 1777649 "OOOEEOEOOEEOEEEOEEOOEE" := by
  have base : Path 95329271 22 1342082 10 1777649 "OOOEEOEOOEEOEEEOEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3530713+12582912*t)=95329271+339738624*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row2mod9P05 (t : Nat) :
    Path (X (837853+2985984*t)) 12 (1342082+4782969*t) 7 9965 "OEOOEEOEOOEO" := by
  have base : Path 2513561 12 1342082 7 9965 "OEOOEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (837853+2985984*t)=2513561+8957952*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row2mod9P06 (t : Nat) :
    Path (Y (837853+2985984*t)) 12 (149120+531441*t) 3 143 "OOEEEEEOEEEE" := by
  have base : Path 22622051 12 149120 3 143 "OOEEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (837853+2985984*t)=22622051+80621568*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem row2mod9P07 (t : Nat) :
    Path (X (34909+124416*t)) 9 (149120+531441*t) 6 1999 "OEOOEEOOO" := by
  have base : Path 104729 9 149120 6 1999 "OEOOEEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (34909+124416*t)=104729+373248*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row2mod9P08 (t : Nat) :
    Path (Y (34909+124416*t)) 8 (33137+118098*t) 2 5 "OOEEEEEE" := by
  have base : Path 942563 8 33137 2 5 "OOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (34909+124416*t)=942563+3359232*t by unfold Y; omega]
  exact liftAffine (z:=13122) base (by decide) (by decide) t

theorem row2mod9P09 (t : Nat) :
    Path (X (62059+221184*t)) 12 (33137+118098*t) 6 4661 "OOEEEOOEOEEO" := by
  have base : Path 186179 12 33137 6 4661 "OOEEEOOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (62059+221184*t)=186179+663552*t by unfold X; omega]
  exact liftAffine (z:=162) base (by decide) (by decide) t

theorem row2mod9P10 (t : Nat) :
    Path (Y (62059+221184*t)) 13 (16568+59049*t) 4 403 "OEEOOEEEOEEEE" := by
  have base : Path 1675613 13 16568 4 403 "OEEOOEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (62059+221184*t)=1675613+5971968*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row2mod9P11 (t : Nat) :
    Path (X (23269+82944*t)) 10 (16568+59049*t) 5 2045 "OEOEEEOEOO" := by
  have base : Path 69809 10 16568 5 2045 "OEOEEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (23269+82944*t)=69809+248832*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row2mod9P12 (t : Nat) :
    Path (Y (23269+82944*t)) 0 (628283+2239488*t) 0 0 "" := by
  have base : Path 628283 0 628283 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (23269+82944*t)=628283+2239488*t by unfold Y; omega]
  exact liftAffine (z:=2239488) base (by decide) (by decide) t

theorem row2mod9P13 (t : Nat) :
    Path (X (1765051+6291456*t)) 11 (628283+2239488*t) 5 919 "OOEEOEEOOEE" := by
  have base : Path 5295155 11 628283 5 919 "OOEEOEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (1765051+6291456*t)=5295155+18874368*t by unfold X; omega]
  exact liftAffine (z:=9216) base (by decide) (by decide) t

theorem row2mod9P14 (t : Nat) :
    Path (Y (1765051+6291456*t)) 15 (117803+419904*t) 4 547 "OEEOEEOEOEEEEEE" := by
  have base : Path 47656397 15 117803 4 547 "OEEOEEOEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1765051+6291456*t)=47656397+169869312*t by unfold Y; omega]
  exact liftAffine (z:=5184) base (by decide) (by decide) t

theorem row2mod9P15 (t : Nat) :
    Path (X (496417+1769472*t)) 10 (117803+419904*t) 4 779 "OEEEOOEEEO" := by
  have base : Path 1489253 10 117803 4 779 "OEEEOOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (496417+1769472*t)=1489253+5308416*t by unfold X; omega]
  exact liftAffine (z:=5184) base (by decide) (by decide) t

theorem row2mod9P16 (t : Nat) :
    Path (Y (496417+1769472*t)) 15 (298187+1062882*t) 6 1225 "OOOOEEEOOEEEEEE" := by
  have base : Path 13403279 15 298187 6 1225 "OOOOEEEOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (496417+1769472*t)=13403279+47775744*t by unfold Y; omega]
  exact liftAffine (z:=1458) base (by decide) (by decide) t

theorem row2mod9P17 (t : Nat) :
    Path (X (220627+786432*t)) 17 (298187+1062882*t) 10 437197 "OOEOOEOEOEOEEEOOO" := by
  have base : Path 661883 17 298187 10 437197 "OOEOOEOEOEOEEEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (220627+786432*t)=661883+2359296*t by unfold X; omega]
  exact liftAffine (z:=18) base (by decide) (by decide) t

theorem row2mod9P18 (t : Nat) :
    Path (Y (220627+786432*t)) 16 (7364+26244*t) 4 94235 "OEEEEEEEEEEEOOEO" := by
  have base : Path 5956949 16 7364 4 94235 "OEEEEEEEEEEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (220627+786432*t)=5956949+21233664*t by unfold Y; omega]
  exact liftAffine (z:=324) base (by decide) (by decide) t

theorem row2mod9P19 (t : Nat) :
    Path (Y (5171+18432*t)) 9 (7364+26244*t) 3 169 "OEEEEOOEE" := by
  have base : Path 139637 9 7364 3 169 "OEEEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (5171+18432*t)=139637+497664*t by unfold Y; omega]
  exact liftAffine (z:=972) base (by decide) (by decide) t

theorem row2mod9 (t : Nat) (ih : Local (5171+18432*t)) :
    Transfer (5171+18432*t) := by
  intro hx
  have hi : Inside (5171+18432*t) := by unfold Inside; omega
  have step0 := (P53Three.meeting (row2mod9P00 t) (row2mod9P01 t)).mp hx
  have step1 := (P53Three.meeting (row2mod9P02 t) (row2mod9P03 t)).mp
    ((pay t ih hi 1765387 6291456 (by decide) (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row2mod9P04 t) (row2mod9P05 t)).mp
    ((pay t ih hi 3530713 12582912 (by decide) (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (row2mod9P06 t) (row2mod9P07 t)).mp
    ((pay t ih hi 837853 2985984 (by decide) (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (row2mod9P08 t) (row2mod9P09 t)).mp
    ((pay t ih hi 34909 124416 (by decide) (by decide) (by decide) (by decide)) step3)
  have step5 := (P53Three.meeting (row2mod9P10 t) (row2mod9P11 t)).mp
    ((pay t ih hi 62059 221184 (by decide) (by decide) (by decide) (by decide)) step4)
  have step6 := (P53Three.meeting (row2mod9P12 t) (row2mod9P13 t)).mp
    ((pay t ih hi 23269 82944 (by decide) (by decide) (by decide) (by decide)) step5)
  have step7 := (P53Three.meeting (row2mod9P14 t) (row2mod9P15 t)).mp
    ((pay t ih hi 1765051 6291456 (by decide) (by decide) (by decide) (by decide)) step6)
  have step8 := (P53Three.meeting (row2mod9P16 t) (row2mod9P17 t)).mp
    ((pay t ih hi 496417 1769472 (by decide) (by decide) (by decide) (by decide)) step7)
  exact (P53Three.meeting (row2mod9P18 t) (row2mod9P19 t)).mp
    ((pay t ih hi 220627 786432 (by decide) (by decide) (by decide) (by decide)) step8)

theorem row8mod9P00 (t : Nat) :
    Path (X (17459+18432*t)) 5 (132587+139968*t) 4 85 "OOEOO" := by
  have base : Path 52379 5 132587 4 85 "OOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (17459+18432*t)=52379+55296*t by unfold X; omega]
  exact liftAffine (z:=1728) base (by decide) (by decide) t

theorem row8mod9P01 (t : Nat) :
    Path (X (11919367+12582912*t)) 16 (132587+139968*t) 5 2603 "OOOEEEEOEEEOEEEE" := by
  have base : Path 35758103 16 132587 5 2603 "OOOEEEEOEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (11919367+12582912*t)=35758103+37748736*t by unfold X; omega]
  exact liftAffine (z:=576) base (by decide) (by decide) t

theorem row8mod9P02 (t : Nat) :
    Path (Y (11919367+12582912*t)) 18 (894962+944784*t) 6 3287 "OEOEEOOEOOEEEEEEEE" := by
  have base : Path 321822929 18 894962 6 3287 "OEOEEOOEOOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (11919367+12582912*t)=321822929+339738624*t by unfold Y; omega]
  exact liftAffine (z:=1296) base (by decide) (by decide) t

theorem row8mod9P03 (t : Nat) :
    Path (X (4469745+4718592*t)) 15 (894962+944784*t) 7 113497 "OEEEEEEOOOEOOEO" := by
  have base : Path 13409237 15 894962 7 113497 "OEEEEEEOOOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (4469745+4718592*t)=13409237+14155776*t by unfold X; omega]
  exact liftAffine (z:=432) base (by decide) (by decide) t

theorem row8mod9P04 (t : Nat) :
    Path (Y (4469745+4718592*t)) 19 (122329649+129140163*t) 12 1067377 "OOOOOOOEOOEEEOEEOEO" := by
  have base : Path 120683135 19 122329649 12 1067377 "OOOOOOOEOOEEEOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (4469745+4718592*t)=120683135+127401984*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row8mod9P05 (t : Nat) :
    Path (X (10056927+10616832*t)) 17 (122329649+129140163*t) 12 665425 "OOOOOEOOOEOEOOOEE" := by
  have base : Path 30170783 17 122329649 12 665425 "OOOOOEOOOEOEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (10056927+10616832*t)=30170783+31850496*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row8mod9P06 (t : Nat) :
    Path (Y (10056927+10616832*t)) 17 (4530728+4782969*t) 7 54253 "OEOOEEOEEEOEEOOEE" := by
  have base : Path 271537049 17 4530728 7 54253 "OEOOEEOEEEOEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (10056927+10616832*t)=271537049+286654464*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row8mod9P07 (t : Nat) :
    Path (X (2828509+2985984*t)) 12 (4530728+4782969*t) 7 9965 "OEOOEEOEOOEO" := by
  have base : Path 8485529 12 4530728 7 9965 "OEOOEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (2828509+2985984*t)=8485529+8957952*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row8mod9P08 (t : Nat) :
    Path (Y (2828509+2985984*t)) 12 (503414+531441*t) 3 143 "OOEEEEEOEEEE" := by
  have base : Path 76369763 12 503414 3 143 "OOEEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2828509+2985984*t)=76369763+80621568*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem row8mod9P09 (t : Nat) :
    Path (X (117853+124416*t)) 9 (503414+531441*t) 6 1999 "OEOOEEOOO" := by
  have base : Path 353561 9 503414 6 1999 "OEOOEEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (117853+124416*t)=353561+373248*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row8mod9P10 (t : Nat) :
    Path (Y (117853+124416*t)) 8 (111869+118098*t) 2 5 "OOEEEEEE" := by
  have base : Path 3182051 8 111869 2 5 "OOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (117853+124416*t)=3182051+3359232*t by unfold Y; omega]
  exact liftAffine (z:=13122) base (by decide) (by decide) t

theorem row8mod9P11 (t : Nat) :
    Path (X (186235+196608*t)) 15 (111869+118098*t) 8 46765 "OOEEOEOEOOEOEEO" := by
  have base : Path 558707 15 111869 8 46765 "OOEEOEOEOOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (186235+196608*t)=558707+589824*t by unfold X; omega]
  exact liftAffine (z:=18) base (by decide) (by decide) t

theorem row8mod9P12 (t : Nat) :
    Path (Y (186235+196608*t)) 14 (24860+26244*t) 4 8675 "OEEOEEEOEEEEEO" := by
  have base : Path 5028365 14 24860 4 8675 "OEEOEEEOEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (186235+196608*t)=5028365+5308416*t by unfold Y; omega]
  exact liftAffine (z:=324) base (by decide) (by decide) t

theorem row8mod9P13 (t : Nat) :
    Path (Y (17459+18432*t)) 9 (24860+26244*t) 3 169 "OEEEEOOEE" := by
  have base : Path 471413 9 24860 3 169 "OEEEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (17459+18432*t)=471413+497664*t by unfold Y; omega]
  exact liftAffine (z:=972) base (by decide) (by decide) t

theorem row8mod9 (t : Nat) (ih : Local (17459+18432*t)) :
    Transfer (17459+18432*t) := by
  intro hx
  have hi : Inside (17459+18432*t) := by unfold Inside; omega
  have step0 := (P53Three.meeting (row8mod9P00 t) (row8mod9P01 t)).mp hx
  have step1 := (P53Three.meeting (row8mod9P02 t) (row8mod9P03 t)).mp
    ((pay t ih hi 11919367 12582912 (by decide) (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row8mod9P04 t) (row8mod9P05 t)).mp
    ((pay t ih hi 4469745 4718592 (by decide) (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (row8mod9P06 t) (row8mod9P07 t)).mp
    ((pay t ih hi 10056927 10616832 (by decide) (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (row8mod9P08 t) (row8mod9P09 t)).mp
    ((pay t ih hi 2828509 2985984 (by decide) (by decide) (by decide) (by decide)) step3)
  have step5 := (P53Three.meeting (row8mod9P10 t) (row8mod9P11 t)).mp
    ((pay t ih hi 117853 124416 (by decide) (by decide) (by decide) (by decide)) step4)
  exact (P53Three.meeting (row8mod9P12 t) (row8mod9P13 t)).mp
    ((pay t ih hi 186235 196608 (by decide) (by decide) (by decide) (by decide)) step5)

theorem row14mod27P00 (t : Nat) :
    Path (X (29747+55296*t)) 0 (89243+165888*t) 0 0 "" := by
  have base : Path 89243 0 89243 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show X (29747+55296*t)=89243+165888*t by unfold X; omega]
  exact liftAffine (z:=165888) base (by decide) (by decide) t

theorem row14mod27P01 (t : Nat) :
    Path (X (19831+36864*t)) 1 (89243+165888*t) 1 1 "O" := by
  have base : Path 59495 1 89243 1 1 "O" := by
    unfold Path
    decide +kernel
  rw [show X (19831+36864*t)=59495+110592*t by unfold X; omega]
  exact liftAffine (z:=55296) base (by decide) (by decide) t

theorem row14mod27P02 (t : Nat) :
    Path (Y (19831+36864*t)) 0 (535457+995328*t) 0 0 "" := by
  have base : Path 535457 0 535457 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (19831+36864*t)=535457+995328*t by unfold Y; omega]
  exact liftAffine (z:=995328) base (by decide) (by decide) t

theorem row14mod27P03 (t : Nat) :
    Path (X (317307+589824*t)) 4 (535457+995328*t) 2 5 "OOEE" := by
  have base : Path 951923 4 535457 2 5 "OOEE" := by
    unfold Path
    decide +kernel
  rw [show X (317307+589824*t)=951923+1769472*t by unfold X; omega]
  exact liftAffine (z:=110592) base (by decide) (by decide) t

theorem row14mod27P04 (t : Nat) :
    Path (Y (317307+589824*t)) 14 (42356+78732*t) 4 8675 "OEEOEEEOEEEEEO" := by
  have base : Path 8567309 14 42356 4 8675 "OEEOEEEOEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (317307+589824*t)=8567309+15925248*t by unfold Y; omega]
  exact liftAffine (z:=972) base (by decide) (by decide) t

theorem row14mod27P05 (t : Nat) :
    Path (Y (29747+55296*t)) 9 (42356+78732*t) 3 169 "OEEEEOOEE" := by
  have base : Path 803189 9 42356 3 169 "OEEEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (29747+55296*t)=803189+1492992*t by unfold Y; omega]
  exact liftAffine (z:=2916) base (by decide) (by decide) t

theorem row14mod27 (t : Nat) (ih : Local (29747+55296*t)) :
    Transfer (29747+55296*t) := by
  intro hx
  have hi : Inside (29747+55296*t) := by unfold Inside; omega
  have step0 := (P53Three.meeting (row14mod27P00 t) (row14mod27P01 t)).mp hx
  have step1 := (P53Three.meeting (row14mod27P02 t) (row14mod27P03 t)).mp
    ((pay t ih hi 19831 36864 (by decide) (by decide) (by decide) (by decide)) step0)
  exact (P53Three.meeting (row14mod27P04 t) (row14mod27P05 t)).mp
    ((pay t ih hi 317307 589824 (by decide) (by decide) (by decide) (by decide)) step1)

theorem row23mod27P00 (t : Nat) :
    Path (X (48179+55296*t)) 0 (144539+165888*t) 0 0 "" := by
  have base : Path 144539 0 144539 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show X (48179+55296*t)=144539+165888*t by unfold X; omega]
  exact liftAffine (z:=165888) base (by decide) (by decide) t

theorem row23mod27P01 (t : Nat) :
    Path (X (32119+36864*t)) 1 (144539+165888*t) 1 1 "O" := by
  have base : Path 96359 1 144539 1 1 "O" := by
    unfold Path
    decide +kernel
  rw [show X (32119+36864*t)=96359+110592*t by unfold X; omega]
  exact liftAffine (z:=55296) base (by decide) (by decide) t

theorem row23mod27P02 (t : Nat) :
    Path (Y (32119+36864*t)) 0 (867233+995328*t) 0 0 "" := by
  have base : Path 867233 0 867233 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (32119+36864*t)=867233+995328*t by unfold Y; omega]
  exact liftAffine (z:=995328) base (by decide) (by decide) t

theorem row23mod27P03 (t : Nat) :
    Path (X (513915+589824*t)) 4 (867233+995328*t) 2 5 "OOEE" := by
  have base : Path 1541747 4 867233 2 5 "OOEE" := by
    unfold Path
    decide +kernel
  rw [show X (513915+589824*t)=1541747+1769472*t by unfold X; omega]
  exact liftAffine (z:=110592) base (by decide) (by decide) t

theorem row23mod27P04 (t : Nat) :
    Path (Y (513915+589824*t)) 14 (68600+78732*t) 4 8675 "OEEOEEEOEEEEEO" := by
  have base : Path 13875725 14 68600 4 8675 "OEEOEEEOEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (513915+589824*t)=13875725+15925248*t by unfold Y; omega]
  exact liftAffine (z:=972) base (by decide) (by decide) t

theorem row23mod27P05 (t : Nat) :
    Path (Y (48179+55296*t)) 9 (68600+78732*t) 3 169 "OEEEEOOEE" := by
  have base : Path 1300853 9 68600 3 169 "OEEEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (48179+55296*t)=1300853+1492992*t by unfold Y; omega]
  exact liftAffine (z:=2916) base (by decide) (by decide) t

theorem row23mod27 (t : Nat) (ih : Local (48179+55296*t)) :
    Transfer (48179+55296*t) := by
  intro hx
  have hi : Inside (48179+55296*t) := by unfold Inside; omega
  have step0 := (P53Three.meeting (row23mod27P00 t) (row23mod27P01 t)).mp hx
  have step1 := (P53Three.meeting (row23mod27P02 t) (row23mod27P03 t)).mp
    ((pay t ih hi 32119 36864 (by decide) (by decide) (by decide) (by decide)) step0)
  exact (P53Three.meeting (row23mod27P04 t) (row23mod27P05 t)).mp
    ((pay t ih hi 513915 589824 (by decide) (by decide) (by decide) (by decide)) step1)

theorem row5mod81P00 (t : Nat) :
    Path (X (11315+165888*t)) 4 (57287+839808*t) 3 23 "OOEO" := by
  have base : Path 33947 4 57287 3 23 "OOEO" := by
    unfold Path
    decide +kernel
  rw [show X (11315+165888*t)=33947+497664*t by unfold X; omega]
  exact liftAffine (z:=31104) base (by decide) (by decide) t

theorem row5mod81P01 (t : Nat) :
    Path (X (40233+589824*t)) 9 (57287+839808*t) 5 601 "OEEOOOOEE" := by
  have base : Path 120701 9 57287 5 601 "OEEOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (40233+589824*t)=120701+1769472*t by unfold X; omega]
  exact liftAffine (z:=3456) base (by decide) (by decide) t

theorem row5mod81P02 (t : Nat) :
    Path (Y (40233+589824*t)) 0 (1086311+15925248*t) 0 0 "" := by
  have base : Path 1086311 0 1086311 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (40233+589824*t)=1086311+15925248*t by unfold Y; omega]
  exact liftAffine (z:=15925248) base (by decide) (by decide) t

theorem row5mod81P03 (t : Nat) :
    Path (X (214579+3145728*t)) 4 (1086311+15925248*t) 3 23 "OOEO" := by
  have base : Path 643739 4 1086311 3 23 "OOEO" := by
    unfold Path
    decide +kernel
  rw [show X (214579+3145728*t)=643739+9437184*t by unfold X; omega]
  exact liftAffine (z:=589824) base (by decide) (by decide) t

theorem row5mod81P04 (t : Nat) :
    Path (Y (214579+3145728*t)) 9 (305525+4478976*t) 3 169 "OEEEEOOEE" := by
  have base : Path 5793653 9 305525 3 169 "OEEEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (214579+3145728*t)=5793653+84934656*t by unfold Y; omega]
  exact liftAffine (z:=165888) base (by decide) (by decide) t

theorem row5mod81P05 (t : Nat) :
    Path (Y (11315+165888*t)) 0 (305525+4478976*t) 0 0 "" := by
  have base : Path 305525 0 305525 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (11315+165888*t)=305525+4478976*t by unfold Y; omega]
  exact liftAffine (z:=4478976) base (by decide) (by decide) t

theorem row5mod81 (t : Nat) (ih : Local (11315+165888*t)) :
    Transfer (11315+165888*t) := by
  intro hx
  have hi : Inside (11315+165888*t) := by unfold Inside; omega
  have step0 := (P53Three.meeting (row5mod81P00 t) (row5mod81P01 t)).mp hx
  have step1 := (P53Three.meeting (row5mod81P02 t) (row5mod81P03 t)).mp
    ((pay t ih hi 40233 589824 (by decide) (by decide) (by decide) (by decide)) step0)
  exact (P53Three.meeting (row5mod81P04 t) (row5mod81P05 t)).mp
    ((pay t ih hi 214579 3145728 (by decide) (by decide) (by decide) (by decide)) step1)

theorem row32mod81P00 (t : Nat) :
    Path (X (66611+165888*t)) 0 (199835+497664*t) 0 0 "" := by
  have base : Path 199835 0 199835 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show X (66611+165888*t)=199835+497664*t by unfold X; omega]
  exact liftAffine (z:=497664) base (by decide) (by decide) t

theorem row32mod81P01 (t : Nat) :
    Path (X (44407+110592*t)) 1 (199835+497664*t) 1 1 "O" := by
  have base : Path 133223 1 199835 1 1 "O" := by
    unfold Path
    decide +kernel
  rw [show X (44407+110592*t)=133223+331776*t by unfold X; omega]
  exact liftAffine (z:=165888) base (by decide) (by decide) t

theorem row32mod81P02 (t : Nat) :
    Path (Y (44407+110592*t)) 0 (1199009+2985984*t) 0 0 "" := by
  have base : Path 1199009 0 1199009 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (44407+110592*t)=1199009+2985984*t by unfold Y; omega]
  exact liftAffine (z:=2985984) base (by decide) (by decide) t

theorem row32mod81P03 (t : Nat) :
    Path (X (710523+1769472*t)) 4 (1199009+2985984*t) 2 5 "OOEE" := by
  have base : Path 2131571 4 1199009 2 5 "OOEE" := by
    unfold Path
    decide +kernel
  rw [show X (710523+1769472*t)=2131571+5308416*t by unfold X; omega]
  exact liftAffine (z:=331776) base (by decide) (by decide) t

theorem row32mod81P04 (t : Nat) :
    Path (Y (710523+1769472*t)) 14 (94844+236196*t) 4 8675 "OEEOEEEOEEEEEO" := by
  have base : Path 19184141 14 94844 4 8675 "OEEOEEEOEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (710523+1769472*t)=19184141+47775744*t by unfold Y; omega]
  exact liftAffine (z:=2916) base (by decide) (by decide) t

theorem row32mod81P05 (t : Nat) :
    Path (Y (66611+165888*t)) 9 (94844+236196*t) 3 169 "OEEEEOOEE" := by
  have base : Path 1798517 9 94844 3 169 "OEEEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (66611+165888*t)=1798517+4478976*t by unfold Y; omega]
  exact liftAffine (z:=8748) base (by decide) (by decide) t

theorem row32mod81 (t : Nat) (ih : Local (66611+165888*t)) :
    Transfer (66611+165888*t) := by
  intro hx
  have hi : Inside (66611+165888*t) := by unfold Inside; omega
  have step0 := (P53Three.meeting (row32mod81P00 t) (row32mod81P01 t)).mp hx
  have step1 := (P53Three.meeting (row32mod81P02 t) (row32mod81P03 t)).mp
    ((pay t ih hi 44407 110592 (by decide) (by decide) (by decide) (by decide)) step0)
  exact (P53Three.meeting (row32mod81P04 t) (row32mod81P05 t)).mp
    ((pay t ih hi 710523 1769472 (by decide) (by decide) (by decide) (by decide)) step1)

theorem row59mod81P00 (t : Nat) :
    Path (X (121907+165888*t)) 0 (365723+497664*t) 0 0 "" := by
  have base : Path 365723 0 365723 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show X (121907+165888*t)=365723+497664*t by unfold X; omega]
  exact liftAffine (z:=497664) base (by decide) (by decide) t

theorem row59mod81P01 (t : Nat) :
    Path (X (81271+110592*t)) 1 (365723+497664*t) 1 1 "O" := by
  have base : Path 243815 1 365723 1 1 "O" := by
    unfold Path
    decide +kernel
  rw [show X (81271+110592*t)=243815+331776*t by unfold X; omega]
  exact liftAffine (z:=165888) base (by decide) (by decide) t

theorem row59mod81P02 (t : Nat) :
    Path (Y (81271+110592*t)) 0 (2194337+2985984*t) 0 0 "" := by
  have base : Path 2194337 0 2194337 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (81271+110592*t)=2194337+2985984*t by unfold Y; omega]
  exact liftAffine (z:=2985984) base (by decide) (by decide) t

theorem row59mod81P03 (t : Nat) :
    Path (X (1300347+1769472*t)) 4 (2194337+2985984*t) 2 5 "OOEE" := by
  have base : Path 3901043 4 2194337 2 5 "OOEE" := by
    unfold Path
    decide +kernel
  rw [show X (1300347+1769472*t)=3901043+5308416*t by unfold X; omega]
  exact liftAffine (z:=331776) base (by decide) (by decide) t

theorem row59mod81P04 (t : Nat) :
    Path (Y (1300347+1769472*t)) 14 (173576+236196*t) 4 8675 "OEEOEEEOEEEEEO" := by
  have base : Path 35109389 14 173576 4 8675 "OEEOEEEOEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1300347+1769472*t)=35109389+47775744*t by unfold Y; omega]
  exact liftAffine (z:=2916) base (by decide) (by decide) t

theorem row59mod81P05 (t : Nat) :
    Path (Y (121907+165888*t)) 9 (173576+236196*t) 3 169 "OEEEEOOEE" := by
  have base : Path 3291509 9 173576 3 169 "OEEEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (121907+165888*t)=3291509+4478976*t by unfold Y; omega]
  exact liftAffine (z:=8748) base (by decide) (by decide) t

theorem row59mod81 (t : Nat) (ih : Local (121907+165888*t)) :
    Transfer (121907+165888*t) := by
  intro hx
  have hi : Inside (121907+165888*t) := by unfold Inside; omega
  have step0 := (P53Three.meeting (row59mod81P00 t) (row59mod81P01 t)).mp hx
  have step1 := (P53Three.meeting (row59mod81P02 t) (row59mod81P03 t)).mp
    ((pay t ih hi 81271 110592 (by decide) (by decide) (by decide) (by decide)) step0)
  exact (P53Three.meeting (row59mod81P04 t) (row59mod81P05 t)).mp
    ((pay t ih hi 1300347 1769472 (by decide) (by decide) (by decide) (by decide)) step1)

theorem row4mod12P00 (t : Nat) :
    Path (X (8533+24576*t)) 9 (12152+34992*t) 5 781 "OEOEOEOEO" := by
  have base : Path 25601 9 12152 5 781 "OEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (8533+24576*t)=25601+73728*t by unfold X; omega]
  exact liftAffine (z:=144) base (by decide) (by decide) t

theorem row4mod12P01 (t : Nat) :
    Path (X (51207+147456*t)) 10 (12152+34992*t) 4 185 "OOOEEEEOEE" := by
  have base : Path 153623 10 12152 4 185 "OOOEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (51207+147456*t)=153623+442368*t by unfold X; omega]
  exact liftAffine (z:=432) base (by decide) (by decide) t

theorem row4mod12P02 (t : Nat) :
    Path (Y (51207+147456*t)) 5 (388859+1119744*t) 2 7 "OEOEE" := by
  have base : Path 1382609 5 388859 2 7 "OEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (51207+147456*t)=1382609+3981312*t by unfold Y; omega]
  exact liftAffine (z:=124416) base (by decide) (by decide) t

theorem row4mod12P03 (t : Nat) :
    Path (X (129619+373248*t)) 0 (388859+1119744*t) 0 0 "" := by
  have base : Path 388859 0 388859 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show X (129619+373248*t)=388859+1119744*t by unfold X; omega]
  exact liftAffine (z:=1119744) base (by decide) (by decide) t

theorem row4mod12P04 (t : Nat) :
    Path (Y (129619+373248*t)) 7 (82025+236196*t) 1 1 "OEEEEEE" := by
  have base : Path 3499733 7 82025 1 1 "OEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (129619+373248*t)=3499733+10077696*t by unfold Y; omega]
  exact liftAffine (z:=78732) base (by decide) (by decide) t

theorem row4mod12P05 (t : Nat) :
    Path (X (1843467+5308416*t)) 14 (82025+236196*t) 5 9671 "OOEEEEOEOEEEEO" := by
  have base : Path 5530403 14 82025 5 9671 "OOEEEEOEOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (1843467+5308416*t)=5530403+15925248*t by unfold X; omega]
  exact liftAffine (z:=972) base (by decide) (by decide) t

theorem row4mod12P06 (t : Nat) :
    Path (Y (1843467+5308416*t)) 15 (369110+1062882*t) 5 4633 "OEEOOOEEEEEEOEE" := by
  have base : Path 49773629 15 369110 5 4633 "OEEOOOEEEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1843467+5308416*t)=49773629+143327232*t by unfold Y; omega]
  exact liftAffine (z:=4374) base (by decide) (by decide) t

theorem row4mod12P07 (t : Nat) :
    Path (X (4369675+12582912*t)) 21 (369110+1062882*t) 10 4839397 "OOEEEEOEOEOEOEEOEOOEO" := by
  have base : Path 13109027 21 369110 10 4839397 "OOEEEEOEOEOEOEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (4369675+12582912*t)=13109027+37748736*t by unfold X; omega]
  exact liftAffine (z:=18) base (by decide) (by decide) t

theorem row4mod12P08 (t : Nat) :
    Path (Y (4369675+12582912*t)) 21 (41012+118098*t) 6 70219 "OEEOOOEEEEOEEEEEOEEEE" := by
  have base : Path 117981245 21 41012 6 70219 "OEEOOOEEEEOEEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (4369675+12582912*t)=117981245+339738624*t by unfold Y; omega]
  exact liftAffine (z:=162) base (by decide) (by decide) t

theorem row4mod12P09 (t : Nat) :
    Path (X (38401+110592*t)) 11 (41012+118098*t) 6 8131 "OEEEOEOEOOO" := by
  have base : Path 115205 11 41012 6 8131 "OEEEOEOEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (38401+110592*t)=115205+331776*t by unfold X; omega]
  exact liftAffine (z:=162) base (by decide) (by decide) t

theorem row4mod12P10 (t : Nat) :
    Path (Y (38401+110592*t)) 6 (3936782+11337408*t) 5 227 "OOOOEO" := by
  have base : Path 1036847 6 3936782 5 227 "OOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (38401+110592*t)=1036847+2985984*t by unfold Y; omega]
  exact liftAffine (z:=46656) base (by decide) (by decide) t

theorem row4mod12P11 (t : Nat) :
    Path (X (3276949+9437184*t)) 14 (3936782+11337408*t) 8 35999 "OEOEOEEOOOOOEE" := by
  have base : Path 9830849 14 3936782 8 35999 "OEOEOEEOOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (3276949+9437184*t)=9830849+28311552*t by unfold X; omega]
  exact liftAffine (z:=1728) base (by decide) (by decide) t

theorem row4mod12P12 (t : Nat) :
    Path (Y (3276949+9437184*t)) 20 (184538+531441*t) 7 1512647 "OOEOEEEOEEEEEEEEOOEO" := by
  have base : Path 88477643 20 184538 7 1512647 "OOEOEEEOEEEEEEEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (3276949+9437184*t)=88477643+254803968*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row4mod12P13 (t : Nat) :
    Path (X (4915453+14155776*t)) 19 (184538+531441*t) 8 184423 "OEOOEOOEEEOEEEEOOEE" := by
  have base : Path 14746361 19 184538 8 184423 "OEOOEOOEEEOEEEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (4915453+14155776*t)=14746361+42467328*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row4mod12P14 (t : Nat) :
    Path (Y (4915453+14155776*t)) 17 (2214452+6377292*t) 7 24607 "OOEEEOOOEOEEEEOEE" := by
  have base : Path 132717251 17 2214452 7 24607 "OOEEEOOOEOEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (4915453+14155776*t)=132717251+382205952*t by unfold Y; omega]
  exact liftAffine (z:=2916) base (by decide) (by decide) t

theorem row4mod12P15 (t : Nat) :
    Path (X (656133+1889568*t)) 3 (2214452+6377292*t) 2 7 "OEO" := by
  have base : Path 1968401 3 2214452 2 7 "OEO" := by
    unfold Path
    decide +kernel
  rw [show X (656133+1889568*t)=1968401+5668704*t by unfold X; omega]
  exact liftAffine (z:=708588) base (by decide) (by decide) t

theorem row4mod12P16 (t : Nat) :
    Path (Y (656133+1889568*t)) 0 (17715611+51018336*t) 0 0 "" := by
  have base : Path 17715611 0 17715611 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (656133+1889568*t)=17715611+51018336*t by unfold Y; omega]
  exact liftAffine (z:=51018336) base (by decide) (by decide) t

theorem row4mod12P17 (t : Nat) :
    Path (X (1638483+4718592*t)) 14 (17715611+51018336*t) 10 104525 "OOEOOEOOOOOOEE" := by
  have base : Path 4915451 14 17715611 10 104525 "OOEOOEOOOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (1638483+4718592*t)=4915451+14155776*t by unfold X; omega]
  exact liftAffine (z:=864) base (by decide) (by decide) t

theorem row4mod12P18 (t : Nat) :
    Path (Y (1638483+4718592*t)) 10 (388820+1119744*t) 2 131 "OEEEEEEOEE" := by
  have base : Path 44239061 10 388820 2 131 "OEEEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1638483+4718592*t)=44239061+127401984*t by unfold Y; omega]
  exact liftAffine (z:=124416) base (by decide) (by decide) t

theorem row4mod12P19 (t : Nat) :
    Path (Y (8533+24576*t)) 4 (388820+1119744*t) 3 23 "OOEO" := by
  have base : Path 230411 4 388820 3 23 "OOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (8533+24576*t)=230411+663552*t by unfold Y; omega]
  exact liftAffine (z:=41472) base (by decide) (by decide) t

theorem row4mod12 (t : Nat) (ih : Local (8533+24576*t)) :
    Transfer (8533+24576*t) := by
  intro hx
  have hi : Inside (8533+24576*t) := by unfold Inside; omega
  have step0 := (P53Three.meeting (row4mod12P00 t) (row4mod12P01 t)).mp hx
  have step1 := (P53Three.meeting (row4mod12P02 t) (row4mod12P03 t)).mp
    ((pay t ih hi 51207 147456 (by decide) (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row4mod12P04 t) (row4mod12P05 t)).mp
    ((pay t ih hi 129619 373248 (by decide) (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (row4mod12P06 t) (row4mod12P07 t)).mp
    ((pay t ih hi 1843467 5308416 (by decide) (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (row4mod12P08 t) (row4mod12P09 t)).mp
    ((pay t ih hi 4369675 12582912 (by decide) (by decide) (by decide) (by decide)) step3)
  have step5 := (P53Three.meeting (row4mod12P10 t) (row4mod12P11 t)).mp
    ((pay t ih hi 38401 110592 (by decide) (by decide) (by decide) (by decide)) step4)
  have step6 := (P53Three.meeting (row4mod12P12 t) (row4mod12P13 t)).mp
    ((pay t ih hi 3276949 9437184 (by decide) (by decide) (by decide) (by decide)) step5)
  have step7 := (P53Three.meeting (row4mod12P14 t) (row4mod12P15 t)).mp
    ((pay t ih hi 4915453 14155776 (by decide) (by decide) (by decide) (by decide)) step6)
  have step8 := (P53Three.meeting (row4mod12P16 t) (row4mod12P17 t)).mp
    ((pay t ih hi 656133 1889568 (by decide) (by decide) (by decide) (by decide)) step7)
  exact (P53Three.meeting (row4mod12P18 t) (row4mod12P19 t)).mp
    ((pay t ih hi 1638483 4718592 (by decide) (by decide) (by decide) (by decide)) step8)

theorem row10mod12P00 (t : Nat) :
    Path (X (20821+24576*t)) 9 (29648+34992*t) 5 781 "OEOEOEOEO" := by
  have base : Path 62465 9 29648 5 781 "OEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (20821+24576*t)=62465+73728*t by unfold X; omega]
  exact liftAffine (z:=144) base (by decide) (by decide) t

theorem row10mod12P01 (t : Nat) :
    Path (X (124935+147456*t)) 10 (29648+34992*t) 4 185 "OOOEEEEOEE" := by
  have base : Path 374807 10 29648 4 185 "OOOEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (124935+147456*t)=374807+442368*t by unfold X; omega]
  exact liftAffine (z:=432) base (by decide) (by decide) t

theorem row10mod12P02 (t : Nat) :
    Path (Y (124935+147456*t)) 5 (948731+1119744*t) 2 7 "OEOEE" := by
  have base : Path 3373265 5 948731 2 7 "OEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (124935+147456*t)=3373265+3981312*t by unfold Y; omega]
  exact liftAffine (z:=124416) base (by decide) (by decide) t

theorem row10mod12P03 (t : Nat) :
    Path (X (316243+373248*t)) 0 (948731+1119744*t) 0 0 "" := by
  have base : Path 948731 0 948731 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show X (316243+373248*t)=948731+1119744*t by unfold X; omega]
  exact liftAffine (z:=1119744) base (by decide) (by decide) t

theorem row10mod12P04 (t : Nat) :
    Path (Y (316243+373248*t)) 7 (200123+236196*t) 1 1 "OEEEEEE" := by
  have base : Path 8538581 7 200123 1 1 "OEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (316243+373248*t)=8538581+10077696*t by unfold Y; omega]
  exact liftAffine (z:=78732) base (by decide) (by decide) t

theorem row10mod12P05 (t : Nat) :
    Path (X (499737+589824*t)) 14 (200123+236196*t) 7 36401 "OEEOEEOOEOEEOO" := by
  have base : Path 1499213 14 200123 7 36401 "OEEOEEOOEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (499737+589824*t)=1499213+1769472*t by unfold X; omega]
  exact liftAffine (z:=108) base (by decide) (by decide) t

theorem row10mod12P06 (t : Nat) :
    Path (Y (499737+589824*t)) 16 (450272+531441*t) 7 11939 "OOOEEOOEOEEEEOEE" := by
  have base : Path 13492919 16 450272 7 11939 "OOOEEOOEOEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (499737+589824*t)=13492919+15925248*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row10mod12P07 (t : Nat) :
    Path (X (79059+93312*t)) 7 (450272+531441*t) 5 319 "OOEOOEO" := by
  have base : Path 237179 7 450272 5 319 "OOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (79059+93312*t)=237179+279936*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row10mod12P08 (t : Nat) :
    Path (Y (79059+93312*t)) 7 (50030+59049*t) 1 1 "OEEEEEE" := by
  have base : Path 2134613 7 50030 1 1 "OEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (79059+93312*t)=2134613+2519424*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem row10mod12P09 (t : Nat) :
    Path (Y (20821+24576*t)) 13 (50030+59049*t) 6 11437 "OOEOEEOEEEEOO" := by
  have base : Path 562187 13 50030 6 11437 "OOEOEEOEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (20821+24576*t)=562187+663552*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row10mod12 (t : Nat) (ih : Local (20821+24576*t)) :
    Transfer (20821+24576*t) := by
  intro hx
  have hi : Inside (20821+24576*t) := by unfold Inside; omega
  have step0 := (P53Three.meeting (row10mod12P00 t) (row10mod12P01 t)).mp hx
  have step1 := (P53Three.meeting (row10mod12P02 t) (row10mod12P03 t)).mp
    ((pay t ih hi 124935 147456 (by decide) (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row10mod12P04 t) (row10mod12P05 t)).mp
    ((pay t ih hi 316243 373248 (by decide) (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (row10mod12P06 t) (row10mod12P07 t)).mp
    ((pay t ih hi 499737 589824 (by decide) (by decide) (by decide) (by decide)) step2)
  exact (P53Three.meeting (row10mod12P08 t) (row10mod12P09 t)).mp
    ((pay t ih hi 79059 93312 (by decide) (by decide) (by decide) (by decide)) step3)

theorem row0mod6 (t : Nat) (ih : Local (341+12288*t)) :
    Transfer (341+12288*t) := by
  intro hx
  have hi : Inside (341+12288*t) := by unfold Inside; omega
  have step0 := (P53Three.meeting (P53Phase341.row0mod6P00 t) (P53Phase341.row0mod6P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Phase341.row0mod6P02 t) (P53Phase341.row0mod6P03 t)).mp
    ((pay t ih hi 769 27648 (by decide) (by decide) (by decide) (by decide)) step0)
  exact (P53Three.meeting (P53Phase341.row0mod6P04 t) (P53Phase341.row0mod6P05 t)).mp
    ((pay t ih hi 65685 2359296 (by decide) (by decide) (by decide) (by decide)) step1)

theorem row2mod6 (t : Nat) (ih : Local (4437+12288*t)) :
    Transfer (4437+12288*t) := by
  intro hx
  have hi : Inside (4437+12288*t) := by unfold Inside; omega
  have step0 := (P53Three.meeting (P53Phase341.row2mod6P00 t) (P53Phase341.row2mod6P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Phase341.row2mod6P02 t) (P53Phase341.row2mod6P03 t)).mp
    ((pay t ih hi 9985 27648 (by decide) (by decide) (by decide) (by decide)) step0)
  exact (P53Three.meeting (P53Phase341.row2mod6P04 t) (P53Phase341.row2mod6P05 t)).mp
    ((pay t ih hi 852117 2359296 (by decide) (by decide) (by decide) (by decide)) step1)

theorem row3mod4 (t : Nat) (ih : Local (6485+8192*t)) :
    Transfer (6485+8192*t) := by
  intro hx
  have hi : Inside (6485+8192*t) := by unfold Inside; omega
  have step0 := (P53Three.meeting (P53Phase341.row3mod4P00 t) (P53Phase341.row3mod4P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Phase341.row3mod4P02 t) (P53Phase341.row3mod4P03 t)).mp
    ((pay t ih hi 8209 10368 (by decide) (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (P53Phase341.row3mod4P04 t) (P53Phase341.row3mod4P05 t)).mp
    ((pay t ih hi 131355 165888 (by decide) (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (P53Phase341.row3mod4P06 t) (P53Phase341.row3mod4P07 t)).mp
    ((pay t ih hi 1401127 1769472 (by decide) (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (P53Phase341.row3mod4P08 t) (P53Phase341.row3mod4P09 t)).mp
    ((pay t ih hi 58377 73728 (by decide) (by decide) (by decide) (by decide)) step3)
  exact (P53Three.meeting (P53Phase341.row3mod4P10 t) (P53Phase341.row3mod4P11 t)).mp
    ((pay t ih hi 311347 393216 (by decide) (by decide) (by decide) (by decide)) step4)

theorem row5mod8 (t : Nat) (ih : Local (10581+16384*t)) :
    Transfer (10581+16384*t) := by
  intro hx
  have hi : Inside (10581+16384*t) := by unfold Inside; omega
  have step0 := (P53Three.meeting (P53Phase341.row5mod8P00 t) (P53Phase341.row5mod8P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Phase341.row5mod8P02 t) (P53Phase341.row5mod8P03 t)).mp
    ((pay t ih hi 35719 55296 (by decide) (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (P53Phase341.row5mod8P04 t) (P53Phase341.row5mod8P05 t)).mp
    ((pay t ih hi 1285909 1990656 (by decide) (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (P53Phase341.row5mod8P06 t) (P53Phase341.row5mod8P07 t)).mp
    ((pay t ih hi 241107 373248 (by decide) (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (P53Phase341.row5mod8P08 t) (P53Phase341.row5mod8P09 t)).mp
    ((pay t ih hi 47623 73728 (by decide) (by decide) (by decide) (by decide)) step3)
  exact (P53Three.meeting (P53Phase341.row5mod8P10 t) (P53Phase341.row5mod8P11 t)).mp
    ((pay t ih hi 380989 589824 (by decide) (by decide) (by decide) (by decide)) step4)

theorem row1mod16 (t : Nat) (_ih : Local (2389+32768*t)) :
    Transfer (2389+32768*t) := by
  intro hx
  exact (P53Three.meeting (P53Phase341.row1mod16P00 t) (P53Phase341.row1mod16P01 t)).mp hx

theorem row9mod96 (t : Nat) (ih : Local (18773+196608*t)) :
    Transfer (18773+196608*t) := by
  intro hx
  have hi : Inside (18773+196608*t) := by unfold Inside; omega
  have step0 := (P53Three.meeting (P53Phase341.row9mod96P00 t) (P53Phase341.row9mod96P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Phase341.row9mod96P02 t) (P53Phase341.row9mod96P03 t)).mp
    ((pay t ih hi 21121 221184 (by decide) (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (P53Phase341.row9mod96P04 t) (P53Phase341.row9mod96P05 t)).mp
    ((pay t ih hi 112641 1179648 (by decide) (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (P53Phase341.row9mod96P06 t) (P53Phase341.row9mod96P07 t)).mp
    ((pay t ih hi 2027551 21233664 (by decide) (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (P53Phase341.row9mod96P08 t) (P53Phase341.row9mod96P09 t)).mp
    ((pay t ih hi 2703399 28311552 (by decide) (by decide) (by decide) (by decide)) step3)
  have step5 := (P53Three.meeting (P53Phase341.row9mod96P10 t) (P53Phase341.row9mod96P11 t)).mp
    ((pay t ih hi 1351653 14155776 (by decide) (by decide) (by decide) (by decide)) step4)
  have step6 := (P53Three.meeting (P53Phase341.row9mod96P12 t) (P53Phase341.row9mod96P13 t)).mp
    ((pay t ih hi 47517 497664 (by decide) (by decide) (by decide) (by decide)) step5)
  exact (P53Three.meeting (P53Phase341.row9mod96P14 t) (P53Phase341.row9mod96P15 t)).mp
    ((pay t ih hi 37543 393216 (by decide) (by decide) (by decide) (by decide)) step6)

theorem row41mod96 (t : Nat) (ih : Local (84309+196608*t)) :
    Transfer (84309+196608*t) := by
  intro hx
  have hi : Inside (84309+196608*t) := by unfold Inside; omega
  have step0 := (P53Three.meeting (P53Phase341.row41mod96P00 t) (P53Phase341.row41mod96P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Phase341.row41mod96P02 t) (P53Phase341.row41mod96P03 t)).mp
    ((pay t ih hi 1011763 2359296 (by decide) (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (P53Phase341.row41mod96P04 t) (P53Phase341.row41mod96P05 t)).mp
    ((pay t ih hi 21584347 50331648 (by decide) (by decide) (by decide) (by decide)) step1)
  exact (P53Three.meeting (P53Phase341.row41mod96P06 t) (P53Phase341.row41mod96P07 t)).mp
    ((pay t ih hi 8094163 18874368 (by decide) (by decide) (by decide) (by decide)) step2)

theorem row73mod96 (t : Nat) (ih : Local (149845+196608*t)) :
    Transfer (149845+196608*t) := by
  intro hx
  have hi : Inside (149845+196608*t) := by unfold Inside; omega
  have step0 := (P53Three.meeting (P53Phase341.row73mod96P00 t) (P53Phase341.row73mod96P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Phase341.row73mod96P02 t) (P53Phase341.row73mod96P03 t)).mp
    ((pay t ih hi 168577 221184 (by decide) (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (P53Phase341.row73mod96P04 t) (P53Phase341.row73mod96P05 t)).mp
    ((pay t ih hi 38360497 50331648 (by decide) (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (P53Phase341.row73mod96P06 t) (P53Phase341.row73mod96P07 t)).mp
    ((pay t ih hi 61446099 80621568 (by decide) (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (P53Phase341.row73mod96P08 t) (P53Phase341.row73mod96P09 t)).mp
    ((pay t ih hi 1706835 2239488 (by decide) (by decide) (by decide) (by decide)) step3)
  exact (P53Three.meeting (P53Phase341.row73mod96P10 t) (P53Phase341.row73mod96P11 t)).mp
    ((pay t ih hi 19180243 25165824 (by decide) (by decide) (by decide) (by decide)) step4)

theorem row25mod96 (t : Nat) (ih : Local (51541+196608*t)) :
    Transfer (51541+196608*t) := by
  intro hx
  have hi : Inside (51541+196608*t) := by unfold Inside; omega
  have step0 := (P53Three.meeting (P53Phase341.row25mod96P00 t) (P53Phase341.row25mod96P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Phase341.row25mod96P02 t) (P53Phase341.row25mod96P03 t)).mp
    ((pay t ih hi 57985 221184 (by decide) (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (P53Phase341.row25mod96P04 t) (P53Phase341.row25mod96P05 t)).mp
    ((pay t ih hi 824665 3145728 (by decide) (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (P53Phase341.row25mod96P06 t) (P53Phase341.row25mod96P07 t)).mp
    ((pay t ih hi 7421991 28311552 (by decide) (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (P53Phase341.row25mod96P08 t) (P53Phase341.row25mod96P09 t)).mp
    ((pay t ih hi 4831 18432 (by decide) (by decide) (by decide) (by decide)) step3)
  have step5 := (P53Three.meeting (P53Phase341.row25mod96P10 t) (P53Phase341.row25mod96P11 t)).mp
    ((pay t ih hi 38653 147456 (by decide) (by decide) (by decide) (by decide)) step4)
  exact (P53Three.meeting (P53Phase341.row25mod96P12 t) (P53Phase341.row25mod96P13 t)).mp
    ((pay t ih hi 12883 49152 (by decide) (by decide) (by decide) (by decide)) step5)

theorem row57mod96 (t : Nat) (ih : Local (117077+196608*t)) :
    Transfer (117077+196608*t) := by
  intro hx
  have hi : Inside (117077+196608*t) := by unfold Inside; omega
  have step0 := (P53Three.meeting (P53Phase341.row57mod96P00 t) (P53Phase341.row57mod96P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Phase341.row57mod96P02 t) (P53Phase341.row57mod96P03 t)).mp
    ((pay t ih hi 131713 221184 (by decide) (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (P53Phase341.row57mod96P04 t) (P53Phase341.row57mod96P05 t)).mp
    ((pay t ih hi 5619729 9437184 (by decide) (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (P53Phase341.row57mod96P06 t) (P53Phase341.row57mod96P07 t)).mp
    ((pay t ih hi 2667175 4478976 (by decide) (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (P53Phase341.row57mod96P08 t) (P53Phase341.row57mod96P09 t)).mp
    ((pay t ih hi 8429541 14155776 (by decide) (by decide) (by decide) (by decide)) step3)
  have step5 := (P53Three.meeting (P53Phase341.row57mod96P10 t) (P53Phase341.row57mod96P11 t)).mp
    ((pay t ih hi 296349 497664 (by decide) (by decide) (by decide) (by decide)) step4)
  exact (P53Three.meeting (P53Phase341.row57mod96P12 t) (P53Phase341.row57mod96P13 t)).mp
    ((pay t ih hi 234151 393216 (by decide) (by decide) (by decide) (by decide)) step5)

theorem row89mod288 (t : Nat) (ih : Local (182613+589824*t)) :
    Transfer (182613+589824*t) := by
  intro hx
  have hi : Inside (182613+589824*t) := by unfold Inside; omega
  have step0 := (P53Three.meeting (P53Phase341.row89mod288P00 t) (P53Phase341.row89mod288P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Phase341.row89mod288P02 t) (P53Phase341.row89mod288P03 t)).mp
    ((pay t ih hi 205441 663552 (by decide) (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (P53Phase341.row89mod288P04 t) (P53Phase341.row89mod288P05 t)).mp
    ((pay t ih hi 8765457 28311552 (by decide) (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (P53Phase341.row89mod288P06 t) (P53Phase341.row89mod288P07 t)).mp
    ((pay t ih hi 4160167 13436928 (by decide) (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (P53Phase341.row89mod288P08 t) (P53Phase341.row89mod288P09 t)).mp
    ((pay t ih hi 17119 55296 (by decide) (by decide) (by decide) (by decide)) step3)
  have step5 := (P53Three.meeting (P53Phase341.row89mod288P10 t) (P53Phase341.row89mod288P11 t)).mp
    ((pay t ih hi 136957 442368 (by decide) (by decide) (by decide) (by decide)) step4)
  exact (P53Three.meeting (P53Phase341.row89mod288P12 t) (P53Phase341.row89mod288P13 t)).mp
    ((pay t ih hi 45651 147456 (by decide) (by decide) (by decide) (by decide)) step5)

theorem row185mod288 (t : Nat) (ih : Local (379221+589824*t)) :
    Transfer (379221+589824*t) := by
  intro hx
  have hi : Inside (379221+589824*t) := by unfold Inside; omega
  have step0 := (P53Three.meeting (P53Phase341.row185mod288P00 t) (P53Phase341.row185mod288P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Phase341.row185mod288P02 t) (P53Phase341.row185mod288P03 t)).mp
    ((pay t ih hi 426625 663552 (by decide) (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (P53Phase341.row185mod288P04 t) (P53Phase341.row185mod288P05 t)).mp
    ((pay t ih hi 18202641 28311552 (by decide) (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (P53Phase341.row185mod288P06 t) (P53Phase341.row185mod288P07 t)).mp
    ((pay t ih hi 8639143 13436928 (by decide) (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (P53Phase341.row185mod288P08 t) (P53Phase341.row185mod288P09 t)).mp
    ((pay t ih hi 35551 55296 (by decide) (by decide) (by decide) (by decide)) step3)
  have step5 := (P53Three.meeting (P53Phase341.row185mod288P10 t) (P53Phase341.row185mod288P11 t)).mp
    ((pay t ih hi 284413 442368 (by decide) (by decide) (by decide) (by decide)) step4)
  exact (P53Three.meeting (P53Phase341.row185mod288P12 t) (P53Phase341.row185mod288P13 t)).mp
    ((pay t ih hi 94803 147456 (by decide) (by decide) (by decide) (by decide)) step5)

theorem row281mod288 (t : Nat) (ih : Local (575829+589824*t)) :
    Transfer (575829+589824*t) := by
  intro hx
  have hi : Inside (575829+589824*t) := by unfold Inside; omega
  have step0 := (P53Three.meeting (P53Phase341.row281mod288P00 t) (P53Phase341.row281mod288P01 t)).mp hx
  exact (P53Three.meeting (P53Phase341.row281mod288P02 t) (P53Phase341.row281mod288P03 t)).mp
    ((pay t ih hi 1535545 1572864 (by decide) (by decide) (by decide) (by decide)) step0)


end P53Pair
