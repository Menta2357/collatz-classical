import P53Phase341Core

namespace P53Phase341

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Three (IH U)
open P53Flex (a)


set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem row0mod6P00 (t : Nat) :
    Path (X (341+12288*t)) 5 (866+31104*t) 3 37 "OEOEO" := by
  have base : Path 1025 5 866 3 37 "OEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (341+12288*t)=1025+36864*t by unfold X; omega]
  exact liftAffine (z:=1152) base (by decide) (by decide) t

theorem row0mod6P01 (t : Nat) :
    Path (X (769+27648*t)) 3 (866+31104*t) 1 1 "OEE" := by
  have base : Path 2309 3 866 1 1 "OEE" := by
    unfold Path
    decide +kernel
  rw [show X (769+27648*t)=2309+82944*t by unfold X; omega]
  exact liftAffine (z:=10368) base (by decide) (by decide) t

theorem row0mod6P02 (t : Nat) :
    Path (Y (769+27648*t)) 6 (78914+2834352*t) 5 227 "OOOOEO" := by
  have base : Path 20783 6 78914 5 227 "OOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (769+27648*t)=20783+746496*t by unfold Y; omega]
  exact liftAffine (z:=11664) base (by decide) (by decide) t

theorem row0mod6P03 (t : Nat) :
    Path (X (65685+2359296*t)) 14 (78914+2834352*t) 8 35999 "OEOEOEEOOOOOEE" := by
  have base : Path 197057 14 78914 8 35999 "OEOEOEEOOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (65685+2359296*t)=197057+7077888*t by unfold X; omega]
  exact liftAffine (z:=432) base (by decide) (by decide) t

theorem row0mod6P04 (t : Nat) :
    Path (Y (65685+2359296*t)) 18 (548+19683*t) 4 197 "OOEOEEEOEEEEEEEEEE" := by
  have base : Path 1773515 18 548 4 197 "OOEOEEEOEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (65685+2359296*t)=1773515+63700992*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row0mod6P05 (t : Nat) :
    Path (Y (341+12288*t)) 12 (548+19683*t) 5 2447 "OOEOEEOEEEEO" := by
  have base : Path 9227 12 548 5 2447 "OOEOEEOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (341+12288*t)=9227+331776*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row0mod6 (t : Nat) (ih : Local (341+12288*t)) :
    Transfer (341+12288*t) := by
  intro hx
  have hi : (341+12288*t)%2048=341 := by omega
  have step0 := (P53Three.meeting (row0mod6P00 t) (row0mod6P01 t)).mp hx
  have step1 := (P53Three.meeting (row0mod6P02 t) (row0mod6P03 t)).mp
    ((pay t ih hi 769 27648 (by decide) (by decide) (by decide)) step0)
  exact (P53Three.meeting (row0mod6P04 t) (row0mod6P05 t)).mp
    ((pay t ih hi 65685 2359296 (by decide) (by decide) (by decide)) step1)

theorem row2mod6P00 (t : Nat) :
    Path (X (4437+12288*t)) 5 (11234+31104*t) 3 37 "OEOEO" := by
  have base : Path 13313 5 11234 3 37 "OEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (4437+12288*t)=13313+36864*t by unfold X; omega]
  exact liftAffine (z:=1152) base (by decide) (by decide) t

theorem row2mod6P01 (t : Nat) :
    Path (X (9985+27648*t)) 3 (11234+31104*t) 1 1 "OEE" := by
  have base : Path 29957 3 11234 1 1 "OEE" := by
    unfold Path
    decide +kernel
  rw [show X (9985+27648*t)=29957+82944*t by unfold X; omega]
  exact liftAffine (z:=10368) base (by decide) (by decide) t

theorem row2mod6P02 (t : Nat) :
    Path (Y (9985+27648*t)) 6 (1023698+2834352*t) 5 227 "OOOOEO" := by
  have base : Path 269615 6 1023698 5 227 "OOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (9985+27648*t)=269615+746496*t by unfold Y; omega]
  exact liftAffine (z:=11664) base (by decide) (by decide) t

theorem row2mod6P03 (t : Nat) :
    Path (X (852117+2359296*t)) 14 (1023698+2834352*t) 8 35999 "OEOEOEEOOOOOEE" := by
  have base : Path 2556353 14 1023698 8 35999 "OEOEOEEOOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (852117+2359296*t)=2556353+7077888*t by unfold X; omega]
  exact liftAffine (z:=432) base (by decide) (by decide) t

theorem row2mod6P04 (t : Nat) :
    Path (Y (852117+2359296*t)) 18 (7109+19683*t) 4 197 "OOEOEEEOEEEEEEEEEE" := by
  have base : Path 23007179 18 7109 4 197 "OOEOEEEOEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (852117+2359296*t)=23007179+63700992*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row2mod6P05 (t : Nat) :
    Path (Y (4437+12288*t)) 12 (7109+19683*t) 5 2447 "OOEOEEOEEEEO" := by
  have base : Path 119819 12 7109 5 2447 "OOEOEEOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (4437+12288*t)=119819+331776*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row2mod6 (t : Nat) (ih : Local (4437+12288*t)) :
    Transfer (4437+12288*t) := by
  intro hx
  have hi : (4437+12288*t)%2048=341 := by omega
  have step0 := (P53Three.meeting (row2mod6P00 t) (row2mod6P01 t)).mp hx
  have step1 := (P53Three.meeting (row2mod6P02 t) (row2mod6P03 t)).mp
    ((pay t ih hi 9985 27648 (by decide) (by decide) (by decide)) step0)
  exact (P53Three.meeting (row2mod6P04 t) (row2mod6P05 t)).mp
    ((pay t ih hi 852117 2359296 (by decide) (by decide) (by decide)) step1)

theorem row4mod6P00 (t : Nat) :
    Path (X (8533+12288*t)) 5 (21602+31104*t) 3 37 "OEOEO" := by
  have base : Path 25601 5 21602 3 37 "OEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (8533+12288*t)=25601+36864*t by unfold X; omega]
  exact liftAffine (z:=1152) base (by decide) (by decide) t

theorem row4mod6P01 (t : Nat) :
    Path (X (19201+27648*t)) 3 (21602+31104*t) 1 1 "OEE" := by
  have base : Path 57605 3 21602 1 1 "OEE" := by
    unfold Path
    decide +kernel
  rw [show X (19201+27648*t)=57605+82944*t by unfold X; omega]
  exact liftAffine (z:=10368) base (by decide) (by decide) t

theorem row4mod6P02 (t : Nat) :
    Path (Y (19201+27648*t)) 0 (518447+746496*t) 0 0 "" := by
  have base : Path 518447 0 518447 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (19201+27648*t)=518447+746496*t by unfold Y; omega]
  exact liftAffine (z:=746496) base (by decide) (by decide) t

theorem row4mod6P03 (t : Nat) :
    Path (X (819273+1179648*t)) 7 (518447+746496*t) 3 49 "OEEOOEE" := by
  have base : Path 2457821 7 518447 3 49 "OEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (819273+1179648*t)=2457821+3538944*t by unfold X; omega]
  exact liftAffine (z:=27648) base (by decide) (by decide) t

theorem row4mod6P04 (t : Nat) :
    Path (Y (819273+1179648*t)) 0 (22120391+31850496*t) 0 0 "" := by
  have base : Path 22120391 0 22120391 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (819273+1179648*t)=22120391+31850496*t by unfold Y; omega]
  exact liftAffine (z:=31850496) base (by decide) (by decide) t

theorem row4mod6P05 (t : Nat) :
    Path (X (4369459+6291456*t)) 4 (22120391+31850496*t) 3 23 "OOEO" := by
  have base : Path 13108379 4 22120391 3 23 "OOEO" := by
    unfold Path
    decide +kernel
  rw [show X (4369459+6291456*t)=13108379+18874368*t by unfold X; omega]
  exact liftAffine (z:=1179648) base (by decide) (by decide) t

theorem row4mod6P06 (t : Nat) :
    Path (Y (4369459+6291456*t)) 21 (13670+19683*t) 5 42481 "OEEEEOOEEEEEEOOEEEEEE" := by
  have base : Path 117975413 21 13670 5 42481 "OEEEEOOEEEEEEOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (4369459+6291456*t)=117975413+169869312*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row4mod6P07 (t : Nat) :
    Path (Y (8533+12288*t)) 12 (13670+19683*t) 5 2447 "OOEOEEOEEEEO" := by
  have base : Path 230411 12 13670 5 2447 "OOEOEEOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (8533+12288*t)=230411+331776*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row4mod6 (t : Nat) (ih : Local (8533+12288*t)) :
    Transfer (8533+12288*t) := by
  intro hx
  have hi : (8533+12288*t)%2048=341 := by omega
  have step0 := (P53Three.meeting (row4mod6P00 t) (row4mod6P01 t)).mp hx
  have step1 := (P53Three.meeting (row4mod6P02 t) (row4mod6P03 t)).mp
    ((pay t ih hi 19201 27648 (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row4mod6P04 t) (row4mod6P05 t)).mp
    ((pay t ih hi 819273 1179648 (by decide) (by decide) (by decide)) step1)
  exact (P53Three.meeting (row4mod6P06 t) (row4mod6P07 t)).mp
    ((pay t ih hi 4369459 6291456 (by decide) (by decide) (by decide)) step2)

theorem row3mod4P00 (t : Nat) :
    Path (X (6485+8192*t)) 9 (9236+11664*t) 5 781 "OEOEOEOEO" := by
  have base : Path 19457 9 9236 5 781 "OEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (6485+8192*t)=19457+24576*t by unfold X; omega]
  exact liftAffine (z:=48) base (by decide) (by decide) t

theorem row3mod4P01 (t : Nat) :
    Path (X (8209+10368*t)) 3 (9236+11664*t) 1 1 "OEE" := by
  have base : Path 24629 3 9236 1 1 "OEE" := by
    unfold Path
    decide +kernel
  rw [show X (8209+10368*t)=24629+31104*t by unfold X; omega]
  exact liftAffine (z:=3888) base (by decide) (by decide) t

theorem row3mod4P02 (t : Nat) :
    Path (Y (8209+10368*t)) 0 (221663+279936*t) 0 0 "" := by
  have base : Path 221663 0 221663 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (8209+10368*t)=221663+279936*t by unfold Y; omega]
  exact liftAffine (z:=279936) base (by decide) (by decide) t

theorem row3mod4P03 (t : Nat) :
    Path (X (131355+165888*t)) 4 (221663+279936*t) 2 5 "OOEE" := by
  have base : Path 394067 4 221663 2 5 "OOEE" := by
    unfold Path
    decide +kernel
  rw [show X (131355+165888*t)=394067+497664*t by unfold X; omega]
  exact liftAffine (z:=31104) base (by decide) (by decide) t

theorem row3mod4P04 (t : Nat) :
    Path (Y (131355+165888*t)) 0 (3546605+4478976*t) 0 0 "" := by
  have base : Path 3546605 0 3546605 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (131355+165888*t)=3546605+4478976*t by unfold Y; omega]
  exact liftAffine (z:=4478976) base (by decide) (by decide) t

theorem row3mod4P05 (t : Nat) :
    Path (X (1401127+1769472*t)) 5 (3546605+4478976*t) 3 19 "OOOEE" := by
  have base : Path 4203383 5 3546605 3 19 "OOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (1401127+1769472*t)=4203383+5308416*t by unfold X; omega]
  exact liftAffine (z:=165888) base (by decide) (by decide) t

theorem row3mod4P06 (t : Nat) :
    Path (Y (1401127+1769472*t)) 16 (46757+59049*t) 4 383 "OEOEEEOOEEEEEEEE" := by
  have base : Path 37830449 16 46757 4 383 "OEOEEEOOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1401127+1769472*t)=37830449+47775744*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row3mod4P07 (t : Nat) :
    Path (X (58377+73728*t)) 13 (46757+59049*t) 7 17473 "OEEOOEOEEOOEO" := by
  have base : Path 175133 13 46757 7 17473 "OEEOOEOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (58377+73728*t)=175133+221184*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row3mod4P08 (t : Nat) :
    Path (Y (58377+73728*t)) 0 (1576199+1990656*t) 0 0 "" := by
  have base : Path 1576199 0 1576199 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (58377+73728*t)=1576199+1990656*t by unfold Y; omega]
  exact liftAffine (z:=1990656) base (by decide) (by decide) t

theorem row3mod4P09 (t : Nat) :
    Path (X (311347+393216*t)) 4 (1576199+1990656*t) 3 23 "OOEO" := by
  have base : Path 934043 4 1576199 3 23 "OOEO" := by
    unfold Path
    decide +kernel
  rw [show X (311347+393216*t)=934043+1179648*t by unfold X; omega]
  exact liftAffine (z:=73728) base (by decide) (by decide) t

theorem row3mod4P10 (t : Nat) :
    Path (Y (311347+393216*t)) 17 (5195+6561*t) 4 1531 "OEEEEOOEEEOEEEEEE" := by
  have base : Path 8406389 17 5195 4 1531 "OEEEEOOEEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (311347+393216*t)=8406389+10616832*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row3mod4P11 (t : Nat) :
    Path (Y (6485+8192*t)) 13 (5195+6561*t) 5 4495 "OOEOEEOEEEEEO" := by
  have base : Path 175115 13 5195 5 4495 "OOEOEEOEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (6485+8192*t)=175115+221184*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row3mod4 (t : Nat) (ih : Local (6485+8192*t)) :
    Transfer (6485+8192*t) := by
  intro hx
  have hi : (6485+8192*t)%2048=341 := by omega
  have step0 := (P53Three.meeting (row3mod4P00 t) (row3mod4P01 t)).mp hx
  have step1 := (P53Three.meeting (row3mod4P02 t) (row3mod4P03 t)).mp
    ((pay t ih hi 8209 10368 (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row3mod4P04 t) (row3mod4P05 t)).mp
    ((pay t ih hi 131355 165888 (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (row3mod4P06 t) (row3mod4P07 t)).mp
    ((pay t ih hi 1401127 1769472 (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (row3mod4P08 t) (row3mod4P09 t)).mp
    ((pay t ih hi 58377 73728 (by decide) (by decide) (by decide)) step3)
  exact (P53Three.meeting (row3mod4P10 t) (row3mod4P11 t)).mp
    ((pay t ih hi 311347 393216 (by decide) (by decide) (by decide)) step4)

theorem row5mod8P00 (t : Nat) :
    Path (X (10581+16384*t)) 12 (5651+8748*t) 6 4391 "OEOEOEOEOEEO" := by
  have base : Path 31745 12 5651 6 4391 "OEOEOEOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (10581+16384*t)=31745+49152*t by unfold X; omega]
  exact liftAffine (z:=12) base (by decide) (by decide) t

theorem row5mod8P01 (t : Nat) :
    Path (X (35719+55296*t)) 9 (5651+8748*t) 3 19 "OOOEEEEEE" := by
  have base : Path 107159 9 5651 3 19 "OOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (35719+55296*t)=107159+165888*t by unfold X; omega]
  exact liftAffine (z:=324) base (by decide) (by decide) t

theorem row5mod8P02 (t : Nat) :
    Path (Y (35719+55296*t)) 11 (343298+531441*t) 6 2647 "OEOEEOOOOEE" := by
  have base : Path 964433 11 343298 6 2647 "OEOEEOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (35719+55296*t)=964433+1492992*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row5mod8P03 (t : Nat) :
    Path (X (1285909+1990656*t)) 13 (343298+531441*t) 6 12775 "OEOEOEEEEOOEO" := by
  have base : Path 3857729 13 343298 6 12775 "OEOEOEEEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1285909+1990656*t)=3857729+5971968*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row5mod8P04 (t : Nat) :
    Path (Y (1285909+1990656*t)) 11 (1373186+2125764*t) 4 325 "OOEOEEEEOEE" := by
  have base : Path 34719563 11 1373186 4 325 "OOEOEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1285909+1990656*t)=34719563+53747712*t by unfold Y; omega]
  exact liftAffine (z:=26244) base (by decide) (by decide) t

theorem row5mod8P05 (t : Nat) :
    Path (X (241107+373248*t)) 7 (1373186+2125764*t) 5 319 "OOEOOEO" := by
  have base : Path 723323 7 1373186 5 319 "OOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (241107+373248*t)=723323+1119744*t by unfold X; omega]
  exact liftAffine (z:=8748) base (by decide) (by decide) t

theorem row5mod8P06 (t : Nat) :
    Path (Y (241107+373248*t)) 9 (38144+59049*t) 1 1 "OEEEEEEEE" := by
  have base : Path 6509909 9 38144 1 1 "OEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (241107+373248*t)=6509909+10077696*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem row5mod8P07 (t : Nat) :
    Path (X (47623+73728*t)) 13 (38144+59049*t) 7 16771 "OOOEEEEOEOOEO" := by
  have base : Path 142871 13 38144 7 16771 "OOOEEEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (47623+73728*t)=142871+221184*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row5mod8P08 (t : Nat) :
    Path (Y (47623+73728*t)) 0 (1285841+1990656*t) 0 0 "" := by
  have base : Path 1285841 0 1285841 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (47623+73728*t)=1285841+1990656*t by unfold Y; omega]
  exact liftAffine (z:=1990656) base (by decide) (by decide) t

theorem row5mod8P09 (t : Nat) :
    Path (X (380989+589824*t)) 3 (1285841+1990656*t) 2 7 "OEO" := by
  have base : Path 1142969 3 1285841 2 7 "OEO" := by
    unfold Path
    decide +kernel
  rw [show X (380989+589824*t)=1142969+1769472*t by unfold X; omega]
  exact liftAffine (z:=221184) base (by decide) (by decide) t

theorem row5mod8P10 (t : Nat) :
    Path (Y (380989+589824*t)) 16 (4238+6561*t) 3 47 "OOEEEOEEEEEEEEEE" := by
  have base : Path 10286723 16 4238 3 47 "OOEEEOEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (380989+589824*t)=10286723+15925248*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row5mod8P11 (t : Nat) :
    Path (Y (10581+16384*t)) 14 (4238+6561*t) 5 8591 "OOEOEEOEEEEEEO" := by
  have base : Path 285707 14 4238 5 8591 "OOEOEEOEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (10581+16384*t)=285707+442368*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row5mod8 (t : Nat) (ih : Local (10581+16384*t)) :
    Transfer (10581+16384*t) := by
  intro hx
  have hi : (10581+16384*t)%2048=341 := by omega
  have step0 := (P53Three.meeting (row5mod8P00 t) (row5mod8P01 t)).mp hx
  have step1 := (P53Three.meeting (row5mod8P02 t) (row5mod8P03 t)).mp
    ((pay t ih hi 35719 55296 (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row5mod8P04 t) (row5mod8P05 t)).mp
    ((pay t ih hi 1285909 1990656 (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (row5mod8P06 t) (row5mod8P07 t)).mp
    ((pay t ih hi 241107 373248 (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (row5mod8P08 t) (row5mod8P09 t)).mp
    ((pay t ih hi 47623 73728 (by decide) (by decide) (by decide)) step3)
  exact (P53Three.meeting (row5mod8P10 t) (row5mod8P11 t)).mp
    ((pay t ih hi 380989 589824 (by decide) (by decide) (by decide)) step4)

theorem row1mod16P00 (t : Nat) :
    Path (X (2389+32768*t)) 15 (479+6561*t) 7 17269 "OEOEOEOEOEEOOEE" := by
  have base : Path 7169 15 479 7 17269 "OEOEOEOEOEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (2389+32768*t)=7169+98304*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem row1mod16P01 (t : Nat) :
    Path (Y (2389+32768*t)) 15 (479+6561*t) 5 16783 "OOEOEEOEEEEEEEO" := by
  have base : Path 64523 15 479 5 16783 "OOEOEEOEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (2389+32768*t)=64523+884736*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row1mod16 (t : Nat) (_ih : Local (2389+32768*t)) :
    Transfer (2389+32768*t) := by
  intro hx
  exact (P53Three.meeting (row1mod16P00 t) (row1mod16P01 t)).mp hx

theorem row9mod96P00 (t : Nat) :
    Path (X (18773+196608*t)) 15 (11279+118098*t) 8 68191 "OEOEOEOEOEEOOEO" := by
  have base : Path 56321 15 11279 8 68191 "OEOEOEOEOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (18773+196608*t)=56321+589824*t by unfold X; omega]
  exact liftAffine (z:=18) base (by decide) (by decide) t

theorem row9mod96P01 (t : Nat) :
    Path (X (21121+221184*t)) 12 (11279+118098*t) 6 5699 "OEEEOEOOOOEE" := by
  have base : Path 63365 12 11279 6 5699 "OEEEOEOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (21121+221184*t)=63365+663552*t by unfold X; omega]
  exact liftAffine (z:=162) base (by decide) (by decide) t

theorem row9mod96P02 (t : Nat) :
    Path (Y (21121+221184*t)) 12 (33833+354294*t) 5 227 "OOOOEOEEEEEE" := by
  have base : Path 570287 12 33833 5 227 "OOOOEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (21121+221184*t)=570287+5971968*t by unfold Y; omega]
  exact liftAffine (z:=1458) base (by decide) (by decide) t

theorem row9mod96P03 (t : Nat) :
    Path (X (112641+1179648*t)) 16 (33833+354294*t) 8 153563 "OEEEOEOEOEOOEOEO" := by
  have base : Path 337925 16 33833 8 153563 "OEEEOEOEOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (112641+1179648*t)=337925+3538944*t by unfold X; omega]
  exact liftAffine (z:=54) base (by decide) (by decide) t

theorem row9mod96P04 (t : Nat) :
    Path (Y (112641+1179648*t)) 6 (11547542+120932352*t) 5 227 "OOOOEO" := by
  have base : Path 3041327 6 11547542 5 227 "OOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (112641+1179648*t)=3041327+31850496*t by unfold Y; omega]
  exact liftAffine (z:=497664) base (by decide) (by decide) t

theorem row9mod96P05 (t : Nat) :
    Path (X (2027551+21233664*t)) 7 (11547542+120932352*t) 5 211 "OOOOOEE" := by
  have base : Path 6082655 7 11547542 5 211 "OOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (2027551+21233664*t)=6082655+63700992*t by unfold X; omega]
  exact liftAffine (z:=497664) base (by decide) (by decide) t

theorem row9mod96P06 (t : Nat) :
    Path (Y (2027551+21233664*t)) 12 (1082582+11337408*t) 4 215 "OEOOEEEOEEEE" := by
  have base : Path 54743897 12 1082582 4 215 "OEOOEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2027551+21233664*t)=54743897+573308928*t by unfold Y; omega]
  exact liftAffine (z:=139968) base (by decide) (by decide) t

theorem row9mod96P07 (t : Nat) :
    Path (X (2703399+28311552*t)) 14 (1082582+11337408*t) 7 18275 "OOOEEOEEEOOEEO" := by
  have base : Path 8110199 14 1082582 7 18275 "OOOEEOEEEOOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (2703399+28311552*t)=8110199+84934656*t by unfold X; omega]
  exact liftAffine (z:=5184) base (by decide) (by decide) t

theorem row9mod96P08 (t : Nat) :
    Path (Y (2703399+28311552*t)) 19 (101492+1062882*t) 6 20599 "OEOEEEOOOEEEEEOEEEE" := by
  have base : Path 72991793 19 101492 6 20599 "OEOEEEOOOEEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2703399+28311552*t)=72991793+764411904*t by unfold Y; omega]
  exact liftAffine (z:=1458) base (by decide) (by decide) t

theorem row9mod96P09 (t : Nat) :
    Path (X (1351653+14155776*t)) 18 (101492+1062882*t) 8 919727 "OEOEEEOEEEEOOEEOOO" := by
  have base : Path 4054961 18 101492 8 919727 "OEOEEEOEEEEOOEEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (1351653+14155776*t)=4054961+42467328*t by unfold X; omega]
  exact liftAffine (z:=162) base (by decide) (by decide) t

theorem row9mod96P10 (t : Nat) :
    Path (Y (1351653+14155776*t)) 17 (22553+236196*t) 4 85 "OOEOOEEEEEEEEEEEE" := by
  have base : Path 36494651 17 22553 4 85 "OOEOOEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1351653+14155776*t)=36494651+382205952*t by unfold Y; omega]
  exact liftAffine (z:=2916) base (by decide) (by decide) t

theorem row9mod96P11 (t : Nat) :
    Path (X (47517+497664*t)) 9 (22553+236196*t) 4 343 "OEOOEEEEO" := by
  have base : Path 142553 9 22553 4 343 "OEOOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (47517+497664*t)=142553+1492992*t by unfold X; omega]
  exact liftAffine (z:=2916) base (by decide) (by decide) t

theorem row9mod96P12 (t : Nat) :
    Path (Y (47517+497664*t)) 10 (101486+1062882*t) 4 365 "OOEEEEOOEE" := by
  have base : Path 1282979 10 101486 4 365 "OOEEEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (47517+497664*t)=1282979+13436928*t by unfold Y; omega]
  exact liftAffine (z:=13122) base (by decide) (by decide) t

theorem row9mod96P13 (t : Nat) :
    Path (X (37543+393216*t)) 16 (101486+1062882*t) 10 238577 "OOOEEOEOOEOEOOEO" := by
  have base : Path 112631 16 101486 10 238577 "OOOEEOEOOEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (37543+393216*t)=112631+1179648*t by unfold X; omega]
  exact liftAffine (z:=18) base (by decide) (by decide) t

theorem row9mod96P14 (t : Nat) :
    Path (Y (37543+393216*t)) 14 (5012+52488*t) 4 8447 "OEOEEEOEEEEEEO" := by
  have base : Path 1013681 14 5012 4 8447 "OEOEEEOEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (37543+393216*t)=1013681+10616832*t by unfold Y; omega]
  exact liftAffine (z:=648) base (by decide) (by decide) t

theorem row9mod96P15 (t : Nat) :
    Path (Y (18773+196608*t)) 13 (5012+52488*t) 4 133 "OOEOEEOEEEEEE" := by
  have base : Path 506891 13 5012 4 133 "OOEOEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (18773+196608*t)=506891+5308416*t by unfold Y; omega]
  exact liftAffine (z:=648) base (by decide) (by decide) t

theorem row9mod96 (t : Nat) (ih : Local (18773+196608*t)) :
    Transfer (18773+196608*t) := by
  intro hx
  have hi : (18773+196608*t)%2048=341 := by omega
  have step0 := (P53Three.meeting (row9mod96P00 t) (row9mod96P01 t)).mp hx
  have step1 := (P53Three.meeting (row9mod96P02 t) (row9mod96P03 t)).mp
    ((pay t ih hi 21121 221184 (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row9mod96P04 t) (row9mod96P05 t)).mp
    ((pay t ih hi 112641 1179648 (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (row9mod96P06 t) (row9mod96P07 t)).mp
    ((pay t ih hi 2027551 21233664 (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (row9mod96P08 t) (row9mod96P09 t)).mp
    ((pay t ih hi 2703399 28311552 (by decide) (by decide) (by decide)) step3)
  have step5 := (P53Three.meeting (row9mod96P10 t) (row9mod96P11 t)).mp
    ((pay t ih hi 1351653 14155776 (by decide) (by decide) (by decide)) step4)
  have step6 := (P53Three.meeting (row9mod96P12 t) (row9mod96P13 t)).mp
    ((pay t ih hi 47517 497664 (by decide) (by decide) (by decide)) step5)
  exact (P53Three.meeting (row9mod96P14 t) (row9mod96P15 t)).mp
    ((pay t ih hi 37543 393216 (by decide) (by decide) (by decide)) step6)

theorem row41mod96P00 (t : Nat) :
    Path (X (84309+196608*t)) 16 (75968+177147*t) 9 237341 "OEOEOEOEOEEOOEOO" := by
  have base : Path 252929 16 75968 9 237341 "OEOEOEOEOEEOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (84309+196608*t)=252929+589824*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row41mod96P01 (t : Nat) :
    Path (X (1011763+2359296*t)) 18 (75968+177147*t) 8 11141 "OOEOOOOEOEEOEEEEEE" := by
  have base : Path 3035291 18 75968 8 11141 "OOEOOOOEOEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (1011763+2359296*t)=3035291+7077888*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row41mod96P02 (t : Nat) :
    Path (Y (1011763+2359296*t)) 18 (683714+1594323*t) 8 611435 "OEEEEOOEEEOEOEOOEO" := by
  have base : Path 27317621 18 683714 8 611435 "OEEEEOOEEEOEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1011763+2359296*t)=27317621+63700992*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row41mod96P03 (t : Nat) :
    Path (X (21584347+50331648*t)) 24 (683714+1594323*t) 11 10151903 "OOEEOOEEEEOOEEOOEOEEOOEE" := by
  have base : Path 64753043 24 683714 11 10151903 "OOEEOOEEEEOOEEOOEOEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (21584347+50331648*t)=64753043+150994944*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row41mod96P04 (t : Nat) :
    Path (Y (21584347+50331648*t)) 23 (151937+354294*t) 7 5783953 "OEEOEOEEOOEEEEEEEEEOEEO" := by
  have base : Path 582777389 23 151937 7 5783953 "OEEOEOEEOOEEEEEEEEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (21584347+50331648*t)=582777389+1358954496*t by unfold Y; omega]
  exact liftAffine (z:=162) base (by decide) (by decide) t

theorem row41mod96P05 (t : Nat) :
    Path (X (8094163+18874368*t)) 20 (151937+354294*t) 8 68261 "OOEOOEOEOEEEEOEOEEEE" := by
  have base : Path 24282491 20 151937 8 68261 "OOEOOEOEOEEEEOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (8094163+18874368*t)=24282491+56623104*t by unfold X; omega]
  exact liftAffine (z:=54) base (by decide) (by decide) t

theorem row41mod96P06 (t : Nat) :
    Path (Y (8094163+18874368*t)) 21 (8441+19683*t) 4 123931 "OEEEEEEEEEOEEEOEOEEEE" := by
  have base : Path 218542421 21 8441 4 123931 "OEEEEEEEEEOEEEOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (8094163+18874368*t)=218542421+509607936*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row41mod96P07 (t : Nat) :
    Path (Y (84309+196608*t)) 16 (8441+19683*t) 5 33167 "OOEOEEOEEEEEEEEO" := by
  have base : Path 2276363 16 8441 5 33167 "OOEOEEOEEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (84309+196608*t)=2276363+5308416*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row41mod96 (t : Nat) (ih : Local (84309+196608*t)) :
    Transfer (84309+196608*t) := by
  intro hx
  have hi : (84309+196608*t)%2048=341 := by omega
  have step0 := (P53Three.meeting (row41mod96P00 t) (row41mod96P01 t)).mp hx
  have step1 := (P53Three.meeting (row41mod96P02 t) (row41mod96P03 t)).mp
    ((pay t ih hi 1011763 2359296 (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row41mod96P04 t) (row41mod96P05 t)).mp
    ((pay t ih hi 21584347 50331648 (by decide) (by decide) (by decide)) step1)
  exact (P53Three.meeting (row41mod96P06 t) (row41mod96P07 t)).mp
    ((pay t ih hi 8094163 18874368 (by decide) (by decide) (by decide)) step2)

theorem row73mod96P00 (t : Nat) :
    Path (X (149845+196608*t)) 15 (90011+118098*t) 8 68191 "OEOEOEOEOEEOOEO" := by
  have base : Path 449537 15 90011 8 68191 "OEOEOEOEOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (149845+196608*t)=449537+589824*t by unfold X; omega]
  exact liftAffine (z:=18) base (by decide) (by decide) t

theorem row73mod96P01 (t : Nat) :
    Path (X (168577+221184*t)) 12 (90011+118098*t) 6 5699 "OEEEOEOOOOEE" := by
  have base : Path 505733 12 90011 6 5699 "OEEEOEOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (168577+221184*t)=505733+663552*t by unfold X; omega]
  exact liftAffine (z:=162) base (by decide) (by decide) t

theorem row73mod96P02 (t : Nat) :
    Path (Y (168577+221184*t)) 12 (270029+354294*t) 5 227 "OOOOEOEEEEEE" := by
  have base : Path 4551599 12 270029 5 227 "OOOOEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (168577+221184*t)=4551599+5971968*t by unfold Y; omega]
  exact liftAffine (z:=1458) base (by decide) (by decide) t

theorem row73mod96P03 (t : Nat) :
    Path (X (38360497+50331648*t)) 23 (270029+354294*t) 9 18402913 "OEEEEEOEEOEEEOEOEOOEOEO" := by
  have base : Path 115081493 23 270029 9 18402913 "OEEEEEOEEOEEEOEOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (38360497+50331648*t)=115081493+150994944*t by unfold X; omega]
  exact liftAffine (z:=18) base (by decide) (by decide) t

theorem row73mod96P04 (t : Nat) :
    Path (Y (38360497+50331648*t)) 19 (349954742+459165024*t) 11 255163 "OOOOOOEOOOEOEEEEOEE" := by
  have base : Path 1035733439 19 349954742 11 255163 "OOOOOOEOOOEOEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (38360497+50331648*t)=1035733439+1358954496*t by unfold Y; omega]
  exact liftAffine (z:=2592) base (by decide) (by decide) t

theorem row73mod96P05 (t : Nat) :
    Path (X (61446099+80621568*t)) 7 (349954742+459165024*t) 5 319 "OOEOOEO" := by
  have base : Path 184338299 7 349954742 5 319 "OOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (61446099+80621568*t)=184338299+241864704*t by unfold X; omega]
  exact liftAffine (z:=1889568) base (by decide) (by decide) t

theorem row73mod96P06 (t : Nat) :
    Path (Y (61446099+80621568*t)) 9 (9720965+12754584*t) 1 1 "OEEEEEEEE" := by
  have base : Path 1659044693 9 9720965 1 1 "OEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (61446099+80621568*t)=1659044693+2176782336*t by unfold Y; omega]
  exact liftAffine (z:=4251528) base (by decide) (by decide) t

theorem row73mod96P07 (t : Nat) :
    Path (X (1706835+2239488*t)) 7 (9720965+12754584*t) 5 319 "OOEOOEO" := by
  have base : Path 5120507 7 9720965 5 319 "OOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1706835+2239488*t)=5120507+6718464*t by unfold X; omega]
  exact liftAffine (z:=52488) base (by decide) (by decide) t

theorem row73mod96P08 (t : Nat) :
    Path (Y (1706835+2239488*t)) 0 (46084565+60466176*t) 0 0 "" := by
  have base : Path 46084565 0 46084565 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (1706835+2239488*t)=46084565+60466176*t by unfold Y; omega]
  exact liftAffine (z:=60466176) base (by decide) (by decide) t

theorem row73mod96P09 (t : Nat) :
    Path (X (19180243+25165824*t)) 13 (46084565+60466176*t) 8 20389 "OOEOOEOEEOOEO" := by
  have base : Path 57540731 13 46084565 8 20389 "OOEOOEOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (19180243+25165824*t)=57540731+75497472*t by unfold X; omega]
  exact liftAffine (z:=9216) base (by decide) (by decide) t

theorem row73mod96P10 (t : Nat) :
    Path (Y (19180243+25165824*t)) 16 (640064+839808*t) 4 41243 "OEEEEEEEOEEOEEEO" := by
  have base : Path 517866581 16 640064 4 41243 "OEEEEEEEOEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (19180243+25165824*t)=517866581+679477248*t by unfold Y; omega]
  exact liftAffine (z:=10368) base (by decide) (by decide) t

theorem row73mod96P11 (t : Nat) :
    Path (Y (149845+196608*t)) 9 (640064+839808*t) 4 133 "OOEOEEOEE" := by
  have base : Path 4045835 9 640064 4 133 "OOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (149845+196608*t)=4045835+5308416*t by unfold Y; omega]
  exact liftAffine (z:=10368) base (by decide) (by decide) t

theorem row73mod96 (t : Nat) (ih : Local (149845+196608*t)) :
    Transfer (149845+196608*t) := by
  intro hx
  have hi : (149845+196608*t)%2048=341 := by omega
  have step0 := (P53Three.meeting (row73mod96P00 t) (row73mod96P01 t)).mp hx
  have step1 := (P53Three.meeting (row73mod96P02 t) (row73mod96P03 t)).mp
    ((pay t ih hi 168577 221184 (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row73mod96P04 t) (row73mod96P05 t)).mp
    ((pay t ih hi 38360497 50331648 (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (row73mod96P06 t) (row73mod96P07 t)).mp
    ((pay t ih hi 61446099 80621568 (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (row73mod96P08 t) (row73mod96P09 t)).mp
    ((pay t ih hi 1706835 2239488 (by decide) (by decide) (by decide)) step3)
  exact (P53Three.meeting (row73mod96P10 t) (row73mod96P11 t)).mp
    ((pay t ih hi 19180243 25165824 (by decide) (by decide) (by decide)) step4)

theorem row25mod96P00 (t : Nat) :
    Path (X (51541+196608*t)) 15 (30962+118098*t) 8 68191 "OEOEOEOEOEEOOEO" := by
  have base : Path 154625 15 30962 8 68191 "OEOEOEOEOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (51541+196608*t)=154625+589824*t by unfold X; omega]
  exact liftAffine (z:=18) base (by decide) (by decide) t

theorem row25mod96P01 (t : Nat) :
    Path (X (57985+221184*t)) 12 (30962+118098*t) 6 5699 "OEEEOEOOOOEE" := by
  have base : Path 173957 12 30962 6 5699 "OEEEOEOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (57985+221184*t)=173957+663552*t by unfold X; omega]
  exact liftAffine (z:=162) base (by decide) (by decide) t

theorem row25mod96P02 (t : Nat) :
    Path (Y (57985+221184*t)) 12 (92882+354294*t) 5 227 "OOOOEOEEEEEE" := by
  have base : Path 1565615 12 92882 5 227 "OOOOEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (57985+221184*t)=1565615+5971968*t by unfold Y; omega]
  exact liftAffine (z:=1458) base (by decide) (by decide) t

theorem row25mod96P03 (t : Nat) :
    Path (X (824665+3145728*t)) 19 (92882+354294*t) 9 1235065 "OEEOEEEOEOEOEOOEOEO" := by
  have base : Path 2473997 19 92882 9 1235065 "OEEOEEEOEOEOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (824665+3145728*t)=2473997+9437184*t by unfold X; omega]
  exact liftAffine (z:=18) base (by decide) (by decide) t

theorem row25mod96P04 (t : Nat) :
    Path (Y (824665+3145728*t)) 0 (22265975+84934656*t) 0 0 "" := by
  have base : Path 22265975 0 22265975 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (824665+3145728*t)=22265975+84934656*t by unfold Y; omega]
  exact liftAffine (z:=84934656) base (by decide) (by decide) t

theorem row25mod96P05 (t : Nat) :
    Path (X (7421991+28311552*t)) 0 (22265975+84934656*t) 0 0 "" := by
  have base : Path 22265975 0 22265975 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show X (7421991+28311552*t)=22265975+84934656*t by unfold X; omega]
  exact liftAffine (z:=84934656) base (by decide) (by decide) t

theorem row25mod96P06 (t : Nat) :
    Path (Y (7421991+28311552*t)) 19 (278639+1062882*t) 6 20599 "OEOEEEOOOEEEEEOEEEE" := by
  have base : Path 200393777 19 278639 6 20599 "OEOEEEOOOEEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (7421991+28311552*t)=200393777+764411904*t by unfold Y; omega]
  exact liftAffine (z:=1458) base (by decide) (by decide) t

theorem row25mod96P07 (t : Nat) :
    Path (X (4831+18432*t)) 10 (278639+1062882*t) 9 21251 "OOOOOEOOOO" := by
  have base : Path 14495 10 278639 9 21251 "OOOOOEOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (4831+18432*t)=14495+55296*t by unfold X; omega]
  exact liftAffine (z:=54) base (by decide) (by decide) t

theorem row25mod96P08 (t : Nat) :
    Path (Y (4831+18432*t)) 0 (130457+497664*t) 0 0 "" := by
  have base : Path 130457 0 130457 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (4831+18432*t)=130457+497664*t by unfold Y; omega]
  exact liftAffine (z:=497664) base (by decide) (by decide) t

theorem row25mod96P09 (t : Nat) :
    Path (X (38653+147456*t)) 3 (130457+497664*t) 2 7 "OEO" := by
  have base : Path 115961 3 130457 2 7 "OEO" := by
    unfold Path
    decide +kernel
  rw [show X (38653+147456*t)=115961+442368*t by unfold X; omega]
  exact liftAffine (z:=55296) base (by decide) (by decide) t

theorem row25mod96P10 (t : Nat) :
    Path (Y (38653+147456*t)) 14 (15479+59049*t) 5 743 "OOEEEOOOEEEEEE" := by
  have base : Path 1043651 14 15479 5 743 "OOEEEOOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (38653+147456*t)=1043651+3981312*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row25mod96P11 (t : Nat) :
    Path (X (12883+49152*t)) 14 (15479+59049*t) 8 18725 "OOEOOEOOOEEEEO" := by
  have base : Path 38651 14 15479 8 18725 "OOEOOEOOOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (12883+49152*t)=38651+147456*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row25mod96P12 (t : Nat) :
    Path (Y (12883+49152*t)) 11 (13760+52488*t) 4 3739 "OEEEEEEOEOO" := by
  have base : Path 347861 11 13760 4 3739 "OEEEEEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (12883+49152*t)=347861+1327104*t by unfold Y; omega]
  exact liftAffine (z:=648) base (by decide) (by decide) t

theorem row25mod96P13 (t : Nat) :
    Path (Y (51541+196608*t)) 13 (13760+52488*t) 4 133 "OOEOEEOEEEEEE" := by
  have base : Path 1391627 13 13760 4 133 "OOEOEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (51541+196608*t)=1391627+5308416*t by unfold Y; omega]
  exact liftAffine (z:=648) base (by decide) (by decide) t

theorem row25mod96 (t : Nat) (ih : Local (51541+196608*t)) :
    Transfer (51541+196608*t) := by
  intro hx
  have hi : (51541+196608*t)%2048=341 := by omega
  have step0 := (P53Three.meeting (row25mod96P00 t) (row25mod96P01 t)).mp hx
  have step1 := (P53Three.meeting (row25mod96P02 t) (row25mod96P03 t)).mp
    ((pay t ih hi 57985 221184 (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row25mod96P04 t) (row25mod96P05 t)).mp
    ((pay t ih hi 824665 3145728 (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (row25mod96P06 t) (row25mod96P07 t)).mp
    ((pay t ih hi 7421991 28311552 (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (row25mod96P08 t) (row25mod96P09 t)).mp
    ((pay t ih hi 4831 18432 (by decide) (by decide) (by decide)) step3)
  have step5 := (P53Three.meeting (row25mod96P10 t) (row25mod96P11 t)).mp
    ((pay t ih hi 38653 147456 (by decide) (by decide) (by decide)) step4)
  exact (P53Three.meeting (row25mod96P12 t) (row25mod96P13 t)).mp
    ((pay t ih hi 12883 49152 (by decide) (by decide) (by decide)) step5)

theorem row57mod96P00 (t : Nat) :
    Path (X (117077+196608*t)) 15 (70328+118098*t) 8 68191 "OEOEOEOEOEEOOEO" := by
  have base : Path 351233 15 70328 8 68191 "OEOEOEOEOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (117077+196608*t)=351233+589824*t by unfold X; omega]
  exact liftAffine (z:=18) base (by decide) (by decide) t

theorem row57mod96P01 (t : Nat) :
    Path (X (131713+221184*t)) 12 (70328+118098*t) 6 5699 "OEEEOEOOOOEE" := by
  have base : Path 395141 12 70328 6 5699 "OEEEOEOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (131713+221184*t)=395141+663552*t by unfold X; omega]
  exact liftAffine (z:=162) base (by decide) (by decide) t

theorem row57mod96P02 (t : Nat) :
    Path (Y (131713+221184*t)) 12 (210980+354294*t) 5 227 "OOOOEOEEEEEE" := by
  have base : Path 3556271 12 210980 5 227 "OOOOEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (131713+221184*t)=3556271+5971968*t by unfold Y; omega]
  exact liftAffine (z:=1458) base (by decide) (by decide) t

theorem row57mod96P03 (t : Nat) :
    Path (X (5619729+9437184*t)) 19 (210980+354294*t) 8 1143211 "OEEEEOEEEOEOEOOEOEO" := by
  have base : Path 16859189 19 210980 8 1143211 "OEEEEOEEEOEOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (5619729+9437184*t)=16859189+28311552*t by unfold X; omega]
  exact liftAffine (z:=54) base (by decide) (by decide) t

theorem row57mod96P04 (t : Nat) :
    Path (Y (5619729+9437184*t)) 20 (8544602+14348907*t) 10 207305 "OOOOOEEOOOOEEEEEEOEE" := by
  have base : Path 151732703 20 8544602 10 207305 "OOOOOEEOOOOEEEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (5619729+9437184*t)=151732703+254803968*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row57mod96P05 (t : Nat) :
    Path (X (2667175+4478976*t)) 11 (8544602+14348907*t) 7 5347 "OOOEEOEOOEO" := by
  have base : Path 8001527 11 8544602 7 5347 "OOOEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (2667175+4478976*t)=8001527+13436928*t by unfold X; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row57mod96P06 (t : Nat) :
    Path (Y (2667175+4478976*t)) 11 (949400+1594323*t) 3 85 "OEOEEEOEEEE" := by
  have base : Path 72013745 11 949400 3 85 "OEOEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2667175+4478976*t)=72013745+120932352*t by unfold Y; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) t

theorem row57mod96P07 (t : Nat) :
    Path (X (8429541+14155776*t)) 19 (949400+1594323*t) 9 3021325 "OEOEEEOEEEEOOEEOOOO" := by
  have base : Path 25288625 19 949400 9 3021325 "OEOEEEOEEEEOOEEOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (8429541+14155776*t)=25288625+42467328*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row57mod96P08 (t : Nat) :
    Path (Y (8429541+14155776*t)) 17 (140651+236196*t) 4 85 "OOEOOEEEEEEEEEEEE" := by
  have base : Path 227597627 17 140651 4 85 "OOEOOEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (8429541+14155776*t)=227597627+382205952*t by unfold Y; omega]
  exact liftAffine (z:=2916) base (by decide) (by decide) t

theorem row57mod96P09 (t : Nat) :
    Path (X (296349+497664*t)) 9 (140651+236196*t) 4 343 "OEOOEEEEO" := by
  have base : Path 889049 9 140651 4 343 "OEOOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (296349+497664*t)=889049+1492992*t by unfold X; omega]
  exact liftAffine (z:=2916) base (by decide) (by decide) t

theorem row57mod96P10 (t : Nat) :
    Path (Y (296349+497664*t)) 10 (632927+1062882*t) 4 365 "OOEEEEOOEE" := by
  have base : Path 8001443 10 632927 4 365 "OOEEEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (296349+497664*t)=8001443+13436928*t by unfold Y; omega]
  exact liftAffine (z:=13122) base (by decide) (by decide) t

theorem row57mod96P11 (t : Nat) :
    Path (X (234151+393216*t)) 16 (632927+1062882*t) 10 238577 "OOOEEOEOOEOEOOEO" := by
  have base : Path 702455 16 632927 10 238577 "OOOEEOEOOEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (234151+393216*t)=702455+1179648*t by unfold X; omega]
  exact liftAffine (z:=18) base (by decide) (by decide) t

theorem row57mod96P12 (t : Nat) :
    Path (Y (234151+393216*t)) 14 (31256+52488*t) 4 8447 "OEOEEEOEEEEEEO" := by
  have base : Path 6322097 14 31256 4 8447 "OEOEEEOEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (234151+393216*t)=6322097+10616832*t by unfold Y; omega]
  exact liftAffine (z:=648) base (by decide) (by decide) t

theorem row57mod96P13 (t : Nat) :
    Path (Y (117077+196608*t)) 13 (31256+52488*t) 4 133 "OOEOEEOEEEEEE" := by
  have base : Path 3161099 13 31256 4 133 "OOEOEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (117077+196608*t)=3161099+5308416*t by unfold Y; omega]
  exact liftAffine (z:=648) base (by decide) (by decide) t

theorem row57mod96 (t : Nat) (ih : Local (117077+196608*t)) :
    Transfer (117077+196608*t) := by
  intro hx
  have hi : (117077+196608*t)%2048=341 := by omega
  have step0 := (P53Three.meeting (row57mod96P00 t) (row57mod96P01 t)).mp hx
  have step1 := (P53Three.meeting (row57mod96P02 t) (row57mod96P03 t)).mp
    ((pay t ih hi 131713 221184 (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row57mod96P04 t) (row57mod96P05 t)).mp
    ((pay t ih hi 5619729 9437184 (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (row57mod96P06 t) (row57mod96P07 t)).mp
    ((pay t ih hi 2667175 4478976 (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (row57mod96P08 t) (row57mod96P09 t)).mp
    ((pay t ih hi 8429541 14155776 (by decide) (by decide) (by decide)) step3)
  have step5 := (P53Three.meeting (row57mod96P10 t) (row57mod96P11 t)).mp
    ((pay t ih hi 296349 497664 (by decide) (by decide) (by decide)) step4)
  exact (P53Three.meeting (row57mod96P12 t) (row57mod96P13 t)).mp
    ((pay t ih hi 234151 393216 (by decide) (by decide) (by decide)) step5)

theorem row89mod288P00 (t : Nat) :
    Path (X (182613+589824*t)) 15 (109694+354294*t) 8 68191 "OEOEOEOEOEEOOEO" := by
  have base : Path 547841 15 109694 8 68191 "OEOEOEOEOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (182613+589824*t)=547841+1769472*t by unfold X; omega]
  exact liftAffine (z:=54) base (by decide) (by decide) t

theorem row89mod288P01 (t : Nat) :
    Path (X (205441+663552*t)) 12 (109694+354294*t) 6 5699 "OEEEOEOOOOEE" := by
  have base : Path 616325 12 109694 6 5699 "OEEEOEOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (205441+663552*t)=616325+1990656*t by unfold X; omega]
  exact liftAffine (z:=486) base (by decide) (by decide) t

theorem row89mod288P02 (t : Nat) :
    Path (Y (205441+663552*t)) 12 (329078+1062882*t) 5 227 "OOOOEOEEEEEE" := by
  have base : Path 5546927 12 329078 5 227 "OOOOEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (205441+663552*t)=5546927+17915904*t by unfold Y; omega]
  exact liftAffine (z:=4374) base (by decide) (by decide) t

theorem row89mod288P03 (t : Nat) :
    Path (X (8765457+28311552*t)) 19 (329078+1062882*t) 8 1143211 "OEEEEOEEEOEOEOOEOEO" := by
  have base : Path 26296373 19 329078 8 1143211 "OEEEEOEEEOEOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (8765457+28311552*t)=26296373+84934656*t by unfold X; omega]
  exact liftAffine (z:=162) base (by decide) (by decide) t

theorem row89mod288P04 (t : Nat) :
    Path (Y (8765457+28311552*t)) 20 (13327571+43046721*t) 10 207305 "OOOOOEEOOOOEEEEEEOEE" := by
  have base : Path 236667359 20 13327571 10 207305 "OOOOOEEOOOOEEEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (8765457+28311552*t)=236667359+764411904*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row89mod288P05 (t : Nat) :
    Path (X (4160167+13436928*t)) 11 (13327571+43046721*t) 7 5347 "OOOEEOEOOEO" := by
  have base : Path 12480503 11 13327571 7 5347 "OOOEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (4160167+13436928*t)=12480503+40310784*t by unfold X; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem row89mod288P06 (t : Nat) :
    Path (Y (4160167+13436928*t)) 11 (1480841+4782969*t) 3 85 "OEOEEEOEEEE" := by
  have base : Path 112324529 11 1480841 3 85 "OEOEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (4160167+13436928*t)=112324529+362797056*t by unfold Y; omega]
  exact liftAffine (z:=177147) base (by decide) (by decide) t

theorem row89mod288P07 (t : Nat) :
    Path (X (17119+55296*t)) 11 (1480841+4782969*t) 10 64777 "OOOOOEOOOOO" := by
  have base : Path 51359 11 1480841 10 64777 "OOOOOEOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (17119+55296*t)=51359+165888*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row89mod288P08 (t : Nat) :
    Path (Y (17119+55296*t)) 0 (462233+1492992*t) 0 0 "" := by
  have base : Path 462233 0 462233 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (17119+55296*t)=462233+1492992*t by unfold Y; omega]
  exact liftAffine (z:=1492992) base (by decide) (by decide) t

theorem row89mod288P09 (t : Nat) :
    Path (X (136957+442368*t)) 3 (462233+1492992*t) 2 7 "OEO" := by
  have base : Path 410873 3 462233 2 7 "OEO" := by
    unfold Path
    decide +kernel
  rw [show X (136957+442368*t)=410873+1327104*t by unfold X; omega]
  exact liftAffine (z:=165888) base (by decide) (by decide) t

theorem row89mod288P10 (t : Nat) :
    Path (Y (136957+442368*t)) 14 (54845+177147*t) 5 743 "OOEEEOOOEEEEEE" := by
  have base : Path 3697859 14 54845 5 743 "OOEEEOOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (136957+442368*t)=3697859+11943936*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row89mod288P11 (t : Nat) :
    Path (X (45651+147456*t)) 14 (54845+177147*t) 8 18725 "OOEOOEOOOEEEEO" := by
  have base : Path 136955 14 54845 8 18725 "OOEOOEOOOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (45651+147456*t)=136955+442368*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row89mod288P12 (t : Nat) :
    Path (Y (45651+147456*t)) 11 (48752+157464*t) 4 3739 "OEEEEEEOEOO" := by
  have base : Path 1232597 11 48752 4 3739 "OEEEEEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (45651+147456*t)=1232597+3981312*t by unfold Y; omega]
  exact liftAffine (z:=1944) base (by decide) (by decide) t

theorem row89mod288P13 (t : Nat) :
    Path (Y (182613+589824*t)) 13 (48752+157464*t) 4 133 "OOEOEEOEEEEEE" := by
  have base : Path 4930571 13 48752 4 133 "OOEOEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (182613+589824*t)=4930571+15925248*t by unfold Y; omega]
  exact liftAffine (z:=1944) base (by decide) (by decide) t

theorem row89mod288 (t : Nat) (ih : Local (182613+589824*t)) :
    Transfer (182613+589824*t) := by
  intro hx
  have hi : (182613+589824*t)%2048=341 := by omega
  have step0 := (P53Three.meeting (row89mod288P00 t) (row89mod288P01 t)).mp hx
  have step1 := (P53Three.meeting (row89mod288P02 t) (row89mod288P03 t)).mp
    ((pay t ih hi 205441 663552 (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row89mod288P04 t) (row89mod288P05 t)).mp
    ((pay t ih hi 8765457 28311552 (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (row89mod288P06 t) (row89mod288P07 t)).mp
    ((pay t ih hi 4160167 13436928 (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (row89mod288P08 t) (row89mod288P09 t)).mp
    ((pay t ih hi 17119 55296 (by decide) (by decide) (by decide)) step3)
  have step5 := (P53Three.meeting (row89mod288P10 t) (row89mod288P11 t)).mp
    ((pay t ih hi 136957 442368 (by decide) (by decide) (by decide)) step4)
  exact (P53Three.meeting (row89mod288P12 t) (row89mod288P13 t)).mp
    ((pay t ih hi 45651 147456 (by decide) (by decide) (by decide)) step5)

theorem row185mod288P00 (t : Nat) :
    Path (X (379221+589824*t)) 15 (227792+354294*t) 8 68191 "OEOEOEOEOEEOOEO" := by
  have base : Path 1137665 15 227792 8 68191 "OEOEOEOEOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (379221+589824*t)=1137665+1769472*t by unfold X; omega]
  exact liftAffine (z:=54) base (by decide) (by decide) t

theorem row185mod288P01 (t : Nat) :
    Path (X (426625+663552*t)) 12 (227792+354294*t) 6 5699 "OEEEOEOOOOEE" := by
  have base : Path 1279877 12 227792 6 5699 "OEEEOEOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (426625+663552*t)=1279877+1990656*t by unfold X; omega]
  exact liftAffine (z:=486) base (by decide) (by decide) t

theorem row185mod288P02 (t : Nat) :
    Path (Y (426625+663552*t)) 12 (683372+1062882*t) 5 227 "OOOOEOEEEEEE" := by
  have base : Path 11518895 12 683372 5 227 "OOOOEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (426625+663552*t)=11518895+17915904*t by unfold Y; omega]
  exact liftAffine (z:=4374) base (by decide) (by decide) t

theorem row185mod288P03 (t : Nat) :
    Path (X (18202641+28311552*t)) 19 (683372+1062882*t) 8 1143211 "OEEEEOEEEOEOEOOEOEO" := by
  have base : Path 54607925 19 683372 8 1143211 "OEEEEOEEEOEOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (18202641+28311552*t)=54607925+84934656*t by unfold X; omega]
  exact liftAffine (z:=162) base (by decide) (by decide) t

theorem row185mod288P04 (t : Nat) :
    Path (Y (18202641+28311552*t)) 20 (27676478+43046721*t) 10 207305 "OOOOOEEOOOOEEEEEEOEE" := by
  have base : Path 491471327 20 27676478 10 207305 "OOOOOEEOOOOEEEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (18202641+28311552*t)=491471327+764411904*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row185mod288P05 (t : Nat) :
    Path (X (8639143+13436928*t)) 11 (27676478+43046721*t) 7 5347 "OOOEEOEOOEO" := by
  have base : Path 25917431 11 27676478 7 5347 "OOOEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (8639143+13436928*t)=25917431+40310784*t by unfold X; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem row185mod288P06 (t : Nat) :
    Path (Y (8639143+13436928*t)) 11 (3075164+4782969*t) 3 85 "OEOEEEOEEEE" := by
  have base : Path 233256881 11 3075164 3 85 "OEOEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (8639143+13436928*t)=233256881+362797056*t by unfold Y; omega]
  exact liftAffine (z:=177147) base (by decide) (by decide) t

theorem row185mod288P07 (t : Nat) :
    Path (X (35551+55296*t)) 11 (3075164+4782969*t) 10 64777 "OOOOOEOOOOO" := by
  have base : Path 106655 11 3075164 10 64777 "OOOOOEOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (35551+55296*t)=106655+165888*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row185mod288P08 (t : Nat) :
    Path (Y (35551+55296*t)) 0 (959897+1492992*t) 0 0 "" := by
  have base : Path 959897 0 959897 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (35551+55296*t)=959897+1492992*t by unfold Y; omega]
  exact liftAffine (z:=1492992) base (by decide) (by decide) t

theorem row185mod288P09 (t : Nat) :
    Path (X (284413+442368*t)) 3 (959897+1492992*t) 2 7 "OEO" := by
  have base : Path 853241 3 959897 2 7 "OEO" := by
    unfold Path
    decide +kernel
  rw [show X (284413+442368*t)=853241+1327104*t by unfold X; omega]
  exact liftAffine (z:=165888) base (by decide) (by decide) t

theorem row185mod288P10 (t : Nat) :
    Path (Y (284413+442368*t)) 14 (113894+177147*t) 5 743 "OOEEEOOOEEEEEE" := by
  have base : Path 7679171 14 113894 5 743 "OOEEEOOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (284413+442368*t)=7679171+11943936*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row185mod288P11 (t : Nat) :
    Path (X (94803+147456*t)) 14 (113894+177147*t) 8 18725 "OOEOOEOOOEEEEO" := by
  have base : Path 284411 14 113894 8 18725 "OOEOOEOOOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (94803+147456*t)=284411+442368*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row185mod288P12 (t : Nat) :
    Path (Y (94803+147456*t)) 11 (101240+157464*t) 4 3739 "OEEEEEEOEOO" := by
  have base : Path 2559701 11 101240 4 3739 "OEEEEEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (94803+147456*t)=2559701+3981312*t by unfold Y; omega]
  exact liftAffine (z:=1944) base (by decide) (by decide) t

theorem row185mod288P13 (t : Nat) :
    Path (Y (379221+589824*t)) 13 (101240+157464*t) 4 133 "OOEOEEOEEEEEE" := by
  have base : Path 10238987 13 101240 4 133 "OOEOEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (379221+589824*t)=10238987+15925248*t by unfold Y; omega]
  exact liftAffine (z:=1944) base (by decide) (by decide) t

theorem row185mod288 (t : Nat) (ih : Local (379221+589824*t)) :
    Transfer (379221+589824*t) := by
  intro hx
  have hi : (379221+589824*t)%2048=341 := by omega
  have step0 := (P53Three.meeting (row185mod288P00 t) (row185mod288P01 t)).mp hx
  have step1 := (P53Three.meeting (row185mod288P02 t) (row185mod288P03 t)).mp
    ((pay t ih hi 426625 663552 (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row185mod288P04 t) (row185mod288P05 t)).mp
    ((pay t ih hi 18202641 28311552 (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (row185mod288P06 t) (row185mod288P07 t)).mp
    ((pay t ih hi 8639143 13436928 (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (row185mod288P08 t) (row185mod288P09 t)).mp
    ((pay t ih hi 35551 55296 (by decide) (by decide) (by decide)) step3)
  have step5 := (P53Three.meeting (row185mod288P10 t) (row185mod288P11 t)).mp
    ((pay t ih hi 284413 442368 (by decide) (by decide) (by decide)) step4)
  exact (P53Three.meeting (row185mod288P12 t) (row185mod288P13 t)).mp
    ((pay t ih hi 94803 147456 (by decide) (by decide) (by decide)) step5)

theorem row281mod288P00 (t : Nat) :
    Path (X (575829+589824*t)) 0 (1727489+1769472*t) 0 0 "" := by
  have base : Path 1727489 0 1727489 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show X (575829+589824*t)=1727489+1769472*t by unfold X; omega]
  exact liftAffine (z:=1769472) base (by decide) (by decide) t

theorem row281mod288P01 (t : Nat) :
    Path (X (1535545+1572864*t)) 3 (1727489+1769472*t) 1 1 "OEE" := by
  have base : Path 4606637 3 1727489 1 1 "OEE" := by
    unfold Path
    decide +kernel
  rw [show X (1535545+1572864*t)=4606637+4718592*t by unfold X; omega]
  exact liftAffine (z:=589824) base (by decide) (by decide) t

theorem row281mod288P02 (t : Nat) :
    Path (Y (1535545+1572864*t)) 12 (2459648+2519424*t) 5 2603 "OOOEEEEOEEEO" := by
  have base : Path 41459735 12 2459648 5 2603 "OOOEEEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1535545+1572864*t)=41459735+42467328*t by unfold Y; omega]
  exact liftAffine (z:=10368) base (by decide) (by decide) t

theorem row281mod288P03 (t : Nat) :
    Path (Y (575829+589824*t)) 9 (2459648+2519424*t) 4 133 "OOEOEEOEE" := by
  have base : Path 15547403 9 2459648 4 133 "OOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (575829+589824*t)=15547403+15925248*t by unfold Y; omega]
  exact liftAffine (z:=31104) base (by decide) (by decide) t

theorem row281mod288 (t : Nat) (ih : Local (575829+589824*t)) :
    Transfer (575829+589824*t) := by
  intro hx
  have hi : (575829+589824*t)%2048=341 := by omega
  have step0 := (P53Three.meeting (row281mod288P00 t) (row281mod288P01 t)).mp hx
  exact (P53Three.meeting (row281mod288P02 t) (row281mod288P03 t)).mp
    ((pay t ih hi 1535545 1572864 (by decide) (by decide) (by decide)) step0)


end P53Phase341
