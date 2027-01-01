import P53M32Sources

namespace P53M32

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Three (U)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem row291P00 (t : Nat) :
    Path (X (291+576*t)) 6 (1109+2187*t) 4 101 "OOEOEO" := by
  have base : Path 875 6 1109 4 101 "OOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (291+576*t)=875+1728*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row291P01 (t : Nat) :
    Path (X (28017+55296*t)) 11 (1109+2187*t) 3 1801 "OEEEEEEEOEO" := by
  have base : Path 84053 11 1109 3 1801 "OEEEEEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (28017+55296*t)=84053+165888*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row291P02 (t : Nat) :
    Path (Y (28017+55296*t)) 11 (7270408+14348907*t) 9 19427 "OOOOOOOOEOE" := by
  have base : Path 756479 11 7270408 9 19427 "OOOOOOOOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (28017+55296*t)=756479+1492992*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row291P03 (t : Nat) :
    Path (X (398473+786432*t)) 18 (7270408+14348907*t) 13 6639769 "OEEOOEOOOOOOOOOEOE" := by
  have base : Path 1195421 18 7270408 13 6639769 "OEEOOEOOOOOOOOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (398473+786432*t)=1195421+2359296*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row291P04 (t : Nat) :
    Path (Y (398473+786432*t)) 18 (89758+177147*t) 7 45235 "OOOEOEEEOEEEEOOEEE" := by
  have base : Path 10758791 18 89758 7 45235 "OOOEOEEEOEEEEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (398473+786432*t)=10758791+21233664*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row291P05 (t : Nat) :
    Path (X (796939+1572864*t)) 19 (89758+177147*t) 9 551927 "OOEEEEOEOEEOOOOOEEE" := by
  have base : Path 2390819 19 89758 9 551927 "OOEEEEOEOEEOOOOOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (796939+1572864*t)=2390819+4718592*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row291P06 (t : Nat) :
    Path (Y (796939+1572864*t)) 19 (9973+19683*t) 5 2585 "OEEOOOEEEEEOEEEEEEE" := by
  have base : Path 21517373 19 9973 5 2585 "OEEOOOEEEEEOEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (796939+1572864*t)=21517373+42467328*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row291P07 (t : Nat) :
    Path (X (149413+294912*t)) 15 (9973+19683*t) 6 27575 "OEOEEEEOEEOOEOE" := by
  have base : Path 448241 15 9973 6 27575 "OEOEEEEOEEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (149413+294912*t)=448241+884736*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row291P08 (t : Nat) :
    Path (Y (149413+294912*t)) 15 (89750+177147*t) 6 17341 "OOEOOEOEEEEEEEO" := by
  have base : Path 4034171 15 89750 6 17341 "OOEOOEOEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (149413+294912*t)=4034171+7962624*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row291P09 (t : Nat) :
    Path (X (1792953+3538944*t)) 17 (89750+177147*t) 7 142993 "OEEOEOEEEOOEEEOEO" := by
  have base : Path 5378861 17 89750 7 142993 "OEEOEOEEEOOEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1792953+3538944*t)=5378861+10616832*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row291P10 (t : Nat) :
    Path (Y (1792953+3538944*t)) 17 (89749+177147*t) 5 11435 "OOOEEEEEEEOEEOEEE" := by
  have base : Path 48409751 17 89749 5 11435 "OOOEEEEEEEOEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1792953+3538944*t)=48409751+95551488*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row291P11 (t : Nat) :
    Path (X (99607+196608*t)) 16 (89749+177147*t) 9 57355 "OOOEOEOOOEEEOEOE" := by
  have base : Path 298823 16 89749 9 57355 "OOOEOEOOOEEEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (99607+196608*t)=298823+589824*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row291P12 (t : Nat) :
    Path (Y (99607+196608*t)) 16 (269246+531441*t) 8 93407 "OEOEOEOOEEEOEOEO" := by
  have base : Path 2689409 16 269246 8 93407 "OEOEOEOOEEEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (99607+196608*t)=2689409+5308416*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row291P13 (t : Nat) :
    Path (X (896469+1769472*t)) 16 (269246+531441*t) 8 93407 "OEOEOEOOEEEOEOEO" := by
  have base : Path 2689409 16 269246 8 93407 "OEOEOEOOEEEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (896469+1769472*t)=2689409+5308416*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row291P14 (t : Nat) :
    Path (Y (896469+1769472*t)) 16 (807734+1594323*t) 7 13703 "OOEOEEOOOEEEEOEE" := by
  have base : Path 24204683 16 807734 7 13703 "OOEOEEOOOEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (896469+1769472*t)=24204683+47775744*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row291P15 (t : Nat) :
    Path (X (2017053+3981312*t)) 14 (807734+1594323*t) 7 24749 "OEOOEEEOEOEOEO" := by
  have base : Path 6051161 14 807734 7 24749 "OEOOEEEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (2017053+3981312*t)=6051161+11943936*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row291P16 (t : Nat) :
    Path (Y (2017053+3981312*t)) 14 (807733+1594323*t) 5 7879 "OOEEEEOEEEOEOE" := by
  have base : Path 54460451 14 807733 5 7879 "OOEEEEOEEEOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (2017053+3981312*t)=54460451+107495424*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row291P17 (t : Nat) :
    Path (X (896467+1769472*t)) 16 (807733+1594323*t) 9 70639 "OOEOOEOEOEOEOEOE" := by
  have base : Path 2689403 16 807733 9 70639 "OOEOOEOEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (896467+1769472*t)=2689403+5308416*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row291P18 (t : Nat) :
    Path (Y (896467+1769472*t)) 16 (1108+2187*t) 1 1 "OEEEEEEEEEEEEEEE" := by
  have base : Path 24204629 16 1108 1 1 "OEEEEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (896467+1769472*t)=24204629+47775744*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row291P19 (t : Nat) :
    Path (Y (291+576*t)) 6 (1108+2187*t) 2 19 "OEEEOE" := by
  have base : Path 7877 6 1108 2 19 "OEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (291+576*t)=7877+15552*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row291 (leaves : Leaves) (t : Nat) : Transfer (291+576*t) := by
  intro hx
  have step0 := (P53Three.meeting (row291P00 t) (row291P01 t)).mp hx
  have step1 := (P53Three.meeting (row291P02 t) (row291P03 t)).mp
    ((pay leaves 28017 55296 t (by decide)) step0)
  have step2 := (P53Three.meeting (row291P04 t) (row291P05 t)).mp
    ((pay leaves 398473 786432 t (by decide)) step1)
  have step3 := (P53Three.meeting (row291P06 t) (row291P07 t)).mp
    ((pay leaves 796939 1572864 t (by decide)) step2)
  have step4 := (P53Three.meeting (row291P08 t) (row291P09 t)).mp
    ((pay leaves 149413 294912 t (by decide)) step3)
  have step5 := (P53Three.meeting (row291P10 t) (row291P11 t)).mp
    ((pay leaves 1792953 3538944 t (by decide)) step4)
  have step6 := (P53Three.meeting (row291P12 t) (row291P13 t)).mp
    ((pay leaves 99607 196608 t (by decide)) step5)
  have step7 := (P53Three.meeting (row291P14 t) (row291P15 t)).mp
    ((pay leaves 896469 1769472 t (by decide)) step6)
  have step8 := (P53Three.meeting (row291P16 t) (row291P17 t)).mp
    ((pay leaves 2017053 3981312 t (by decide)) step7)
  exact (P53Three.meeting (row291P18 t) (row291P19 t)).mp
    ((pay leaves 896467 1769472 t (by decide)) step8)

theorem row355P00 (t : Nat) :
    Path (X (355+576*t)) 6 (1352+2187*t) 4 101 "OOEOEO" := by
  have base : Path 1067 6 1352 4 101 "OOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (355+576*t)=1067+1728*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row355P01 (t : Nat) :
    Path (X (1897+3072*t)) 10 (1352+2187*t) 5 1049 "OEEOOOEEEO" := by
  have base : Path 5693 10 1352 5 1049 "OEEOOOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (1897+3072*t)=5693+9216*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row355P02 (t : Nat) :
    Path (Y (1897+3072*t)) 10 (36479+59049*t) 6 1265 "OOOEOOEEEO" := by
  have base : Path 51239 10 36479 6 1265 "OOOEOOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1897+3072*t)=51239+82944*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row355P03 (t : Nat) :
    Path (X (15181+24576*t)) 13 (36479+59049*t) 8 15223 "OEOOOOEOOEEEO" := by
  have base : Path 45545 13 36479 8 15223 "OEOOOOEOOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (15181+24576*t)=45545+73728*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row355P04 (t : Nat) :
    Path (Y (15181+24576*t)) 13 (36478+59049*t) 6 5573 "OOEEOEEOEOEOE" := by
  have base : Path 409907 13 36478 6 5573 "OOEEOEEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (15181+24576*t)=409907+663552*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row355P05 (t : Nat) :
    Path (X (409905+663552*t)) 13 (36478+59049*t) 5 6545 "OEEEEEOOEOEOE" := by
  have base : Path 1229717 13 36478 5 6545 "OEEEEEOOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (409905+663552*t)=1229717+1990656*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row355P06 (t : Nat) :
    Path (Y (409905+663552*t)) 13 (26591888+43046721*t) 9 29731 "OOOOOOEEEOOEO" := by
  have base : Path 11067455 13 26591888 9 29731 "OOOOOOEEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (409905+663552*t)=11067455+17915904*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row355P07 (t : Nat) :
    Path (X (5829769+9437184*t)) 20 (26591888+43046721*t) 13 7958681 "OEEOOEOOOOOOOEEEOOEO" := by
  have base : Path 17489309 20 26591888 13 7958681 "OEEOOEOOOOOOOEEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (5829769+9437184*t)=17489309+28311552*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row355P08 (t : Nat) :
    Path (Y (5829769+9437184*t)) 20 (328295+531441*t) 7 184499 "OOOEOEEEOEEEEEOEEOEE" := by
  have base : Path 157403783 20 328295 7 184499 "OOOEOEEEOEEEEEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (5829769+9437184*t)=157403783+254803968*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row355P09 (t : Nat) :
    Path (X (2914873+4718592*t)) 19 (328295+531441*t) 9 753817 "OEEOEOEOEOOEEEOEOEO" := by
  have base : Path 8744621 19 328295 9 753817 "OEEOEOEOEOOEEEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (2914873+4718592*t)=8744621+14155776*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row355P10 (t : Nat) :
    Path (Y (2914873+4718592*t)) 19 (984881+1594323*t) 8 151177 "OOOEEEEOEEOOEOEEOEE" := by
  have base : Path 78701591 19 984881 8 151177 "OOOEEEEOEEOOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2914873+4718592*t)=78701591+127401984*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row355P11 (t : Nat) :
    Path (X (2459421+3981312*t)) 14 (984881+1594323*t) 7 24749 "OEOOEEEOEOEOEO" := by
  have base : Path 7378265 14 984881 7 24749 "OEOOEEEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (2459421+3981312*t)=7378265+11943936*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row355P12 (t : Nat) :
    Path (Y (2459421+3981312*t)) 14 (984880+1594323*t) 5 7879 "OOEEEEOEEEOEOE" := by
  have base : Path 66404387 14 984880 5 7879 "OOEEEEOEEEOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (2459421+3981312*t)=66404387+107495424*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row355P13 (t : Nat) :
    Path (X (1093075+1769472*t)) 16 (984880+1594323*t) 9 70639 "OOEOOEOEOEOEOEOE" := by
  have base : Path 3279227 16 984880 9 70639 "OOEOOEOEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (1093075+1769472*t)=3279227+5308416*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row355P14 (t : Nat) :
    Path (Y (1093075+1769472*t)) 16 (1351+2187*t) 1 1 "OEEEEEEEEEEEEEEE" := by
  have base : Path 29513045 16 1351 1 1 "OEEEEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1093075+1769472*t)=29513045+47775744*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row355P15 (t : Nat) :
    Path (Y (355+576*t)) 6 (1351+2187*t) 2 19 "OEEEOE" := by
  have base : Path 9605 6 1351 2 19 "OEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (355+576*t)=9605+15552*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row355 (leaves : Leaves) (t : Nat) : Transfer (355+576*t) := by
  intro hx
  have step0 := (P53Three.meeting (row355P00 t) (row355P01 t)).mp hx
  have step1 := (P53Three.meeting (row355P02 t) (row355P03 t)).mp
    ((pay leaves 1897 3072 t (by decide)) step0)
  have step2 := (P53Three.meeting (row355P04 t) (row355P05 t)).mp
    ((pay leaves 15181 24576 t (by decide)) step1)
  have step3 := (P53Three.meeting (row355P06 t) (row355P07 t)).mp
    ((pay leaves 409905 663552 t (by decide)) step2)
  have step4 := (P53Three.meeting (row355P08 t) (row355P09 t)).mp
    ((pay leaves 5829769 9437184 t (by decide)) step3)
  have step5 := (P53Three.meeting (row355P10 t) (row355P11 t)).mp
    ((pay leaves 2914873 4718592 t (by decide)) step4)
  have step6 := (P53Three.meeting (row355P12 t) (row355P13 t)).mp
    ((pay leaves 2459421 3981312 t (by decide)) step5)
  exact (P53Three.meeting (row355P14 t) (row355P15 t)).mp
    ((pay leaves 1093075 1769472 t (by decide)) step6)


end P53M32
