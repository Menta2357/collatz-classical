import P53M32Sources

namespace P53M32

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Three (U)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem row483P00 (t : Nat) :
    Path (X (483+576*t)) 6 (1838+2187*t) 4 101 "OOEOEO" := by
  have base : Path 1451 6 1838 4 101 "OOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (483+576*t)=1451+1728*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row483P01 (t : Nat) :
    Path (X (10321+12288*t)) 12 (1838+2187*t) 5 3953 "OEEEEOOOEEEO" := by
  have base : Path 30965 12 1838 5 3953 "OEEEEOOOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (10321+12288*t)=30965+36864*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row483P02 (t : Nat) :
    Path (Y (10321+12288*t)) 12 (4017640+4782969*t) 10 64777 "OOOOOEOOOOOE" := by
  have base : Path 278687 12 4017640 10 64777 "OOOOOEOOOOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (10321+12288*t)=278687+331776*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row483P03 (t : Nat) :
    Path (X (185791+221184*t)) 13 (4017640+4782969*t) 10 70505 "OOOOOOEEOOOOE" := by
  have base : Path 557375 13 4017640 10 70505 "OOOOOOEEOOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (185791+221184*t)=557375+663552*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row483P04 (t : Nat) :
    Path (Y (185791+221184*t)) 13 (12052907+14348907*t) 9 65653 "OEOOEOEOOEOOO" := by
  have base : Path 5016377 13 12052907 9 65653 "OEOOEOEOOEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (185791+221184*t)=5016377+5971968*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row483P05 (t : Nat) :
    Path (X (2972667+3538944*t)) 17 (12052907+14348907*t) 11 1148863 "OOEEOEOOEOEOOEOOO" := by
  have base : Path 8918003 17 12052907 11 1148863 "OOEEOEOOEOEOOEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (2972667+3538944*t)=8918003+10616832*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row483P06 (t : Nat) :
    Path (Y (2972667+3538944*t)) 17 (49601+59049*t) 4 77923 "OEEOEEEEEEEEOEEEO" := by
  have base : Path 80262029 17 49601 4 77923 "OEEOEEEEEEEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (2972667+3538944*t)=80262029+95551488*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row483P07 (t : Nat) :
    Path (X (23223+27648*t)) 10 (49601+59049*t) 6 1265 "OOOEOOEEEO" := by
  have base : Path 69671 10 49601 6 1265 "OOOEOOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (23223+27648*t)=69671+82944*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row483P08 (t : Nat) :
    Path (Y (23223+27648*t)) 10 (446401+531441*t) 6 1735 "OEOEOOOEOE" := by
  have base : Path 627041 10 446401 6 1735 "OEOEOOOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (23223+27648*t)=627041+746496*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row483P09 (t : Nat) :
    Path (X (123859+147456*t)) 14 (446401+531441*t) 9 44527 "OOEOOEOEOOOEOE" := by
  have base : Path 371579 14 446401 9 44527 "OOEOOEOEOOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (123859+147456*t)=371579+442368*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row483P10 (t : Nat) :
    Path (Y (123859+147456*t)) 14 (16534+19683*t) 4 11803 "OEEEEEEEEOOEOE" := by
  have base : Path 3344213 14 16534 4 11803 "OEEEEEEEEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (123859+147456*t)=3344213+3981312*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row483P11 (t : Nat) :
    Path (X (247717+294912*t)) 15 (16534+19683*t) 6 27575 "OEOEEEEOEEOOEOE" := by
  have base : Path 743153 15 16534 6 27575 "OEOEEEEOEEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (247717+294912*t)=743153+884736*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row483P12 (t : Nat) :
    Path (Y (247717+294912*t)) 15 (148799+177147*t) 6 17341 "OOEOOEOEEEEEEEO" := by
  have base : Path 6688379 15 148799 6 17341 "OOEOOEOEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (247717+294912*t)=6688379+7962624*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row483P13 (t : Nat) :
    Path (X (1114725+1327104*t)) 14 (148799+177147*t) 6 17783 "OEOEEEOOEEEOEO" := by
  have base : Path 3344177 14 148799 6 17783 "OEOEEEOOEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1114725+1327104*t)=3344177+3981312*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row483P14 (t : Nat) :
    Path (Y (1114725+1327104*t)) 14 (12052633+14348907*t) 8 18277 "OOEOOEEOOOEEOE" := by
  have base : Path 30097595 14 12052633 8 18277 "OOEOOEEOOOEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (1114725+1327104*t)=30097595+35831808*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row483P15 (t : Nat) :
    Path (X (5945203+7077888*t)) 18 (12052633+14348907*t) 11 443335 "OOEOOOEOOEEOOOEEOE" := by
  have base : Path 17835611 18 12052633 11 443335 "OOEOOOEOOEEOOOEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (5945203+7077888*t)=17835611+21233664*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row483P16 (t : Nat) :
    Path (Y (5945203+7077888*t)) 18 (148798+177147*t) 5 21169 "OEEEEOEEOOEEEEOEEE" := by
  have base : Path 160520501 18 148798 5 21169 "OEEEEOEEOOEEEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (5945203+7077888*t)=160520501+191102976*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row483P17 (t : Nat) :
    Path (X (1981725+2359296*t)) 18 (148798+177147*t) 8 196615 "OEOOEEEOEEOEOEOEOE" := by
  have base : Path 5945177 18 148798 8 196615 "OEOOEEEOEEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (1981725+2359296*t)=5945177+7077888*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row483P18 (t : Nat) :
    Path (Y (1981725+2359296*t)) 18 (446393+531441*t) 7 323327 "OOEEEEOEEOEEEOEOEO" := by
  have base : Path 53506595 18 446393 7 323327 "OOEEEEOEEOEEEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1981725+2359296*t)=53506595+63700992*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row483P19 (t : Nat) :
    Path (X (1486293+1769472*t)) 16 (446393+531441*t) 8 93407 "OEOEOEOOEEEOEOEO" := by
  have base : Path 4458881 16 446393 8 93407 "OEOEOEOOEEEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1486293+1769472*t)=4458881+5308416*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row483P20 (t : Nat) :
    Path (Y (1486293+1769472*t)) 16 (1339175+1594323*t) 7 13703 "OOEOEEOOOEEEEOEE" := by
  have base : Path 40129931 16 1339175 7 13703 "OOEOEEOOOEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1486293+1769472*t)=40129931+47775744*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row483P21 (t : Nat) :
    Path (X (3344157+3981312*t)) 14 (1339175+1594323*t) 7 24749 "OEOOEEEOEOEOEO" := by
  have base : Path 10032473 14 1339175 7 24749 "OEOOEEEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (3344157+3981312*t)=10032473+11943936*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row483P22 (t : Nat) :
    Path (Y (3344157+3981312*t)) 14 (1339174+1594323*t) 5 7879 "OOEEEEOEEEOEOE" := by
  have base : Path 90292259 14 1339174 5 7879 "OOEEEEOEEEOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (3344157+3981312*t)=90292259+107495424*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row483P23 (t : Nat) :
    Path (X (1486291+1769472*t)) 16 (1339174+1594323*t) 9 70639 "OOEOOEOEOEOEOEOE" := by
  have base : Path 4458875 16 1339174 9 70639 "OOEOOEOEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (1486291+1769472*t)=4458875+5308416*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row483P24 (t : Nat) :
    Path (Y (1486291+1769472*t)) 16 (1837+2187*t) 1 1 "OEEEEEEEEEEEEEEE" := by
  have base : Path 40129877 16 1837 1 1 "OEEEEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1486291+1769472*t)=40129877+47775744*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row483P25 (t : Nat) :
    Path (Y (483+576*t)) 6 (1837+2187*t) 2 19 "OEEEOE" := by
  have base : Path 13061 6 1837 2 19 "OEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (483+576*t)=13061+15552*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row483 (leaves : Leaves) (t : Nat) : Transfer (483+576*t) := by
  intro hx
  have step0 := (P53Three.meeting (row483P00 t) (row483P01 t)).mp hx
  have step1 := (P53Three.meeting (row483P02 t) (row483P03 t)).mp
    ((pay leaves 10321 12288 t (by decide)) step0)
  have step2 := (P53Three.meeting (row483P04 t) (row483P05 t)).mp
    ((pay leaves 185791 221184 t (by decide)) step1)
  have step3 := (P53Three.meeting (row483P06 t) (row483P07 t)).mp
    ((pay leaves 2972667 3538944 t (by decide)) step2)
  have step4 := (P53Three.meeting (row483P08 t) (row483P09 t)).mp
    ((pay leaves 23223 27648 t (by decide)) step3)
  have step5 := (P53Three.meeting (row483P10 t) (row483P11 t)).mp
    ((pay leaves 123859 147456 t (by decide)) step4)
  have step6 := (P53Three.meeting (row483P12 t) (row483P13 t)).mp
    ((pay leaves 247717 294912 t (by decide)) step5)
  have step7 := (P53Three.meeting (row483P14 t) (row483P15 t)).mp
    ((pay leaves 1114725 1327104 t (by decide)) step6)
  have step8 := (P53Three.meeting (row483P16 t) (row483P17 t)).mp
    ((pay leaves 5945203 7077888 t (by decide)) step7)
  have step9 := (P53Three.meeting (row483P18 t) (row483P19 t)).mp
    ((pay leaves 1981725 2359296 t (by decide)) step8)
  have step10 := (P53Three.meeting (row483P20 t) (row483P21 t)).mp
    ((pay leaves 1486293 1769472 t (by decide)) step9)
  have step11 := (P53Three.meeting (row483P22 t) (row483P23 t)).mp
    ((pay leaves 3344157 3981312 t (by decide)) step10)
  exact (P53Three.meeting (row483P24 t) (row483P25 t)).mp
    ((pay leaves 1486291 1769472 t (by decide)) step11)

theorem row547P00 (t : Nat) :
    Path (X (547+576*t)) 6 (2081+2187*t) 4 101 "OOEOEO" := by
  have base : Path 1643 6 2081 4 101 "OOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (547+576*t)=1643+1728*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row547P01 (t : Nat) :
    Path (X (93499+98304*t)) 15 (2081+2187*t) 5 28951 "OOEEOEEEEEEEOEO" := by
  have base : Path 280499 15 2081 5 28951 "OOEEOEEEEEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (93499+98304*t)=280499+294912*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row547P02 (t : Nat) :
    Path (Y (93499+98304*t)) 15 (1516411+1594323*t) 9 159929 "OEEOEEOOOOOOEOE" := by
  have base : Path 2524493 15 1516411 9 159929 "OEEOEEOOOOOOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (93499+98304*t)=2524493+2654208*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row547P03 (t : Nat) :
    Path (X (4487995+4718592*t)) 19 (1516411+1594323*t) 10 1122005 "OOEEOEEEEOOOOOOOEEE" := by
  have base : Path 13463987 19 1516411 10 1122005 "OOEEOEEEEOOOOOOOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (4487995+4718592*t)=13463987+14155776*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row547P04 (t : Nat) :
    Path (Y (4487995+4718592*t)) 19 (1516409+1594323*t) 8 60307 "OEEOEEOOOEOOOEEEEEE" := by
  have base : Path 121175885 19 1516409 8 60307 "OEEOEEOOOEOOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (4487995+4718592*t)=121175885+127401984*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row547P05 (t : Nat) :
    Path (X (631123+663552*t)) 13 (1516409+1594323*t) 8 15397 "OOEOOEOOEOEEO" := by
  have base : Path 1893371 13 1516409 8 15397 "OOEOOEOOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (631123+663552*t)=1893371+1990656*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row547P06 (t : Nat) :
    Path (Y (631123+663552*t)) 13 (168490+177147*t) 4 2459 "OEEEEEEOOOEEE" := by
  have base : Path 17040341 13 168490 4 2459 "OEEEEEEOOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (631123+663552*t)=17040341+17915904*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row547P07 (t : Nat) :
    Path (X (70123+73728*t)) 13 (168490+177147*t) 8 25949 "OOEEEOOOOOEOE" := by
  have base : Path 210371 13 168490 8 25949 "OOEEEOOOOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (70123+73728*t)=210371+221184*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row547P08 (t : Nat) :
    Path (Y (70123+73728*t)) 13 (168488+177147*t) 6 8107 "OEEOOEEOEOEEO" := by
  have base : Path 1893341 13 168488 6 8107 "OEEOOEEOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (70123+73728*t)=1893341+1990656*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row547P09 (t : Nat) :
    Path (X (420741+442368*t)) 14 (168488+177147*t) 7 21317 "OEOEEOEOOEOEEO" := by
  have base : Path 1262225 14 168488 7 21317 "OEOEEOEOOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (420741+442368*t)=1262225+1327104*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row547P10 (t : Nat) :
    Path (Y (420741+442368*t)) 14 (368480522+387420489*t) 12 763541 "OOEOOOOOOOOOEO" := by
  have base : Path 11360027 14 368480522 12 763541 "OOEOOOOOOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (420741+442368*t)=11360027+11943936*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row547P11 (t : Nat) :
    Path (X (2243955+2359296*t)) 18 (368480522+387420489*t) 15 24439799 "OOEOOOEOOOOOOOOOEO" := by
  have base : Path 6731867 18 368480522 15 24439799 "OOEOOOEOOOOOOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (2243955+2359296*t)=6731867+7077888*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row547P12 (t : Nat) :
    Path (Y (2243955+2359296*t)) 18 (18721+19683*t) 4 66619 "OEEEEOEEOEEEEEEEOE" := by
  have base : Path 60586805 18 18721 4 66619 "OEEEEOEEOEEEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (2243955+2359296*t)=60586805+63700992*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row547P13 (t : Nat) :
    Path (X (140241+147456*t)) 14 (18721+19683*t) 6 16339 "OEEEEOOEEOOEOE" := by
  have base : Path 420725 14 18721 6 16339 "OEEEEOOEEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (140241+147456*t)=420725+442368*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row547P14 (t : Nat) :
    Path (Y (140241+147456*t)) 14 (1516322+1594323*t) 8 16001 "OOOOOEOEEOEEEO" := by
  have base : Path 3786527 14 1516322 8 16001 "OOOOOEOEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (140241+147456*t)=3786527+3981312*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row547P15 (t : Nat) :
    Path (X (3786525+3981312*t)) 14 (1516322+1594323*t) 7 24749 "OEOOEEEOEOEOEO" := by
  have base : Path 11359577 14 1516322 7 24749 "OEOOEEEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (3786525+3981312*t)=11359577+11943936*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row547P16 (t : Nat) :
    Path (Y (3786525+3981312*t)) 14 (1516321+1594323*t) 5 7879 "OOEEEEOEEEOEOE" := by
  have base : Path 102236195 14 1516321 5 7879 "OOEEEEOEEEOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (3786525+3981312*t)=102236195+107495424*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row547P17 (t : Nat) :
    Path (X (1682899+1769472*t)) 16 (1516321+1594323*t) 9 70639 "OOEOOEOEOEOEOEOE" := by
  have base : Path 5048699 16 1516321 9 70639 "OOEOOEOEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (1682899+1769472*t)=5048699+5308416*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row547P18 (t : Nat) :
    Path (Y (1682899+1769472*t)) 16 (2080+2187*t) 1 1 "OEEEEEEEEEEEEEEE" := by
  have base : Path 45438293 16 2080 1 1 "OEEEEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1682899+1769472*t)=45438293+47775744*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row547P19 (t : Nat) :
    Path (Y (547+576*t)) 6 (2080+2187*t) 2 19 "OEEEOE" := by
  have base : Path 14789 6 2080 2 19 "OEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (547+576*t)=14789+15552*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row547 (leaves : Leaves) (t : Nat) : Transfer (547+576*t) := by
  intro hx
  have step0 := (P53Three.meeting (row547P00 t) (row547P01 t)).mp hx
  have step1 := (P53Three.meeting (row547P02 t) (row547P03 t)).mp
    ((pay leaves 93499 98304 t (by decide)) step0)
  have step2 := (P53Three.meeting (row547P04 t) (row547P05 t)).mp
    ((pay leaves 4487995 4718592 t (by decide)) step1)
  have step3 := (P53Three.meeting (row547P06 t) (row547P07 t)).mp
    ((pay leaves 631123 663552 t (by decide)) step2)
  have step4 := (P53Three.meeting (row547P08 t) (row547P09 t)).mp
    ((pay leaves 70123 73728 t (by decide)) step3)
  have step5 := (P53Three.meeting (row547P10 t) (row547P11 t)).mp
    ((pay leaves 420741 442368 t (by decide)) step4)
  have step6 := (P53Three.meeting (row547P12 t) (row547P13 t)).mp
    ((pay leaves 2243955 2359296 t (by decide)) step5)
  have step7 := (P53Three.meeting (row547P14 t) (row547P15 t)).mp
    ((pay leaves 140241 147456 t (by decide)) step6)
  have step8 := (P53Three.meeting (row547P16 t) (row547P17 t)).mp
    ((pay leaves 3786525 3981312 t (by decide)) step7)
  exact (P53Three.meeting (row547P18 t) (row547P19 t)).mp
    ((pay leaves 1682899 1769472 t (by decide)) step8)


end P53M32
