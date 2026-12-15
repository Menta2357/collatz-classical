import P53M32Sources

namespace P53M32

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Three (U)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem row3P00 (t : Nat) :
    Path (X (3+192*t)) 6 (5+243*t) 3 23 "OOEOEE" := by
  have base : Path 11 6 5 3 23 "OOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (3+192*t)=11+576*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row3P01 (t : Nat) :
    Path (X (7+384*t)) 7 (5+243*t) 3 19 "OOOEEEE" := by
  have base : Path 23 7 5 3 19 "OOOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (7+384*t)=23+1152*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row3P02 (t : Nat) :
    Path (Y (7+384*t)) 7 (134+6561*t) 4 223 "OEOEEOO" := by
  have base : Path 209 7 134 4 223 "OEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (7+384*t)=209+10368*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row3P03 (t : Nat) :
    Path (X (61+3072*t)) 10 (134+6561*t) 6 2351 "OEOOEOEEOO" := by
  have base : Path 185 10 134 6 2351 "OEOOEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (61+3072*t)=185+9216*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row3P04 (t : Nat) :
    Path (Y (61+3072*t)) 10 (44+2187*t) 3 47 "OOEEEOEEEE" := by
  have base : Path 1667 10 44 3 47 "OOEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (61+3072*t)=1667+82944*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row3P05 (t : Nat) :
    Path (Y (3+192*t)) 6 (44+2187*t) 3 89 "OEEEOO" := by
  have base : Path 101 6 44 3 89 "OEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (3+192*t)=101+5184*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row3 (leaves : Leaves) (t : Nat) : Transfer (3+192*t) := by
  intro hx
  have step0 := (P53Three.meeting (row3P00 t) (row3P01 t)).mp hx
  have step1 := (P53Three.meeting (row3P02 t) (row3P03 t)).mp
    ((pay leaves 7 384 t (by decide)) step0)
  exact (P53Three.meeting (row3P04 t) (row3P05 t)).mp
    ((pay leaves 61 3072 t (by decide)) step1)

theorem row67P00 (t : Nat) :
    Path (X (67+576*t)) 6 (86+729*t) 3 23 "OOEOEE" := by
  have base : Path 203 6 86 3 23 "OOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (67+576*t)=203+1728*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row67P01 (t : Nat) :
    Path (X (92689+786432*t)) 18 (86+729*t) 4 20795 "OEEEEOEEEEEEOOEEEE" := by
  have base : Path 278069 18 86 4 20795 "OEEEEOEEEEEEOOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (92689+786432*t)=278069+2359296*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row67P02 (t : Nat) :
    Path (Y (92689+786432*t)) 18 (187910+1594323*t) 9 350531 "OOOOOEEOOEEEEEEEOO" := by
  have base : Path 2502623 18 187910 9 350531 "OOOOOEEOOEEEEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (92689+786432*t)=2502623+21233664*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row67P03 (t : Nat) :
    Path (X (104275+884736*t)) 15 (187910+1594323*t) 9 61039 "OOEOOEOOEEOOEEO" := by
  have base : Path 312827 15 187910 9 61039 "OOEOOEOOEEOOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (104275+884736*t)=312827+2654208*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row67P04 (t : Nat) :
    Path (Y (104275+884736*t)) 15 (62639+531441*t) 6 95347 "OEEEEEEOOEEEOOO" := by
  have base : Path 2815445 15 62639 6 95347 "OEEEEEEOOEEEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (104275+884736*t)=2815445+23887872*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row67P05 (t : Nat) :
    Path (X (4887+41472*t)) 9 (62639+531441*t) 7 3187 "OOOEOEOOO" := by
  have base : Path 14663 9 62639 7 3187 "OOOEOEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (4887+41472*t)=14663+124416*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row67P06 (t : Nat) :
    Path (Y (4887+41472*t)) 9 (62635+531441*t) 5 653 "OEOEOEOOE" := by
  have base : Path 131969 9 62635 5 653 "OEOEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (4887+41472*t)=131969+1119744*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row67P07 (t : Nat) :
    Path (X (26067+221184*t)) 13 (62635+531441*t) 8 16037 "OOEOOEOEOEOOE" := by
  have base : Path 78203 13 62635 8 16037 "OOEOOEOEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (26067+221184*t)=78203+663552*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row67P08 (t : Nat) :
    Path (Y (26067+221184*t)) 13 (2321+19683*t) 3 10249 "OEEEEEEEEEEOO" := by
  have base : Path 703829 13 2321 3 10249 "OEEEEEEEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (26067+221184*t)=703829+5971968*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row67P09 (t : Nat) :
    Path (X (1447+12288*t)) 12 (2321+19683*t) 7 8675 "OOOEEOEOEEOO" := by
  have base : Path 4343 12 2321 7 8675 "OOOEEOEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (1447+12288*t)=4343+36864*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row67P10 (t : Nat) :
    Path (Y (1447+12288*t)) 12 (6959+59049*t) 6 8183 "OEOEEEOEOOEO" := by
  have base : Path 39089 12 6959 6 8183 "OEOEEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1447+12288*t)=39089+331776*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row67P11 (t : Nat) :
    Path (X (11581+98304*t)) 15 (6959+59049*t) 8 70567 "OEOOEOEEEOEOOEO" := by
  have base : Path 34745 15 6959 8 70567 "OEOOEOEEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (11581+98304*t)=34745+294912*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row67P12 (t : Nat) :
    Path (Y (11581+98304*t)) 15 (773+6561*t) 4 397 "OOEEEOEEOEEEEEE" := by
  have base : Path 312707 15 773 4 397 "OOEEEOEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (11581+98304*t)=312707+2654208*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row67P13 (t : Nat) :
    Path (Y (67+576*t)) 6 (773+6561*t) 3 89 "OEEEOO" := by
  have base : Path 1829 6 773 3 89 "OEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (67+576*t)=1829+15552*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row67 (leaves : Leaves) (t : Nat) : Transfer (67+576*t) := by
  intro hx
  have step0 := (P53Three.meeting (row67P00 t) (row67P01 t)).mp hx
  have step1 := (P53Three.meeting (row67P02 t) (row67P03 t)).mp
    ((pay leaves 92689 786432 t (by decide)) step0)
  have step2 := (P53Three.meeting (row67P04 t) (row67P05 t)).mp
    ((pay leaves 104275 884736 t (by decide)) step1)
  have step3 := (P53Three.meeting (row67P06 t) (row67P07 t)).mp
    ((pay leaves 4887 41472 t (by decide)) step2)
  have step4 := (P53Three.meeting (row67P08 t) (row67P09 t)).mp
    ((pay leaves 26067 221184 t (by decide)) step3)
  have step5 := (P53Three.meeting (row67P10 t) (row67P11 t)).mp
    ((pay leaves 1447 12288 t (by decide)) step4)
  exact (P53Three.meeting (row67P12 t) (row67P13 t)).mp
    ((pay leaves 11581 98304 t (by decide)) step5)

theorem row259P00 (t : Nat) :
    Path (X (259+576*t)) 6 (329+729*t) 3 23 "OOEOEE" := by
  have base : Path 779 6 329 3 23 "OOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (259+576*t)=779+1728*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row259P01 (t : Nat) :
    Path (X (519+1152*t)) 7 (329+729*t) 3 19 "OOOEEEE" := by
  have base : Path 1559 7 329 3 19 "OOOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (519+1152*t)=1559+3456*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row259P02 (t : Nat) :
    Path (Y (519+1152*t)) 7 (8882+19683*t) 4 223 "OEOEEOO" := by
  have base : Path 14033 7 8882 4 223 "OEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (519+1152*t)=14033+31104*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row259P03 (t : Nat) :
    Path (X (9355+20736*t)) 8 (8882+19683*t) 4 365 "OOEEEEOO" := by
  have base : Path 28067 8 8882 4 365 "OOEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (9355+20736*t)=28067+62208*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row259P04 (t : Nat) :
    Path (Y (9355+20736*t)) 8 (239780+531441*t) 5 665 "OEEOOOEO" := by
  have base : Path 252605 8 239780 5 665 "OEEOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (9355+20736*t)=252605+559872*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row259P05 (t : Nat) :
    Path (X (7185241+15925248*t)) 16 (239780+531441*t) 6 98555 "OEEOEEEOEEEEOOEO" := by
  have base : Path 21555725 16 239780 6 98555 "OEEOEEEOEEEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (7185241+15925248*t)=21555725+47775744*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row259P06 (t : Nat) :
    Path (Y (7185241+15925248*t)) 16 (719336+1594323*t) 5 33035 "OOOEEOEEEEEEEEEO" := by
  have base : Path 194001527 16 719336 5 33035 "OOOEEOEEEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (7185241+15925248*t)=194001527+429981696*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row259P07 (t : Nat) :
    Path (X (168403+373248*t)) 9 (719336+1594323*t) 6 1213 "OOEOOEOEO" := by
  have base : Path 505211 9 719336 6 1213 "OOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (168403+373248*t)=505211+1119744*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row259P08 (t : Nat) :
    Path (Y (168403+373248*t)) 9 (26642+59049*t) 1 1 "OEEEEEEEE" := by
  have base : Path 4546901 9 26642 1 1 "OEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (168403+373248*t)=4546901+10077696*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem row259P09 (t : Nat) :
    Path (X (88699+196608*t)) 16 (26642+59049*t) 8 134573 "OOEEOEOEEEOEOOEO" := by
  have base : Path 266099 16 26642 8 134573 "OOEEOEOEEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (88699+196608*t)=266099+589824*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row259P10 (t : Nat) :
    Path (Y (88699+196608*t)) 16 (239762+531441*t) 8 149459 "OEEOEEEOOOEOEOEO" := by
  have base : Path 2394893 16 239762 8 149459 "OEEOEEEOOOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (88699+196608*t)=2394893+5308416*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row259P11 (t : Nat) :
    Path (X (1419193+3145728*t)) 20 (239762+531441*t) 10 2778443 "OEEOEOEEEOEOOOEOEOEO" := by
  have base : Path 4257581 20 239762 10 2778443 "OEEOEOEEEOEOOOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1419193+3145728*t)=4257581+9437184*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row259P12 (t : Nat) :
    Path (Y (1419193+3145728*t)) 20 (2960+6561*t) 4 8249 "OOOEEEEEEEEEEOEEEEEE" := by
  have base : Path 38318231 20 2960 4 8249 "OOOEEEEEEEEEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1419193+3145728*t)=38318231+84934656*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row259P13 (t : Nat) :
    Path (Y (259+576*t)) 6 (2960+6561*t) 3 89 "OEEEOO" := by
  have base : Path 7013 6 2960 3 89 "OEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (259+576*t)=7013+15552*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row259 (leaves : Leaves) (t : Nat) : Transfer (259+576*t) := by
  intro hx
  have step0 := (P53Three.meeting (row259P00 t) (row259P01 t)).mp hx
  have step1 := (P53Three.meeting (row259P02 t) (row259P03 t)).mp
    ((pay leaves 519 1152 t (by decide)) step0)
  have step2 := (P53Three.meeting (row259P04 t) (row259P05 t)).mp
    ((pay leaves 9355 20736 t (by decide)) step1)
  have step3 := (P53Three.meeting (row259P06 t) (row259P07 t)).mp
    ((pay leaves 7185241 15925248 t (by decide)) step2)
  have step4 := (P53Three.meeting (row259P08 t) (row259P09 t)).mp
    ((pay leaves 168403 373248 t (by decide)) step3)
  have step5 := (P53Three.meeting (row259P10 t) (row259P11 t)).mp
    ((pay leaves 88699 196608 t (by decide)) step4)
  exact (P53Three.meeting (row259P12 t) (row259P13 t)).mp
    ((pay leaves 1419193 3145728 t (by decide)) step5)


end P53M32
