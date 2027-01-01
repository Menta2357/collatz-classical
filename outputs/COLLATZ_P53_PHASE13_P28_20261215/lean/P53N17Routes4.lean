import P53N17Local

namespace P53N17

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Three (IH U)
open P53Flex (a)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem row38mod64P00 (t : Nat) :
    Path (X (160385365+268435456*t)) 28 (2083291163+3486784401*t) 19 22165461029 "OEOEOEOEOEEOOEOOEOOOOOOEOOOO" := by
  have base : Path 481156097 28 2083291163 19 22165461029 "OEOEOEOEOEEOOEOOEOOOOOOEOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (160385365+268435456*t)=481156097+805306368*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem row38mod64P01 (t : Nat) :
    Path (X (19030099+31850496*t)) 17 (2083291163+3486784401*t) 14 8999005 "OOEOOEOOOOOOEOOOO" := by
  have base : Path 57090299 17 2083291163 14 8999005 "OOEOOEOOOOOOEOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (19030099+31850496*t)=57090299+95551488*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row38mod64P02 (t : Nat) :
    Path (Y (19030099+31850496*t)) 17 (952580+1594323*t) 5 81361 "OEEEEEEOEEEEOOOEE" := by
  have base : Path 513812693 17 952580 5 81361 "OEEEEEEOEEEEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (19030099+31850496*t)=513812693+859963392*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row38mod64P03 (t : Nat) :
    Path (X (22554133+37748736*t)) 22 (952580+1594323*t) 10 12987671 "OEOEOEEEOEEOEEEOEOOOEO" := by
  have base : Path 67662401 22 952580 10 12987671 "OEOEOEEEOEEOEEEOEOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (22554133+37748736*t)=67662401+113246208*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row38mod64P04 (t : Nat) :
    Path (Y (22554133+37748736*t)) 22 (8573195+14348907*t) 10 11913341 "OOEOEEEEEEOEEOOEOEOOEO" := by
  have base : Path 608961611 22 8573195 10 11913341 "OOEOEEEEEEOEEOOEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (22554133+37748736*t)=608961611+1019215872*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row38mod64P05 (t : Nat) :
    Path (X (8457799+14155776*t)) 19 (8573195+14348907*t) 11 1747507 "OOOEEEOOEEOOEOEOOEO" := by
  have base : Path 25373399 19 8573195 11 1747507 "OOOEEEOOEEOOEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (8457799+14155776*t)=25373399+42467328*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row38mod64P06 (t : Nat) :
    Path (Y (8457799+14155776*t)) 19 (105842+177147*t) 5 66397 "OEOEEOEOEEEEEEEEOEE" := by
  have base : Path 228360593 19 105842 5 66397 "OEOEEOEOEEEEEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (8457799+14155776*t)=228360593+382205952*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row38mod64P07 (t : Nat) :
    Path (X (352407+589824*t)) 16 (105842+177147*t) 8 21209 "OOOEOEOEOEOEEOEE" := by
  have base : Path 1057223 16 105842 8 21209 "OOOEOEOEOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (352407+589824*t)=1057223+1769472*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row38mod64P08 (t : Nat) :
    Path (Y (352407+589824*t)) 16 (952577+1594323*t) 8 112223 "OEOEOEOEOEOEEEOO" := by
  have base : Path 9515009 16 952577 8 112223 "OEOEOEOEOEOEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (352407+589824*t)=9515009+15925248*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row38mod64P09 (t : Nat) :
    Path (X (1879507+3145728*t)) 20 (952577+1594323*t) 11 1946471 "OOEOOEOEOEOEOEOEEEOO" := by
  have base : Path 5638523 20 952577 11 1946471 "OOEOOEOEOEOEOEOEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (1879507+3145728*t)=5638523+9437184*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row38mod64P10 (t : Nat) :
    Path (Y (1879507+3145728*t)) 20 (1307+2187*t) 3 327689 "OEEEEEEEEEEEEEEEOOEE" := by
  have base : Path 50746709 20 1307 3 327689 "OEEEEEEEEEEEEEEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1879507+3145728*t)=50746709+84934656*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row38mod64P11 (t : Nat) :
    Path (X (58747+98304*t)) 15 (1307+2187*t) 5 727 "OOEEOEOEOEEEEEE" := by
  have base : Path 176243 15 1307 5 727 "OOEEOEOEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (58747+98304*t)=176243+294912*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row38mod64P12 (t : Nat) :
    Path (Y (58747+98304*t)) 15 (952802+1594323*t) 9 457849 "OEEOEEEOEOOOOOO" := by
  have base : Path 1586189 15 952802 9 457849 "OEEOEEEOEOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (58747+98304*t)=1586189+2654208*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row38mod64P13 (t : Nat) :
    Path (X (1057465+1769472*t)) 16 (952802+1594323*t) 9 541721 "OEEOEOEEOEEOOOOO" := by
  have base : Path 3172397 16 952802 9 541721 "OEEOEOEEOEEOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (1057465+1769472*t)=3172397+5308416*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row38mod64P14 (t : Nat) :
    Path (Y (1057465+1769472*t)) 16 (105866+177147*t) 5 1451 "OOOEEEEEOOEEEEEE" := by
  have base : Path 28551575 16 105866 5 1451 "OOOEEEEEOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1057465+1769472*t)=28551575+47775744*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row38mod64P15 (t : Nat) :
    Path (X (29371+49152*t)) 14 (105866+177147*t) 9 140999 "OOEEOEEOOEOOOO" := by
  have base : Path 88115 14 105866 9 140999 "OOEEOEEOOEOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (29371+49152*t)=88115+147456*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row38mod64P16 (t : Nat) :
    Path (Y (29371+49152*t)) 14 (105860+177147*t) 7 38321 "OEEOEEOEOEOOEO" := by
  have base : Path 793037 14 105860 7 38321 "OEEOEEOEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (29371+49152*t)=793037+1327104*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row38mod64P17 (t : Nat) :
    Path (X (234973+393216*t)) 17 (105860+177147*t) 9 321877 "OEOOEEOEEOEOEOOEO" := by
  have base : Path 704921 17 105860 9 321877 "OEOOEEOEEOEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (234973+393216*t)=704921+1179648*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row38mod64P18 (t : Nat) :
    Path (Y (234973+393216*t)) 17 (11762+19683*t) 5 6151 "OOEEEEEOOEEEOEEEE" := by
  have base : Path 6344291 17 11762 5 6151 "OOEEEEEOOEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (234973+393216*t)=6344291+10616832*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row38mod64P19 (t : Nat) :
    Path (X (14683+24576*t)) 13 (11762+19683*t) 7 14767 "OOEEOOEOEEEOO" := by
  have base : Path 44051 13 11762 7 14767 "OOEEOOEOEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (14683+24576*t)=44051+73728*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row38mod64P20 (t : Nat) :
    Path (Y (14683+24576*t)) 13 (35282+59049*t) 6 10075 "OEEOEOEOEEOEO" := by
  have base : Path 396461 13 35282 6 10075 "OEEOEOEOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (14683+24576*t)=396461+663552*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row38mod64P21 (t : Nat) :
    Path (X (117469+196608*t)) 16 (35282+59049*t) 8 85703 "OEOOEEOEOEOEEOEO" := by
  have base : Path 352409 16 35282 8 85703 "OEOOEEOEOEOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (117469+196608*t)=352409+589824*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row38mod64P22 (t : Nat) :
    Path (Y (117469+196608*t)) 16 (35281+59049*t) 6 18709 "OOEEEEEOEOEOOEEE" := by
  have base : Path 3171683 16 35281 6 18709 "OOEEEEEOEOEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (117469+196608*t)=3171683+5308416*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row38mod64P23 (t : Nat) :
    Path (X (1057227+1769472*t)) 16 (35281+59049*t) 6 18709 "OOEEEEEOEOEOOEEE" := by
  have base : Path 3171683 16 35281 6 18709 "OOEEEEEOEOEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (1057227+1769472*t)=3171683+5308416*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row38mod64P24 (t : Nat) :
    Path (Y (1057227+1769472*t)) 16 (77158939+129140163*t) 11 716401 "OEEOOOOEOEOOOOOE" := by
  have base : Path 28545149 16 77158939 11 716401 "OEEOOOOEOEOOOOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (1057227+1769472*t)=28545149+47775744*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row38mod64P25 (t : Nat) :
    Path (Y (160385365+268435456*t)) 28 (77158939+129140163*t) 14 2700367309 "OOEOEEOEEEEEEEEOOOOEOEOOOOOE" := by
  have base : Path 4330404875 28 77158939 14 2700367309 "OOEOEEOEEEEEEEEOOOOEOEOOOOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (160385365+268435456*t)=4330404875+7247757312*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row38mod64 (t : Nat) (ih : Local (160385365+268435456*t)) :
    Transfer (160385365+268435456*t) := by
  intro hx
  have step0 := (P53Three.meeting (row38mod64P00 t) (row38mod64P01 t)).mp hx
  have step1 := (P53Three.meeting (row38mod64P02 t) (row38mod64P03 t)).mp
    ((pay t ih 19030099 31850496 (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row38mod64P04 t) (row38mod64P05 t)).mp
    ((pay t ih 22554133 37748736 (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (row38mod64P06 t) (row38mod64P07 t)).mp
    ((pay t ih 8457799 14155776 (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (row38mod64P08 t) (row38mod64P09 t)).mp
    ((pay t ih 352407 589824 (by decide) (by decide) (by decide)) step3)
  have step5 := (P53Three.meeting (row38mod64P10 t) (row38mod64P11 t)).mp
    ((pay t ih 1879507 3145728 (by decide) (by decide) (by decide)) step4)
  have step6 := (P53Three.meeting (row38mod64P12 t) (row38mod64P13 t)).mp
    ((pay t ih 58747 98304 (by decide) (by decide) (by decide)) step5)
  have step7 := (P53Three.meeting (row38mod64P14 t) (row38mod64P15 t)).mp
    ((pay t ih 1057465 1769472 (by decide) (by decide) (by decide)) step6)
  have step8 := (P53Three.meeting (row38mod64P16 t) (row38mod64P17 t)).mp
    ((pay t ih 29371 49152 (by decide) (by decide) (by decide)) step7)
  have step9 := (P53Three.meeting (row38mod64P18 t) (row38mod64P19 t)).mp
    ((pay t ih 234973 393216 (by decide) (by decide) (by decide)) step8)
  have step10 := (P53Three.meeting (row38mod64P20 t) (row38mod64P21 t)).mp
    ((pay t ih 14683 24576 (by decide) (by decide) (by decide)) step9)
  have step11 := (P53Three.meeting (row38mod64P22 t) (row38mod64P23 t)).mp
    ((pay t ih 117469 196608 (by decide) (by decide) (by decide)) step10)
  exact (P53Three.meeting (row38mod64P24 t) (row38mod64P25 t)).mp
    ((pay t ih 1057227 1769472 (by decide) (by decide) (by decide)) step11)

theorem row54mod64P00 (t : Nat) :
    Path (X (227494229+268435456*t)) 28 (328331918+387420489*t) 17 2425546301 "OEOEOEOEOEEOOEOOEOOOOOOEOOEE" := by
  have base : Path 682482689 28 328331918 17 2425546301 "OEOEOEOEOEEOOEOOEOOOOOOEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (227494229+268435456*t)=682482689+805306368*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem row54mod64P01 (t : Nat) :
    Path (X (26992723+31850496*t)) 17 (328331918+387420489*t) 12 981685 "OOEOOEOOOOOOEOOEE" := by
  have base : Path 80978171 17 328331918 12 981685 "OOEOOEOOOOOOEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (26992723+31850496*t)=80978171+95551488*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row54mod64P02 (t : Nat) :
    Path (Y (26992723+31850496*t)) 17 (12160448+14348907*t) 7 896089 "OEEEEEEOEEEEOOOOO" := by
  have base : Path 728803541 17 12160448 7 896089 "OEEEEEEOEEEEOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (26992723+31850496*t)=728803541+859963392*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row54mod64P03 (t : Nat) :
    Path (X (2530567+2985984*t)) 12 (12160448+14348907*t) 8 31625 "OOOEEEEOOOOO" := by
  have base : Path 7591703 12 12160448 8 31625 "OOOEEEEOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (2530567+2985984*t)=7591703+8957952*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row54mod64P04 (t : Nat) :
    Path (Y (2530567+2985984*t)) 12 (12160442+14348907*t) 6 5591 "OEOEEOOEEOEO" := by
  have base : Path 68325329 12 12160442 6 5591 "OEOEEOOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (2530567+2985984*t)=68325329+80621568*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem row54mod64P05 (t : Nat) :
    Path (X (23993527+28311552*t)) 20 (12160442+14348907*t) 11 3293891 "OOOEOOEEEEEOEOOEOOEO" := by
  have base : Path 71980583 20 12160442 11 3293891 "OOOEOOEEEEEOEOOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (23993527+28311552*t)=71980583+84934656*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row54mod64P06 (t : Nat) :
    Path (Y (23993527+28311552*t)) 20 (12160439+14348907*t) 9 108797 "OEOEOOOEOOEEEOEOEEEE" := by
  have base : Path 647825249 20 12160439 9 108797 "OEOEOOOEOOEEEOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (23993527+28311552*t)=647825249+764411904*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row54mod64P07 (t : Nat) :
    Path (X (21327571+25165824*t)) 23 (12160439+14348907*t) 13 41751967 "OOEOOEOEEOEEOEEOOEOOEOO" := by
  have base : Path 63982715 23 12160439 13 41751967 "OOEOOEOEEOEEOEEOOEOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (21327571+25165824*t)=63982715+75497472*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row54mod64P08 (t : Nat) :
    Path (Y (21327571+25165824*t)) 23 (16681+19683*t) 5 171857 "OEEEEEEEOEOEEOEEEOEEEEE" := by
  have base : Path 575844437 23 16681 5 171857 "OEEEEEEEOEOEEOEEEOEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (21327571+25165824*t)=575844437+679477248*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row54mod64P09 (t : Nat) :
    Path (X (11996769+14155776*t)) 19 (16681+19683*t) 5 3041 "OEEEOOOEEEEOEEEEEEE" := by
  have base : Path 35990309 19 16681 5 3041 "OEEEOOOEEEEOEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (11996769+14155776*t)=35990309+42467328*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row54mod64P10 (t : Nat) :
    Path (Y (11996769+14155776*t)) 19 (36481337+43046721*t) 10 1289689 "OOOOEEOEEEEOOEEOEOO" := by
  have base : Path 323912783 19 36481337 10 1289689 "OOOOEEOEEEEOOEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (11996769+14155776*t)=323912783+382205952*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row54mod64P11 (t : Nat) :
    Path (X (31991383+37748736*t)) 22 (36481337+43046721*t) 13 21359675 "OOOEOEEOOEOEEEOOEOOEOO" := by
  have base : Path 95974151 22 36481337 13 21359675 "OOOEOEEOOEOEEEOOEOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (31991383+37748736*t)=95974151+113246208*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row54mod64P12 (t : Nat) :
    Path (Y (31991383+37748736*t)) 22 (36481346+43046721*t) 11 58754117 "OEOEOEEEEEEEOOEEOOOOOO" := by
  have base : Path 863767361 22 36481346 11 58754117 "OEOEOEEEEEEEOOEEOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (31991383+37748736*t)=863767361+1019215872*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row54mod64P13 (t : Nat) :
    Path (X (2999191+3538944*t)) 17 (36481346+43046721*t) 12 2727337 "OOOEOEOEEEOOOOOOO" := by
  have base : Path 8997575 17 36481346 12 2727337 "OOOEOEOEEEOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (2999191+3538944*t)=8997575+10616832*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row54mod64P14 (t : Nat) :
    Path (Y (2999191+3538944*t)) 17 (12160444+14348907*t) 9 258077 "OEOEOEOEEOEOOEOOE" := by
  have base : Path 80978177 17 12160444 9 258077 "OEOEOEOEEOEOOEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (2999191+3538944*t)=80978177+95551488*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row54mod64P15 (t : Nat) :
    Path (X (26992725+31850496*t)) 17 (12160444+14348907*t) 9 258077 "OEOEOEOEEOEOOEOOE" := by
  have base : Path 80978177 17 12160444 9 258077 "OEOEOEOEEOEOOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (26992725+31850496*t)=80978177+95551488*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row54mod64P16 (t : Nat) :
    Path (Y (26992725+31850496*t)) 17 (109443980+129140163*t) 9 186175 "OOEOEEOEOEEOOOOEE" := by
  have base : Path 728803595 17 109443980 9 186175 "OOEOEEOEOEEOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (26992725+31850496*t)=728803595+859963392*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row54mod64P17 (t : Nat) :
    Path (Y (227494229+268435456*t)) 28 (109443980+129140163*t) 14 2767476173 "OOEOEEOEEEEEEEEOOOOEOEOOOOEO" := by
  have base : Path 6142344203 28 109443980 14 2767476173 "OOEOEEOEEEEEEEEOOOOEOEOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (227494229+268435456*t)=6142344203+7247757312*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row54mod64 (t : Nat) (ih : Local (227494229+268435456*t)) :
    Transfer (227494229+268435456*t) := by
  intro hx
  have step0 := (P53Three.meeting (row54mod64P00 t) (row54mod64P01 t)).mp hx
  have step1 := (P53Three.meeting (row54mod64P02 t) (row54mod64P03 t)).mp
    ((pay t ih 26992723 31850496 (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row54mod64P04 t) (row54mod64P05 t)).mp
    ((pay t ih 2530567 2985984 (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (row54mod64P06 t) (row54mod64P07 t)).mp
    ((pay t ih 23993527 28311552 (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (row54mod64P08 t) (row54mod64P09 t)).mp
    ((pay t ih 21327571 25165824 (by decide) (by decide) (by decide)) step3)
  have step5 := (P53Three.meeting (row54mod64P10 t) (row54mod64P11 t)).mp
    ((pay t ih 11996769 14155776 (by decide) (by decide) (by decide)) step4)
  have step6 := (P53Three.meeting (row54mod64P12 t) (row54mod64P13 t)).mp
    ((pay t ih 31991383 37748736 (by decide) (by decide) (by decide)) step5)
  have step7 := (P53Three.meeting (row54mod64P14 t) (row54mod64P15 t)).mp
    ((pay t ih 2999191 3538944 (by decide) (by decide) (by decide)) step6)
  exact (P53Three.meeting (row54mod64P16 t) (row54mod64P17 t)).mp
    ((pay t ih 26992725 31850496 (by decide) (by decide) (by decide)) step7)

theorem row22mod128P00 (t : Nat) :
    Path (X (93276501+536870912*t)) 29 (605797532+3486784401*t) 19 22501005349 "OEOEOEOEOEEOOEOOEOOOOOOEOOEOO" := by
  have base : Path 279829505 29 605797532 19 22501005349 "OEOEOEOEOEEOOEOOEOOOOOOEOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (93276501+536870912*t)=279829505+1610612736*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem row22mod128P01 (t : Nat) :
    Path (X (11067475+63700992*t)) 18 (605797532+3486784401*t) 14 9162845 "OOEOOEOOOOOOEOOEOO" := by
  have base : Path 33202427 18 605797532 14 9162845 "OOEOOEOOOOOOEOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (11067475+63700992*t)=33202427+191102976*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row22mod128P02 (t : Nat) :
    Path (Y (11067475+63700992*t)) 18 (830999+4782969*t) 6 276851 "OEEEEEEOEEEEOOOOEE" := by
  have base : Path 298821845 18 830999 6 276851 "OEEEEEEOEEEEOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (11067475+63700992*t)=298821845+1719926784*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row22mod128P03 (t : Nat) :
    Path (X (3112725+17915904*t)) 13 (830999+4782969*t) 6 12775 "OEOEOEEEEOOEO" := by
  have base : Path 9338177 13 830999 6 12775 "OEOEOEEEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (3112725+17915904*t)=9338177+53747712*t by unfold X; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row22mod128P04 (t : Nat) :
    Path (Y (3112725+17915904*t)) 13 (2492993+14348907*t) 5 5071 "OOEOEEEEOEEEO" := by
  have base : Path 84043595 13 2492993 5 5071 "OOEOEEEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (3112725+17915904*t)=84043595+483729408*t by unfold Y; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) t

theorem row22mod128P05 (t : Nat) :
    Path (X (8744659+50331648*t)) 24 (2492993+14348907*t) 13 45946271 "OOEOOEOEEOEEOEEOOEOOEOEO" := by
  have base : Path 26233979 24 2492993 13 45946271 "OOEOOEOEEOEEOEEOOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (8744659+50331648*t)=26233979+150994944*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row22mod128P06 (t : Nat) :
    Path (Y (8744659+50331648*t)) 24 (30779+177147*t) 7 22518233 "OEEEEEEEOEOEEOEEEOEEEEOO" := by
  have base : Path 236105813 24 30779 7 22518233 "OEEEEEEEOEOEEOEEEOEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (8744659+50331648*t)=236105813+1358954496*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row22mod128P07 (t : Nat) :
    Path (X (922311+5308416*t)) 16 (30779+177147*t) 6 36929 "OOOEEEOEEEOEEEEO" := by
  have base : Path 2766935 16 30779 6 36929 "OOOEEEOEEEOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (922311+5308416*t)=2766935+15925248*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row22mod128P08 (t : Nat) :
    Path (Y (922311+5308416*t)) 16 (2493055+14348907*t) 8 94543 "OEOEEOEEOOEOOEOE" := by
  have base : Path 24902417 16 2493055 8 94543 "OEOEEOEEOOEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (922311+5308416*t)=24902417+143327232*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row22mod128P09 (t : Nat) :
    Path (X (875475+5038848*t)) 8 (2493055+14348907*t) 5 319 "OOEOOEOE" := by
  have base : Path 2626427 8 2493055 5 319 "OOEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (875475+5038848*t)=2626427+15116544*t by unfold X; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) t

theorem row22mod128P10 (t : Nat) :
    Path (Y (875475+5038848*t)) 8 (277006+1594323*t) 1 1 "OEEEEEEE" := by
  have base : Path 23637845 8 277006 1 1 "OEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (875475+5038848*t)=23637845+136048896*t by unfold Y; omega]
  exact liftAffine (z:=531441) base (by decide) (by decide) t

theorem row22mod128P11 (t : Nat) :
    Path (X (819829+4718592*t)) 19 (277006+1594323*t) 10 555767 "OEOEOOOEOOEEEOEEOOE" := by
  have base : Path 2459489 19 277006 10 555767 "OEOEOOOEOOEEEOEEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (819829+4718592*t)=2459489+14155776*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row22mod128P12 (t : Nat) :
    Path (Y (819829+4718592*t)) 19 (92335+531441*t) 7 6119 "OOEOEOOEOEEOEEEEEEE" := by
  have base : Path 22135403 19 92335 7 6119 "OOEOEOOEOEEOEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (819829+4718592*t)=22135403+127401984*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row22mod128P13 (t : Nat) :
    Path (X (614859+3538944*t)) 17 (92335+531441*t) 8 250301 "OOEEEEEOEOEOOEOOE" := by
  have base : Path 1844579 17 92335 8 250301 "OOEEEEEOEOEOOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (614859+3538944*t)=1844579+10616832*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row22mod128P14 (t : Nat) :
    Path (Y (614859+3538944*t)) 17 (7478983+43046721*t) 10 233339 "OEEOOOOEOEOOOOEEE" := by
  have base : Path 16601213 17 7478983 10 233339 "OEEOOOOEOEOOOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (614859+3538944*t)=16601213+95551488*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row22mod128P15 (t : Nat) :
    Path (Y (93276501+536870912*t)) 29 (7478983+43046721*t) 13 877752815 "OOEOEEOEEEEEEEEOOOOEOEOOOOEEE" := by
  have base : Path 2518465547 29 7478983 13 877752815 "OOEOEEOEEEEEEEEOOOOEOEOOOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (93276501+536870912*t)=2518465547+14495514624*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row22mod128 (t : Nat) (ih : Local (93276501+536870912*t)) :
    Transfer (93276501+536870912*t) := by
  intro hx
  have step0 := (P53Three.meeting (row22mod128P00 t) (row22mod128P01 t)).mp hx
  have step1 := (P53Three.meeting (row22mod128P02 t) (row22mod128P03 t)).mp
    ((pay t ih 11067475 63700992 (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row22mod128P04 t) (row22mod128P05 t)).mp
    ((pay t ih 3112725 17915904 (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (row22mod128P06 t) (row22mod128P07 t)).mp
    ((pay t ih 8744659 50331648 (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (row22mod128P08 t) (row22mod128P09 t)).mp
    ((pay t ih 922311 5308416 (by decide) (by decide) (by decide)) step3)
  have step5 := (P53Three.meeting (row22mod128P10 t) (row22mod128P11 t)).mp
    ((pay t ih 875475 5038848 (by decide) (by decide) (by decide)) step4)
  have step6 := (P53Three.meeting (row22mod128P12 t) (row22mod128P13 t)).mp
    ((pay t ih 819829 4718592 (by decide) (by decide) (by decide)) step5)
  exact (P53Three.meeting (row22mod128P14 t) (row22mod128P15 t)).mp
    ((pay t ih 614859 3538944 (by decide) (by decide) (by decide)) step6)

theorem row86mod128P00 (t : Nat) :
    Path (X (361711957+536870912*t)) 29 (783063244+1162261467*t) 18 7410856631 "OEOEOEOEOEEOOEOOEOOOOOOEOOEOE" := by
  have base : Path 1085135873 29 783063244 18 7410856631 "OEOEOEOEOEEOOEOOEOOOOOOEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (361711957+536870912*t)=1085135873+1610612736*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem row86mod128P01 (t : Nat) :
    Path (X (42917971+63700992*t)) 18 (783063244+1162261467*t) 13 3010591 "OOEOOEOOOOOOEOOEOE" := by
  have base : Path 128753915 18 783063244 13 3010591 "OOEOOEOOOOOOEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (42917971+63700992*t)=128753915+191102976*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row86mod128P02 (t : Nat) :
    Path (Y (42917971+63700992*t)) 18 (9667451+14348907*t) 7 961625 "OEEEEEEOEEEEOOOOEO" := by
  have base : Path 1158785237 18 9667451 7 961625 "OEEEEEEOEEEEOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (42917971+63700992*t)=1158785237+1719926784*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row86mod128P03 (t : Nat) :
    Path (X (1697439+2519424*t)) 7 (9667451+14348907*t) 5 211 "OOOOOEE" := by
  have base : Path 5092319 7 9667451 5 211 "OOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (1697439+2519424*t)=5092319+7558272*t by unfold X; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) t

theorem row86mod128P04 (t : Nat) :
    Path (Y (1697439+2519424*t)) 7 (9667450+14348907*t) 3 29 "OEOOEEE" := by
  have base : Path 45830873 7 9667450 3 29 "OEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1697439+2519424*t)=45830873+68024448*t by unfold Y; omega]
  exact liftAffine (z:=531441) base (by decide) (by decide) t

theorem row86mod128P05 (t : Nat) :
    Path (X (16955251+25165824*t)) 23 (9667450+14348907*t) 13 5300735 "OOEOOOEOOEEOOOEEOEOOEEE" := by
  have base : Path 50865755 23 9667450 13 5300735 "OOEOOOEOOEEOOOEEOEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (16955251+25165824*t)=50865755+75497472*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row86mod128P06 (t : Nat) :
    Path (Y (16955251+25165824*t)) 23 (39784+59049*t) 6 2160659 "OEEEEOEEOOEEEEOEEEEEEOE" := by
  have base : Path 457791797 23 39784 6 2160659 "OEEEEOEEOOEEEEOEEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (16955251+25165824*t)=457791797+679477248*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row86mod128P07 (t : Nat) :
    Path (X (3576519+5308416*t)) 16 (39784+59049*t) 5 1387 "OOOEEEOEEEOEEEEE" := by
  have base : Path 10729559 16 39784 5 1387 "OOOEEEOEEEOEEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (3576519+5308416*t)=10729559+15925248*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row86mod128P08 (t : Nat) :
    Path (Y (3576519+5308416*t)) 16 (29002526+43046721*t) 9 316397 "OEOEEOEEOOEOOEOO" := by
  have base : Path 96566033 16 29002526 9 316397 "OEOEEOEEOOEOOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (3576519+5308416*t)=96566033+143327232*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row86mod128P09 (t : Nat) :
    Path (X (3394899+5038848*t)) 8 (29002526+43046721*t) 6 1085 "OOEOOEOO" := by
  have base : Path 10184699 8 29002526 6 1085 "OOEOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (3394899+5038848*t)=10184699+15116544*t by unfold X; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) t

theorem row86mod128P10 (t : Nat) :
    Path (Y (3394899+5038848*t)) 8 (3222503+4782969*t) 2 131 "OEEEEEEO" := by
  have base : Path 91662293 8 3222503 2 131 "OEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (3394899+5038848*t)=91662293+136048896*t by unfold Y; omega]
  exact liftAffine (z:=531441) base (by decide) (by decide) t

theorem row86mod128P11 (t : Nat) :
    Path (X (3179125+4718592*t)) 19 (3222503+4782969*t) 11 1929445 "OEOEOOOEOOEEEOEEOOO" := by
  have base : Path 9537377 19 3222503 11 1929445 "OEOEOOOEOOEEEOEEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (3179125+4718592*t)=9537377+14155776*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row86mod128P12 (t : Nat) :
    Path (Y (3179125+4718592*t)) 19 (1074167+1594323*t) 8 280501 "OOEOEOOEOEEOEEEEEEO" := by
  have base : Path 85836395 19 1074167 8 280501 "OOEOEOOEOEEOEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (3179125+4718592*t)=85836395+127401984*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row86mod128P13 (t : Nat) :
    Path (X (2384331+3538944*t)) 17 (1074167+1594323*t) 9 816439 "OOEEEEEOEOEOOEOOO" := by
  have base : Path 7152995 17 1074167 9 816439 "OOEEEEEOEOEOOEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (2384331+3538944*t)=7152995+10616832*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row86mod128P14 (t : Nat) :
    Path (Y (2384331+3538944*t)) 17 (87007031+129140163*t) 11 765553 "OEEOOOOEOEOOOOEEO" := by
  have base : Path 64376957 17 87007031 11 765553 "OEEOOOOEOEOOOOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (2384331+3538944*t)=64376957+95551488*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row86mod128P15 (t : Nat) :
    Path (Y (361711957+536870912*t)) 29 (87007031+129140163*t) 14 2901693901 "OOEOEEOEEEEEEEEOOOOEOEOOOOEEO" := by
  have base : Path 9766222859 29 87007031 14 2901693901 "OOEOEEOEEEEEEEEOOOOEOEOOOOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (361711957+536870912*t)=9766222859+14495514624*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row86mod128 (t : Nat) (ih : Local (361711957+536870912*t)) :
    Transfer (361711957+536870912*t) := by
  intro hx
  have step0 := (P53Three.meeting (row86mod128P00 t) (row86mod128P01 t)).mp hx
  have step1 := (P53Three.meeting (row86mod128P02 t) (row86mod128P03 t)).mp
    ((pay t ih 42917971 63700992 (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row86mod128P04 t) (row86mod128P05 t)).mp
    ((pay t ih 1697439 2519424 (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (row86mod128P06 t) (row86mod128P07 t)).mp
    ((pay t ih 16955251 25165824 (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (row86mod128P08 t) (row86mod128P09 t)).mp
    ((pay t ih 3576519 5308416 (by decide) (by decide) (by decide)) step3)
  have step5 := (P53Three.meeting (row86mod128P10 t) (row86mod128P11 t)).mp
    ((pay t ih 3394899 5038848 (by decide) (by decide) (by decide)) step4)
  have step6 := (P53Three.meeting (row86mod128P12 t) (row86mod128P13 t)).mp
    ((pay t ih 3179125 4718592 (by decide) (by decide) (by decide)) step5)
  exact (P53Three.meeting (row86mod128P14 t) (row86mod128P15 t)).mp
    ((pay t ih 2384331 3538944 (by decide) (by decide) (by decide)) step6)


end P53N17
