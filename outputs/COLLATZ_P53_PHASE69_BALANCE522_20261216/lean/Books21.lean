import Phase13

namespace Phase21
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem p00 (t : Nat) :
    Path (X (21+2048*t)) 9 (11+972*t) 4 367 "OEOEOEEEO" := by
  have base : Path 65 9 11 4 367 "OEOEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (21+2048*t)=65+6144*t by unfold X; omega]
  exact liftAffine (z:=12) base (by decide) (by decide) t

theorem p01 (t : Nat) :
    Path (X (2161+196608*t)) 14 (11+972*t) 3 5129 "OEEEEEEEEEOOEE" := by
  have base : Path 6485 14 11 3 5129 "OEEEEEEEEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (2161+196608*t)=6485+589824*t by unfold X; omega]
  exact liftAffine (z:=36) base (by decide) (by decide) t

theorem p02 (t : Nat) :
    Path (Y (2161+196608*t)) 12 (841448+76527504*t) 10 58025 "OOOOOOOOOOEE" := by
  have base : Path 58367 12 841448 10 58025 "OOOOOOOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2161+196608*t)=58367+5308416*t by unfold Y; omega]
  exact liftAffine (z:=1296) base (by decide) (by decide) t

theorem p03 (t : Nat) :
    Path (X (276697+25165824*t)) 19 (841448+76527504*t) 12 15635011 "OEEOEEEEOOOOOOOOOEO" := by
  have base : Path 830093 19 841448 12 15635011 "OEEOEEEEOOOOOOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (276697+25165824*t)=830093+75497472*t by unfold X; omega]
  exact liftAffine (z:=144) base (by decide) (by decide) t

theorem p04 (t : Nat) :
    Path (Y (276697+25165824*t)) 23 (52589+4782969*t) 10 2934001 "OOOEEOEOEOOEEEOEEEEOOEE" := by
  have base : Path 7470839 23 52589 10 2934001 "OOOEEOEOEOOEEEOEEEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (276697+25165824*t)=7470839+679477248*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem p05 (t : Nat) :
    Path (X (32829+2985984*t)) 12 (52589+4782969*t) 7 9101 "OEOOEOEEOOEO" := by
  have base : Path 98489 12 52589 7 9101 "OEOOEOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (32829+2985984*t)=98489+8957952*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem p06 (t : Nat) :
    Path (Y (32829+2985984*t)) 12 (5843+531441*t) 3 47 "OOEEEOEEEEEE" := by
  have base : Path 886403 12 5843 3 47 "OOEEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (32829+2985984*t)=886403+80621568*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem p07 (t : Nat) :
    Path (X (12967+1179648*t)) 17 (5843+531441*t) 9 125947 "OOOEEOEOOEOEOEEEO" := by
  have base : Path 38903 17 5843 9 125947 "OOOEEOEOOEOEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (12967+1179648*t)=38903+3538944*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem p08 (t : Nat) :
    Path (Y (12967+1179648*t)) 13 (1154+104976*t) 3 85 "OEOEEEOEEEEEE" := by
  have base : Path 350129 13 1154 3 85 "OEOEEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (12967+1179648*t)=350129+31850496*t by unfold Y; omega]
  exact liftAffine (z:=3888) base (by decide) (by decide) t

theorem p09 (t : Nat) :
    Path (X (1617+147456*t)) 10 (1154+104976*t) 5 2417 "OEEEEOOOEO" := by
  have base : Path 4853 10 1154 5 2417 "OEEEEOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1617+147456*t)=4853+442368*t by unfold X; omega]
  exact liftAffine (z:=432) base (by decide) (by decide) t

theorem p10 (t : Nat) :
    Path (Y (1617+147456*t)) 0 (43679+3981312*t) 0 0 "" := by
  have base : Path 43679 0 43679 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (1617+147456*t)=43679+3981312*t by unfold Y; omega]
  exact liftAffine (z:=3981312) base (by decide) (by decide) t

theorem p11 (t : Nat) :
    Path (X (14559+1327104*t)) 0 (43679+3981312*t) 0 0 "" := by
  have base : Path 43679 0 43679 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show X (14559+1327104*t)=43679+3981312*t by unfold X; omega]
  exact liftAffine (z:=3981312) base (by decide) (by decide) t

theorem p12 (t : Nat) :
    Path (Y (14559+1327104*t)) 13 (3887+354294*t) 4 151 "OEOOEEOEEEEEE" := by
  have base : Path 393113 13 3887 4 151 "OEOOEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (14559+1327104*t)=393113+35831808*t by unfold Y; omega]
  exact liftAffine (z:=4374) base (by decide) (by decide) t

theorem p13 (t : Nat) :
    Path (X (807+73728*t)) 12 (3887+354294*t) 8 23849 "OOOEEOEEOOOO" := by
  have base : Path 2423 12 3887 8 23849 "OOOEEOEEOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (807+73728*t)=2423+221184*t by unfold X; omega]
  exact liftAffine (z:=54) base (by decide) (by decide) t

theorem p14 (t : Nat) :
    Path (Y (807+73728*t)) 7 (4601+419904*t) 3 85 "OEOEEEO" := by
  have base : Path 21809 7 4601 3 85 "OEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (807+73728*t)=21809+1990656*t by unfold Y; omega]
  exact liftAffine (z:=15552) base (by decide) (by decide) t

theorem p15 (t : Nat) :
    Path (X (9693+884736*t)) 9 (4601+419904*t) 4 151 "OEOOEEOEE" := by
  have base : Path 29081 9 4601 4 151 "OEOOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (9693+884736*t)=29081+2654208*t by unfold X; omega]
  exact liftAffine (z:=5184) base (by decide) (by decide) t

theorem p16 (t : Nat) :
    Path (Y (9693+884736*t)) 15 (647+59049*t) 4 685 "OOEEEEEOOEEEEEE" := by
  have base : Path 261731 15 647 4 685 "OOEEEEEOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (9693+884736*t)=261731+23887872*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem p17 (t : Nat) :
    Path (X (1813+165888*t)) 11 (647+59049*t) 5 2893 "OEOEOEEEEOO" := by
  have base : Path 5441 11 647 5 2893 "OEOEOEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (1813+165888*t)=5441+497664*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem p18 (t : Nat) :
    Path (Y (1813+165888*t)) 11 (1937+177147*t) 4 325 "OOEOEEEEOEE" := by
  have base : Path 48971 11 1937 4 325 "OOEOEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1813+165888*t)=48971+4478976*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem p19 (t : Nat) :
    Path (X (339+31104*t)) 7 (1937+177147*t) 5 319 "OOEOOEO" := by
  have base : Path 1019 7 1937 5 319 "OOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (339+31104*t)=1019+93312*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem p20 (t : Nat) :
    Path (Y (339+31104*t)) 7 (215+19683*t) 1 1 "OEEEEEE" := by
  have base : Path 9173 7 215 1 1 "OEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (339+31104*t)=9173+839808*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem p21 (t : Nat) :
    Path (X (265+24576*t)) 13 (215+19683*t) 7 18241 "OEEOOEOEOEEOO" := by
  have base : Path 797 13 215 7 18241 "OEEOOEOEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (265+24576*t)=797+73728*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem p22 (t : Nat) :
    Path (Y (265+24576*t)) 11 (2555+236196*t) 6 2065 "OOOEOEEOEEO" := by
  have base : Path 7175 11 2555 6 2065 "OOOEOEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (265+24576*t)=7175+663552*t by unfold Y; omega]
  exact liftAffine (z:=324) base (by decide) (by decide) t

theorem p23 (t : Nat) :
    Path (X (16149+1492992*t)) 9 (2555+236196*t) 3 37 "OEOEOEEEE" := by
  have base : Path 48449 9 2555 3 37 "OEOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (16149+1492992*t)=48449+4478976*t by unfold X; omega]
  exact liftAffine (z:=8748) base (by decide) (by decide) t

theorem p24 (t : Nat) :
    Path (Y (16149+1492992*t)) 11 (17246+1594323*t) 4 325 "OOEOEEEEOEE" := by
  have base : Path 436043 11 17246 4 325 "OOEOEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (16149+1492992*t)=436043+40310784*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem p25 (t : Nat) :
    Path (X (153109+14155776*t)) 19 (17246+1594323*t) 9 898141 "OEOEOEEEOEEOOOEEOEO" := by
  have base : Path 459329 19 17246 9 898141 "OEOEOEEEOEEOOOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (153109+14155776*t)=459329+42467328*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem p26 (t : Nat) :
    Path (Y (153109+14155776*t)) 10 (109001+10077696*t) 3 23 "OOEOEEEEEE" := by
  have base : Path 4133963 10 109001 3 23 "OOEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (153109+14155776*t)=4133963+382205952*t by unfold Y; omega]
  exact liftAffine (z:=373248) base (by decide) (by decide) t

theorem p27 (t : Nat) :
    Path (X (17011+1572864*t)) 10 (109001+10077696*t) 7 3479 "OOEOOOEOEO" := by
  have base : Path 51035 10 109001 7 3479 "OOEOOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (17011+1572864*t)=51035+4718592*t by unfold X; omega]
  exact liftAffine (z:=4608) base (by decide) (by decide) t

theorem p28 (t : Nat) :
    Path (Y (17011+1572864*t)) 19 (71+6561*t) 4 19771 "OEEEEOEEEEOEEEOEEEE" := by
  have base : Path 459317 19 71 4 19771 "OEEEEOEEEEOEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (17011+1572864*t)=459317+42467328*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem p29 (t : Nat) :
    Path (Y (21+2048*t)) 11 (71+6561*t) 5 2767 "OOEOEEEEEOO" := by
  have base : Path 587 11 71 5 2767 "OOEOEEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (21+2048*t)=587+55296*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

end Phase21
