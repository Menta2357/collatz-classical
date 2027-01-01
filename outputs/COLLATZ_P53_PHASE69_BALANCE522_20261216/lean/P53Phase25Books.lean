import Phase13

namespace P53Phase25Books
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem p00 (t : Nat) : Path (X (25+2048*t)) 8 (26+1944*t) 4 419 "OEEOEEOO" := by
  have base : Path 77 8 26 4 419 "OEEOEEOO" := by
    unfold Path; decide +kernel
  rw [show X (25+2048*t)=77+6144*t by unfold X; omega]
  exact liftAffine (z:=24) base (by decide) (by decide) t

theorem p01 (t : Nat) : Path (X (985+73728*t)) 10 (26+1944*t) 2 11 "OEEOEEEEEE" := by
  have base : Path 2957 10 26 2 11 "OEEOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (985+73728*t)=2957+221184*t by unfold X; omega]
  exact liftAffine (z:=216) base (by decide) (by decide) t

theorem p02 (t : Nat) : Path (Y (985+73728*t)) 5 (22457+1679616*t) 3 19 "OOOEE" := by
  have base : Path 26615 5 22457 3 19 "OOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (985+73728*t)=26615+1990656*t by unfold Y; omega]
  exact liftAffine (z:=62208) base (by decide) (by decide) t

theorem p03 (t : Nat) : Path (X (4435+331776*t)) 4 (22457+1679616*t) 3 23 "OOEO" := by
  have base : Path 13307 4 22457 3 23 "OOEO" := by
    unfold Path; decide +kernel
  rw [show X (4435+331776*t)=13307+995328*t by unfold X; omega]
  exact liftAffine (z:=62208) base (by decide) (by decide) t

theorem p04 (t : Nat) : Path (Y (4435+331776*t)) 7 (2807+209952*t) 1 1 "OEEEEEE" := by
  have base : Path 119765 7 2807 1 1 "OEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (4435+331776*t)=119765+8957952*t by unfold Y; omega]
  exact liftAffine (z:=69984) base (by decide) (by decide) t

theorem p05 (t : Nat) : Path (X (10507+786432*t)) 13 (2807+209952*t) 6 14677 "OOEEEEOEOEEOO" := by
  have base : Path 31523 13 2807 6 14677 "OOEEEEOEOEEOO" := by
    unfold Path; decide +kernel
  rw [show X (10507+786432*t)=31523+2359296*t by unfold X; omega]
  exact liftAffine (z:=288) base (by decide) (by decide) t

theorem p06 (t : Nat) : Path (Y (10507+786432*t)) 18 (263+19683*t) 5 2585 "OEEOOOEEEEEOEEEEEE" := by
  have base : Path 283709 18 263 5 2585 "OEEOOOEEEEEOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (10507+786432*t)=283709+21233664*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem p07 (t : Nat) : Path (X (166873+12582912*t)) 22 (263+19683*t) 7 8243825 "OEEOEEEEEEEEEEOOEEOOEO" := by
  have base : Path 500621 22 263 7 8243825 "OEEOEEEEEEEEEEOOEEOOEO" := by
    unfold Path; decide +kernel
  rw [show X (166873+12582912*t)=500621+37748736*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem p08 (t : Nat) : Path (Y (166873+12582912*t)) 8 (4276793+322486272*t) 5 395 "OOOEEOEO" := by
  have base : Path 4505591 8 4276793 5 395 "OOOEEOEO" := by
    unfold Path; decide +kernel
  rw [show Y (166873+12582912*t)=4505591+339738624*t by unfold Y; omega]
  exact liftAffine (z:=1327104) base (by decide) (by decide) t

theorem p09 (t : Nat) : Path (X (2534395+191102976*t)) 4 (4276793+322486272*t) 2 5 "OOEE" := by
  have base : Path 7603187 4 4276793 2 5 "OOEE" := by
    unfold Path; decide +kernel
  rw [show X (2534395+191102976*t)=7603187+573308928*t by unfold X; omega]
  exact liftAffine (z:=35831808) base (by decide) (by decide) t

theorem p10 (t : Nat) : Path (Y (2534395+191102976*t)) 17 (14096+1062882*t) 3 16417 "OEEOEEEEEEEEEEOEE" := by
  have base : Path 68428685 17 14096 3 16417 "OEEOEEEEEEEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (2534395+191102976*t)=68428685+5159780352*t by unfold Y; omega]
  exact liftAffine (z:=39366) base (by decide) (by decide) t

theorem p11 (t : Nat) : Path (X (26397+1990656*t)) 12 (14096+1062882*t) 6 5519 "OEOOEEEOEOEO" := by
  have base : Path 79193 12 14096 6 5519 "OEOOEEEOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (26397+1990656*t)=79193+5971968*t by unfold X; omega]
  exact liftAffine (z:=1458) base (by decide) (by decide) t

theorem p12 (t : Nat) : Path (Y (26397+1990656*t)) 9 (37586+2834352*t) 3 79 "OOEEEEOEE" := by
  have base : Path 712739 9 37586 3 79 "OOEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (26397+1990656*t)=712739+53747712*t by unfold Y; omega]
  exact liftAffine (z:=104976) base (by decide) (by decide) t

theorem p13 (t : Nat) : Path (X (11731+884736*t)) 11 (37586+2834352*t) 7 4663 "OOEOOEOEOEO" := by
  have base : Path 35195 11 37586 7 4663 "OOEOOEOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (11731+884736*t)=35195+2654208*t by unfold X; omega]
  exact liftAffine (z:=1296) base (by decide) (by decide) t

theorem p14 (t : Nat) : Path (Y (11731+884736*t)) 15 (29+2187*t) 1 1 "OEEEEEEEEEEEEEE" := by
  have base : Path 316757 15 29 1 1 "OEEEEEEEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (11731+884736*t)=316757+23887872*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem p15 (t : Nat) : Path (X (157+12288*t)) 12 (29+2187*t) 5 3845 "OEOOEEEEEOEO" := by
  have base : Path 473 12 29 5 3845 "OEOOEEEEEOEO" := by
    unfold Path; decide +kernel
  rw [show X (157+12288*t)=473+36864*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem p16 (t : Nat) : Path (Y (157+12288*t)) 11 (506+39366*t) 5 1351 "OOEEEEOOOEE" := by
  have base : Path 4259 11 506 5 1351 "OOEEEEOOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (157+12288*t)=4259+331776*t by unfold Y; omega]
  exact liftAffine (z:=162) base (by decide) (by decide) t

theorem p17 (t : Nat) : Path (X (265+20736*t)) 7 (506+39366*t) 4 211 "OEEOOEO" := by
  have base : Path 797 7 506 4 211 "OEEOOEO" := by
    unfold Path; decide +kernel
  rw [show X (265+20736*t)=797+62208*t by unfold X; omega]
  exact liftAffine (z:=486) base (by decide) (by decide) t

theorem p18 (t : Nat) : Path (Y (265+20736*t)) 0 (7175+559872*t) 0 0 "" := by
  have base : Path 7175 0 7175 0 0 "" := by
    unfold Path; decide +kernel
  rw [show Y (265+20736*t)=7175+559872*t by unfold Y; omega]
  exact liftAffine (z:=559872) base (by decide) (by decide) t

theorem p19 (t : Nat) : Path (X (20155+1572864*t)) 11 (7175+559872*t) 5 919 "OOEEOEEOOEE" := by
  have base : Path 60467 11 7175 5 919 "OOEEOEEOOEE" := by
    unfold Path; decide +kernel
  rw [show X (20155+1572864*t)=60467+4718592*t by unfold X; omega]
  exact liftAffine (z:=2304) base (by decide) (by decide) t

theorem p20 (t : Nat) : Path (Y (20155+1572864*t)) 16 (2018+157464*t) 5 9833 "OEEOEEOEOEEEEOEE" := by
  have base : Path 544205 16 2018 5 9833 "OEEOEEOEOEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (20155+1572864*t)=544205+42467328*t by unfold Y; omega]
  exact liftAffine (z:=648) base (by decide) (by decide) t

theorem p21 (t : Nat) : Path (X (5035+393216*t)) 14 (2018+157464*t) 7 23903 "OOEEEOEOOEEOEO" := by
  have base : Path 15107 14 2018 7 23903 "OOEEEOEOOEEOEO" := by
    unfold Path; decide +kernel
  rw [show X (5035+393216*t)=15107+1179648*t by unfold X; omega]
  exact liftAffine (z:=72) base (by decide) (by decide) t

theorem p22 (t : Nat) : Path (Y (5035+393216*t)) 14 (6050+472392*t) 6 4715 "OEEOOEOEOEEOEE" := by
  have base : Path 135965 14 6050 6 4715 "OEEOOEOEOEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (5035+393216*t)=135965+10616832*t by unfold Y; omega]
  exact liftAffine (z:=648) base (by decide) (by decide) t

theorem p23 (t : Nat) : Path (X (322225+25165824*t)) 20 (6050+472392*t) 8 1517003 "OEEEEEOEOEOEOEEOEOEO" := by
  have base : Path 966677 20 6050 8 1517003 "OEEEEEOEOEOEOEEOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (322225+25165824*t)=966677+75497472*t by unfold X; omega]
  exact liftAffine (z:=72) base (by decide) (by decide) t

theorem p24 (t : Nat) : Path (Y (322225+25165824*t)) 23 (20414+1594323*t) 9 1073827 "OOOOOOEOEEEOEEEEEEEEOEE" := by
  have base : Path 8700095 23 20414 9 1073827 "OOOOOOEOEEEOEEEEEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (322225+25165824*t)=8700095+679477248*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem p25 (t : Nat) : Path (X (50973+3981312*t)) 14 (20414+1594323*t) 7 24749 "OEOOEEEOEOEOEO" := by
  have base : Path 152921 14 20414 7 24749 "OEOOEEEOEOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (50973+3981312*t)=152921+11943936*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem p26 (t : Nat) : Path (Y (50973+3981312*t)) 9 (72578+5668704*t) 3 79 "OOEEEEOEE" := by
  have base : Path 1376291 9 72578 3 79 "OOEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (50973+3981312*t)=1376291+107495424*t by unfold Y; omega]
  exact liftAffine (z:=209952) base (by decide) (by decide) t

theorem p27 (t : Nat) : Path (X (60411+4718592*t)) 14 (72578+5668704*t) 8 35117 "OOEEOEOOEOEOEO" := by
  have base : Path 181235 14 72578 8 35117 "OOEEOEOOEOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (60411+4718592*t)=181235+14155776*t by unfold X; omega]
  exact liftAffine (z:=864) base (by decide) (by decide) t

theorem p28 (t : Nat) : Path (Y (60411+4718592*t)) 18 (56+4374*t) 2 11 "OEEOEEEEEEEEEEEEEE" := by
  have base : Path 1631117 18 56 2 11 "OEEOEEEEEEEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (60411+4718592*t)=1631117+127401984*t by unfold Y; omega]
  exact liftAffine (z:=486) base (by decide) (by decide) t

theorem p29 (t : Nat) : Path (X (1857+147456*t)) 13 (56+4374*t) 4 7339 "OEEEOEEEEEOEO" := by
  have base : Path 5573 13 56 4 7339 "OEEEOEEEEEOEO" := by
    unfold Path; decide +kernel
  rw [show X (1857+147456*t)=5573+442368*t by unfold X; omega]
  exact liftAffine (z:=54) base (by decide) (by decide) t

theorem p30 (t : Nat) : Path (Y (1857+147456*t)) 0 (50159+3981312*t) 0 0 "" := by
  have base : Path 50159 0 50159 0 0 "" := by
    unfold Path; decide +kernel
  rw [show Y (1857+147456*t)=50159+3981312*t by unfold Y; omega]
  exact liftAffine (z:=3981312) base (by decide) (by decide) t

theorem p31 (t : Nat) : Path (X (9907+786432*t)) 4 (50159+3981312*t) 3 23 "OOEO" := by
  have base : Path 29723 4 50159 3 23 "OOEO" := by
    unfold Path; decide +kernel
  rw [show X (9907+786432*t)=29723+2359296*t by unfold X; omega]
  exact liftAffine (z:=147456) base (by decide) (by decide) t

theorem p32 (t : Nat) : Path (Y (9907+786432*t)) 10 (21161+1679616*t) 4 635 "OEEEEOOOEE" := by
  have base : Path 267509 10 21161 4 635 "OEEEEOOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (9907+786432*t)=267509+21233664*t by unfold Y; omega]
  exact liftAffine (z:=20736) base (by decide) (by decide) t

theorem p33 (t : Nat) : Path (X (4179+331776*t)) 4 (21161+1679616*t) 3 23 "OOEO" := by
  have base : Path 12539 4 21161 3 23 "OOEO" := by
    unfold Path; decide +kernel
  rw [show X (4179+331776*t)=12539+995328*t by unfold X; omega]
  exact liftAffine (z:=62208) base (by decide) (by decide) t

theorem p34 (t : Nat) : Path (Y (4179+331776*t)) 10 (992+78732*t) 2 131 "OEEEEEEOEE" := by
  have base : Path 112853 10 992 2 131 "OEEEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (4179+331776*t)=112853+8957952*t by unfold Y; omega]
  exact liftAffine (z:=8748) base (by decide) (by decide) t

theorem p35 (t : Nat) : Path (Y (25+2048*t)) 9 (992+78732*t) 6 1249 "OOOEEOOEO" := by
  have base : Path 695 9 992 6 1249 "OOOEEOOEO" := by
    unfold Path; decide +kernel
  rw [show Y (25+2048*t)=695+55296*t by unfold Y; omega]
  exact liftAffine (z:=108) base (by decide) (by decide) t

end P53Phase25Books
