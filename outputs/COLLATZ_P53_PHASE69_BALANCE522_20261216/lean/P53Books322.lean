import P53Phase25

namespace P53Local322
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem path0_00 (t : Nat) :
    Path (X (1+6144*t)) 5 (2+5184*t) 2 19 "OEEEO" := by
  have base : Path 5 5 2 2 19 "OEEEO" := by
    unfold Path; decide +kernel
  rw [show X (1+6144*t)=5+18432*t by unfold X; omega]
  exact liftAffine (z:=576) base (by decide) (by decide) t

theorem path0_01 (t : Nat) :
    Path (X (37+98304*t)) 9 (2+5184*t) 2 7 "OEOEEEEEE" := by
  have base : Path 113 9 2 2 7 "OEOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (37+98304*t)=113+294912*t by unfold X; omega]
  exact liftAffine (z:=576) base (by decide) (by decide) t

theorem path0_02 (t : Nat) :
    Path (Y (37+98304*t)) 0 (1019+2654208*t) 0 0 "" := by
  have base : Path 1019 0 1019 0 0 "" := by
    unfold Path; decide +kernel
  rw [show Y (37+98304*t)=1019+2654208*t by unfold Y; omega]
  exact liftAffine (z:=2654208) base (by decide) (by decide) t

theorem path0_03 (t : Nat) :
    Path (X (339+884736*t)) 0 (1019+2654208*t) 0 0 "" := by
  have base : Path 1019 0 1019 0 0 "" := by
    unfold Path; decide +kernel
  rw [show X (339+884736*t)=1019+2654208*t by unfold X; omega]
  exact liftAffine (z:=2654208) base (by decide) (by decide) t

theorem path0_04 (t : Nat) :
    Path (Y (339+884736*t)) 12 (182+472392*t) 4 2459 "OEEEEEEOOOEE" := by
  have base : Path 9173 12 182 4 2459 "OEEEEEEOOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (339+884736*t)=9173+23887872*t by unfold Y; omega]
  exact liftAffine (z:=5832) base (by decide) (by decide) t

theorem path0_05 (t : Nat) :
    Path (X (73+196608*t)) 13 (182+472392*t) 8 40963 "OEEOOEEOOOOEO" := by
  have base : Path 221 13 182 8 40963 "OEEOOEEOOOOEO" := by
    unfold Path; decide +kernel
  rw [show X (73+196608*t)=221+589824*t by unfold X; omega]
  exact liftAffine (z:=72) base (by decide) (by decide) t

theorem path0_06 (t : Nat) :
    Path (Y (73+196608*t)) 16 (200+531441*t) 8 44249 "OOOEOEOEOOEEEEEO" := by
  have base : Path 1991 16 200 8 44249 "OOOEOEOEOOEEEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (73+196608*t)=1991+5308416*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem path0_07 (t : Nat) :
    Path (X (14203+37748736*t)) 22 (200+531441*t) 9 148487 "OOEEOEOEOOEOEOEOEEEEEE" := by
  have base : Path 42611 22 200 9 148487 "OOEEOEOEOOEOEOEOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (14203+37748736*t)=42611+113246208*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem path0_08 (t : Nat) :
    Path (Y (14203+37748736*t)) 18 (119+314928*t) 4 131555 "OEEOEEEOEEEEEEEEEO" := by
  have base : Path 383501 18 119 4 131555 "OEEOEEEOEEEEEEEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (14203+37748736*t)=383501+1019215872*t by unfold Y; omega]
  exact liftAffine (z:=3888) base (by decide) (by decide) t

theorem path0_09 (t : Nat) :
    Path (X (93+248832*t)) 6 (119+314928*t) 3 29 "OEOOEE" := by
  have base : Path 281 6 119 3 29 "OEOOEE" := by
    unfold Path; decide +kernel
  rw [show X (93+248832*t)=281+746496*t by unfold X; omega]
  exact liftAffine (z:=11664) base (by decide) (by decide) t

theorem path0_10 (t : Nat) :
    Path (Y (93+248832*t)) 8 (89+236196*t) 2 5 "OOEEEEEE" := by
  have base : Path 2531 8 89 2 5 "OOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (93+248832*t)=2531+6718464*t by unfold Y; omega]
  exact liftAffine (z:=26244) base (by decide) (by decide) t

theorem path0_11 (t : Nat) :
    Path (X (61+165888*t)) 9 (89+236196*t) 5 613 "OEOOEOEEO" := by
  have base : Path 185 9 89 5 613 "OEOOEOEEO" := by
    unfold Path; decide +kernel
  rw [show X (61+165888*t)=185+497664*t by unfold X; omega]
  exact liftAffine (z:=972) base (by decide) (by decide) t

theorem path0_12 (t : Nat) :
    Path (Y (61+165888*t)) 10 (44+118098*t) 3 47 "OOEEEOEEEE" := by
  have base : Path 1667 10 44 3 47 "OOEEEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (61+165888*t)=1667+4478976*t by unfold Y; omega]
  exact liftAffine (z:=4374) base (by decide) (by decide) t

theorem path0_13 (t : Nat) :
    Path (X (139+393216*t)) 16 (44+118098*t) 8 134525 "OOEEEEOOEOOEEEOO" := by
  have base : Path 419 16 44 8 134525 "OOEEEEOOEOOEEEOO" := by
    unfold Path; decide +kernel
  rw [show X (139+393216*t)=419+1179648*t by unfold X; omega]
  exact liftAffine (z:=18) base (by decide) (by decide) t

theorem path0_14 (t : Nat) :
    Path (Y (139+393216*t)) 14 (56+157464*t) 5 665 "OEEOOOEOEEEEEE" := by
  have base : Path 3773 14 56 5 665 "OEEOOOEOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (139+393216*t)=3773+10616832*t by unfold Y; omega]
  exact liftAffine (z:=648) base (by decide) (by decide) t

theorem path0_15 (t : Nat) :
    Path (X (4953+14155776*t)) 16 (56+157464*t) 5 58793 "OEEOEEEOEEEEEOEO" := by
  have base : Path 14861 16 56 5 58793 "OEEOEEEOEEEEEOEO" := by
    unfold Path; decide +kernel
  rw [show X (4953+14155776*t)=14861+42467328*t by unfold X; omega]
  exact liftAffine (z:=648) base (by decide) (by decide) t

theorem path0_16 (t : Nat) :
    Path (Y (4953+14155776*t)) 19 (62+177147*t) 5 4363 "OOOEEOEEEEEEOEEEEEE" := by
  have base : Path 133751 19 62 5 4363 "OOOEEOEEEEEEOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (4953+14155776*t)=133751+382205952*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem path0_17 (t : Nat) :
    Path (X (1081+3145728*t)) 20 (62+177147*t) 9 1140377 "OEEOEOEOEEOEOEOEOEEO" := by
  have base : Path 3245 20 62 9 1140377 "OEEOEOEOEEOEOEOEOEEO" := by
    unfold Path; decide +kernel
  rw [show X (1081+3145728*t)=3245+9437184*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem path0_18 (t : Nat) :
    Path (Y (1081+3145728*t)) 15 (650+1889568*t) 6 7297 "OOOEEEEOEOEEOEE" := by
  have base : Path 29207 15 650 6 7297 "OOOEEEEOEOEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (1081+3145728*t)=29207+84934656*t by unfold Y; omega]
  exact liftAffine (z:=2592) base (by decide) (by decide) t

theorem path0_19 (t : Nat) :
    Path (X (1617+4718592*t)) 14 (650+1889568*t) 7 36089 "OEEEEOOOEOEOEO" := by
  have base : Path 4853 14 650 7 36089 "OEEEEOOOEOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (1617+4718592*t)=4853+14155776*t by unfold X; omega]
  exact liftAffine (z:=864) base (by decide) (by decide) t

theorem path0_20 (t : Nat) :
    Path (Y (1617+4718592*t)) 14 (157427+459165024*t) 10 82697 "OOOOOEOOOEEEOO" := by
  have base : Path 43679 14 157427 10 82697 "OOOOOEOOOEEEOO" := by
    unfold Path; decide +kernel
  rw [show Y (1617+4718592*t)=43679+127401984*t by unfold Y; omega]
  exact liftAffine (z:=7776) base (by decide) (by decide) t

theorem path0_21 (t : Nat) :
    Path (X (3727389+10871635968*t)) 22 (157427+459165024*t) 10 798527 "OEOOEEEOOEEOOOEOEOEEEE" := by
  have base : Path 11182169 22 157427 10 798527 "OEOOEEEOOEEOOOEOEOEEEE" := by
    unfold Path; decide +kernel
  rw [show X (3727389+10871635968*t)=11182169+32614907904*t by unfold X; omega]
  exact liftAffine (z:=7776) base (by decide) (by decide) t

theorem path0_22 (t : Nat) :
    Path (Y (3727389+10871635968*t)) 27 (1640+4782969*t) 7 18437119 "OOEEEEOEOEEEEOEEEEEOEEEEOEE" := by
  have base : Path 100639523 27 1640 7 18437119 "OOEEEEOEOEEEEOEEEEEOEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (3727389+10871635968*t)=100639523+293534171136*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem path0_23 (t : Nat) :
    Path (X (601+1769472*t)) 16 (1640+4782969*t) 10 895595 "OEEOEEEOOOOOOOEO" := by
  have base : Path 1805 16 1640 10 895595 "OEEOEEEOOOOOOOEO" := by
    unfold Path; decide +kernel
  rw [show X (601+1769472*t)=1805+5308416*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem path0_24 (t : Nat) :
    Path (Y (601+1769472*t)) 15 (362+1062882*t) 6 17953 "OOOEEOEEOEEEEEO" := by
  have base : Path 16247 15 362 6 17953 "OOOEEOEEOEEEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (601+1769472*t)=16247+47775744*t by unfold Y; omega]
  exact liftAffine (z:=1458) base (by decide) (by decide) t

theorem path0_25 (t : Nat) :
    Path (X (38497+113246208*t)) 21 (362+1062882*t) 8 1419451 "OEEEOOOEEEEEEEOOEOOEE" := by
  have base : Path 115493 21 362 8 1419451 "OEEEOOOEEEEEEEOOEOOEE" := by
    unfold Path; decide +kernel
  rw [show X (38497+113246208*t)=115493+339738624*t by unfold X; omega]
  exact liftAffine (z:=162) base (by decide) (by decide) t

theorem path0_26 (t : Nat) :
    Path (Y (38497+113246208*t)) 22 (542+1594323*t) 7 59675 "OOOOEEOEEEEEEOEOEEEEEE" := by
  have base : Path 1039439 22 542 7 59675 "OOOOEEOEEEEEEOEOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (38497+113246208*t)=1039439+3057647616*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem path0_27 (t : Nat) :
    Path (X (1597+4718592*t)) 19 (542+1594323*t) 10 1142239 "OEOOEOEEOEEOEOOEOEO" := by
  have base : Path 4793 19 542 10 1142239 "OEOOEOEEOEEOEOOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (1597+4718592*t)=4793+14155776*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem path0_28 (t : Nat) :
    Path (Y (1597+4718592*t)) 19 (20+59049*t) 5 2983 "OOEEEOEEEOOEEEEEEEE" := by
  have base : Path 43139 19 20 5 2983 "OOEEEOEEEOOEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (1597+4718592*t)=43139+127401984*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem path0_29 (t : Nat) :
    Path (X (43+147456*t)) 14 (20+59049*t) 7 41183 "OOEEEOEEEOOOEO" := by
  have base : Path 131 14 20 7 41183 "OOEEEOEEEOOOEO" := by
    unfold Path; decide +kernel
  rw [show X (43+147456*t)=131+442368*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem path0_30 (t : Nat) :
    Path (Y (43+147456*t)) 0 (1181+3981312*t) 0 0 "" := by
  have base : Path 1181 0 1181 0 0 "" := by
    unfold Path; decide +kernel
  rw [show Y (43+147456*t)=1181+3981312*t by unfold Y; omega]
  exact liftAffine (z:=3981312) base (by decide) (by decide) t

theorem path0_31 (t : Nat) :
    Path (X (349+1179648*t)) 3 (1181+3981312*t) 2 7 "OEO" := by
  have base : Path 1049 3 1181 2 7 "OEO" := by
    unfold Path; decide +kernel
  rw [show X (349+1179648*t)=1049+3538944*t by unfold X; omega]
  exact liftAffine (z:=442368) base (by decide) (by decide) t

theorem path0_32 (t : Nat) :
    Path (Y (349+1179648*t)) 14 (47+157464*t) 4 5165 "OOEEEEEEEEOOEE" := by
  have base : Path 9443 14 47 4 5165 "OOEEEEEEEEOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (349+1179648*t)=9443+31850496*t by unfold Y; omega]
  exact liftAffine (z:=1944) base (by decide) (by decide) t

theorem path0_33 (t : Nat) :
    Path (X (85+294912*t)) 12 (47+157464*t) 6 5159 "OEOEOEOEEOEO" := by
  have base : Path 257 12 47 6 5159 "OEOEOEOEEOEO" := by
    unfold Path; decide +kernel
  rw [show X (85+294912*t)=257+884736*t by unfold X; omega]
  exact liftAffine (z:=216) base (by decide) (by decide) t

theorem path0_34 (t : Nat) :
    Path (Y (85+294912*t)) 15 (155+531441*t) 7 16135 "OOEOEEOEOEEOOEE" := by
  have base : Path 2315 15 155 7 16135 "OOEOEEOEOEEOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (85+294912*t)=2315+7962624*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem path0_35 (t : Nat) :
    Path (Y (1+6144*t)) 11 (155+531441*t) 8 9073 "OOOOEOEOOEO" := by
  have base : Path 47 11 155 8 9073 "OOOOEOEOOEO" := by
    unfold Path; decide +kernel
  rw [show Y (1+6144*t)=47+165888*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem path1_00 (t : Nat) :
    Path (X (2049+6144*t)) 1 (9224+27648*t) 1 1 "O" := by
  have base : Path 6149 1 9224 1 1 "O" := by
    unfold Path; decide +kernel
  rw [show X (2049+6144*t)=6149+18432*t by unfold X; omega]
  exact liftAffine (z:=9216) base (by decide) (by decide) t

theorem path1_01 (t : Nat) :
    Path (X (131185+393216*t)) 7 (9224+27648*t) 1 1 "OEEEEEE" := by
  have base : Path 393557 7 9224 1 1 "OEEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (131185+393216*t)=393557+1179648*t by unfold X; omega]
  exact liftAffine (z:=9216) base (by decide) (by decide) t

theorem path1_02 (t : Nat) :
    Path (Y (131185+393216*t)) 0 (3542015+10616832*t) 0 0 "" := by
  have base : Path 3542015 0 3542015 0 0 "" := by
    unfold Path; decide +kernel
  rw [show Y (131185+393216*t)=3542015+10616832*t by unfold Y; omega]
  exact liftAffine (z:=10616832) base (by decide) (by decide) t

theorem path1_03 (t : Nat) :
    Path (X (1049485+3145728*t)) 3 (3542015+10616832*t) 2 7 "OEO" := by
  have base : Path 3148457 3 3542015 2 7 "OEO" := by
    unfold Path; decide +kernel
  rw [show X (1049485+3145728*t)=3148457+9437184*t by unfold X; omega]
  exact liftAffine (z:=1179648) base (by decide) (by decide) t

theorem path1_04 (t : Nat) :
    Path (Y (1049485+3145728*t)) 20 (4787120+14348907*t) 11 1377215 "OOEEOEOOEOOEOEEOOOEE" := by
  have base : Path 28336115 20 4787120 11 1377215 "OOEEOEOOEOOEOEEOOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (1049485+3145728*t)=28336115+84934656*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem path1_05 (t : Nat) :
    Path (X (33583525+100663296*t)) 25 (4787120+14348907*t) 13 130341469 "OEOEEEEOEOOEOOEOOEEEOOOEO" := by
  have base : Path 100750577 25 4787120 13 130341469 "OEOEEEEOEOOEOOEOOEEEOOOEO" := by
    unfold Path; decide +kernel
  rw [show X (33583525+100663296*t)=100750577+301989888*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem path1_06 (t : Nat) :
    Path (Y (33583525+100663296*t)) 16 (10086434+30233088*t) 6 1469 "OOEOOEOEEOEEEEEE" := by
  have base : Path 906755195 16 10086434 6 1469 "OOEOOEOEEOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (33583525+100663296*t)=906755195+2717908992*t by unfold Y; omega]
  exact liftAffine (z:=41472) base (by decide) (by decide) t

theorem path1_07 (t : Nat) :
    Path (X (3542011+10616832*t)) 8 (10086434+30233088*t) 5 599 "OOEEOEOO" := by
  have base : Path 10626035 8 10086434 5 599 "OOEEOEOO" := by
    unfold Path; decide +kernel
  rw [show X (3542011+10616832*t)=10626035+31850496*t by unfold X; omega]
  exact liftAffine (z:=124416) base (by decide) (by decide) t

theorem path1_08 (t : Nat) :
    Path (Y (3542011+10616832*t)) 12 (210134+629856*t) 2 11 "OEEOEEEEEEEE" := by
  have base : Path 95634317 12 210134 2 11 "OEEOEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (3542011+10616832*t)=95634317+286654464*t by unfold Y; omega]
  exact liftAffine (z:=69984) base (by decide) (by decide) t

theorem path1_09 (t : Nat) :
    Path (Y (2049+6144*t)) 6 (210134+629856*t) 5 227 "OOOOEO" := by
  have base : Path 55343 6 210134 5 227 "OOOOEO" := by
    unfold Path; decide +kernel
  rw [show Y (2049+6144*t)=55343+165888*t by unfold Y; omega]
  exact liftAffine (z:=2592) base (by decide) (by decide) t

theorem path2_00 (t : Nat) :
    Path (X (27+2048*t)) 5 (71+5184*t) 3 31 "OOEEO" := by
  have base : Path 83 5 71 3 31 "OOEEO" := by
    unfold Path; decide +kernel
  rw [show X (27+2048*t)=83+6144*t by unfold X; omega]
  exact liftAffine (z:=192) base (by decide) (by decide) t

theorem path2_01 (t : Nat) :
    Path (X (1345+98304*t)) 9 (71+5184*t) 2 19 "OEEEOEEEE" := by
  have base : Path 4037 9 71 2 19 "OEEEOEEEE" := by
    unfold Path; decide +kernel
  rw [show X (1345+98304*t)=4037+294912*t by unfold X; omega]
  exact liftAffine (z:=576) base (by decide) (by decide) t

theorem path2_02 (t : Nat) :
    Path (Y (1345+98304*t)) 12 (174611+12754584*t) 9 24851 "OOOOEOOOEOEO" := by
  have base : Path 36335 12 174611 9 24851 "OOOOEOOOEOEO" := by
    unfold Path; decide +kernel
  rw [show Y (1345+98304*t)=36335+2654208*t by unfold Y; omega]
  exact liftAffine (z:=648) base (by decide) (by decide) t

theorem path2_03 (t : Nat) :
    Path (X (2756167+201326592*t)) 23 (174611+12754584*t) 11 2730547 "OOOEEEOOEEOOEOEOEOEEOEE" := by
  have base : Path 8268503 23 174611 11 2730547 "OOOEEEOOEEOOEOEOEOEEOEE" := by
    unfold Path; decide +kernel
  rw [show X (2756167+201326592*t)=8268503+603979776*t by unfold X; omega]
  exact liftAffine (z:=72) base (by decide) (by decide) t

theorem path2_04 (t : Nat) :
    Path (Y (2756167+201326592*t)) 18 (22994+1679616*t) 4 287 "OEOEEOEOEEEEEEEEEE" := by
  have base : Path 74416529 18 22994 4 287 "OEOEEOEOEEEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (2756167+201326592*t)=74416529+5435817984*t by unfold Y; omega]
  exact liftAffine (z:=20736) base (by decide) (by decide) t

theorem path2_05 (t : Nat) :
    Path (X (3027+221184*t)) 5 (22994+1679616*t) 4 85 "OOEOO" := by
  have base : Path 9083 5 22994 4 85 "OOEOO" := by
    unfold Path; decide +kernel
  rw [show X (3027+221184*t)=9083+663552*t by unfold X; omega]
  exact liftAffine (z:=20736) base (by decide) (by decide) t

theorem path2_06 (t : Nat) :
    Path (Y (3027+221184*t)) 7 (1916+139968*t) 1 1 "OEEEEEE" := by
  have base : Path 81749 7 1916 1 1 "OEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (3027+221184*t)=81749+5971968*t by unfold Y; omega]
  exact liftAffine (z:=46656) base (by decide) (by decide) t

theorem path2_07 (t : Nat) :
    Path (X (4033+294912*t)) 9 (1916+139968*t) 4 811 "OEEEOEEOO" := by
  have base : Path 12101 9 1916 4 811 "OEEEOEEOO" := by
    unfold Path; decide +kernel
  rw [show X (4033+294912*t)=12101+884736*t by unfold X; omega]
  exact liftAffine (z:=1728) base (by decide) (by decide) t

theorem path2_08 (t : Nat) :
    Path (Y (4033+294912*t)) 15 (2423+177147*t) 6 745 "OOOOEOOEEEEEEEE" := by
  have base : Path 108911 15 2423 6 745 "OOOOEOOEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (4033+294912*t)=108911+7962624*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem path2_09 (t : Nat) :
    Path (X (6045+442368*t)) 14 (2423+177147*t) 7 32813 "OEOOEEEEOEOOEO" := by
  have base : Path 18137 14 2423 7 32813 "OEOOEEEEOEOOEO" := by
    unfold Path; decide +kernel
  rw [show X (6045+442368*t)=18137+1327104*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem path2_10 (t : Nat) :
    Path (Y (6045+442368*t)) 4 (91820+6718464*t) 2 5 "OOEE" := by
  have base : Path 163235 4 91820 2 5 "OOEE" := by
    unfold Path; decide +kernel
  rw [show Y (6045+442368*t)=163235+11943936*t by unfold Y; omega]
  exact liftAffine (z:=746496) base (by decide) (by decide) t

theorem path2_11 (t : Nat) :
    Path (X (687865+50331648*t)) 14 (91820+6718464*t) 6 16667 "OEEOEOOEEEEOEO" := by
  have base : Path 2063597 14 91820 6 16667 "OEEOEOOEEEEOEO" := by
    unfold Path; decide +kernel
  rw [show X (687865+50331648*t)=2063597+150994944*t by unfold X; omega]
  exact liftAffine (z:=9216) base (by decide) (by decide) t

theorem path2_12 (t : Nat) :
    Path (Y (687865+50331648*t)) 11 (734552+53747712*t) 4 121 "OOOEEEOEEEE" := by
  have base : Path 18572375 11 734552 4 121 "OOOEEEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (687865+50331648*t)=18572375+1358954496*t by unfold Y; omega]
  exact liftAffine (z:=663552) base (by decide) (by decide) t

theorem path2_13 (t : Nat) :
    Path (X (435289+31850496*t)) 4 (734552+53747712*t) 2 11 "OEEO" := by
  have base : Path 1305869 4 734552 2 11 "OEEO" := by
    unfold Path; decide +kernel
  rw [show X (435289+31850496*t)=1305869+95551488*t by unfold X; omega]
  exact liftAffine (z:=5971968) base (by decide) (by decide) t

theorem path2_14 (t : Nat) :
    Path (Y (435289+31850496*t)) 17 (588305+43046721*t) 8 41257 "OOOEEOEEOOEOEEOEE" := by
  have base : Path 11752823 17 588305 8 41257 "OOOEEOEEOOEOEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (435289+31850496*t)=11752823+859963392*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem path2_15 (t : Nat) :
    Path (X (2751451+201326592*t)) 26 (588305+43046721*t) 14 156155525 "OOEEOOEEEOEOOOEOEOEOEOEOEO" := by
  have base : Path 8254355 26 588305 14 156155525 "OOEEOOEEEOEOOOEOEOEOEOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (2751451+201326592*t)=8254355+603979776*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem path2_16 (t : Nat) :
    Path (Y (2751451+201326592*t)) 26 (269+19683*t) 5 9545 "OEEOEOEEOEEEEOEEEEEEEEEEEE" := by
  have base : Path 74289197 26 269 5 9545 "OEEOEOEEOEEEEOEEEEEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (2751451+201326592*t)=74289197+5435817984*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem path2_17 (t : Nat) :
    Path (Y (27+2048*t)) 11 (269+19683*t) 6 4891 "OEEOEOOEEOO" := by
  have base : Path 749 11 269 6 4891 "OEEOEOOEEOO" := by
    unfold Path; decide +kernel
  rw [show Y (27+2048*t)=749+55296*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem path3_00 (t : Nat) :
    Path (X (31+4096*t)) 7 (182+23328*t) 5 211 "OOOOOEE" := by
  have base : Path 95 7 182 5 211 "OOOOOEE" := by
    unfold Path; decide +kernel
  rw [show X (31+4096*t)=95+12288*t by unfold X; omega]
  exact liftAffine (z:=96) base (by decide) (by decide) t

theorem path3_01 (t : Nat) :
    Path (X (9177+1179648*t)) 12 (182+23328*t) 3 2081 "OEEOEEEEEEEO" := by
  have base : Path 27533 12 182 3 2081 "OEEOEEEEEEEO" := by
    unfold Path; decide +kernel
  rw [show X (9177+1179648*t)=27533+3538944*t by unfold X; omega]
  exact liftAffine (z:=864) base (by decide) (by decide) t

theorem path3_02 (t : Nat) :
    Path (Y (9177+1179648*t)) 5 (209081+26873856*t) 3 19 "OOOEE" := by
  have base : Path 247799 5 209081 3 19 "OOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (9177+1179648*t)=247799+31850496*t by unfold Y; omega]
  exact liftAffine (z:=995328) base (by decide) (by decide) t

theorem path3_03 (t : Nat) :
    Path (X (69693+8957952*t)) 0 (209081+26873856*t) 0 0 "" := by
  have base : Path 209081 0 209081 0 0 "" := by
    unfold Path; decide +kernel
  rw [show X (69693+8957952*t)=209081+26873856*t by unfold X; omega]
  exact liftAffine (z:=26873856) base (by decide) (by decide) t

theorem path3_04 (t : Nat) :
    Path (Y (69693+8957952*t)) 12 (12404+1594323*t) 3 47 "OOEEEOEEEEEE" := by
  have base : Path 1881731 12 12404 3 47 "OOEEEOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (69693+8957952*t)=1881731+241864704*t by unfold Y; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) t

theorem path3_05 (t : Nat) :
    Path (X (1566229+201326592*t)) 26 (12404+1594323*t) 11 59688773 "OEOEOEEEOEEOEEOEOOEOEOEEEO" := by
  have base : Path 4698689 26 12404 11 59688773 "OEOEOEEEOEEOEEOEOOEOEOEEEO" := by
    unfold Path; decide +kernel
  rw [show X (1566229+201326592*t)=4698689+603979776*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem path3_06 (t : Nat) :
    Path (Y (1566229+201326592*t)) 22 (2450+314928*t) 5 11471 "OOEOEEEEEEOEEOEEEEEEEE" := by
  have base : Path 42288203 22 2450 5 11471 "OOEOEEEEEEOEEOEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (1566229+201326592*t)=42288203+5435817984*t by unfold Y; omega]
  exact liftAffine (z:=1296) base (by decide) (by decide) t

theorem path3_07 (t : Nat) :
    Path (X (763+98304*t)) 11 (2450+314928*t) 7 7183 "OOEEOEOOOEO" := by
  have base : Path 2291 11 2450 7 7183 "OOEEOEOOOEO" := by
    unfold Path; decide +kernel
  rw [show X (763+98304*t)=2291+294912*t by unfold X; omega]
  exact liftAffine (z:=144) base (by decide) (by decide) t

theorem path3_08 (t : Nat) :
    Path (Y (763+98304*t)) 11 (272+34992*t) 3 289 "OEEOEEEEOEE" := by
  have base : Path 20621 11 272 3 289 "OEEOEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (763+98304*t)=20621+2654208*t by unfold Y; omega]
  exact liftAffine (z:=1296) base (by decide) (by decide) t

theorem path3_09 (t : Nat) :
    Path (Y (31+4096*t)) 8 (272+34992*t) 4 215 "OEOOEEEO" := by
  have base : Path 857 8 272 4 215 "OEOOEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (31+4096*t)=857+110592*t by unfold Y; omega]
  exact liftAffine (z:=432) base (by decide) (by decide) t

end P53Local322
