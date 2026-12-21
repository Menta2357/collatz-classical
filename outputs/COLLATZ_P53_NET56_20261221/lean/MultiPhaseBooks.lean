import MultiPhaseAdapter

namespace MultiPhaseBooks
open CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384

/-- Physical books from pilot_2041_2048_131072.json, SHA-256 abe7282fdb762ac2c7cbdcf14d5ea44c207dfad1a1d755809828baeced98ac0b. -/
def r2041_a (u : Nat) : Nat := 2041+2048*u
def r2041_s1 (u : Nat) : Nat := 49009+49152*u
def r2041_s2 (u : Nat) : Nat := 200743909+201326592*u
def r2041_s3 (u : Nat) : Nat := 1488669+1492992*u
def r2041_s4 (u : Nat) : Nat := 1176231+1179648*u
def r2041_s5 (u : Nat) : Nat := 49003+49152*u

theorem r2041_p0 (u : Nat) : Path (X (r2041_a u)) 11
    (2182+2187*u) 6 3611 "OEEOEOOEOOE" := by
  have book : Path 6125 11 2182 6 3611 "OEEOEOOEOOE" := by
    unfold Path; decide +kernel
  rw [show X (r2041_a u)=6125+6144*u by
    unfold X r2041_a; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) u

theorem r2041_p1 (u : Nat) : Path (X (r2041_s1 u)) 14
    (2182+2187*u) 5 21841 "OEEEEEEEOOEOOE" := by
  have book : Path 147029 14 2182 5 21841 "OEEEEEEEOOEOOE" := by
    unfold Path; decide +kernel
  rw [show X (r2041_s1 u)=147029+147456*u by
    unfold X r2041_s1; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) u

theorem r2041_p2 (u : Nat) : Path (Y (r2041_s1 u)) 14
    (1589710+1594323*u) 9 23011 "OOOOOOOOEEEEOE" := by
  have book : Path 1323263 14 1589710 9 23011 "OOOOOOOOEEEEOE" := by
    unfold Path; decide +kernel
  rw [show Y (r2041_s1 u)=1323263+1327104*u by
    unfold Y r2041_s1; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

theorem r2041_p3 (u : Nat) : Path (X (r2041_s2 u)) 26
    (1589710+1594323*u) 11 88092277 "OEOEEEOEEEOEEEEOOOOOEOEEOE" := by
  have book : Path 602231729 26 1589710 11 88092277 "OEOEEEOEEEOEEEEOOOOOEOEEOE" := by
    unfold Path; decide +kernel
  rw [show X (r2041_s2 u)=602231729+603979776*u by
    unfold X r2041_s2; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) u

theorem r2041_p4 (u : Nat) : Path (Y (r2041_s2 u)) 26
    (529903+531441*u) 8 6981349 "OOEOOEEEEEOEEEEEEOEOEEOEEE" := by
  have book : Path 5420085563 26 529903 8 6981349 "OOEOOEEEEEOEEEEEEOEOEEOEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r2041_s2 u)=5420085563+5435817984*u by
    unfold Y r2041_s2; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

theorem r2041_p5 (u : Nat) : Path (X (r2041_s3 u)) 11
    (529903+531441*u) 5 1157 "OEOOEEEOEOE" := by
  have book : Path 4466009 11 529903 5 1157 "OEOOEEEOEOE" := by
    unfold Path; decide +kernel
  rw [show X (r2041_s3 u)=4466009+4478976*u by
    unfold X r2041_s3; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) u

theorem r2041_p6 (u : Nat) : Path (Y (r2041_s3 u)) 11
    (1589708+1594323*u) 4 1261 "OOEEEEOEEEO" := by
  have book : Path 40194083 11 1589708 4 1261 "OOEEEEOEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (r2041_s3 u)=40194083+40310784*u by
    unfold Y r2041_s3; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) u

theorem r2041_p7 (u : Nat) : Path (X (r2041_s4 u)) 17
    (1589708+1594323*u) 10 295921 "OOOEEOEOOEOEOEOEO" := by
  have book : Path 3528695 17 1589708 10 295921 "OOOEEOEOOEOEOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (r2041_s4 u)=3528695+3538944*u by
    unfold X r2041_s4; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) u

theorem r2041_p8 (u : Nat) : Path (Y (r2041_s4 u)) 17
    (6542+6561*u) 3 85 "OEOEEEOEEEEEEEEEE" := by
  have book : Path 31758257 17 6542 3 85 "OEOEEEOEEEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r2041_s4 u)=31758257+31850496*u by
    unfold Y r2041_s4; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) u

theorem r2041_p9 (u : Nat) : Path (X (r2041_s5 u)) 14
    (6542+6561*u) 6 13109 "OOEEEOOEEEOEEO" := by
  have book : Path 147011 14 6542 6 13109 "OOEEEOOEEEOEEO" := by
    unfold Path; decide +kernel
  rw [show X (r2041_s5 u)=147011+147456*u by
    unfold X r2041_s5; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) u

theorem r2041_p10 (u : Nat) : Path (Y (r2041_s5 u)) 14
    (19624+19683*u) 5 6073 "OEEOOEEEEOEEOE" := by
  have book : Path 1323101 14 19624 5 6073 "OEEOOEEEEOEEOE" := by
    unfold Path; decide +kernel
  rw [show Y (r2041_s5 u)=1323101+1327104*u by
    unfold Y r2041_s5; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

theorem r2041_p11 (u : Nat) : Path (Y (r2041_a u)) 11
    (19624+19683*u) 6 2369 "OOOEEEOEOOE" := by
  have book : Path 55127 11 19624 6 2369 "OOOEEEOEOOE" := by
    unfold Path; decide +kernel
  rw [show Y (r2041_a u)=55127+55296*u by
    unfold Y r2041_a; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) u

/-- Physical books from pilot_555_2048_131072.json, SHA-256 c072c6c9b376da58ea578805824bf87941cdda43fea5ee2a19d169ecbcc218d3. -/
def r555_a (u : Nat) : Nat := 555+2048*u
def r555_s1 (u : Nat) : Nat := 6673+24576*u
def r555_s2 (u : Nat) : Nat := 53389+196608*u
def r555_s3 (u : Nat) : Nat := 240253+884736*u
def r555_s4 (u : Nat) : Nat := 1081141+3981312*u
def r555_s5 (u : Nat) : Nat := 30752475+113246208*u
def r555_s6 (u : Nat) : Nat := 10005+36864*u

theorem r555_p0 (u : Nat) : Path (X (r555_a u)) 11
    (22+81*u) 3 47 "OOEEEOEEEEE" := by
  have book : Path 1667 11 22 3 47 "OOEEEOEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (r555_a u)=1667+6144*u by
    unfold X r555_a; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) u

theorem r555_p1 (u : Nat) : Path (X (r555_s1 u)) 13
    (22+81*u) 2 35 "OEEEEOEEEEEEE" := by
  have book : Path 20021 13 22 2 35 "OEEEEOEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (r555_s1 u)=20021+73728*u by
    unfold X r555_s1; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) u

theorem r555_p2 (u : Nat) : Path (Y (r555_s1 u)) 13
    (144317+531441*u) 8 11713 "OOOOOEEOOEEEO" := by
  have book : Path 180191 13 144317 8 11713 "OOOOOEEOOEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (r555_s1 u)=180191+663552*u by
    unfold Y r555_s1; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

theorem r555_p3 (u : Nat) : Path (X (r555_s2 u)) 16
    (144317+531441*u) 10 139631 "OEOOOOOOEEOOEEEO" := by
  have book : Path 160169 16 144317 10 139631 "OEOOOOOOEEOOEEEO" := by
    unfold Path; decide +kernel
  rw [show X (r555_s2 u)=160169+589824*u by
    unfold X r555_s2; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) u

theorem r555_p4 (u : Nat) : Path (Y (r555_s2 u)) 16
    (432947+1594323*u) 9 117383 "OOEEOEOOOOEEEOEO" := by
  have book : Path 1441523 16 432947 9 117383 "OOEEOEOOOOEEEOEO" := by
    unfold Path; decide +kernel
  rw [show Y (r555_s2 u)=1441523+5308416*u by
    unfold Y r555_s2; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

theorem r555_p5 (u : Nat) : Path (X (r555_s3 u)) 15
    (432947+1594323*u) 9 68533 "OEOOEOOOOEEEOEO" := by
  have book : Path 720761 15 432947 9 68533 "OEOOEOOOOEEEOEO" := by
    unfold Path; decide +kernel
  rw [show X (r555_s3 u)=720761+2654208*u by
    unfold X r555_s3; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

theorem r555_p6 (u : Nat) : Path (Y (r555_s3 u)) 15
    (1298837+4782969*u) 8 61405 "OOEEEOOEOEOEOEO" := by
  have book : Path 6486851 15 1298837 8 61405 "OOEEEOOEOEOEOEO" := by
    unfold Path; decide +kernel
  rw [show Y (r555_s3 u)=6486851+23887872*u by
    unfold Y r555_s3; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) u

theorem r555_p7 (u : Nat) : Path (X (r555_s4 u)) 14
    (1298837+4782969*u) 8 33983 "OEOEOOEOEOEOEO" := by
  have book : Path 3243425 14 1298837 8 33983 "OEOEOOEOEOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (r555_s4 u)=3243425+11943936*u by
    unfold X r555_s4; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) u

theorem r555_p8 (u : Nat) : Path (Y (r555_s4 u)) 14
    (11689517+43046721*u) 8 30581 "OOEOEOEOEOEOEO" := by
  have book : Path 29190827 14 11689517 8 30581 "OOEOEOEOEOEOEO" := by
    unfold Path; decide +kernel
  rw [show Y (r555_s4 u)=29190827+107495424*u by
    unfold Y r555_s4; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) u

theorem r555_p9 (u : Nat) : Path (X (r555_s5 u)) 22
    (11689517+43046721*u) 12 8648861 "OOEEOOEEOOEOEOEOEOEOEO" := by
  have book : Path 92257427 22 11689517 12 8648861 "OOEEOOEEOOEOEOEOEOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (r555_s5 u)=92257427+339738624*u by
    unfold X r555_s5; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

theorem r555_p10 (u : Nat) : Path (Y (r555_s5 u)) 22
    (5345+19683*u) 3 65 "OEEOEOEEEEEEEEEEEEEEEE" := by
  have book : Path 830316845 22 5345 3 65 "OEEOEOEEEEEEEEEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r555_s5 u)=830316845+3057647616*u by
    unfold Y r555_s5; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) u

theorem r555_p11 (u : Nat) : Path (X (r555_s6 u)) 12
    (5345+19683*u) 6 10727 "OEOEOEEEEOOO" := by
  have book : Path 30017 12 5345 6 10727 "OEOEOEEEEOOO" := by
    unfold Path; decide +kernel
  rw [show X (r555_s6 u)=30017+110592*u by
    unfold X r555_s6; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) u

theorem r555_p12 (u : Nat) : Path (Y (r555_s6 u)) 12
    (16028+59049*u) 5 3023 "OOEOEEEEOEEO" := by
  have book : Path 270155 12 16028 5 3023 "OOEOEEEEOEEO" := by
    unfold Path; decide +kernel
  rw [show Y (r555_s6 u)=270155+995328*u by
    unfold Y r555_s6; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) u

theorem r555_p13 (u : Nat) : Path (Y (r555_a u)) 11
    (16028+59049*u) 7 9409 "OEEOOEOOEOO" := by
  have book : Path 15005 11 16028 7 9409 "OEEOOEOOEOO" := by
    unfold Path; decide +kernel
  rw [show Y (r555_a u)=15005+55296*u by
    unfold Y r555_a; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) u

/-- Physical books from pilot_1239_6144_131072.json, SHA-256 ad57d4d3e00f270ec3bb903b5198c4864628c71d40f2a3caf98234492465bbf9. -/
def r1239a_a (u : Nat) : Nat := 1239+6144*u
def r1239a_s1 (u : Nat) : Nat := 79345+393216*u
def r1239a_s2 (u : Nat) : Nat := 1904289+9437184*u
def r1239a_s3 (u : Nat) : Nat := 238035+1179648*u

theorem r1239a_p0 (u : Nat) : Path (X (r1239a_a u)) 11
    (1325+6561*u) 6 2449 "OOOEOEEEOEO" := by
  have book : Path 3719 11 1325 6 2449 "OOOEOEEEOEO" := by
    unfold Path; decide +kernel
  rw [show X (r1239a_a u)=3719+18432*u by
    unfold X r1239a_a; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) u

theorem r1239a_p1 (u : Nat) : Path (X (r1239a_s1 u)) 17
    (1325+6561*u) 6 141427 "OEEEEEEOOEOEEEOEO" := by
  have book : Path 238037 17 1325 6 141427 "OEEEEEEOOEOEEEOEO" := by
    unfold Path; decide +kernel
  rw [show X (r1239a_s1 u)=238037+1179648*u by
    unfold X r1239a_s1; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) u

theorem r1239a_p2 (u : Nat) : Path (Y (r1239a_s1 u)) 17
    (965141+4782969*u) 10 221737 "OOOOOOOEOEEEEEEOO" := by
  have book : Path 2142335 17 965141 10 221737 "OOOOOOOEOEEEEEEOO" := by
    unfold Path; decide +kernel
  rw [show Y (r1239a_s1 u)=2142335+10616832*u by
    unfold Y r1239a_s1; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

theorem r1239a_p3 (u : Nat) : Path (X (r1239a_s2 u)) 20
    (965141+4782969*u) 11 6084473 "OEEEOOEOOEEEOOEOEOOO" := by
  have book : Path 5712869 20 965141 11 6084473 "OEEEOOEOOEEEOOEOEOOO" := by
    unfold Path; decide +kernel
  rw [show X (r1239a_s2 u)=5712869+28311552*u by
    unfold X r1239a_s2; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) u

theorem r1239a_p4 (u : Nat) : Path (Y (r1239a_s2 u)) 20
    (35747+177147*u) 6 1311305 "OOOOEEEEEEEEEEEEEEOO" := by
  have book : Path 51415823 20 35747 6 1311305 "OOOOEEEEEEEEEEEEEEOO" := by
    unfold Path; decide +kernel
  rw [show Y (r1239a_s2 u)=51415823+254803968*u by
    unfold Y r1239a_s2; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) u

theorem r1239a_p5 (u : Nat) : Path (X (r1239a_s3 u)) 17
    (35747+177147*u) 8 174757 "OOEOOEOEOEEEEEEOO" := by
  have book : Path 714107 17 35747 8 174757 "OOEOOEOEOEEEEEEOO" := by
    unfold Path; decide +kernel
  rw [show X (r1239a_s3 u)=714107+3538944*u by
    unfold X r1239a_s3; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) u

theorem r1239a_p6 (u : Nat) : Path (Y (r1239a_s3 u)) 17
    (1324+6561*u) 3 11273 "OEEEEEEEEEOEEOEEE" := by
  have book : Path 6426965 17 1324 3 11273 "OEEEEEEEEEOEEOEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r1239a_s3 u)=6426965+31850496*u by
    unfold Y r1239a_s3; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) u

theorem r1239a_p7 (u : Nat) : Path (Y (r1239a_a u)) 11
    (1324+6561*u) 4 239 "OEOEOEEOEEE" := by
  have book : Path 33473 11 1324 4 239 "OEOEOEEOEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r1239a_a u)=33473+165888*u by
    unfold Y r1239a_a; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

/-- Physical books from pilot_5335_6144_131072.json, SHA-256 6a92895bc5c7a1f935e7a68afdff7009552b376780dd7523226709e5a6a37150. -/
def r1239b_a (u : Nat) : Nat := 5335+6144*u
def r1239b_s1 (u : Nat) : Nat := 2732005+3145728*u
def r1239b_s2 (u : Nat) : Nat := 432211+497664*u
def r1239b_s3 (u : Nat) : Nat := 682981+786432*u
def r1239b_s4 (u : Nat) : Nat := 1024467+1179648*u

theorem r1239b_p0 (u : Nat) : Path (X (r1239b_a u)) 11
    (5699+6561*u) 6 2449 "OOOEOEEEOEO" := by
  have book : Path 16007 11 5699 6 2449 "OOOEOEEEOEO" := by
    unfold Path; decide +kernel
  rw [show X (r1239b_a u)=16007+18432*u by
    unfold X r1239b_a; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) u

theorem r1239b_p1 (u : Nat) : Path (X (r1239b_s1 u)) 20
    (5699+6561*u) 6 938231 "OEOEEEOEEEEOEEEEEOEO" := by
  have book : Path 8196017 20 5699 6 938231 "OEOEEEOEEEEOEEEEEOEO" := by
    unfold Path; decide +kernel
  rw [show X (r1239b_s1 u)=8196017+9437184*u by
    unfold X r1239b_s1; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) u

theorem r1239b_p2 (u : Nat) : Path (Y (r1239b_s1 u)) 20
    (12461768+14348907*u) 11 12076583 "OOEOOEEEEEEEOOEOOOOO" := by
  have book : Path 73764155 20 12461768 11 12076583 "OOEOOEEEEEEEOOEOOOOO" := by
    unfold Path; decide +kernel
  rw [show Y (r1239b_s1 u)=73764155+84934656*u by
    unfold Y r1239b_s1; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

theorem r1239b_p3 (u : Nat) : Path (X (r1239b_s2 u)) 11
    (12461768+14348907*u) 9 34159 "OOEOOEOOOOO" := by
  have book : Path 1296635 11 12461768 9 34159 "OOEOOEOOOOO" := by
    unfold Path; decide +kernel
  rw [show X (r1239b_s2 u)=1296635+1492992*u by
    unfold X r1239b_s2; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) u

theorem r1239b_p4 (u : Nat) : Path (Y (r1239b_s2 u)) 11
    (51283+59049*u) 2 131 "OEEEEEEOEEE" := by
  have book : Path 11669717 11 51283 2 131 "OEEEEEEOEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r1239b_s2 u)=11669717+13436928*u by
    unfold Y r1239b_s2; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) u

theorem r1239b_p5 (u : Nat) : Path (X (r1239b_s3 u)) 18
    (51283+59049*u) 8 402607 "OEOEEEOEEEOEOOOEOE" := by
  have book : Path 2048945 18 51283 8 402607 "OEOEEEOEEEOEOOOEOE" := by
    unfold Path; decide +kernel
  rw [show X (r1239b_s3 u)=2048945+2359296*u by
    unfold X r1239b_s3; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) u

theorem r1239b_p6 (u : Nat) : Path (Y (r1239b_s3 u)) 18
    (153845+177147*u) 7 154871 "OOEOOEEEEEOEOEEEEO" := by
  have book : Path 18440507 18 153845 7 154871 "OOEOOEEEEEOEOEEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (r1239b_s3 u)=18440507+21233664*u by
    unfold Y r1239b_s3; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

theorem r1239b_p7 (u : Nat) : Path (X (r1239b_s4 u)) 17
    (153845+177147*u) 8 174757 "OOEOOEOEOEEEEEEOO" := by
  have book : Path 3073403 17 153845 8 174757 "OOEOOEOEOEEEEEEOO" := by
    unfold Path; decide +kernel
  rw [show X (r1239b_s4 u)=3073403+3538944*u by
    unfold X r1239b_s4; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) u

theorem r1239b_p8 (u : Nat) : Path (Y (r1239b_s4 u)) 17
    (5698+6561*u) 3 11273 "OEEEEEEEEEOEEOEEE" := by
  have book : Path 27660629 17 5698 3 11273 "OEEEEEEEEEOEEOEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r1239b_s4 u)=27660629+31850496*u by
    unfold Y r1239b_s4; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) u

theorem r1239b_p9 (u : Nat) : Path (Y (r1239b_a u)) 11
    (5698+6561*u) 4 239 "OEOEOEEOEEE" := by
  have book : Path 144065 11 5698 4 239 "OEOEOEEOEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r1239b_a u)=144065+165888*u by
    unfold Y r1239b_a; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

/-- Physical books from pilot_405_6144_131072.json, SHA-256 6d29f25f5afba85ec76486f00b490cdce3802d8019c42bead758c654b98fc472. -/
def r405a_a (u : Nat) : Nat := 405+6144*u
def r405a_s1 (u : Nat) : Nat := 811+12288*u
def r405a_s2 (u : Nat) : Nat := 311737+4718592*u
def r405a_s3 (u : Nat) : Nat := 43837+663552*u
def r405a_s4 (u : Nat) : Nat := 155863+2359296*u

theorem r405a_p0 (u : Nat) : Path (X (r405a_a u)) 11
    (145+2187*u) 5 1229 "OEOEOEEOEOE" := by
  have book : Path 1217 11 145 5 1229 "OEOEOEEOEOE" := by
    unfold Path; decide +kernel
  rw [show X (r405a_a u)=1217+18432*u by
    unfold X r405a_a; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) u

theorem r405a_p1 (u : Nat) : Path (X (r405a_s1 u)) 12
    (145+2187*u) 5 2215 "OOEEEOEEOEOE" := by
  have book : Path 2435 12 145 5 2215 "OOEEEOEEOEOE" := by
    unfold Path; decide +kernel
  rw [show X (r405a_s1 u)=2435+36864*u by
    unfold X r405a_s1; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) u

theorem r405a_p2 (u : Nat) : Path (Y (r405a_s1 u)) 12
    (35113+531441*u) 8 25411 "OEEOOEOOOOOE" := by
  have book : Path 21917 12 35113 8 25411 "OEEOOEOOOOOE" := by
    unfold Path; decide +kernel
  rw [show Y (r405a_s1 u)=21917+331776*u by
    unfold Y r405a_s1; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

theorem r405a_p3 (u : Nat) : Path (X (r405a_s2 u)) 19
    (35113+531441*u) 9 1527065 "OEEOEOEEEEOOEEOOOOE" := by
  have book : Path 935213 19 35113 9 1527065 "OEEOEOEEEEOOEEOOOOE" := by
    unfold Path; decide +kernel
  rw [show X (r405a_s2 u)=935213+14155776*u by
    unfold X r405a_s2; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) u

theorem r405a_p4 (u : Nat) : Path (Y (r405a_s2 u)) 19
    (11704+177147*u) 6 332801 "OOOEEEEEEOEEEEEEOOE" := by
  have book : Path 8416919 19 11704 6 332801 "OOOEEEEEEOEEEEEEOOE" := by
    unfold Path; decide +kernel
  rw [show Y (r405a_s2 u)=8416919+127401984*u by
    unfold Y r405a_s2; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) u

theorem r405a_p5 (u : Nat) : Path (X (r405a_s3 u)) 13
    (11704+177147*u) 6 6191 "OEOOEOEEEEOOE" := by
  have book : Path 131513 13 11704 6 6191 "OEOOEOEEEEOOE" := by
    unfold Path; decide +kernel
  rw [show X (r405a_s3 u)=131513+1990656*u by
    unfold X r405a_s3; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) u

theorem r405a_p6 (u : Nat) : Path (Y (r405a_s3 u)) 13
    (35110+531441*u) 5 1703 "OOEEEOEEOOEEE" := by
  have book : Path 1183619 13 35110 5 1703 "OOEEEOEEOOEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r405a_s3 u)=1183619+17915904*u by
    unfold Y r405a_s3; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) u

theorem r405a_p7 (u : Nat) : Path (X (r405a_s4 u)) 18
    (35110+531441*u) 9 282187 "OOOEOEEEOEEOEOOEOE" := by
  have book : Path 467591 18 35110 9 282187 "OOOEOEEEOEEOEOOEOE" := by
    unfold Path; decide +kernel
  rw [show X (r405a_s4 u)=467591+7077888*u by
    unfold X r405a_s4; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) u

theorem r405a_p8 (u : Nat) : Path (Y (r405a_s4 u)) 18
    (3901+59049*u) 5 1741 "OEOEOEEOEEOEEEEEEE" := by
  have book : Path 4208321 18 3901 5 1741 "OEOEOEEOEEOEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r405a_s4 u)=4208321+63700992*u by
    unfold Y r405a_s4; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) u

theorem r405a_p9 (u : Nat) : Path (Y (r405a_a u)) 11
    (3901+59049*u) 6 3053 "OOEOEEEOOOE" := by
  have book : Path 10955 11 3901 6 3053 "OOEOEEEOOOE" := by
    unfold Path; decide +kernel
  rw [show Y (r405a_a u)=10955+165888*u by
    unfold Y r405a_a; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

/-- Physical books from pilot_4501_6144_131072.json, SHA-256 a6a0968884e1bad2dcb158c087f371d68b41d0ab1152646ca0ecab16aa3151bd. -/
def r405b_a (u : Nat) : Nat := 4501+6144*u
def r405b_s1 (u : Nat) : Nat := 576241+786432*u
def r405b_s2 (u : Nat) : Nat := 2593087+3538944*u
def r405b_s3 (u : Nat) : Nat := 1728723+2359296*u
def r405b_s4 (u : Nat) : Nat := 486205+663552*u
def r405b_s5 (u : Nat) : Nat := 864363+1179648*u

theorem r405b_p0 (u : Nat) : Path (X (r405b_a u)) 11
    (1603+2187*u) 5 1229 "OEOEOEEOEOE" := by
  have book : Path 13505 11 1603 5 1229 "OEOEOEEOEOE" := by
    unfold Path; decide +kernel
  rw [show X (r405b_a u)=13505+18432*u by
    unfold X r405b_a; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) u

theorem r405b_p1 (u : Nat) : Path (X (r405b_s1 u)) 18
    (1603+2187*u) 5 136657 "OEEEEEEOEEEOEEOEOE" := by
  have book : Path 1728725 18 1603 5 136657 "OEEEEEEOEEEOEEOEOE" := by
    unfold Path; decide +kernel
  rw [show X (r405b_s1 u)=1728725+2359296*u by
    unfold X r405b_s1; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) u

theorem r405b_p2 (u : Nat) : Path (Y (r405b_s1 u)) 18
    (10513865+14348907*u) 11 244091 "OOOOOOOEEOEOOEEOEE" := by
  have book : Path 15558527 18 10513865 11 244091 "OOOOOOOEEOEOOEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (r405b_s1 u)=15558527+21233664*u by
    unfold Y r405b_s1; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

theorem r405b_p3 (u : Nat) : Path (X (r405b_s2 u)) 17
    (10513865+14348907*u) 11 210619 "OOOOOOEOOEOOEEOEE" := by
  have book : Path 7779263 17 10513865 11 210619 "OOOOOOEOOEOOEEOEE" := by
    unfold Path; decide +kernel
  rw [show X (r405b_s2 u)=7779263+10616832*u by
    unfold X r405b_s2; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

theorem r405b_p4 (u : Nat) : Path (Y (r405b_s2 u)) 17
    (3504622+4782969*u) 8 100775 "OEOOEOEEEEOOOEEOE" := by
  have book : Path 70013369 17 3504622 8 100775 "OEOOEOEEEEOOOEEOE" := by
    unfold Path; decide +kernel
  rw [show Y (r405b_s2 u)=70013369+95551488*u by
    unfold Y r405b_s2; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) u

theorem r405b_p5 (u : Nat) : Path (X (r405b_s3 u)) 18
    (3504622+4782969*u) 11 995431 "OOEOOEOEEEOOOOEOOE" := by
  have book : Path 5186171 18 3504622 11 995431 "OOEOOEOEEEOOOOEOOE" := by
    unfold Path; decide +kernel
  rw [show X (r405b_s3 u)=5186171+7077888*u by
    unfold X r405b_s3; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) u

theorem r405b_p6 (u : Nat) : Path (Y (r405b_s3 u)) 18
    (129802+177147*u) 6 346099 "OEEEEEEEOOEEEEOOOE" := by
  have book : Path 46675541 18 129802 6 346099 "OEEEEEEEOOEEEEOOOE" := by
    unfold Path; decide +kernel
  rw [show Y (r405b_s3 u)=46675541+63700992*u by
    unfold Y r405b_s3; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) u

theorem r405b_p7 (u : Nat) : Path (X (r405b_s4 u)) 13
    (129802+177147*u) 6 6191 "OEOOEOEEEEOOE" := by
  have book : Path 1458617 13 129802 6 6191 "OEOOEOEEEEOOE" := by
    unfold Path; decide +kernel
  rw [show X (r405b_s4 u)=1458617+1990656*u by
    unfold X r405b_s4; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) u

theorem r405b_p8 (u : Nat) : Path (Y (r405b_s4 u)) 13
    (389404+531441*u) 5 1703 "OOEEEOEEOOEEE" := by
  have book : Path 13127555 13 389404 5 1703 "OOEEEOEEOOEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r405b_s4 u)=13127555+17915904*u by
    unfold Y r405b_s4; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) u

theorem r405b_p9 (u : Nat) : Path (X (r405b_s5 u)) 17
    (389404+531441*u) 9 150935 "OOEEEOOEOOOEEOEOE" := by
  have book : Path 2593091 17 389404 9 150935 "OOEEEOOEOOOEEOEOE" := by
    unfold Path; decide +kernel
  rw [show X (r405b_s5 u)=2593091+3538944*u by
    unfold X r405b_s5; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) u

theorem r405b_p10 (u : Nat) : Path (Y (r405b_s5 u)) 17
    (43267+59049*u) 5 1721 "OEEOOEEEOOEEEEEEE" := by
  have book : Path 23337821 17 43267 5 1721 "OEEOOEEEOOEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r405b_s5 u)=23337821+31850496*u by
    unfold Y r405b_s5; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) u

theorem r405b_p11 (u : Nat) : Path (Y (r405b_a u)) 11
    (43267+59049*u) 6 3053 "OOEOEEEOOOE" := by
  have book : Path 121547 11 43267 6 3053 "OOEOEEEOOOE" := by
    unfold Path; decide +kernel
  rw [show Y (r405b_a u)=121547+165888*u by
    unfold Y r405b_a; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

end MultiPhaseBooks
