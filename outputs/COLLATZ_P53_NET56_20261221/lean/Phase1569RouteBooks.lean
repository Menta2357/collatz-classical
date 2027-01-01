import Phase1569Adapter

namespace Phase1569RouteBooks
open CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384

/-- Physical books from route_0_3.json, SHA-256 3063fa739c2285d9bfd4938e10be001cc9aa06cef73bdb498eb719409c215a9f. -/
def r0_a (u : Nat) : Nat := 1569+6144*u
def r0_s1 (u : Nat) : Nat := 100465+393216*u
def r0_s2 (u : Nat) : Nat := 14467065+56623104*u
def r0_s3 (u : Nat) : Nat := 2411169+9437184*u
def r0_s4 (u : Nat) : Nat := 602791+2359296*u

theorem r0_p0 (u : Nat) : Path (X (r0_a u)) 11
    (560+2187*u) 5 2593 "OEEEOOEEOEO" := by
  have book : Path 4709 11 560 5 2593 "OEEEOOEEOEO" := by
    unfold Path; decide +kernel
  rw [show X (r0_a u)=4709+18432*u by
    unfold X r0_a; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) u

theorem r0_p1 (u : Nat) : Path (X (r0_s1 u)) 17
    (560+2187*u) 5 160849 "OEEEEEEEEEOOEEOEO" := by
  have book : Path 301397 17 560 5 160849 "OEEEEEEEEEOOEEOEO" := by
    unfold Path; decide +kernel
  rw [show X (r0_s1 u)=301397+1179648*u by
    unfold X r0_s1; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) u

theorem r0_p2 (u : Nat) : Path (Y (r0_s1 u)) 17
    (3666113+14348907*u) 11 239611 "OOOOOOOOOOEEEEEEO" := by
  have book : Path 2712575 17 3666113 11 239611 "OOOOOOOOOOEEEEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (r0_s1 u)=2712575+10616832*u by
    unfold Y r0_s1; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

theorem r0_p3 (u : Nat) : Path (X (r0_s2 u)) 21
    (3666113+14348907*u) 11 4365217 "OEEOEOOEOOEOOEEEOEEOO" := by
  have book : Path 43401197 21 3666113 11 4365217 "OEEOEOOEOOEOOEEEOEEOO" := by
    unfold Path; decide +kernel
  rw [show X (r0_s2 u)=43401197+169869312*u by
    unfold X r0_s2; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

theorem r0_p4 (u : Nat) : Path (Y (r0_s2 u)) 21
    (1222037+4782969*u) 8 43849 "OOOEEEOEOOEOEEOEEEEEE" := by
  have book : Path 390610775 21 1222037 8 43849 "OOOEEEOEOOEOEEOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r0_s2 u)=390610775+1528823808*u by
    unfold Y r0_s2; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) u

theorem r0_p5 (u : Nat) : Path (X (r0_s3 u)) 20
    (1222037+4782969*u) 11 4250489 "OEEEOOEOOEOOEEEOOEOO" := by
  have book : Path 7233509 20 1222037 11 4250489 "OEEEOOEOOEOOEEEOOEOO" := by
    unfold Path; decide +kernel
  rw [show X (r0_s3 u)=7233509+28311552*u by
    unfold X r0_s3; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) u

theorem r0_p6 (u : Nat) : Path (Y (r0_s3 u)) 20
    (135782+531441*u) 7 584411 "OOOOEEEEEEOEEEOEEEEO" := by
  have book : Path 65101583 20 135782 7 584411 "OOOOEEEEEEOEEEOEEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (r0_s3 u)=65101583+254803968*u by
    unfold Y r0_s3; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) u

theorem r0_p7 (u : Nat) : Path (X (r0_s4 u)) 18
    (135782+531441*u) 9 191483 "OOOEEOEOOEOEOEEEEO" := by
  have book : Path 1808375 18 135782 9 191483 "OOOEEOEOOEOEOEEEEO" := by
    unfold Path; decide +kernel
  rw [show X (r0_s4 u)=1808375+7077888*u by
    unfold X r0_s4; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) u

theorem r0_p8 (u : Nat) : Path (Y (r0_s4 u)) 18
    (5029+19683*u) 4 16639 "OEOEEEOEEEEEEEOEEE" := by
  have book : Path 16275377 18 5029 4 16639 "OEOEEEOEEEEEEEOEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r0_s4 u)=16275377+63700992*u by
    unfold Y r0_s4; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) u

theorem r0_p9 (u : Nat) : Path (Y (r0_a u)) 11
    (5029+19683*u) 5 323 "OOOOEEEOEEE" := by
  have book : Path 42383 11 5029 5 323 "OOOOEEEOEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r0_a u)=42383+165888*u by
    unfold Y r0_a; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

/-- Physical books from route_2_3.json, SHA-256 0f9debe44bc262de23b2122efbc151a95a4df579f5d09c01e6feae982a8a502d. -/
def r2_a (u : Nat) : Nat := 5665+6144*u
def r2_s1 (u : Nat) : Nat := 90667+98304*u
def r2_s2 (u : Nat) : Nat := 306003+331776*u
def r2_s3 (u : Nat) : Nat := 1450681+1572864*u
def r2_s4 (u : Nat) : Nat := 5802457+6291456*u
def r2_s5 (u : Nat) : Nat := 26111059+28311552*u
def r2_s6 (u : Nat) : Nat := 203991+221184*u
def r2_s7 (u : Nat) : Nat := 1223947+1327104*u
def r2_s8 (u : Nat) : Nat := 271987+294912*u
def r2_s9 (u : Nat) : Nat := 22663+24576*u
def r2_s10 (u : Nat) : Nat := 181309+196608*u
def r2_s11 (u : Nat) : Nat := 67989+73728*u
def r2_s12 (u : Nat) : Nat := 362611+393216*u
def r2_s13 (u : Nat) : Nat := 2900881+3145728*u
def r2_s14 (u : Nat) : Nat := 34810579+37748736*u

theorem r2_p0 (u : Nat) : Path (X (r2_a u)) 11
    (2018+2187*u) 5 2593 "OEEEOOEEOEO" := by
  have book : Path 16997 11 2018 5 2593 "OEEEOOEEOEO" := by
    unfold Path; decide +kernel
  rw [show X (r2_a u)=16997+18432*u by
    unfold X r2_a; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) u

theorem r2_p1 (u : Nat) : Path (X (r2_s1 u)) 15
    (2018+2187*u) 5 29095 "OOEEEOEEEEEEOEO" := by
  have book : Path 272003 15 2018 5 29095 "OOEEEOEEEEEEOEO" := by
    unfold Path; decide +kernel
  rw [show X (r2_s1 u)=272003+294912*u by
    unfold X r2_s1; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) u

theorem r2_p2 (u : Nat) : Path (Y (r2_s1 u)) 15
    (490160+531441*u) 8 44611 "OEEOOEOOEOOEEEO" := by
  have book : Path 2448029 15 490160 8 44611 "OEEOOEOOEOOEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (r2_s1 u)=2448029+2654208*u by
    unfold Y r2_s1; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

theorem r2_p3 (u : Nat) : Path (X (r2_s2 u)) 12
    (490160+531441*u) 7 5303 "OOEOOEOOEEEO" := by
  have book : Path 918011 12 490160 7 5303 "OOEOOEOOEEEO" := by
    unfold Path; decide +kernel
  rw [show X (r2_s2 u)=918011+995328*u by
    unfold X r2_s2; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) u

theorem r2_p4 (u : Nat) : Path (Y (r2_s2 u)) 12
    (163387+177147*u) 4 2971 "OEEEEEEOOEOE" := by
  have book : Path 8262101 12 163387 4 2971 "OEEEEEEOOEOE" := by
    unfold Path; decide +kernel
  rw [show Y (r2_s2 u)=8262101+8957952*u by
    unfold Y r2_s2; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) u

theorem r2_p5 (u : Nat) : Path (X (r2_s3 u)) 19
    (163387+177147*u) 9 541721 "OEEOEOEEOEEOOOOOEEE" := by
  have book : Path 4352045 19 163387 9 541721 "OEEOEOEEOEEOOOOOEEE" := by
    unfold Path; decide +kernel
  rw [show X (r2_s3 u)=4352045+4718592*u by
    unfold X r2_s3; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) u

theorem r2_p6 (u : Nat) : Path (Y (r2_s3 u)) 19
    (18154+19683*u) 5 1451 "OOOEEEEEOOEEEEEEEEE" := by
  have book : Path 39168407 19 18154 5 1451 "OOOEEEEEOOEEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r2_s3 u)=39168407+42467328*u by
    unfold Y r2_s3; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

theorem r2_p7 (u : Nat) : Path (X (r2_s4 u)) 21
    (18154+19683*u) 7 1772657 "OEEOEEEEEOEEEOEEOOEOE" := by
  have book : Path 17407373 21 18154 7 1772657 "OEEOEEEEEOEEEOEEOOEOE" := by
    unfold Path; decide +kernel
  rw [show X (r2_s4 u)=17407373+18874368*u by
    unfold X r2_s4; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) u

theorem r2_p8 (u : Nat) : Path (Y (r2_s4 u)) 21
    (39700952+43046721*u) 12 4395385 "OOOEEOEOOOOEEOEOEEEOO" := by
  have book : Path 156666359 21 39700952 12 4395385 "OOOEEOEOOOOEEOEOEEEOO" := by
    unfold Path; decide +kernel
  rw [show Y (r2_s4 u)=156666359+169869312*u by
    unfold Y r2_s4; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

theorem r2_p9 (u : Nat) : Path (X (r2_s5 u)) 20
    (39700952+43046721*u) 12 2463413 "OOEOOEOOOOEEOEOEEEOO" := by
  have book : Path 78333179 20 39700952 12 2463413 "OOEOOEOOOOEEOEOEEEOO" := by
    unfold Path; decide +kernel
  rw [show X (r2_s5 u)=78333179+84934656*u by
    unfold X r2_s5; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

theorem r2_p10 (u : Nat) : Path (Y (r2_s5 u)) 20
    (163379+177147*u) 5 635345 "OEEEEEEOEEOEEEEOEEEO" := by
  have book : Path 704998613 20 163379 5 635345 "OEEEEEEOEEOEEEEOEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (r2_s5 u)=704998613+764411904*u by
    unfold Y r2_s5; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) u

theorem r2_p11 (u : Nat) : Path (X (r2_s6 u)) 13
    (163379+177147*u) 7 11443 "OOOEOEEEOEOEO" := by
  have book : Path 611975 13 163379 7 11443 "OOOEOEEEOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (r2_s6 u)=611975+663552*u by
    unfold X r2_s6; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

theorem r2_p12 (u : Nat) : Path (Y (r2_s6 u)) 13
    (163378+177147*u) 5 2765 "OEOEOEEOEEEOE" := by
  have book : Path 5507777 13 163378 5 2765 "OEOEOEEOEEEOE" := by
    unfold Path; decide +kernel
  rw [show Y (r2_s6 u)=5507777+5971968*u by
    unfold Y r2_s6; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) u

theorem r2_p13 (u : Nat) : Path (X (r2_s7 u)) 14
    (163378+177147*u) 6 11605 "OOEEEEOEOEOEOE" := by
  have book : Path 3671843 14 163378 6 11605 "OOEEEEOEOEOEOE" := by
    unfold Path; decide +kernel
  rw [show X (r2_s7 u)=3671843+3981312*u by
    unfold X r2_s7; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) u

theorem r2_p14 (u : Nat) : Path (Y (r2_s7 u)) 14
    (490132+531441*u) 5 1561 "OEEOOOEEEEOEEE" := by
  have book : Path 33046589 14 490132 5 1561 "OEEOOOEEEEOEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r2_s7 u)=33046589+35831808*u by
    unfold Y r2_s7; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) u

theorem r2_p15 (u : Nat) : Path (X (r2_s8 u)) 15
    (490132+531441*u) 9 45647 "OOEOOOEOEOEOEOE" := by
  have book : Path 815963 15 490132 9 45647 "OOEOOOEOEOEOEOE" := by
    unfold Path; decide +kernel
  rw [show X (r2_s8 u)=815963+884736*u by
    unfold X r2_s8; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) u

theorem r2_p16 (u : Nat) : Path (Y (r2_s8 u)) 15
    (2017+2187*u) 2 35 "OEEEEOEEEEEEEEE" := by
  have book : Path 7343669 15 2017 2 35 "OEEEEOEEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r2_s8 u)=7343669+7962624*u by
    unfold Y r2_s8; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) u

theorem r2_p17 (u : Nat) : Path (X (r2_s9 u)) 13
    (2017+2187*u) 5 1451 "OOOEEEEEOOEEE" := by
  have book : Path 67991 13 2017 5 1451 "OOOEEEEEOOEEE" := by
    unfold Path; decide +kernel
  rw [show X (r2_s9 u)=67991+73728*u by
    unfold X r2_s9; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) u

theorem r2_p18 (u : Nat) : Path (Y (r2_s9 u)) 13
    (490094+531441*u) 8 36367 "OEOEEOOOEOEOO" := by
  have book : Path 611921 13 490094 8 36367 "OEOEEOOOEOEOO" := by
    unfold Path; decide +kernel
  rw [show Y (r2_s9 u)=611921+663552*u by
    unfold Y r2_s9; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

theorem r2_p19 (u : Nat) : Path (X (r2_s10 u)) 16
    (490094+531441*u) 10 336863 "OEOOEOEEOOOEOEOO" := by
  have book : Path 543929 16 490094 10 336863 "OEOOEOEEOOOEOEOO" := by
    unfold Path; decide +kernel
  rw [show X (r2_s10 u)=543929+589824*u by
    unfold X r2_s10; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) u

theorem r2_p20 (u : Nat) : Path (Y (r2_s10 u)) 16
    (18152+19683*u) 5 36263 "OOEEEOEEEEOEEEEO" := by
  have book : Path 4895363 16 18152 5 36263 "OOEEEOEEEEOEEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (r2_s10 u)=4895363+5308416*u by
    unfold Y r2_s10; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

theorem r2_p21 (u : Nat) : Path (X (r2_s11 u)) 13
    (18152+19683*u) 6 7783 "OEOEOEEOEOEEO" := by
  have book : Path 203969 13 18152 6 7783 "OEOEOEEOEOEEO" := by
    unfold Path; decide +kernel
  rw [show X (r2_s11 u)=203969+221184*u by
    unfold X r2_s11; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) u

theorem r2_p22 (u : Nat) : Path (Y (r2_s11 u)) 13
    (163360+177147*u) 6 3053 "OOEOEEEOOOEEE" := by
  have book : Path 1835723 13 163360 6 3053 "OOEOEEEOOOEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r2_s11 u)=1835723+1990656*u by
    unfold Y r2_s11; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) u

theorem r2_p23 (u : Nat) : Path (X (r2_s12 u)) 17
    (163360+177147*u) 9 65615 "OOEOOOEOEEEOOOEEE" := by
  have book : Path 1087835 17 163360 9 65615 "OOEOOOEOEEEOOOEEE" := by
    unfold Path; decide +kernel
  rw [show X (r2_s12 u)=1087835+1179648*u by
    unfold X r2_s12; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) u

theorem r2_p24 (u : Nat) : Path (Y (r2_s12 u)) 17
    (54454+59049*u) 6 107795 "OEEEEOEEEOOEEEOOE" := by
  have book : Path 9790517 17 54454 6 107795 "OEEEEOEEEOOEEEOOE" := by
    unfold Path; decide +kernel
  rw [show Y (r2_s12 u)=9790517+10616832*u by
    unfold Y r2_s12; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

theorem r2_p25 (u : Nat) : Path (X (r2_s13 u)) 20
    (54454+59049*u) 8 1103659 "OEEEEOEOEOEOEEEOEOOE" := by
  have book : Path 8702645 20 54454 8 1103659 "OEEEEOEOEOEOEEEOEOOE" := by
    unfold Path; decide +kernel
  rw [show X (r2_s13 u)=8702645+9437184*u by
    unfold X r2_s13; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) u

theorem r2_p26 (u : Nat) : Path (Y (r2_s13 u)) 20
    (4410689+4782969*u) 10 149321 "OOOOOEEEOOEOOEEOEEEE" := by
  have book : Path 78323807 20 4410689 10 149321 "OOOOOEEEOOEOOEEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r2_s13 u)=78323807+84934656*u by
    unfold Y r2_s13; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

theorem r2_p27 (u : Nat) : Path (X (r2_s14 u)) 22
    (4410689+4782969*u) 11 1246823 "OOEOOEOEEOOEOOEOEEEOEE" := by
  have book : Path 104431739 22 4410689 11 1246823 "OOEOOEOEEOOEOOEOEEEOEE" := by
    unfold Path; decide +kernel
  rw [show X (r2_s14 u)=104431739+113246208*u by
    unfold X r2_s14; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) u

theorem r2_p28 (u : Nat) : Path (Y (r2_s14 u)) 22
    (18151+19683*u) 4 74011 "OEEEEEEEOEEOEEEEOEEEEE" := by
  have book : Path 939885653 22 18151 4 74011 "OEEEEEEEOEEOEEEEOEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r2_s14 u)=939885653+1019215872*u by
    unfold Y r2_s14; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) u

theorem r2_p29 (u : Nat) : Path (Y (r2_a u)) 11
    (18151+19683*u) 5 323 "OOOOEEEOEEE" := by
  have book : Path 152975 11 18151 5 323 "OOOOEEEOEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r2_a u)=152975+165888*u by
    unfold Y r2_a; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

end Phase1569RouteBooks
