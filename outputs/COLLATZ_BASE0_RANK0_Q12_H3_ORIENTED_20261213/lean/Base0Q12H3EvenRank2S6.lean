import Base0Q12H3EvenRank2S5

namespace Base0Q12H3EvenRank2S6

open CollatzCharacterBridge.CoberturaInverted TerrasClock
open CollatzResidualBase0W768Complete (liftAffine)
open Base0Variable620 (Path)
open Base0Q12H3Even (CleanOdd)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have shift := converges_shift x k
  rw [p.1] at shift
  exact shift.symm

private theorem transport {x y m k l o p B C : Nat} {u v : String}
    (left : Path x k m o B u) (right : Path y l m p C v)
    (hx : Converges x) : Converges y :=
  (pathConv right).mpr ((pathConv left).mp hx)

theorem r42_1536L0 (j : Nat) :
    Path (X (42+1536*j)) 9 (1+27*j) 1 128
      "EEEEEEEOE" := by
  have book : Path 128 9 1 1 128
      "EEEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (42+1536*j)=128+4608*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r42_1536R0 (j : Nat) :
    Path (X (1+48*j)) 4 (1+27*j) 1 1
      "OEEE" := by
  have book : Path 5 4 1 1 1
      "OEEE" := by
    unfold Path
    decide +kernel
  rw [show X (1+48*j)=5+144*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r42_1536L1 (j : Nat) :
    Path (Y (1+48*j)) 4 (242+6561*j) 4 65
      "OOOO" := by
  have book : Path 47 4 242 4 65
      "OOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (1+48*j)=47+1296*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r42_1536R1 (j : Nat) :
    Path (X (82+2304*j)) 8 (242+6561*j) 5 1688
      "EEEOOOOO" := by
  have book : Path 248 8 242 5 1688
      "EEEOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (82+2304*j)=248+6912*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r42_1536L2 (j : Nat) :
    Path (Y (82+2304*j)) 8 (236+6561*j) 3 98
      "EOEEOOEE" := by
  have book : Path 2234 8 236 3 98
      "EOEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (82+2304*j)=2234+62208*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r42_1536R2 (j : Nat) :
    Path (X (1314+36864*j)) 12 (236+6561*j) 5 8264
      "EEEOEEOEOOEO" := by
  have book : Path 3944 12 236 5 8264
      "EEEOEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1314+36864*j)=3944+110592*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r42_1536L3 (j : Nat) :
    Path (Y (1314+36864*j)) 12 (26+729*j) 1 2
      "EOEEEEEEEEEE" := by
  have book : Path 35498 12 26 1 2
      "EOEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1314+36864*j)=35498+995328*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r42_1536R3 (j : Nat) :
    Path (X (24+768*j)) 8 (26+729*j) 4 662
      "EOEEEOOO" := by
  have book : Path 74 8 26 4 662
      "EOEEEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (24+768*j)=74+2304*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r42_1536L4 (j : Nat) :
    Path (Y (24+768*j)) 8 (638+19683*j) 5 1004
      "EEOOOEOO" := by
  have book : Path 668 8 638 5 1004
      "EEOOOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (24+768*j)=668+20736*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r42_1536R4 (j : Nat) :
    Path (X (6346+196608*j)) 16 (638+19683*j) 7 171488
      "EEEEEOOEEOOOOEEO" := by
  have book : Path 19040 16 638 7 171488
      "EEEEEOOEEOOOOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (6346+196608*j)=19040+589824*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r42_1536L5 (j : Nat) :
    Path (Y (6346+196608*j)) 16 (1907+59049*j) 6 54254
      "EOEOEEEOEOEEOEEO" := by
  have book : Path 171362 16 1907 6 54254
      "EOEOEEEOEOEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (6346+196608*j)=171362+5308416*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r42_1536R5 (j : Nat) :
    Path (X (3168+98304*j)) 15 (1907+59049*j) 8 119710
      "EOEOEEOEOOEOEOO" := by
  have book : Path 9506 15 1907 8 119710
      "EOEOEEOEOOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (3168+98304*j)=9506+294912*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r42_1536L6 (j : Nat) :
    Path (Y (3168+98304*j)) 15 (71+2187*j) 3 16516
      "EEOEEOEEEEEEEEO" := by
  have book : Path 85556 15 71 3 16516
      "EEOEEOEEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (3168+98304*j)=85556+2654208*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r42_1536R6 (j : Nat) :
    Path (X (96+3072*j)) 10 (71+2187*j) 5 2234
      "EOEOEEOEOO" := by
  have book : Path 290 10 71 5 2234
      "EOEOEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (96+3072*j)=290+9216*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r42_1536L7 (j : Nat) :
    Path (Y (96+3072*j)) 10 (23+729*j) 2 44
      "EEOEEOEEEE" := by
  have book : Path 2612 10 23 2 44
      "EEOEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (96+3072*j)=2612+82944*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r42_1536R7 (j : Nat) :
    Path (X (2314+73728*j)) 13 (23+729*j) 3 928
      "EEEEEOEOOEEEE" := by
  have book : Path 6944 13 23 3 928
      "EEEEEOEOOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (2314+73728*j)=6944+221184*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r42_1536L8 (j : Nat) :
    Path (Y (2314+73728*j)) 13 (206+6561*j) 3 106
      "EOEOEEOEEEEEE" := by
  have book : Path 62498 13 206 3 106
      "EOEOEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2314+73728*j)=62498+1990656*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r42_1536R8 (j : Nat) :
    Path (X (378+12288*j)) 12 (206+6561*j) 6 15632
      "EEEEOOOEOEOO" := by
  have book : Path 1136 12 206 6 15632
      "EEEEOOOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (378+12288*j)=1136+36864*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r42_1536L9 (j : Nat) :
    Path (Y (378+12288*j)) 12 (16388+531441*j) 8 32462
      "EOEOOEOOEOOO" := by
  have book : Path 10226 12 16388 8 32462
      "EOEOOEOOEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (378+12288*j)=10226+331776*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r42_1536R9 (j : Nat) :
    Path (X (109090+3538944*j)) 17 (16388+531441*j) 8 776344
      "EEEOEEOEEOEOOEOOO" := by
  have book : Path 327272 17 16388 8 776344
      "EEEOEEOEEOEOOEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (109090+3538944*j)=327272+10616832*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r42_1536L10 (j : Nat) :
    Path (Y (109090+3538944*j)) 17 (607+19683*j) 3 33554
      "EOEEEEEEOEEEEEEOE" := by
  have book : Path 2945450 17 607 3 33554
      "EOEEEEEEOEEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (109090+3538944*j)=2945450+95551488*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r42_1536R10 (j : Nat) :
    Path (X (12082+393216*j)) 17 (607+19683*j) 7 286328
      "EEEOOEEOEEEEOOOOE" := by
  have book : Path 36248 17 607 7 286328
      "EEEOOEEOEEEEOOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (12082+393216*j)=36248+1179648*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r42_1536L11 (j : Nat) :
    Path (Y (12082+393216*j)) 17 (605+19683*j) 5 23698
      "EOEEOEOEEEEOEEOEE" := by
  have book : Path 326234 17 605 5 23698
      "EOEEOEOEEEEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (12082+393216*j)=326234+10616832*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r42_1536R11 (j : Nat) :
    Path (X (12066+393216*j)) 17 (605+19683*j) 7 129160
      "EEEOEEOEOEOOEOOEE" := by
  have book : Path 36200 17 605 7 129160
      "EEEOEEOEOEOOEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (12066+393216*j)=36200+1179648*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r42_1536L12 (j : Nat) :
    Path (Y (12066+393216*j)) 17 (202+6561*j) 4 86582
      "EOEEEEEEEOEEEEOOE" := by
  have book : Path 325802 17 202 4 86582
      "EOEEEEEEEOEEEEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (12066+393216*j)=325802+10616832*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r42_1536R12 (j : Nat) :
    Path (X (52+1728*j)) 6 (202+6561*j) 4 130
      "EOOOOE" := by
  have book : Path 158 6 202 4 130
      "EOOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (52+1728*j)=158+5184*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r42_1536L13 (j : Nat) :
    Path (Y (52+1728*j)) 6 (67+2187*j) 1 16
      "EEEEOE" := by
  have book : Path 1424 6 67 1 16
      "EEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (52+1728*j)=1424+46656*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r42_1536R13 (j : Nat) :
    Path (X (370+12288*j)) 12 (67+2187*j) 5 4216
      "EEEOOEOEEOOE" := by
  have book : Path 1112 12 67 5 4216
      "EEEOOEOEEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (370+12288*j)=1112+36864*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r42_1536L14 (j : Nat) :
    Path (Y (370+12288*j)) 12 (22+729*j) 2 22
      "EOEEOEEEEEEE" := by
  have book : Path 10010 12 22 2 22
      "EOEEOEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (370+12288*j)=10010+331776*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r42_1536R14 (j : Nat) :
    Path (X (88+3072*j)) 10 (22+729*j) 4 982
      "EOEEEOEOOE" := by
  have book : Path 266 10 22 4 982
      "EOEEEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (88+3072*j)=266+9216*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r42_1536L15 (j : Nat) :
    Path (Y (88+3072*j)) 10 (190+6561*j) 4 484
      "EEOOOEEEOE" := by
  have book : Path 2396 10 190 4 484
      "EEOOOEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (88+3072*j)=2396+82944*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r42_1536R15 (j : Nat) :
    Path (X (132+4608*j)) 9 (190+6561*j) 5 566
      "EOOOEOEOE" := by
  have book : Path 398 9 190 5 566
      "EOOOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (132+4608*j)=398+13824*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r42_1536L16 (j : Nat) :
    Path (Y (132+4608*j)) 9 (7+243*j) 0 0
      "EEEEEEEEE" := by
  have book : Path 3584 9 7 0 0
      "EEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (132+4608*j)=3584+124416*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r42_1536R16 (j : Nat) :
    Path (X (21+768*j)) 8 (7+243*j) 3 37
      "OEOEOEEE" := by
  have book : Path 65 8 7 3 37
      "OEOEOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (21+768*j)=65+2304*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r42_1536L17 (j : Nat) :
    Path (Y (21+768*j)) 8 (62+2187*j) 3 23
      "OOEOEEEE" := by
  have book : Path 587 8 62 3 23
      "OOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (21+768*j)=587+20736*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r42_1536R17 (j : Nat) :
    Path (X (96+3456*j)) 7 (62+2187*j) 3 106
      "EOEOEEO" := by
  have book : Path 290 7 62 3 106
      "EOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (96+3456*j)=290+10368*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r42_1536L18 (j : Nat) :
    Path (Y (96+3456*j)) 7 (184+6561*j) 2 44
      "EEOEEOE" := by
  have book : Path 2612 7 184 2 44
      "EEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (96+3456*j)=2612+93312*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r42_1536R18 (j : Nat) :
    Path (X (192+6912*j)) 8 (184+6561*j) 4 286
      "EOEOEOOE" := by
  have book : Path 578 8 184 4 286
      "EOEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (192+6912*j)=578+20736*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r42_1536L19 (j : Nat) :
    Path (Y (192+6912*j)) 8 (61+2187*j) 1 4
      "EEOEEEEE" := by
  have book : Path 5204 8 61 1 4
      "EEOEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (192+6912*j)=5204+186624*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r42_1536R19 (j : Nat) :
    Path (Y (42+1536*j)) 9 (61+2187*j) 3 74
      "EOEOEOEEE" := by
  have book : Path 1154 9 61 3 74
      "EOEOEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (42+1536*j)=1154+41472*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem transfer42_1536 (clean : CleanOdd) (j : Nat) :
    Transfer (42+1536*j) := by
  have p0 : Transfer (1+48*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p1 : Transfer (82+2304*j) := by
    have eq : 82+2304*j=82+288*(0+8*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer82_288 clean (0+8*j)
  have p2 : Transfer (1314+36864*j) := by
    have eq : 1314+36864*j=66+96*(13+384*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (13+384*j)
  have p3 : Transfer (24+768*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p4 : Transfer (6346+196608*j) := by
    have eq : 6346+196608*j=202+768*(8+256*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S1.transfer202_768 clean (8+256*j)
  have p5 : Transfer (3168+98304*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p6 : Transfer (96+3072*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p7 : Transfer (2314+73728*j) := by
    have eq : 2314+73728*j=10+768*(3+96*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S3.transfer10_768 clean (3+96*j)
  have p8 : Transfer (378+12288*j) := by
    by_cases hr0 : j%3=0
    ·
      have eq : 378+12288*j=378+1152*(0+32*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S2.transfer378_1152 clean (0+32*(j/3))
    by_cases hr1 : j%3=1
    ·
      have eq : 378+12288*j=1146+1152*(10+32*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S2.transfer1146_1152 clean (10+32*(j/3))
    by_cases hr2 : j%3=2
    ·
      have eq : 378+12288*j=762+1152*(21+32*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S2.transfer762_1152 clean (21+32*(j/3))
    · have bound : j%3<3 := Nat.mod_lt _ (by decide)
      omega
  have p9 : Transfer (109090+3538944*j) := by
    have eq : 109090+3538944*j=34+192*(568+18432*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (568+18432*j)
  have p10 : Transfer (12082+393216*j) := by
    by_cases hr0 : j%3=0
    ·
      have eq : 12082+393216*j=274+288*(41+4096*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer274_288 clean (41+4096*(j/3))
    by_cases hr1 : j%3=1
    ·
      have eq : 12082+393216*j=82+288*(1407+4096*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer82_288 clean (1407+4096*(j/3))
    by_cases hr2 : j%3=2
    ·
      have eq : 12082+393216*j=178+1152*(693+1024*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer178_1152 clean (693+1024*(j/3))
    · have bound : j%3<3 := Nat.mod_lt _ (by decide)
      omega
  have p11 : Transfer (12066+393216*j) := by
    have eq : 12066+393216*j=66+96*(125+4096*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (125+4096*j)
  have p12 : Transfer (52+1728*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p13 : Transfer (370+12288*j) := by
    by_cases hr0 : j%3=0
    ·
      have eq : 370+12288*j=82+288*(1+128*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer82_288 clean (1+128*(j/3))
    by_cases hr1 : j%3=1
    ·
      have eq : 370+12288*j=274+288*(43+128*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer274_288 clean (43+128*(j/3))
    by_cases hr2 : j%3=2
    ·
      have eq : 370+12288*j=754+1152*(21+32*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer754_1152 clean (21+32*(j/3))
    · have bound : j%3<3 := Nat.mod_lt _ (by decide)
      omega
  have p14 : Transfer (88+3072*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p15 : Transfer (132+4608*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p16 : Transfer (21+768*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p17 : Transfer (96+3456*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p18 : Transfer (192+6912*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  intro hx
  have h0 := p0 (transport (r42_1536L0 j) (r42_1536R0 j) hx)
  have h1 := p1 (transport (r42_1536L1 j) (r42_1536R1 j) h0)
  have h2 := p2 (transport (r42_1536L2 j) (r42_1536R2 j) h1)
  have h3 := p3 (transport (r42_1536L3 j) (r42_1536R3 j) h2)
  have h4 := p4 (transport (r42_1536L4 j) (r42_1536R4 j) h3)
  have h5 := p5 (transport (r42_1536L5 j) (r42_1536R5 j) h4)
  have h6 := p6 (transport (r42_1536L6 j) (r42_1536R6 j) h5)
  have h7 := p7 (transport (r42_1536L7 j) (r42_1536R7 j) h6)
  have h8 := p8 (transport (r42_1536L8 j) (r42_1536R8 j) h7)
  have h9 := p9 (transport (r42_1536L9 j) (r42_1536R9 j) h8)
  have h10 := p10 (transport (r42_1536L10 j) (r42_1536R10 j) h9)
  have h11 := p11 (transport (r42_1536L11 j) (r42_1536R11 j) h10)
  have h12 := p12 (transport (r42_1536L12 j) (r42_1536R12 j) h11)
  have h13 := p13 (transport (r42_1536L13 j) (r42_1536R13 j) h12)
  have h14 := p14 (transport (r42_1536L14 j) (r42_1536R14 j) h13)
  have h15 := p15 (transport (r42_1536L15 j) (r42_1536R15 j) h14)
  have h16 := p16 (transport (r42_1536L16 j) (r42_1536R16 j) h15)
  have h17 := p17 (transport (r42_1536L17 j) (r42_1536R17 j) h16)
  have h18 := p18 (transport (r42_1536L18 j) (r42_1536R18 j) h17)
  exact transport (r42_1536L19 j) (r42_1536R19 j) h18

theorem r2218_6144L0 (j : Nat) :
    Path (X (2218+6144*j)) 11 (10+27*j) 1 512
      "EEEEEEEEEOE" := by
  have book : Path 6656 11 10 1 512
      "EEEEEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (2218+6144*j)=6656+18432*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r2218_6144R0 (j : Nat) :
    Path (X (138+384*j)) 7 (10+27*j) 1 32
      "EEEEEOE" := by
  have book : Path 416 7 10 1 32
      "EEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (138+384*j)=416+1152*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r2218_6144L1 (j : Nat) :
    Path (Y (138+384*j)) 7 (791+2187*j) 3 106
      "EOEOEEO" := by
  have book : Path 3746 7 791 3 106
      "EOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (138+384*j)=3746+10368*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r2218_6144R1 (j : Nat) :
    Path (X (1248+3456*j)) 7 (791+2187*j) 3 106
      "EOEOEEO" := by
  have book : Path 3746 7 791 3 106
      "EOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (1248+3456*j)=3746+10368*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r2218_6144L2 (j : Nat) :
    Path (Y (1248+3456*j)) 7 (2371+6561*j) 2 44
      "EEOEEOE" := by
  have book : Path 33716 7 2371 2 44
      "EEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (1248+3456*j)=33716+93312*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r2218_6144R2 (j : Nat) :
    Path (X (2496+6912*j)) 8 (2371+6561*j) 4 286
      "EOEOEOOE" := by
  have book : Path 7490 8 2371 4 286
      "EOEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (2496+6912*j)=7490+20736*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r2218_6144L3 (j : Nat) :
    Path (Y (2496+6912*j)) 8 (790+2187*j) 1 4
      "EEOEEEEE" := by
  have book : Path 67412 8 790 1 4
      "EEOEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2496+6912*j)=67412+186624*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r2218_6144R3 (j : Nat) :
    Path (X (71008+196608*j)) 16 (790+2187*j) 5 8122
      "EOEOEEOEEEOEOEEE" := by
  have book : Path 213026 16 790 5 8122
      "EOEOEEOEEEOEOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (71008+196608*j)=213026+589824*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r2218_6144L4 (j : Nat) :
    Path (Y (71008+196608*j)) 16 (7109+19683*j) 5 7076
      "EEOEEOEEOOEOEEEE" := by
  have book : Path 1917236 16 7109 5 7076
      "EEOEEOEEOOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (71008+196608*j)=1917236+5308416*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r2218_6144R4 (j : Nat) :
    Path (Y (2218+6144*j)) 11 (7109+19683*j) 5 2074
      "EOEOEOEOEEO" := by
  have book : Path 59906 11 7109 5 2074
      "EOEOEOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (2218+6144*j)=59906+165888*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem transfer2218_6144 (clean : CleanOdd) (j : Nat) :
    Transfer (2218+6144*j) := by
  have p0 : Transfer (138+384*j) := by
    have eq : 138+384*j=138+384*(0+1*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S3.transfer138_384 clean (0+1*j)
  have p1 : Transfer (1248+3456*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p2 : Transfer (2496+6912*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p3 : Transfer (71008+196608*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  intro hx
  have h0 := p0 (transport (r2218_6144L0 j) (r2218_6144R0 j) hx)
  have h1 := p1 (transport (r2218_6144L1 j) (r2218_6144R1 j) h0)
  have h2 := p2 (transport (r2218_6144L2 j) (r2218_6144R2 j) h1)
  have h3 := p3 (transport (r2218_6144L3 j) (r2218_6144R3 j) h2)
  exact transport (r2218_6144L4 j) (r2218_6144R4 j) h3

theorem r3754_6144L0 (j : Nat) :
    Path (X (3754+6144*j)) 11 (17+27*j) 1 1024
      "EEEEEEEEEEO" := by
  have book : Path 11264 11 17 1 1024
      "EEEEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (3754+6144*j)=11264+18432*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r3754_6144R0 (j : Nat) :
    Path (X (234+384*j)) 7 (17+27*j) 1 64
      "EEEEEEO" := by
  have book : Path 704 7 17 1 64
      "EEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (234+384*j)=704+1152*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r3754_6144L1 (j : Nat) :
    Path (Y (234+384*j)) 7 (4013+6561*j) 4 286
      "EOEOEOO" := by
  have book : Path 6338 7 4013 4 286
      "EOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (234+384*j)=6338+10368*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3754_6144R1 (j : Nat) :
    Path (X (2112+3456*j)) 7 (4013+6561*j) 4 286
      "EOEOEOO" := by
  have book : Path 6338 7 4013 4 286
      "EOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (2112+3456*j)=6338+10368*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3754_6144L2 (j : Nat) :
    Path (Y (2112+3456*j)) 7 (1337+2187*j) 1 4
      "EEOEEEE" := by
  have book : Path 57044 7 1337 1 4
      "EEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2112+3456*j)=57044+93312*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r3754_6144R2 (j : Nat) :
    Path (X (30040+49152*j)) 14 (1337+2187*j) 5 5762
      "EOEEEOEOEOEOEE" := by
  have book : Path 90122 14 1337 5 5762
      "EOEEEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (30040+49152*j)=90122+147456*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r3754_6144L3 (j : Nat) :
    Path (Y (30040+49152*j)) 14 (4010+6561*j) 4 740
      "EEOOOEEEEOEEEE" := by
  have book : Path 811100 14 4010 4 740
      "EEOOOEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (30040+49152*j)=811100+1327104*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3754_6144R3 (j : Nat) :
    Path (X (9504+15552*j)) 6 (4010+6561*j) 2 14
      "EOEOEE" := by
  have book : Path 28514 6 4010 2 14
      "EOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (9504+15552*j)=28514+46656*j by
    unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r3754_6144L4 (j : Nat) :
    Path (Y (9504+15552*j)) 6 (36089+59049*j) 2 44
      "EEOEEO" := by
  have book : Path 256628 6 36089 2 44
      "EEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (9504+15552*j)=256628+419904*j by
    unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r3754_6144R4 (j : Nat) :
    Path (Y (3754+6144*j)) 11 (36089+59049*j) 6 5710
      "EOEOEOEOEOO" := by
  have book : Path 101378 11 36089 6 5710
      "EOEOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (3754+6144*j)=101378+165888*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem transfer3754_6144 (clean : CleanOdd) (j : Nat) :
    Transfer (3754+6144*j) := by
  have p0 : Transfer (234+384*j) := by
    have eq : 234+384*j=234+384*(0+1*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S3.transfer234_384 clean (0+1*j)
  have p1 : Transfer (2112+3456*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p2 : Transfer (30040+49152*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p3 : Transfer (9504+15552*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  intro hx
  have h0 := p0 (transport (r3754_6144L0 j) (r3754_6144R0 j) hx)
  have h1 := p1 (transport (r3754_6144L1 j) (r3754_6144R1 j) h0)
  have h2 := p2 (transport (r3754_6144L2 j) (r3754_6144R2 j) h1)
  have h3 := p3 (transport (r3754_6144L3 j) (r3754_6144R3 j) h2)
  exact transport (r3754_6144L4 j) (r3754_6144R4 j) h3

theorem r5290_6144L0 (j : Nat) :
    Path (X (5290+6144*j)) 11 (71+81*j) 2 2560
      "EEEEEEEEEOO" := by
  have book : Path 15872 11 71 2 2560
      "EEEEEEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (5290+6144*j)=15872+18432*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r5290_6144R0 (j : Nat) :
    Path (X (330+384*j)) 7 (71+81*j) 2 160
      "EEEEEOO" := by
  have book : Path 992 7 71 2 160
      "EEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (330+384*j)=992+1152*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r5290_6144L1 (j : Nat) :
    Path (Y (330+384*j)) 7 (628+729*j) 2 14
      "EOEOEEE" := by
  have book : Path 8930 7 628 2 14
      "EOEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (330+384*j)=8930+10368*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r5290_6144R1 (j : Nat) :
    Path (X (2976+3456*j)) 7 (628+729*j) 2 14
      "EOEOEEE" := by
  have book : Path 8930 7 628 2 14
      "EOEOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (2976+3456*j)=8930+10368*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r5290_6144L2 (j : Nat) :
    Path (Y (2976+3456*j)) 7 (16955+19683*j) 3 196
      "EEOEEOO" := by
  have book : Path 80372 7 16955 3 196
      "EEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (2976+3456*j)=80372+93312*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r5290_6144R2 (j : Nat) :
    Path (X (5952+6912*j)) 8 (16955+19683*j) 5 986
      "EOEOEOOO" := by
  have book : Path 17858 8 16955 5 986
      "EOEOEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (5952+6912*j)=17858+20736*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r5290_6144L3 (j : Nat) :
    Path (Y (5952+6912*j)) 8 (5651+6561*j) 2 140
      "EEOEEEEO" := by
  have book : Path 160724 8 5651 2 140
      "EEOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (5952+6912*j)=160724+186624*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r5290_6144R3 (j : Nat) :
    Path (X (10581+12288*j)) 12 (5651+6561*j) 6 4391
      "OEOEOEOEOEEO" := by
  have book : Path 31745 12 5651 6 4391
      "OEOEOEOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (10581+12288*j)=31745+36864*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r5290_6144L4 (j : Nat) :
    Path (Y (10581+12288*j)) 12 (5650+6561*j) 4 133
      "OOEOEEOEEEEE" := by
  have book : Path 285707 12 5650 4 133
      "OOEOEEOEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (10581+12288*j)=285707+331776*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r5290_6144R4 (j : Nat) :
    Path (Y (5290+6144*j)) 11 (5650+6561*j) 4 350
      "EOEOEOEOEEE" := by
  have book : Path 142850 11 5650 4 350
      "EOEOEOEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (5290+6144*j)=142850+165888*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem transfer5290_6144 (clean : CleanOdd) (j : Nat) :
    Transfer (5290+6144*j) := by
  have p0 : Transfer (330+384*j) := by
    have eq : 330+384*j=330+384*(0+1*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S3.transfer330_384 clean (0+1*j)
  have p1 : Transfer (2976+3456*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p2 : Transfer (5952+6912*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p3 : Transfer (10581+12288*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  intro hx
  have h0 := p0 (transport (r5290_6144L0 j) (r5290_6144R0 j) hx)
  have h1 := p1 (transport (r5290_6144L1 j) (r5290_6144R1 j) h0)
  have h2 := p2 (transport (r5290_6144L2 j) (r5290_6144R2 j) h1)
  have h3 := p3 (transport (r5290_6144L3 j) (r5290_6144R3 j) h2)
  exact transport (r5290_6144L4 j) (r5290_6144R4 j) h3

theorem r426_4608L0 (j : Nat) :
    Path (X (426+4608*j)) 9 (8+81*j) 1 256
      "EEEEEEEEO" := by
  have book : Path 1280 9 8 1 256
      "EEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (426+4608*j)=1280+13824*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r426_4608R0 (j : Nat) :
    Path (X (906+9216*j)) 10 (8+81*j) 1 32
      "EEEEEOEEEE" := by
  have book : Path 2720 10 8 1 32
      "EEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (906+9216*j)=2720+27648*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r426_4608L1 (j : Nat) :
    Path (Y (906+9216*j)) 10 (1937+19683*j) 4 446
      "EOEOEEOOEE" := by
  have book : Path 24482 10 1937 4 446
      "EOEOEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (906+9216*j)=24482+248832*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r426_4608R1 (j : Nat) :
    Path (X (339+3456*j)) 7 (1937+19683*j) 5 319
      "OOEOOEO" := by
  have book : Path 1019 7 1937 5 319
      "OOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (339+3456*j)=1019+10368*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r426_4608L2 (j : Nat) :
    Path (Y (339+3456*j)) 7 (215+2187*j) 1 1
      "OEEEEEE" := by
  have book : Path 9173 7 215 1 1
      "OEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (339+3456*j)=9173+93312*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r426_4608R2 (j : Nat) :
    Path (X (168+1728*j)) 6 (215+2187*j) 3 98
      "EOEEOO" := by
  have book : Path 506 6 215 3 98
      "EOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (168+1728*j)=506+5184*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r426_4608L3 (j : Nat) :
    Path (Y (168+1728*j)) 6 (641+6561*j) 2 20
      "EEOOEE" := by
  have book : Path 4556 6 641 2 20
      "EEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (168+1728*j)=4556+46656*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r426_4608R3 (j : Nat) :
    Path (X (448+4608*j)) 9 (641+6561*j) 5 1114
      "EOEOEOOEO" := by
  have book : Path 1346 9 641 5 1114
      "EOEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (448+4608*j)=1346+13824*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r426_4608L4 (j : Nat) :
    Path (Y (448+4608*j)) 9 (71+729*j) 1 4
      "EEOEEEEEE" := by
  have book : Path 12116 9 71 1 4
      "EEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (448+4608*j)=12116+124416*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r426_4608R4 (j : Nat) :
    Path (X (72+768*j)) 8 (71+729*j) 4 518
      "EOEEOEOO" := by
  have book : Path 218 8 71 4 518
      "EOEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (72+768*j)=218+2304*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r426_4608L5 (j : Nat) :
    Path (Y (72+768*j)) 8 (623+6561*j) 4 404
      "EEOOEOEO" := by
  have book : Path 1964 8 623 4 404
      "EEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (72+768*j)=1964+20736*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r426_4608R5 (j : Nat) :
    Path (X (9306+98304*j)) 15 (623+6561*j) 6 60784
      "EEEEOEOEEOOEOEO" := by
  have book : Path 27920 15 623 6 60784
      "EEEEOEOEEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (9306+98304*j)=27920+294912*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r426_4608L6 (j : Nat) :
    Path (Y (9306+98304*j)) 15 (5591+59049*j) 6 21310
      "EOEOOOEEEEOEEEO" := by
  have book : Path 251282 15 5591 6 21310
      "EOEOOOEEEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (9306+98304*j)=251282+2654208*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r426_4608R6 (j : Nat) :
    Path (X (3925+41472*j)) 9 (5591+59049*j) 5 781
      "OEOEOEOEO" := by
  have book : Path 11777 9 5591 5 781
      "OEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (3925+41472*j)=11777+124416*j by
    unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r426_4608L7 (j : Nat) :
    Path (Y (3925+41472*j)) 9 (16769+177147*j) 4 133
      "OOEOEEOEE" := by
  have book : Path 105995 9 16769 4 133
      "OOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3925+41472*j)=105995+1119744*j by
    unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r426_4608R7 (j : Nat) :
    Path (X (13956+147456*j)) 14 (16769+177147*j) 8 34226
      "EOOOEOEOEOEOEO" := by
  have book : Path 41870 14 16769 8 34226
      "EOOOEOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (13956+147456*j)=41870+442368*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r426_4608L8 (j : Nat) :
    Path (Y (13956+147456*j)) 14 (23+243*j) 0 0
      "EEEEEEEEEEEEEE" := by
  have book : Path 376832 14 23 0 0
      "EEEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (13956+147456*j)=376832+3981312*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r426_4608R8 (j : Nat) :
    Path (X (2314+24576*j)) 13 (23+243*j) 3 928
      "EEEEEOEOOEEEE" := by
  have book : Path 6944 13 23 3 928
      "EEEEEOEOOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (2314+24576*j)=6944+73728*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r426_4608L9 (j : Nat) :
    Path (Y (2314+24576*j)) 13 (206+2187*j) 3 106
      "EOEOEEOEEEEEE" := by
  have book : Path 62498 13 206 3 106
      "EOEOEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2314+24576*j)=62498+663552*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r426_4608R9 (j : Nat) :
    Path (X (4578+49152*j)) 14 (206+2187*j) 5 37256
      "EEEOEEEEOEOEOO" := by
  have book : Path 13736 14 206 5 37256
      "EEEOEEEEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (4578+49152*j)=13736+147456*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r426_4608L10 (j : Nat) :
    Path (Y (4578+49152*j)) 14 (1835+19683*j) 5 23522
      "EOEEEEOOEEEEOO" := by
  have book : Path 123626 14 1835 5 23522
      "EOEEEEOOEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (4578+49152*j)=123626+1327104*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r426_4608R10 (j : Nat) :
    Path (X (3432+36864*j)) 12 (1835+19683*j) 6 8918
      "EOEEOOEOEEOO" := by
  have book : Path 10298 12 1835 6 8918
      "EOEEOOEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (3432+36864*j)=10298+110592*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r426_4608L11 (j : Nat) :
    Path (Y (3432+36864*j)) 12 (611+6561*j) 3 188
      "EEOOEEEOEEEE" := by
  have book : Path 92684 12 611 3 188
      "EEOOEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3432+36864*j)=92684+995328*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r426_4608R11 (j : Nat) :
    Path (X (1138+12288*j)) 12 (611+6561*j) 6 12392
      "EEEOOEOEOEOO" := by
  have book : Path 3416 12 611 6 12392
      "EEEOOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (1138+12288*j)=3416+36864*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r426_4608L12 (j : Nat) :
    Path (Y (1138+12288*j)) 12 (1826+19683*j) 5 8018
      "EOEEOEEEOEOO" := by
  have book : Path 30746 12 1826 5 8018
      "EOEEOEEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (1138+12288*j)=30746+331776*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r426_4608R12 (j : Nat) :
    Path (X (9106+98304*j)) 15 (1826+19683*j) 7 85528
      "EEEOOOEEEOEOEOO" := by
  have book : Path 27320 15 1826 7 85528
      "EEEOOOEEEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (9106+98304*j)=27320+294912*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r426_4608L13 (j : Nat) :
    Path (Y (9106+98304*j)) 15 (5471+59049*j) 6 25750
      "EOEEOOOEEEEOEEO" := by
  have book : Path 245882 15 5471 6 25750
      "EOEEOOOEEEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (9106+98304*j)=245882+2654208*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r426_4608R13 (j : Nat) :
    Path (Y (426+4608*j)) 9 (5471+59049*j) 5 1306
      "EOEOEOEOO" := by
  have book : Path 11522 9 5471 5 1306
      "EOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (426+4608*j)=11522+124416*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem transfer426_4608 (clean : CleanOdd) (j : Nat) :
    Transfer (426+4608*j) := by
  have p0 : Transfer (906+9216*j) := by
    have eq : 906+9216*j=138+384*(2+24*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S3.transfer138_384 clean (2+24*j)
  have p1 : Transfer (339+3456*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p2 : Transfer (168+1728*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p3 : Transfer (448+4608*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p4 : Transfer (72+768*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p5 : Transfer (9306+98304*j) := by
    by_cases hr0 : j%3=0
    ·
      have eq : 9306+98304*j=90+1152*(8+256*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S1.transfer90_1152 clean (8+256*(j/3))
    by_cases hr1 : j%3=1
    ·
      have eq : 9306+98304*j=474+1152*(93+256*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S1.transfer474_1152 clean (93+256*(j/3))
    by_cases hr2 : j%3=2
    ·
      have eq : 9306+98304*j=858+1152*(178+256*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S1.transfer858_1152 clean (178+256*(j/3))
    · have bound : j%3<3 := Nat.mod_lt _ (by decide)
      omega
  have p6 : Transfer (3925+41472*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p7 : Transfer (13956+147456*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p8 : Transfer (2314+24576*j) := by
    have eq : 2314+24576*j=10+768*(3+32*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S3.transfer10_768 clean (3+32*j)
  have p9 : Transfer (4578+49152*j) := by
    have eq : 4578+49152*j=66+96*(47+512*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (47+512*j)
  have p10 : Transfer (3432+36864*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p11 : Transfer (1138+12288*j) := by
    by_cases hr0 : j%3=0
    ·
      have eq : 1138+12288*j=274+288*(3+128*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer274_288 clean (3+128*(j/3))
    by_cases hr1 : j%3=1
    ·
      have eq : 1138+12288*j=754+1152*(11+32*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer754_1152 clean (11+32*(j/3))
    by_cases hr2 : j%3=2
    ·
      have eq : 1138+12288*j=82+288*(89+128*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer82_288 clean (89+128*(j/3))
    · have bound : j%3<3 := Nat.mod_lt _ (by decide)
      omega
  have p12 : Transfer (9106+98304*j) := by
    by_cases hr0 : j%3=0
    ·
      have eq : 9106+98304*j=1042+1152*(7+256*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer1042_1152 clean (7+256*(j/3))
    by_cases hr1 : j%3=1
    ·
      have eq : 9106+98304*j=274+288*(372+1024*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer274_288 clean (372+1024*(j/3))
    by_cases hr2 : j%3=2
    ·
      have eq : 9106+98304*j=82+288*(714+1024*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer82_288 clean (714+1024*(j/3))
    · have bound : j%3<3 := Nat.mod_lt _ (by decide)
      omega
  intro hx
  have h0 := p0 (transport (r426_4608L0 j) (r426_4608R0 j) hx)
  have h1 := p1 (transport (r426_4608L1 j) (r426_4608R1 j) h0)
  have h2 := p2 (transport (r426_4608L2 j) (r426_4608R2 j) h1)
  have h3 := p3 (transport (r426_4608L3 j) (r426_4608R3 j) h2)
  have h4 := p4 (transport (r426_4608L4 j) (r426_4608R4 j) h3)
  have h5 := p5 (transport (r426_4608L5 j) (r426_4608R5 j) h4)
  have h6 := p6 (transport (r426_4608L6 j) (r426_4608R6 j) h5)
  have h7 := p7 (transport (r426_4608L7 j) (r426_4608R7 j) h6)
  have h8 := p8 (transport (r426_4608L8 j) (r426_4608R8 j) h7)
  have h9 := p9 (transport (r426_4608L9 j) (r426_4608R9 j) h8)
  have h10 := p10 (transport (r426_4608L10 j) (r426_4608R10 j) h9)
  have h11 := p11 (transport (r426_4608L11 j) (r426_4608R11 j) h10)
  have h12 := p12 (transport (r426_4608L12 j) (r426_4608R12 j) h11)
  exact transport (r426_4608L13 j) (r426_4608R13 j) h12

theorem r810_4608L0 (j : Nat) :
    Path (X (810+4608*j)) 9 (44+243*j) 2 640
      "EEEEEEEOO" := by
  have book : Path 2432 9 44 2 640
      "EEEEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (810+4608*j)=2432+13824*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r810_4608R0 (j : Nat) :
    Path (X (546+3072*j)) 10 (44+243*j) 3 776
      "EEEOEEOEEO" := by
  have book : Path 1640 10 44 3 776
      "EEEOEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (546+3072*j)=1640+9216*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r810_4608L1 (j : Nat) :
    Path (Y (546+3072*j)) 10 (130+729*j) 2 262
      "EOEEEEEEOE" := by
  have book : Path 14762 10 130 2 262
      "EOEEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (546+3072*j)=14762+82944*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r810_4608R1 (j : Nat) :
    Path (X (544+3072*j)) 10 (130+729*j) 4 766
      "EOEOEEEOOE" := by
  have book : Path 1634 10 130 4 766
      "EOEOEEEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (544+3072*j)=1634+9216*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r810_4608L2 (j : Nat) :
    Path (Y (544+3072*j)) 10 (388+2187*j) 3 196
      "EEOEEOOEEE" := by
  have book : Path 14708 10 388 3 196
      "EEOEEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (544+3072*j)=14708+82944*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r810_4608R2 (j : Nat) :
    Path (X (1632+9216*j)) 10 (388+2187*j) 4 574
      "EOEOEEOEOE" := by
  have book : Path 4898 10 388 4 574
      "EOEOEEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (1632+9216*j)=4898+27648*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r810_4608L3 (j : Nat) :
    Path (Y (1632+9216*j)) 10 (1163+6561*j) 3 644
      "EEOEEOEEEO" := by
  have book : Path 44084 10 1163 3 644
      "EEOEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1632+9216*j)=44084+248832*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r810_4608R3 (j : Nat) :
    Path (X (3672+20736*j)) 8 (1163+6561*j) 3 242
      "EOEEEOEO" := by
  have book : Path 11018 8 1163 3 242
      "EOEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (3672+20736*j)=11018+62208*j by
    unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r810_4608L4 (j : Nat) :
    Path (Y (3672+20736*j)) 8 (10459+59049*j) 3 76
      "EEOOOEEE" := by
  have book : Path 99164 8 10459 3 76
      "EEOOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3672+20736*j)=99164+559872*j by
    unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r810_4608R4 (j : Nat) :
    Path (X (5508+31104*j)) 7 (10459+59049*j) 4 146
      "EOOOEOE" := by
  have book : Path 16526 7 10459 4 146
      "EOOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (5508+31104*j)=16526+93312*j by
    unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r810_4608L5 (j : Nat) :
    Path (Y (5508+31104*j)) 7 (1162+6561*j) 0 0
      "EEEEEEE" := by
  have book : Path 148736 7 1162 0 0
      "EEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (5508+31104*j)=148736+839808*j by
    unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r810_4608R5 (j : Nat) :
    Path (X (34786+196608*j)) 16 (1162+6561*j) 6 74392
      "EEEOEEEEOOOEOEOE" := by
  have book : Path 104360 16 1162 6 74392
      "EEEOEEEEOOOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (34786+196608*j)=104360+589824*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r810_4608L6 (j : Nat) :
    Path (Y (34786+196608*j)) 16 (94034+531441*j) 8 245462
      "EOEEEEOOEOOEOOEO" := by
  have book : Path 939242 16 94034 8 245462
      "EOEEEEOOEOOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (34786+196608*j)=939242+5308416*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r810_4608R6 (j : Nat) :
    Path (X (13044+73728*j)) 13 (94034+531441*j) 9 52006
      "EOOOOEOOEOOEO" := by
  have book : Path 39134 13 94034 9 52006
      "EOOOOEOOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (13044+73728*j)=39134+221184*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r810_4608L7 (j : Nat) :
    Path (Y (13044+73728*j)) 13 (94040+531441*j) 7 96784
      "EEEEOEEOOOOOO" := by
  have book : Path 352208 13 94040 7 96784
      "EEEEOEEOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (13044+73728*j)=352208+1990656*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r810_4608R7 (j : Nat) :
    Path (X (52170+294912*j)) 15 (94040+531441*j) 9 877024
      "EEEEEOOEOOOOOOO" := by
  have book : Path 156512 15 94040 9 877024
      "EEEEEOOEOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (52170+294912*j)=156512+884736*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r810_4608L8 (j : Nat) :
    Path (Y (52170+294912*j)) 15 (3482+19683*j) 4 766
      "EOEOEEEOOEEEEEE" := by
  have book : Path 1408610 15 3482 4 766
      "EOEOEEEOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (52170+294912*j)=1408610+7962624*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r810_4608R8 (j : Nat) :
    Path (X (6514+36864*j)) 12 (3482+19683*j) 6 14696
      "EEEOOEOEEOOO" := by
  have book : Path 19544 12 3482 6 14696
      "EEEOOEOEEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (6514+36864*j)=19544+110592*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r810_4608L9 (j : Nat) :
    Path (Y (6514+36864*j)) 12 (1160+6561*j) 3 2114
      "EOEEOEEEEEEO" := by
  have book : Path 175898 12 1160 3 2114
      "EOEEOEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (6514+36864*j)=175898+995328*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r810_4608R9 (j : Nat) :
    Path (X (1624+9216*j)) 10 (1160+6561*j) 5 3458
      "EOEEEOEOOO" := by
  have book : Path 4874 10 1160 5 3458
      "EOEEEOEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (1624+9216*j)=4874+27648*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r810_4608L10 (j : Nat) :
    Path (Y (1624+9216*j)) 10 (10412+59049*j) 5 1964
      "EEOOOEEEOO" := by
  have book : Path 43868 10 10412 5 1964
      "EEOOOEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (1624+9216*j)=43868+248832*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r810_4608R10 (j : Nat) :
    Path (X (2436+13824*j)) 9 (10412+59049*j) 6 1954
      "EOOOEOEOO" := by
  have book : Path 7310 9 10412 6 1954
      "EOOOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (2436+13824*j)=7310+41472*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r810_4608L11 (j : Nat) :
    Path (Y (2436+13824*j)) 9 (386+2187*j) 1 256
      "EEEEEEEEO" := by
  have book : Path 65792 9 386 1 256
      "EEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (2436+13824*j)=65792+373248*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r810_4608R11 (j : Nat) :
    Path (X (17314+98304*j)) 15 (386+2187*j) 5 26056
      "EEEOEEOOEEEOEEO" := by
  have book : Path 51944 15 386 5 26056
      "EEEOEEOOEEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (17314+98304*j)=51944+294912*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r810_4608L12 (j : Nat) :
    Path (Y (17314+98304*j)) 15 (1156+6561*j) 4 12470
      "EOEEEEEOEEOEEOE" := by
  have book : Path 467498 15 1156 4 12470
      "EOEEEEEOEEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (17314+98304*j)=467498+2654208*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r810_4608R12 (j : Nat) :
    Path (X (1216+6912*j)) 8 (1156+6561*j) 4 286
      "EOEOEOOE" := by
  have book : Path 3650 8 1156 4 286
      "EOEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (1216+6912*j)=3650+20736*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r810_4608L13 (j : Nat) :
    Path (Y (1216+6912*j)) 8 (385+2187*j) 1 4
      "EEOEEEEE" := by
  have book : Path 32852 8 385 1 4
      "EEOEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1216+6912*j)=32852+186624*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r810_4608R13 (j : Nat) :
    Path (X (3243+18432*j)) 11 (385+2187*j) 4 269
      "OOEEEOEOEEE" := by
  have book : Path 9731 11 385 4 269
      "OOEEEOEOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (3243+18432*j)=9731+55296*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r810_4608L14 (j : Nat) :
    Path (Y (3243+18432*j)) 11 (3464+19683*j) 4 211
      "OEEOOEOEEEE" := by
  have book : Path 87581 11 3464 4 211
      "OEEOOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3243+18432*j)=87581+497664*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r810_4608R14 (j : Nat) :
    Path (Y (810+4608*j)) 9 (3464+19683*j) 4 478
      "EOEOEOEEO" := by
  have book : Path 21890 9 3464 4 478
      "EOEOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (810+4608*j)=21890+124416*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem transfer810_4608 (clean : CleanOdd) (j : Nat) :
    Transfer (810+4608*j) := by
  have p0 : Transfer (546+3072*j) := by
    have eq : 546+3072*j=66+96*(5+32*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (5+32*j)
  have p1 : Transfer (544+3072*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p2 : Transfer (1632+9216*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p3 : Transfer (3672+20736*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p4 : Transfer (5508+31104*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p5 : Transfer (34786+196608*j) := by
    have eq : 34786+196608*j=34+192*(181+1024*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (181+1024*j)
  have p6 : Transfer (13044+73728*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p7 : Transfer (52170+294912*j) := by
    have eq : 52170+294912*j=330+384*(135+768*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S3.transfer330_384 clean (135+768*j)
  have p8 : Transfer (6514+36864*j) := by
    have eq : 6514+36864*j=754+1152*(5+32*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer754_1152 clean (5+32*j)
  have p9 : Transfer (1624+9216*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p10 : Transfer (2436+13824*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p11 : Transfer (17314+98304*j) := by
    have eq : 17314+98304*j=34+192*(90+512*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (90+512*j)
  have p12 : Transfer (1216+6912*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p13 : Transfer (3243+18432*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  intro hx
  have h0 := p0 (transport (r810_4608L0 j) (r810_4608R0 j) hx)
  have h1 := p1 (transport (r810_4608L1 j) (r810_4608R1 j) h0)
  have h2 := p2 (transport (r810_4608L2 j) (r810_4608R2 j) h1)
  have h3 := p3 (transport (r810_4608L3 j) (r810_4608R3 j) h2)
  have h4 := p4 (transport (r810_4608L4 j) (r810_4608R4 j) h3)
  have h5 := p5 (transport (r810_4608L5 j) (r810_4608R5 j) h4)
  have h6 := p6 (transport (r810_4608L6 j) (r810_4608R6 j) h5)
  have h7 := p7 (transport (r810_4608L7 j) (r810_4608R7 j) h6)
  have h8 := p8 (transport (r810_4608L8 j) (r810_4608R8 j) h7)
  have h9 := p9 (transport (r810_4608L9 j) (r810_4608R9 j) h8)
  have h10 := p10 (transport (r810_4608L10 j) (r810_4608R10 j) h9)
  have h11 := p11 (transport (r810_4608L11 j) (r810_4608R11 j) h10)
  have h12 := p12 (transport (r810_4608L12 j) (r810_4608R12 j) h11)
  have h13 := p13 (transport (r810_4608L13 j) (r810_4608R13 j) h12)
  exact transport (r810_4608L14 j) (r810_4608R14 j) h13

theorem r1962_4608L0 (j : Nat) :
    Path (X (1962+4608*j)) 9 (35+81*j) 1 256
      "EEEEEEEEO" := by
  have book : Path 5888 9 35 1 256
      "EEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (1962+4608*j)=5888+13824*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1962_4608R0 (j : Nat) :
    Path (X (3978+9216*j)) 10 (35+81*j) 1 32
      "EEEEEOEEEE" := by
  have book : Path 11936 10 35 1 32
      "EEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (3978+9216*j)=11936+27648*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1962_4608L1 (j : Nat) :
    Path (Y (3978+9216*j)) 10 (8498+19683*j) 4 446
      "EOEOEEOOEE" := by
  have book : Path 107426 10 8498 4 446
      "EOEOEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3978+9216*j)=107426+248832*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1962_4608R1 (j : Nat) :
    Path (X (1491+3456*j)) 7 (8498+19683*j) 5 319
      "OOEOOEO" := by
  have book : Path 4475 7 8498 5 319
      "OOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1491+3456*j)=4475+10368*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1962_4608L2 (j : Nat) :
    Path (Y (1491+3456*j)) 7 (944+2187*j) 1 1
      "OEEEEEE" := by
  have book : Path 40277 7 944 1 1
      "OEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1491+3456*j)=40277+93312*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1962_4608R2 (j : Nat) :
    Path (X (744+1728*j)) 6 (944+2187*j) 3 98
      "EOEEOO" := by
  have book : Path 2234 6 944 3 98
      "EOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (744+1728*j)=2234+5184*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1962_4608L3 (j : Nat) :
    Path (Y (744+1728*j)) 6 (2828+6561*j) 2 20
      "EEOOEE" := by
  have book : Path 20108 6 2828 2 20
      "EEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (744+1728*j)=20108+46656*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1962_4608R3 (j : Nat) :
    Path (X (1984+4608*j)) 9 (2828+6561*j) 5 1114
      "EOEOEOOEO" := by
  have book : Path 5954 9 2828 5 1114
      "EOEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1984+4608*j)=5954+13824*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1962_4608L4 (j : Nat) :
    Path (Y (1984+4608*j)) 9 (314+729*j) 1 4
      "EEOEEEEEE" := by
  have book : Path 53588 9 314 1 4
      "EEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1984+4608*j)=53588+124416*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1962_4608R4 (j : Nat) :
    Path (X (1314+3072*j)) 10 (314+729*j) 4 2072
      "EEEOEEOEOO" := by
  have book : Path 3944 10 314 4 2072
      "EEEOEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (1314+3072*j)=3944+9216*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1962_4608L5 (j : Nat) :
    Path (Y (1314+3072*j)) 10 (104+243*j) 1 2
      "EOEEEEEEEE" := by
  have book : Path 35498 10 104 1 2
      "EOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1314+3072*j)=35498+82944*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1962_4608R5 (j : Nat) :
    Path (X (10506+24576*j)) 13 (104+243*j) 3 928
      "EEEEEOEOOEEEE" := by
  have book : Path 31520 13 104 3 928
      "EEEEEOEOOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (10506+24576*j)=31520+73728*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1962_4608L6 (j : Nat) :
    Path (Y (10506+24576*j)) 13 (935+2187*j) 3 106
      "EOEOEEOEEEEEE" := by
  have book : Path 283682 13 935 3 106
      "EOEOEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (10506+24576*j)=283682+663552*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1962_4608R6 (j : Nat) :
    Path (X (163+384*j)) 7 (935+2187*j) 5 367
      "OOEOEOO" := by
  have book : Path 491 7 935 5 367
      "OOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (163+384*j)=491+1152*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1962_4608L7 (j : Nat) :
    Path (Y (163+384*j)) 7 (311+729*j) 2 19
      "OEEEOEE" := by
  have book : Path 4421 7 311 2 19
      "OEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (163+384*j)=4421+10368*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1962_4608R7 (j : Nat) :
    Path (X (736+1728*j)) 6 (311+729*j) 2 14
      "EOEOEE" := by
  have book : Path 2210 6 311 2 14
      "EOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (736+1728*j)=2210+5184*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1962_4608L8 (j : Nat) :
    Path (Y (736+1728*j)) 6 (2798+6561*j) 2 44
      "EEOEEO" := by
  have book : Path 19892 6 2798 2 44
      "EEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (736+1728*j)=19892+46656*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1962_4608R8 (j : Nat) :
    Path (X (2617+6144*j)) 11 (2798+6561*j) 6 5467
      "OEEOEOEOEOO" := by
  have book : Path 7853 11 2798 6 5467
      "OEEOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (2617+6144*j)=7853+18432*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1962_4608L9 (j : Nat) :
    Path (Y (2617+6144*j)) 11 (8387+19683*j) 5 1579
      "OOOEEEEOEEO" := by
  have book : Path 70679 11 8387 5 1579
      "OOOEEEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (2617+6144*j)=70679+165888*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1962_4608R9 (j : Nat) :
    Path (X (3925+9216*j)) 10 (8387+19683*j) 6 2855
      "OEOEOEOEOO" := by
  have book : Path 11777 10 8387 6 2855
      "OEOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (3925+9216*j)=11777+27648*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1962_4608L10 (j : Nat) :
    Path (Y (3925+9216*j)) 10 (25154+59049*j) 5 911
      "OOEOEEOEEO" := by
  have book : Path 105995 10 25154 5 911
      "OOEOEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (3925+9216*j)=105995+248832*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1962_4608R10 (j : Nat) :
    Path (Y (1962+4608*j)) 9 (25154+59049*j) 5 1306
      "EOEOEOEOO" := by
  have book : Path 52994 9 25154 5 1306
      "EOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (1962+4608*j)=52994+124416*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem transfer1962_4608 (clean : CleanOdd) (j : Nat) :
    Transfer (1962+4608*j) := by
  have p0 : Transfer (3978+9216*j) := by
    have eq : 3978+9216*j=138+384*(10+24*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S3.transfer138_384 clean (10+24*j)
  have p1 : Transfer (1491+3456*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p2 : Transfer (744+1728*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p3 : Transfer (1984+4608*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p4 : Transfer (1314+3072*j) := by
    have eq : 1314+3072*j=66+96*(13+32*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (13+32*j)
  have p5 : Transfer (10506+24576*j) := by
    have eq : 10506+24576*j=138+384*(27+64*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S3.transfer138_384 clean (27+64*j)
  have p6 : Transfer (163+384*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p7 : Transfer (736+1728*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p8 : Transfer (2617+6144*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p9 : Transfer (3925+9216*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  intro hx
  have h0 := p0 (transport (r1962_4608L0 j) (r1962_4608R0 j) hx)
  have h1 := p1 (transport (r1962_4608L1 j) (r1962_4608R1 j) h0)
  have h2 := p2 (transport (r1962_4608L2 j) (r1962_4608R2 j) h1)
  have h3 := p3 (transport (r1962_4608L3 j) (r1962_4608R3 j) h2)
  have h4 := p4 (transport (r1962_4608L4 j) (r1962_4608R4 j) h3)
  have h5 := p5 (transport (r1962_4608L5 j) (r1962_4608R5 j) h4)
  have h6 := p6 (transport (r1962_4608L6 j) (r1962_4608R6 j) h5)
  have h7 := p7 (transport (r1962_4608L7 j) (r1962_4608R7 j) h6)
  have h8 := p8 (transport (r1962_4608L8 j) (r1962_4608R8 j) h7)
  have h9 := p9 (transport (r1962_4608L9 j) (r1962_4608R9 j) h8)
  exact transport (r1962_4608L10 j) (r1962_4608R10 j) h9

theorem r2346_4608L0 (j : Nat) :
    Path (X (2346+4608*j)) 9 (125+243*j) 2 640
      "EEEEEEEOO" := by
  have book : Path 7040 9 125 2 640
      "EEEEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (2346+4608*j)=7040+13824*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r2346_4608R0 (j : Nat) :
    Path (X (1570+3072*j)) 10 (125+243*j) 3 776
      "EEEOEEOEEO" := by
  have book : Path 4712 10 125 3 776
      "EEEOEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (1570+3072*j)=4712+9216*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r2346_4608L1 (j : Nat) :
    Path (Y (1570+3072*j)) 10 (373+729*j) 2 262
      "EOEEEEEEOE" := by
  have book : Path 42410 10 373 2 262
      "EOEEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (1570+3072*j)=42410+82944*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r2346_4608R1 (j : Nat) :
    Path (X (75306+147456*j)) 14 (373+729*j) 3 11392
      "EEEEEEEOEEEOOE" := by
  have book : Path 225920 14 373 3 11392
      "EEEEEEEOEEEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (75306+147456*j)=225920+442368*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r2346_4608L2 (j : Nat) :
    Path (Y (75306+147456*j)) 14 (30158+59049*j) 5 21146
      "EOEOEOEEEEEEOO" := by
  have book : Path 2033282 14 30158 5 21146
      "EOEOEOEEEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (75306+147456*j)=2033282+3981312*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r2346_4608R2 (j : Nat) :
    Path (X (9412+18432*j)) 11 (30158+59049*j) 7 7078
      "EOOOEOOEEOO" := by
  have book : Path 28238 11 30158 7 7078
      "EOOOEOOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (9412+18432*j)=28238+55296*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r2346_4608L3 (j : Nat) :
    Path (Y (9412+18432*j)) 11 (1117+2187*j) 2 320
      "EEEEEEOOEEE" := by
  have book : Path 254144 11 1117 2 320
      "EEEEEEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (9412+18432*j)=254144+497664*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r2346_4608R3 (j : Nat) :
    Path (X (4704+9216*j)) 10 (1117+2187*j) 4 574
      "EOEOEEOEOE" := by
  have book : Path 14114 10 1117 4 574
      "EOEOEEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (4704+9216*j)=14114+27648*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r2346_4608L4 (j : Nat) :
    Path (Y (4704+9216*j)) 10 (3350+6561*j) 3 644
      "EEOEEOEEEO" := by
  have book : Path 127028 10 3350 3 644
      "EEOEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (4704+9216*j)=127028+248832*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r2346_4608R4 (j : Nat) :
    Path (X (602154+1179648*j)) 17 (3350+6561*j) 5 120448
      "EEEEEEEOEOEOOEEEO" := by
  have book : Path 1806464 17 3350 5 120448
      "EEEEEEEOEOEOOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (602154+1179648*j)=1806464+3538944*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r2346_4608L5 (j : Nat) :
    Path (Y (602154+1179648*j)) 17 (30142+59049*j) 5 34970
      "EOEOEOEEEOEEEEEOE" := by
  have book : Path 16258178 17 30142 5 34970
      "EOEOEOEEEOEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (602154+1179648*j)=16258178+31850496*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r2346_4608R5 (j : Nat) :
    Path (X (15876+31104*j)) 7 (30142+59049*j) 4 146
      "EOOOEOE" := by
  have book : Path 47630 7 30142 4 146
      "EOOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (15876+31104*j)=47630+93312*j by
    unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r2346_4608L6 (j : Nat) :
    Path (Y (15876+31104*j)) 7 (3349+6561*j) 0 0
      "EEEEEEE" := by
  have book : Path 428672 7 3349 0 0
      "EEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (15876+31104*j)=428672+839808*j by
    unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r2346_4608R6 (j : Nat) :
    Path (X (18810+36864*j)) 12 (3349+6561*j) 5 4528
      "EEEEOOOEOEOE" := by
  have book : Path 56432 12 3349 5 4528
      "EEEEOOOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (18810+36864*j)=56432+110592*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r2346_4608L7 (j : Nat) :
    Path (Y (18810+36864*j)) 12 (271183+531441*j) 7 10138
      "EOEOOEOOEOOE" := by
  have book : Path 507890 12 271183 7 10138
      "EOEOOEOOEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (18810+36864*j)=507890+995328*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r2346_4608R7 (j : Nat) :
    Path (X (200647+393216*j)) 17 (271183+531441*j) 10 365969
      "OOOEEEOEOOEOOEOOE" := by
  have book : Path 601943 17 271183 10 365969
      "OOOEEEOEOOEOOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (200647+393216*j)=601943+1179648*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r2346_4608L8 (j : Nat) :
    Path (Y (200647+393216*j)) 17 (271187+531441*j) 8 877135
      "OEOEEOEEEEEEOOOOO" := by
  have book : Path 5417489 17 271187 8 877135
      "OEOEEOEEEEEEOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (200647+393216*j)=5417489+10616832*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r2346_4608R8 (j : Nat) :
    Path (X (150474+294912*j)) 15 (271187+531441*j) 9 877024
      "EEEEEOOEOOOOOOO" := by
  have book : Path 451424 15 271187 9 877024
      "EEEEEOOEOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (150474+294912*j)=451424+884736*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r2346_4608L9 (j : Nat) :
    Path (Y (150474+294912*j)) 15 (10043+19683*j) 4 766
      "EOEOEEEOOEEEEEE" := by
  have book : Path 4062818 15 10043 4 766
      "EOEOEEEOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (150474+294912*j)=4062818+7962624*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r2346_4608R9 (j : Nat) :
    Path (X (18802+36864*j)) 12 (10043+19683*j) 6 14696
      "EEEOOEOEEOOO" := by
  have book : Path 56408 12 10043 6 14696
      "EEEOOEOEEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (18802+36864*j)=56408+110592*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r2346_4608L10 (j : Nat) :
    Path (Y (18802+36864*j)) 12 (3347+6561*j) 3 2114
      "EOEEOEEEEEEO" := by
  have book : Path 507674 12 3347 3 2114
      "EOEEOEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (18802+36864*j)=507674+995328*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r2346_4608R10 (j : Nat) :
    Path (X (25050+49152*j)) 14 (3347+6561*j) 6 51440
      "EEEEOEOOEEEOOO" := by
  have book : Path 75152 14 3347 6 51440
      "EEEEOEOOEEEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (25050+49152*j)=75152+147456*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r2346_4608L11 (j : Nat) :
    Path (Y (25050+49152*j)) 14 (30095+59049*j) 6 2750
      "EOEOOOEOEOEEEE" := by
  have book : Path 676370 14 30095 6 2750
      "EOEOOOEOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (25050+49152*j)=676370+1327104*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r2346_4608R11 (j : Nat) :
    Path (X (7044+13824*j)) 9 (30095+59049*j) 6 1954
      "EOOOEOEOO" := by
  have book : Path 21134 9 30095 6 1954
      "EOOOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (7044+13824*j)=21134+41472*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r2346_4608L12 (j : Nat) :
    Path (Y (7044+13824*j)) 9 (1115+2187*j) 1 256
      "EEEEEEEEO" := by
  have book : Path 190208 9 1115 1 256
      "EEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (7044+13824*j)=190208+373248*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r2346_4608R12 (j : Nat) :
    Path (X (12520+24576*j)) 13 (1115+2187*j) 5 6514
      "EOEEOOEEEOEEO" := by
  have book : Path 37562 13 1115 5 6514
      "EOEEOOEEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (12520+24576*j)=37562+73728*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r2346_4608L13 (j : Nat) :
    Path (Y (12520+24576*j)) 13 (3343+6561*j) 4 2996
      "EEOOEEEEOEEOE" := by
  have book : Path 338060 13 3343 4 2996
      "EEOOEEEEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (12520+24576*j)=338060+663552*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r2346_4608R13 (j : Nat) :
    Path (X (3520+6912*j)) 8 (3343+6561*j) 4 286
      "EOEOEOOE" := by
  have book : Path 10562 8 3343 4 286
      "EOEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (3520+6912*j)=10562+20736*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r2346_4608L14 (j : Nat) :
    Path (Y (3520+6912*j)) 8 (1114+2187*j) 1 4
      "EEOEEEEE" := by
  have book : Path 95060 8 1114 1 4
      "EEOEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3520+6912*j)=95060+186624*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r2346_4608R14 (j : Nat) :
    Path (X (9387+18432*j)) 11 (1114+2187*j) 4 269
      "OOEEEOEOEEE" := by
  have book : Path 28163 11 1114 4 269
      "OOEEEOEOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (9387+18432*j)=28163+55296*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r2346_4608L15 (j : Nat) :
    Path (Y (9387+18432*j)) 11 (10025+19683*j) 4 211
      "OEEOOEOEEEE" := by
  have book : Path 253469 11 10025 4 211
      "OEEOOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (9387+18432*j)=253469+497664*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r2346_4608R15 (j : Nat) :
    Path (Y (2346+4608*j)) 9 (10025+19683*j) 4 478
      "EOEOEOEEO" := by
  have book : Path 63362 9 10025 4 478
      "EOEOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (2346+4608*j)=63362+124416*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem transfer2346_4608 (clean : CleanOdd) (j : Nat) :
    Transfer (2346+4608*j) := by
  have p0 : Transfer (1570+3072*j) := by
    have eq : 1570+3072*j=34+192*(8+16*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (8+16*j)
  have p1 : Transfer (75306+147456*j) := by
    have eq : 75306+147456*j=42+1536*(49+96*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S6.transfer42_1536 clean (49+96*j)
  have p2 : Transfer (9412+18432*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p3 : Transfer (4704+9216*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p4 : Transfer (602154+1179648*j) := by
    have eq : 602154+1179648*j=42+1536*(392+768*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S6.transfer42_1536 clean (392+768*j)
  have p5 : Transfer (15876+31104*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p6 : Transfer (18810+36864*j) := by
    have eq : 18810+36864*j=378+1152*(16+32*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S2.transfer378_1152 clean (16+32*j)
  have p7 : Transfer (200647+393216*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p8 : Transfer (150474+294912*j) := by
    have eq : 150474+294912*j=330+384*(391+768*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S3.transfer330_384 clean (391+768*j)
  have p9 : Transfer (18802+36864*j) := by
    have eq : 18802+36864*j=82+288*(65+128*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer82_288 clean (65+128*j)
  have p10 : Transfer (25050+49152*j) := by
    by_cases hr0 : j%3=0
    ·
      have eq : 25050+49152*j=858+1152*(21+128*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S1.transfer858_1152 clean (21+128*(j/3))
    by_cases hr1 : j%3=1
    ·
      have eq : 25050+49152*j=474+1152*(64+128*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S1.transfer474_1152 clean (64+128*(j/3))
    by_cases hr2 : j%3=2
    ·
      have eq : 25050+49152*j=90+1152*(107+128*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S1.transfer90_1152 clean (107+128*(j/3))
    · have bound : j%3<3 := Nat.mod_lt _ (by decide)
      omega
  have p11 : Transfer (7044+13824*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p12 : Transfer (12520+24576*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p13 : Transfer (3520+6912*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p14 : Transfer (9387+18432*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  intro hx
  have h0 := p0 (transport (r2346_4608L0 j) (r2346_4608R0 j) hx)
  have h1 := p1 (transport (r2346_4608L1 j) (r2346_4608R1 j) h0)
  have h2 := p2 (transport (r2346_4608L2 j) (r2346_4608R2 j) h1)
  have h3 := p3 (transport (r2346_4608L3 j) (r2346_4608R3 j) h2)
  have h4 := p4 (transport (r2346_4608L4 j) (r2346_4608R4 j) h3)
  have h5 := p5 (transport (r2346_4608L5 j) (r2346_4608R5 j) h4)
  have h6 := p6 (transport (r2346_4608L6 j) (r2346_4608R6 j) h5)
  have h7 := p7 (transport (r2346_4608L7 j) (r2346_4608R7 j) h6)
  have h8 := p8 (transport (r2346_4608L8 j) (r2346_4608R8 j) h7)
  have h9 := p9 (transport (r2346_4608L9 j) (r2346_4608R9 j) h8)
  have h10 := p10 (transport (r2346_4608L10 j) (r2346_4608R10 j) h9)
  have h11 := p11 (transport (r2346_4608L11 j) (r2346_4608R11 j) h10)
  have h12 := p12 (transport (r2346_4608L12 j) (r2346_4608R12 j) h11)
  have h13 := p13 (transport (r2346_4608L13 j) (r2346_4608R13 j) h12)
  have h14 := p14 (transport (r2346_4608L14 j) (r2346_4608R14 j) h13)
  exact transport (r2346_4608L15 j) (r2346_4608R15 j) h14

theorem r3498_4608L0 (j : Nat) :
    Path (X (3498+4608*j)) 9 (62+81*j) 1 256
      "EEEEEEEEO" := by
  have book : Path 10496 9 62 1 256
      "EEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (3498+4608*j)=10496+13824*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r3498_4608R0 (j : Nat) :
    Path (X (7050+9216*j)) 10 (62+81*j) 1 32
      "EEEEEOEEEE" := by
  have book : Path 21152 10 62 1 32
      "EEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (7050+9216*j)=21152+27648*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r3498_4608L1 (j : Nat) :
    Path (Y (7050+9216*j)) 10 (15059+19683*j) 4 446
      "EOEOEEOOEE" := by
  have book : Path 190370 10 15059 4 446
      "EOEOEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (7050+9216*j)=190370+248832*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r3498_4608R1 (j : Nat) :
    Path (X (2643+3456*j)) 7 (15059+19683*j) 5 319
      "OOEOOEO" := by
  have book : Path 7931 7 15059 5 319
      "OOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (2643+3456*j)=7931+10368*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3498_4608L2 (j : Nat) :
    Path (Y (2643+3456*j)) 7 (1673+2187*j) 1 1
      "OEEEEEE" := by
  have book : Path 71381 7 1673 1 1
      "OEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2643+3456*j)=71381+93312*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r3498_4608R2 (j : Nat) :
    Path (X (1320+1728*j)) 6 (1673+2187*j) 3 98
      "EOEEOO" := by
  have book : Path 3962 6 1673 3 98
      "EOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (1320+1728*j)=3962+5184*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3498_4608L3 (j : Nat) :
    Path (Y (1320+1728*j)) 6 (5015+6561*j) 2 20
      "EEOOEE" := by
  have book : Path 35660 6 5015 2 20
      "EEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1320+1728*j)=35660+46656*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r3498_4608R3 (j : Nat) :
    Path (X (3520+4608*j)) 9 (5015+6561*j) 5 1114
      "EOEOEOOEO" := by
  have book : Path 10562 9 5015 5 1114
      "EOEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (3520+4608*j)=10562+13824*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r3498_4608L4 (j : Nat) :
    Path (Y (3520+4608*j)) 9 (557+729*j) 1 4
      "EEOEEEEEE" := by
  have book : Path 95060 9 557 1 4
      "EEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3520+4608*j)=95060+124416*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r3498_4608R4 (j : Nat) :
    Path (X (2338+3072*j)) 10 (557+729*j) 4 2072
      "EEEOEEOEOO" := by
  have book : Path 7016 10 557 4 2072
      "EEEOEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (2338+3072*j)=7016+9216*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r3498_4608L5 (j : Nat) :
    Path (Y (2338+3072*j)) 10 (185+243*j) 1 2
      "EOEEEEEEEE" := by
  have book : Path 63146 10 185 1 2
      "EOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2338+3072*j)=63146+82944*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3498_4608R5 (j : Nat) :
    Path (X (1314+1728*j)) 6 (185+243*j) 1 8
      "EEEOEE" := by
  have book : Path 3944 6 185 1 8
      "EEEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (1314+1728*j)=3944+5184*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3498_4608L6 (j : Nat) :
    Path (Y (1314+1728*j)) 6 (1664+2187*j) 1 2
      "EOEEEE" := by
  have book : Path 35498 6 1664 1 2
      "EOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1314+1728*j)=35498+46656*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r3498_4608R6 (j : Nat) :
    Path (X (291+384*j)) 7 (1664+2187*j) 5 367
      "OOEOEOO" := by
  have book : Path 875 7 1664 5 367
      "OOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (291+384*j)=875+1152*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r3498_4608L7 (j : Nat) :
    Path (Y (291+384*j)) 7 (554+729*j) 2 19
      "OEEEOEE" := by
  have book : Path 7877 7 554 2 19
      "OEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (291+384*j)=7877+10368*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3498_4608R7 (j : Nat) :
    Path (X (1312+1728*j)) 6 (554+729*j) 2 14
      "EOEOEE" := by
  have book : Path 3938 6 554 2 14
      "EOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (1312+1728*j)=3938+5184*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3498_4608L8 (j : Nat) :
    Path (Y (1312+1728*j)) 6 (4985+6561*j) 2 44
      "EEOEEO" := by
  have book : Path 35444 6 4985 2 44
      "EEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1312+1728*j)=35444+46656*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r3498_4608R8 (j : Nat) :
    Path (X (4665+6144*j)) 11 (4985+6561*j) 6 5467
      "OEEOEOEOEOO" := by
  have book : Path 13997 11 4985 6 5467
      "OEEOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (4665+6144*j)=13997+18432*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r3498_4608L9 (j : Nat) :
    Path (Y (4665+6144*j)) 11 (14948+19683*j) 5 1579
      "OOOEEEEOEEO" := by
  have book : Path 125975 11 14948 5 1579
      "OOOEEEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (4665+6144*j)=125975+165888*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3498_4608R9 (j : Nat) :
    Path (X (298570+393216*j)) 17 (14948+19683*j) 7 342112
      "EEEEEOOOEEEOEOEOO" := by
  have book : Path 895712 17 14948 7 342112
      "EEEEEOOOEEEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (298570+393216*j)=895712+1179648*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r3498_4608L10 (j : Nat) :
    Path (Y (298570+393216*j)) 17 (44837+59049*j) 6 107374
      "EOEOEEEEOEOEEOEEO" := by
  have book : Path 8061410 17 44837 6 107374
      "EOEOEEEEOEOEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (298570+393216*j)=8061410+10616832*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3498_4608R10 (j : Nat) :
    Path (Y (3498+4608*j)) 9 (44837+59049*j) 5 1306
      "EOEOEOEOO" := by
  have book : Path 94466 9 44837 5 1306
      "EOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (3498+4608*j)=94466+124416*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem transfer3498_4608 (clean : CleanOdd) (j : Nat) :
    Transfer (3498+4608*j) := by
  have p0 : Transfer (7050+9216*j) := by
    have eq : 7050+9216*j=138+384*(18+24*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S3.transfer138_384 clean (18+24*j)
  have p1 : Transfer (2643+3456*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p2 : Transfer (1320+1728*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p3 : Transfer (3520+4608*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p4 : Transfer (2338+3072*j) := by
    have eq : 2338+3072*j=34+192*(12+16*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (12+16*j)
  have p5 : Transfer (1314+1728*j) := by
    have eq : 1314+1728*j=66+96*(13+18*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (13+18*j)
  have p6 : Transfer (291+384*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p7 : Transfer (1312+1728*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p8 : Transfer (4665+6144*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p9 : Transfer (298570+393216*j) := by
    have eq : 298570+393216*j=586+768*(388+512*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S3.transfer586_768 clean (388+512*j)
  intro hx
  have h0 := p0 (transport (r3498_4608L0 j) (r3498_4608R0 j) hx)
  have h1 := p1 (transport (r3498_4608L1 j) (r3498_4608R1 j) h0)
  have h2 := p2 (transport (r3498_4608L2 j) (r3498_4608R2 j) h1)
  have h3 := p3 (transport (r3498_4608L3 j) (r3498_4608R3 j) h2)
  have h4 := p4 (transport (r3498_4608L4 j) (r3498_4608R4 j) h3)
  have h5 := p5 (transport (r3498_4608L5 j) (r3498_4608R5 j) h4)
  have h6 := p6 (transport (r3498_4608L6 j) (r3498_4608R6 j) h5)
  have h7 := p7 (transport (r3498_4608L7 j) (r3498_4608R7 j) h6)
  have h8 := p8 (transport (r3498_4608L8 j) (r3498_4608R8 j) h7)
  have h9 := p9 (transport (r3498_4608L9 j) (r3498_4608R9 j) h8)
  exact transport (r3498_4608L10 j) (r3498_4608R10 j) h9

theorem r3882_4608L0 (j : Nat) :
    Path (X (3882+4608*j)) 9 (206+243*j) 2 640
      "EEEEEEEOO" := by
  have book : Path 11648 9 206 2 640
      "EEEEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (3882+4608*j)=11648+13824*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r3882_4608R0 (j : Nat) :
    Path (X (41514+49152*j)) 14 (206+243*j) 3 12416
      "EEEEEEEOEEOEEO" := by
  have book : Path 124544 14 206 3 12416
      "EEEEEEEOEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (41514+49152*j)=124544+147456*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r3882_4608L1 (j : Nat) :
    Path (Y (41514+49152*j)) 14 (16625+19683*j) 5 5786
      "EOEOEOEEEEOOEE" := by
  have book : Path 1120898 14 16625 5 5786
      "EOEOEOEEEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (41514+49152*j)=1120898+1327104*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3882_4608R1 (j : Nat) :
    Path (X (5188+6144*j)) 11 (16625+19683*j) 7 5158
      "EOOOEOOOOEE" := by
  have book : Path 15566 11 16625 7 5158
      "EOOOEOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (5188+6144*j)=15566+18432*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r3882_4608L2 (j : Nat) :
    Path (Y (5188+6144*j)) 11 (616+729*j) 2 704
      "EEEEEEOEEOE" := by
  have book : Path 140096 11 616 2 704
      "EEEEEEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (5188+6144*j)=140096+165888*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3882_4608R2 (j : Nat) :
    Path (X (2592+3072*j)) 10 (616+729*j) 4 766
      "EOEOEEEOOE" := by
  have book : Path 7778 10 616 4 766
      "EOEOEEEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (2592+3072*j)=7778+9216*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r3882_4608L3 (j : Nat) :
    Path (Y (2592+3072*j)) 10 (1846+2187*j) 3 196
      "EEOEEOOEEE" := by
  have book : Path 70004 10 1846 3 196
      "EEOEEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2592+3072*j)=70004+82944*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3882_4608R3 (j : Nat) :
    Path (X (7776+9216*j)) 10 (1846+2187*j) 4 574
      "EOEOEEOEOE" := by
  have book : Path 23330 10 1846 4 574
      "EOEOEEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (7776+9216*j)=23330+27648*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r3882_4608L4 (j : Nat) :
    Path (Y (7776+9216*j)) 10 (5537+6561*j) 3 644
      "EEOEEOEEEO" := by
  have book : Path 209972 10 5537 3 644
      "EEOEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (7776+9216*j)=209972+248832*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r3882_4608R4 (j : Nat) :
    Path (X (995370+1179648*j)) 17 (5537+6561*j) 5 120448
      "EEEEEEEOEOEOOEEEO" := by
  have book : Path 2986112 17 5537 5 120448
      "EEEEEEEOEOEOOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (995370+1179648*j)=2986112+3538944*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r3882_4608L5 (j : Nat) :
    Path (Y (995370+1179648*j)) 17 (49825+59049*j) 5 34970
      "EOEOEOEEEOEEEEEOE" := by
  have book : Path 26875010 17 49825 5 34970
      "EOEOEOEEEOEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (995370+1179648*j)=26875010+31850496*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r3882_4608R5 (j : Nat) :
    Path (X (26244+31104*j)) 7 (49825+59049*j) 4 146
      "EOOOEOE" := by
  have book : Path 78734 7 49825 4 146
      "EOOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (26244+31104*j)=78734+93312*j by
    unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r3882_4608L6 (j : Nat) :
    Path (Y (26244+31104*j)) 7 (5536+6561*j) 0 0
      "EEEEEEE" := by
  have book : Path 708608 7 5536 0 0
      "EEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (26244+31104*j)=708608+839808*j by
    unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r3882_4608R6 (j : Nat) :
    Path (X (31098+36864*j)) 12 (5536+6561*j) 5 4528
      "EEEEOOOEOEOE" := by
  have book : Path 93296 12 5536 5 4528
      "EEEEOOOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (31098+36864*j)=93296+110592*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r3882_4608L7 (j : Nat) :
    Path (Y (31098+36864*j)) 12 (448330+531441*j) 7 10138
      "EOEOOEOOEOOE" := by
  have book : Path 839666 12 448330 7 10138
      "EOEOOEOOEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (31098+36864*j)=839666+995328*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r3882_4608R7 (j : Nat) :
    Path (X (331719+393216*j)) 17 (448330+531441*j) 10 365969
      "OOOEEEOEOOEOOEOOE" := by
  have book : Path 995159 17 448330 10 365969
      "OOOEEEOEOOEOOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (331719+393216*j)=995159+1179648*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r3882_4608L8 (j : Nat) :
    Path (Y (331719+393216*j)) 17 (448334+531441*j) 8 877135
      "OEOEEOEEEEEEOOOOO" := by
  have book : Path 8956433 17 448334 8 877135
      "OEOEEOEEEEEEOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (331719+393216*j)=8956433+10616832*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3882_4608R8 (j : Nat) :
    Path (X (248778+294912*j)) 15 (448334+531441*j) 9 877024
      "EEEEEOOEOOOOOOO" := by
  have book : Path 746336 15 448334 9 877024
      "EEEEEOOEOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (248778+294912*j)=746336+884736*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r3882_4608L9 (j : Nat) :
    Path (Y (248778+294912*j)) 15 (16604+19683*j) 4 766
      "EOEOEEEOOEEEEEE" := by
  have book : Path 6717026 15 16604 4 766
      "EOEOEEEOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (248778+294912*j)=6717026+7962624*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r3882_4608R9 (j : Nat) :
    Path (X (31090+36864*j)) 12 (16604+19683*j) 6 14696
      "EEEOOEOEEOOO" := by
  have book : Path 93272 12 16604 6 14696
      "EEEOOEOEEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (31090+36864*j)=93272+110592*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r3882_4608L10 (j : Nat) :
    Path (Y (31090+36864*j)) 12 (5534+6561*j) 3 2114
      "EOEEOEEEEEEO" := by
  have book : Path 839450 12 5534 3 2114
      "EOEEOEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (31090+36864*j)=839450+995328*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r3882_4608R10 (j : Nat) :
    Path (X (41434+49152*j)) 14 (5534+6561*j) 6 51440
      "EEEEOEOOEEEOOO" := by
  have book : Path 124304 14 5534 6 51440
      "EEEEOEOOEEEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (41434+49152*j)=124304+147456*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r3882_4608L11 (j : Nat) :
    Path (Y (41434+49152*j)) 14 (49778+59049*j) 6 2750
      "EOEOOOEOEOEEEE" := by
  have book : Path 1118738 14 49778 6 2750
      "EOEOOOEOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (41434+49152*j)=1118738+1327104*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3882_4608R11 (j : Nat) :
    Path (X (11652+13824*j)) 9 (49778+59049*j) 6 1954
      "EOOOEOEOO" := by
  have book : Path 34958 9 49778 6 1954
      "EOOOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (11652+13824*j)=34958+41472*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3882_4608L12 (j : Nat) :
    Path (Y (11652+13824*j)) 9 (1844+2187*j) 1 256
      "EEEEEEEEO" := by
  have book : Path 314624 9 1844 1 256
      "EEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (11652+13824*j)=314624+373248*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r3882_4608R12 (j : Nat) :
    Path (X (10354+12288*j)) 12 (1844+2187*j) 5 4472
      "EEEOOEOEOEEO" := by
  have book : Path 31064 12 1844 5 4472
      "EEEOOEOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (10354+12288*j)=31064+36864*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r3882_4608L13 (j : Nat) :
    Path (Y (10354+12288*j)) 12 (1843+2187*j) 3 322
      "EOEEOEEEOEEE" := by
  have book : Path 279578 12 1843 3 322
      "EOEEOEEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (10354+12288*j)=279578+331776*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3882_4608R13 (j : Nat) :
    Path (X (15531+18432*j)) 11 (1843+2187*j) 4 269
      "OOEEEOEOEEE" := by
  have book : Path 46595 11 1843 4 269
      "OOEEEOEOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (15531+18432*j)=46595+55296*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r3882_4608L14 (j : Nat) :
    Path (Y (15531+18432*j)) 11 (16586+19683*j) 4 211
      "OEEOOEOEEEE" := by
  have book : Path 419357 11 16586 4 211
      "OEEOOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (15531+18432*j)=419357+497664*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r3882_4608R14 (j : Nat) :
    Path (Y (3882+4608*j)) 9 (16586+19683*j) 4 478
      "EOEOEOEEO" := by
  have book : Path 104834 9 16586 4 478
      "EOEOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (3882+4608*j)=104834+124416*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem transfer3882_4608 (clean : CleanOdd) (j : Nat) :
    Transfer (3882+4608*j) := by
  have p0 : Transfer (41514+49152*j) := by
    have eq : 41514+49152*j=42+1536*(27+32*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S6.transfer42_1536 clean (27+32*j)
  have p1 : Transfer (5188+6144*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p2 : Transfer (2592+3072*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p3 : Transfer (7776+9216*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p4 : Transfer (995370+1179648*j) := by
    have eq : 995370+1179648*j=42+1536*(648+768*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S6.transfer42_1536 clean (648+768*j)
  have p5 : Transfer (26244+31104*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p6 : Transfer (31098+36864*j) := by
    have eq : 31098+36864*j=1146+1152*(26+32*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S2.transfer1146_1152 clean (26+32*j)
  have p7 : Transfer (331719+393216*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p8 : Transfer (248778+294912*j) := by
    have eq : 248778+294912*j=330+384*(647+768*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S3.transfer330_384 clean (647+768*j)
  have p9 : Transfer (31090+36864*j) := by
    have eq : 31090+36864*j=274+288*(107+128*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer274_288 clean (107+128*j)
  have p10 : Transfer (41434+49152*j) := by
    by_cases hr0 : j%3=0
    ·
      have eq : 41434+49152*j=250+288*(143+512*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer250_288 clean (143+512*(j/3))
    by_cases hr1 : j%3=1
    ·
      have eq : 41434+49152*j=154+288*(314+512*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer154_288 clean (314+512*(j/3))
    by_cases hr2 : j%3=2
    ·
      have eq : 41434+49152*j=58+288*(485+512*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer58_288 clean (485+512*(j/3))
    · have bound : j%3<3 := Nat.mod_lt _ (by decide)
      omega
  have p11 : Transfer (11652+13824*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p12 : Transfer (10354+12288*j) := by
    by_cases hr0 : j%3=0
    ·
      have eq : 10354+12288*j=274+288*(35+128*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer274_288 clean (35+128*(j/3))
    by_cases hr1 : j%3=1
    ·
      have eq : 10354+12288*j=754+1152*(19+32*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer754_1152 clean (19+32*(j/3))
    by_cases hr2 : j%3=2
    ·
      have eq : 10354+12288*j=82+288*(121+128*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer82_288 clean (121+128*(j/3))
    · have bound : j%3<3 := Nat.mod_lt _ (by decide)
      omega
  have p13 : Transfer (15531+18432*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  intro hx
  have h0 := p0 (transport (r3882_4608L0 j) (r3882_4608R0 j) hx)
  have h1 := p1 (transport (r3882_4608L1 j) (r3882_4608R1 j) h0)
  have h2 := p2 (transport (r3882_4608L2 j) (r3882_4608R2 j) h1)
  have h3 := p3 (transport (r3882_4608L3 j) (r3882_4608R3 j) h2)
  have h4 := p4 (transport (r3882_4608L4 j) (r3882_4608R4 j) h3)
  have h5 := p5 (transport (r3882_4608L5 j) (r3882_4608R5 j) h4)
  have h6 := p6 (transport (r3882_4608L6 j) (r3882_4608R6 j) h5)
  have h7 := p7 (transport (r3882_4608L7 j) (r3882_4608R7 j) h6)
  have h8 := p8 (transport (r3882_4608L8 j) (r3882_4608R8 j) h7)
  have h9 := p9 (transport (r3882_4608L9 j) (r3882_4608R9 j) h8)
  have h10 := p10 (transport (r3882_4608L10 j) (r3882_4608R10 j) h9)
  have h11 := p11 (transport (r3882_4608L11 j) (r3882_4608R11 j) h10)
  have h12 := p12 (transport (r3882_4608L12 j) (r3882_4608R12 j) h11)
  have h13 := p13 (transport (r3882_4608L13 j) (r3882_4608R13 j) h12)
  exact transport (r3882_4608L14 j) (r3882_4608R14 j) h13

theorem r682_24576L0 (j : Nat) :
    Path (X (682+24576*j)) 13 (1+27*j) 1 2048
      "EEEEEEEEEEEOE" := by
  have book : Path 2048 13 1 1 2048
      "EEEEEEEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (682+24576*j)=2048+73728*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r682_24576R0 (j : Nat) :
    Path (X (42+1536*j)) 9 (1+27*j) 1 128
      "EEEEEEEOE" := by
  have book : Path 128 9 1 1 128
      "EEEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (42+1536*j)=128+4608*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r682_24576L1 (j : Nat) :
    Path (Y (42+1536*j)) 9 (61+2187*j) 3 74
      "EOEOEOEEE" := by
  have book : Path 1154 9 61 3 74
      "EOEOEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (42+1536*j)=1154+41472*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r682_24576R1 (j : Nat) :
    Path (X (5472+196608*j)) 16 (61+2187*j) 5 8122
      "EOEOEEOEEEOEOEEE" := by
  have book : Path 16418 16 61 5 8122
      "EOEOEEOEEEOEOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (5472+196608*j)=16418+589824*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r682_24576L2 (j : Nat) :
    Path (Y (5472+196608*j)) 16 (548+19683*j) 5 7076
      "EEOEEOEEOOEOEEEE" := by
  have book : Path 147764 16 548 5 7076
      "EEOEEOEEOOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (5472+196608*j)=147764+5308416*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r682_24576R2 (j : Nat) :
    Path (X (2731+98304*j)) 15 (548+19683*j) 7 34399
      "OOEEEOEOEOEOEEO" := by
  have book : Path 8195 15 548 7 34399
      "OOEEEOEOEOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (2731+98304*j)=8195+294912*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r682_24576L3 (j : Nat) :
    Path (Y (2731+98304*j)) 15 (547+19683*j) 5 1145
      "OEEOOEOEEOEEEEE" := by
  have book : Path 73757 15 547 5 1145
      "OEEOOEOEEOEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2731+98304*j)=73757+2654208*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r682_24576R3 (j : Nat) :
    Path (Y (682+24576*j)) 13 (547+19683*j) 5 1562
      "EOEOEOEOEOEEE" := by
  have book : Path 18434 13 547 5 1562
      "EOEOEOEOEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (682+24576*j)=18434+663552*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem transfer682_24576 (clean : CleanOdd) (j : Nat) :
    Transfer (682+24576*j) := by
  have p0 : Transfer (42+1536*j) := by
    have eq : 42+1536*j=42+1536*(0+1*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S6.transfer42_1536 clean (0+1*j)
  have p1 : Transfer (5472+196608*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p2 : Transfer (2731+98304*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  intro hx
  have h0 := p0 (transport (r682_24576L0 j) (r682_24576R0 j) hx)
  have h1 := p1 (transport (r682_24576L1 j) (r682_24576R1 j) h0)
  have h2 := p2 (transport (r682_24576L2 j) (r682_24576R2 j) h1)
  exact transport (r682_24576L3 j) (r682_24576R3 j) h2

end Base0Q12H3EvenRank2S6
