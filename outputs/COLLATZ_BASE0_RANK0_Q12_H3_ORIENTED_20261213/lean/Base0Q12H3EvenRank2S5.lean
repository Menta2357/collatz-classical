import Base0Q12H3EvenRank2S4

namespace Base0Q12H3EvenRank2S5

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

theorem r18_384L0 (j : Nat) :
    Path (X (18+384*j)) 7 (13+243*j) 3 152
      "EEEOOOE" := by
  have book : Path 56 7 13 3 152
      "EEEOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (18+384*j)=56+1152*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r18_384R0 (j : Nat) :
    Path (X (298+6144*j)) 11 (13+243*j) 3 2432
      "EEEEEEEOOOE" := by
  have book : Path 896 11 13 3 2432
      "EEEEEEEOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (298+6144*j)=896+18432*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r18_384L1 (j : Nat) :
    Path (Y (298+6144*j)) 11 (958+19683*j) 5 1946
      "EOEOEOEEOOE" := by
  have book : Path 8066 11 958 5 1946
      "EOEOEOEEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (298+6144*j)=8066+165888*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r18_384R1 (j : Nat) :
    Path (X (2389+49152*j)) 14 (958+19683*j) 7 17269
      "OEOEOEOEOEEOOE" := by
  have book : Path 7169 14 958 7 17269
      "OEOEOEOEOEEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (2389+49152*j)=7169+147456*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r18_384L2 (j : Nat) :
    Path (Y (2389+49152*j)) 14 (319+6561*j) 4 133
      "OOEOEEOEEEEEEE" := by
  have book : Path 64523 14 319 4 133
      "OOEOEEOEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2389+49152*j)=64523+1327104*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r18_384R2 (j : Nat) :
    Path (X (1186+24576*j)) 13 (319+6561*j) 6 18008
      "EEEOEEOOOEOOE" := by
  have book : Path 3560 13 319 6 18008
      "EEEOEEOOOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (1186+24576*j)=3560+73728*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r18_384L3 (j : Nat) :
    Path (Y (1186+24576*j)) 13 (2855+59049*j) 6 29542
      "EOEEEEEOOOOEO" := by
  have book : Path 32042 13 2855 6 29542
      "EOEEEEEOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1186+24576*j)=32042+663552*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r18_384R3 (j : Nat) :
    Path (X (2370+49152*j)) 14 (2855+59049*j) 8 114488
      "EEEOEOOEOOOOEO" := by
  have book : Path 7112 14 2855 8 114488
      "EEEOEOOEOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (2370+49152*j)=7112+147456*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r18_384L4 (j : Nat) :
    Path (Y (2370+49152*j)) 14 (317+6561*j) 4 8918
      "EOEEEOEOEEEEEO" := by
  have book : Path 64010 14 317 4 8918
      "EOEEEOEOEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (2370+49152*j)=64010+1327104*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r18_384R4 (j : Nat) :
    Path (X (4000+82944*j)) 10 (317+6561*j) 3 554
      "EOEOEEEEEO" := by
  have book : Path 12002 10 317 3 554
      "EOEOEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (4000+82944*j)=12002+248832*j by
    unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r18_384L5 (j : Nat) :
    Path (Y (4000+82944*j)) 10 (25636+531441*j) 5 2404
      "EEOEEOOOOE" := by
  have book : Path 108020 10 25636 5 2404
      "EEOEEOOOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (4000+82944*j)=108020+2239488*j by
    unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r18_384R5 (j : Nat) :
    Path (X (4740+98304*j)) 15 (25636+531441*j) 10 245570
      "EOOOEOEOEOOOOOE" := by
  have book : Path 14222 15 25636 10 245570
      "EOOOEOEOEOOOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (4740+98304*j)=14222+294912*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r18_384L6 (j : Nat) :
    Path (Y (4740+98304*j)) 15 (107+2187*j) 3 50176
      "EEEEEEEEEEOEEOO" := by
  have book : Path 128000 15 107 3 50176
      "EEEEEEEEEEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (4740+98304*j)=128000+2654208*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r18_384R6 (j : Nat) :
    Path (X (3042+62208*j)) 8 (107+2187*j) 1 8
      "EEEOEEEE" := by
  have book : Path 9128 8 107 1 8
      "EEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (3042+62208*j)=9128+186624*j by
    unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r18_384L7 (j : Nat) :
    Path (Y (3042+62208*j)) 8 (8666+177147*j) 3 338
      "EOEEEEOO" := by
  have book : Path 82154 8 8666 3 338
      "EOEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (3042+62208*j)=82154+1679616*j by
    unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r18_384R7 (j : Nat) :
    Path (X (900+18432*j)) 11 (8666+177147*j) 8 20146
      "EOOOEOEOOOO" := by
  have book : Path 2702 11 8666 8 20146
      "EOOOEOEOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (900+18432*j)=2702+55296*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r18_384L8 (j : Nat) :
    Path (Y (900+18432*j)) 11 (323+6561*j) 3 4864
      "EEEEEEEEOOO" := by
  have book : Path 24320 11 323 3 4864
      "EEEEEEEEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (900+18432*j)=24320+497664*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r18_384R8 (j : Nat) :
    Path (Y (18+384*j)) 7 (323+6561*j) 4 358
      "EOEEOOO" := by
  have book : Path 506 7 323 4 358
      "EOEEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (18+384*j)=506+10368*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem transfer18_384 (clean : CleanOdd) (j : Nat) :
    Transfer (18+384*j) := by
  have p0 : Transfer (298+6144*j) := by
    by_cases hr0 : j%3=0
    ·
      have eq : 298+6144*j=298+2304*(0+8*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S3.transfer298_2304 clean (0+8*(j/3))
    by_cases hr1 : j%3=1
    ·
      have eq : 298+6144*j=1834+2304*(2+8*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S3.transfer1834_2304 clean (2+8*(j/3))
    by_cases hr2 : j%3=2
    ·
      have eq : 298+6144*j=1066+2304*(5+8*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S3.transfer1066_2304 clean (5+8*(j/3))
    · have bound : j%3<3 := Nat.mod_lt _ (by decide)
      omega
  have p1 : Transfer (2389+49152*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p2 : Transfer (1186+24576*j) := by
    have eq : 1186+24576*j=34+192*(6+128*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (6+128*j)
  have p3 : Transfer (2370+49152*j) := by
    have eq : 2370+49152*j=66+96*(24+512*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (24+512*j)
  have p4 : Transfer (4000+82944*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p5 : Transfer (4740+98304*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p6 : Transfer (3042+62208*j) := by
    have eq : 3042+62208*j=66+96*(31+648*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (31+648*j)
  have p7 : Transfer (900+18432*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  intro hx
  have h0 := p0 (transport (r18_384L0 j) (r18_384R0 j) hx)
  have h1 := p1 (transport (r18_384L1 j) (r18_384R1 j) h0)
  have h2 := p2 (transport (r18_384L2 j) (r18_384R2 j) h1)
  have h3 := p3 (transport (r18_384L3 j) (r18_384R3 j) h2)
  have h4 := p4 (transport (r18_384L4 j) (r18_384R4 j) h3)
  have h5 := p5 (transport (r18_384L5 j) (r18_384R5 j) h4)
  have h6 := p6 (transport (r18_384L6 j) (r18_384R6 j) h5)
  have h7 := p7 (transport (r18_384L7 j) (r18_384R7 j) h6)
  exact transport (r18_384L8 j) (r18_384R8 j) h7

theorem r114_384L0 (j : Nat) :
    Path (X (114+384*j)) 7 (74+243*j) 3 184
      "EEEOOEO" := by
  have book : Path 344 7 74 3 184
      "EEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (114+384*j)=344+1152*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r114_384R0 (j : Nat) :
    Path (X (1834+6144*j)) 11 (74+243*j) 3 2944
      "EEEEEEEOOEO" := by
  have book : Path 5504 11 74 3 2944
      "EEEEEEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1834+6144*j)=5504+18432*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r114_384L1 (j : Nat) :
    Path (Y (1834+6144*j)) 11 (5879+19683*j) 5 2458
      "EOEOEOEEOEO" := by
  have book : Path 49538 11 5879 5 2458
      "EOEOEOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1834+6144*j)=49538+165888*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r114_384R1 (j : Nat) :
    Path (X (12384+41472*j)) 9 (5879+19683*j) 4 574
      "EOEOEEOEO" := by
  have book : Path 37154 9 5879 4 574
      "EOEOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (12384+41472*j)=37154+124416*j by
    unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r114_384L2 (j : Nat) :
    Path (Y (12384+41472*j)) 9 (5878+19683*j) 2 44
      "EEOEEOEEE" := by
  have book : Path 334388 9 5878 2 44
      "EEOEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (12384+41472*j)=334388+1119744*j by
    unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r114_384R2 (j : Nat) :
    Path (X (176130+589824*j)) 16 (5878+19683*j) 6 22840
      "EEEOEOEOEOEOOEEE" := by
  have book : Path 528392 16 5878 6 22840
      "EEEOEOEOEOEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (176130+589824*j)=528392+1769472*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r114_384L3 (j : Nat) :
    Path (Y (176130+589824*j)) 16 (17633+59049*j) 5 2498
      "EOEEEOOOEOEEEEEE" := by
  have book : Path 4755530 16 17633 5 2498
      "EOEEEOOOEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (176130+589824*j)=4755530+15925248*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r114_384R3 (j : Nat) :
    Path (X (29346+98304*j)) 15 (17633+59049*j) 8 167704
      "EEEOEEOOOOOEOEO" := by
  have book : Path 88040 15 17633 8 167704
      "EEEOEEOOOOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (29346+98304*j)=88040+294912*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r114_384L4 (j : Nat) :
    Path (Y (29346+98304*j)) 15 (17630+59049*j) 6 67942
      "EOEEEEEOOEOEEOO" := by
  have book : Path 792362 15 17630 6 67942
      "EOEEEEEOOEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (29346+98304*j)=792362+2654208*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r114_384R4 (j : Nat) :
    Path (X (58690+196608*j)) 16 (17630+59049*j) 8 191288
      "EEEOEOOEOOEOEEOO" := by
  have book : Path 176072 16 17630 8 191288
      "EEEOEOOEOOEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (58690+196608*j)=176072+589824*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r114_384L5 (j : Nat) :
    Path (Y (58690+196608*j)) 16 (52883+177147*j) 7 110738
      "EOEEEOEOEEOOOEEO" := by
  have book : Path 1584650 16 52883 7 110738
      "EOEEEOEOEEOOOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (58690+196608*j)=1584650+5308416*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r114_384R5 (j : Nat) :
    Path (X (3667+12288*j)) 12 (52883+177147*j) 9 36719
      "OOEOOEOOOEOO" := by
  have book : Path 11003 12 52883 9 36719
      "OOEOOEOOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (3667+12288*j)=11003+36864*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r114_384L6 (j : Nat) :
    Path (Y (3667+12288*j)) 12 (653+2187*j) 3 905
      "OEEEEEEOEOEE" := by
  have book : Path 99029 12 653 3 905
      "OEEEEEEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3667+12288*j)=99029+331776*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r114_384R6 (j : Nat) :
    Path (X (7330+24576*j)) 13 (653+2187*j) 5 5320
      "EEEOEEOOOEOEE" := by
  have book : Path 21992 13 653 5 5320
      "EEEOEEOOOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (7330+24576*j)=21992+73728*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r114_384L7 (j : Nat) :
    Path (Y (7330+24576*j)) 13 (17617+59049*j) 6 27494
      "EOEEEEEOOOOOE" := by
  have book : Path 197930 13 17617 6 27494
      "EOEEEEEOOOOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (7330+24576*j)=197930+663552*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r114_384R7 (j : Nat) :
    Path (X (14658+49152*j)) 14 (17617+59049*j) 8 110392
      "EEEOEOOEOOOOOE" := by
  have book : Path 43976 14 17617 8 110392
      "EEEOEOOEOOOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (14658+49152*j)=43976+147456*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r114_384L8 (j : Nat) :
    Path (Y (14658+49152*j)) 14 (1957+6561*j) 4 4822
      "EOEEEOEOEEEEOE" := by
  have book : Path 395786 14 1957 4 4822
      "EOEEEOEOEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (14658+49152*j)=395786+1327104*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r114_384R8 (j : Nat) :
    Path (X (131928+442368*j)) 14 (1957+6561*j) 4 4822
      "EOEEEOEOEEEEOE" := by
  have book : Path 395786 14 1957 4 4822
      "EOEEEOEOEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (131928+442368*j)=395786+1327104*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r114_384L9 (j : Nat) :
    Path (Y (131928+442368*j)) 14 (52832+177147*j) 5 15020
      "EEOOOEEEEEEOEO" := by
  have book : Path 3562076 14 52832 5 15020
      "EEOOOEEEEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (131928+442368*j)=3562076+11943936*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r114_384R9 (j : Nat) :
    Path (X (29316+98304*j)) 15 (52832+177147*j) 9 79126
      "EOOOEOEOEOOOOEE" := by
  have book : Path 87950 15 52832 9 79126
      "EOOOEOEOEOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (29316+98304*j)=87950+294912*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r114_384L10 (j : Nat) :
    Path (Y (29316+98304*j)) 15 (218+729*j) 2 19456
      "EEEEEEEEEEOEEEO" := by
  have book : Path 791552 15 218 2 19456
      "EEEEEEEEEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (29316+98304*j)=791552+2654208*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r114_384R10 (j : Nat) :
    Path (Y (114+384*j)) 7 (218+729*j) 2 22
      "EOEEOEE" := by
  have book : Path 3098 7 218 2 22
      "EOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (114+384*j)=3098+10368*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem transfer114_384 (clean : CleanOdd) (j : Nat) :
    Transfer (114+384*j) := by
  have p0 : Transfer (1834+6144*j) := by
    by_cases hr0 : j%3=0
    ·
      have eq : 1834+6144*j=1834+2304*(0+8*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S3.transfer1834_2304 clean (0+8*(j/3))
    by_cases hr1 : j%3=1
    ·
      have eq : 1834+6144*j=1066+2304*(3+8*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S3.transfer1066_2304 clean (3+8*(j/3))
    by_cases hr2 : j%3=2
    ·
      have eq : 1834+6144*j=298+2304*(6+8*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S3.transfer298_2304 clean (6+8*(j/3))
    · have bound : j%3<3 := Nat.mod_lt _ (by decide)
      omega
  have p1 : Transfer (12384+41472*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p2 : Transfer (176130+589824*j) := by
    have eq : 176130+589824*j=66+96*(1834+6144*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (1834+6144*j)
  have p3 : Transfer (29346+98304*j) := by
    have eq : 29346+98304*j=66+96*(305+1024*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (305+1024*j)
  have p4 : Transfer (58690+196608*j) := by
    have eq : 58690+196608*j=34+96*(611+2048*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S1.transfer34_96 clean (611+2048*j)
  have p5 : Transfer (3667+12288*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p6 : Transfer (7330+24576*j) := by
    have eq : 7330+24576*j=34+192*(38+128*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (38+128*j)
  have p7 : Transfer (14658+49152*j) := by
    have eq : 14658+49152*j=66+96*(152+512*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (152+512*j)
  have p8 : Transfer (131928+442368*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p9 : Transfer (29316+98304*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  intro hx
  have h0 := p0 (transport (r114_384L0 j) (r114_384R0 j) hx)
  have h1 := p1 (transport (r114_384L1 j) (r114_384R1 j) h0)
  have h2 := p2 (transport (r114_384L2 j) (r114_384R2 j) h1)
  have h3 := p3 (transport (r114_384L3 j) (r114_384R3 j) h2)
  have h4 := p4 (transport (r114_384L4 j) (r114_384R4 j) h3)
  have h5 := p5 (transport (r114_384L5 j) (r114_384R5 j) h4)
  have h6 := p6 (transport (r114_384L6 j) (r114_384R6 j) h5)
  have h7 := p7 (transport (r114_384L7 j) (r114_384R7 j) h6)
  have h8 := p8 (transport (r114_384L8 j) (r114_384R8 j) h7)
  have h9 := p9 (transport (r114_384L9 j) (r114_384R9 j) h8)
  exact transport (r114_384L10 j) (r114_384R10 j) h9

theorem r210_384L0 (j : Nat) :
    Path (X (210+384*j)) 7 (404+729*j) 4 520
      "EEEOOOO" := by
  have book : Path 632 7 404 4 520
      "EEEOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (210+384*j)=632+1152*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r210_384R0 (j : Nat) :
    Path (X (1272+2304*j)) 8 (404+729*j) 3 338
      "EOEEEEOO" := by
  have book : Path 3818 8 404 3 338
      "EOEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (1272+2304*j)=3818+6912*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r210_384L1 (j : Nat) :
    Path (Y (1272+2304*j)) 8 (10874+19683*j) 4 260
      "EEOOOOEE" := by
  have book : Path 34364 8 10874 4 260
      "EEOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1272+2304*j)=34364+62208*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r210_384R1 (j : Nat) :
    Path (X (1908+3456*j)) 7 (10874+19683*j) 5 454
      "EOOOOEO" := by
  have book : Path 5726 7 10874 5 454
      "EOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1908+3456*j)=5726+10368*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r210_384L2 (j : Nat) :
    Path (Y (1908+3456*j)) 7 (1208+2187*j) 1 16
      "EEEEOEE" := by
  have book : Path 51536 7 1208 1 16
      "EEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1908+3456*j)=51536+93312*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r210_384R2 (j : Nat) :
    Path (X (211+384*j)) 7 (1208+2187*j) 5 319
      "OOEOOEO" := by
  have book : Path 635 7 1208 5 319
      "OOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (211+384*j)=635+1152*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r210_384L3 (j : Nat) :
    Path (Y (211+384*j)) 7 (134+243*j) 1 1
      "OEEEEEE" := by
  have book : Path 5717 7 134 1 1
      "OEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (211+384*j)=5717+10368*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r210_384R3 (j : Nat) :
    Path (X (2530+4608*j)) 9 (134+243*j) 2 280
      "EEEOEEEEO" := by
  have book : Path 7592 9 134 2 280
      "EEEOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (2530+4608*j)=7592+13824*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r210_384L4 (j : Nat) :
    Path (Y (2530+4608*j)) 9 (3604+6561*j) 3 338
      "EOEEEEOOE" := by
  have book : Path 68330 9 3604 3 338
      "EOEEEEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (2530+4608*j)=68330+124416*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r210_384R4 (j : Nat) :
    Path (X (948+1728*j)) 6 (3604+6561*j) 4 130
      "EOOOOE" := by
  have book : Path 2846 6 3604 4 130
      "EOOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (948+1728*j)=2846+5184*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r210_384L5 (j : Nat) :
    Path (Y (948+1728*j)) 6 (1201+2187*j) 1 16
      "EEEEOE" := by
  have book : Path 25616 6 1201 1 16
      "EEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (948+1728*j)=25616+46656*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r210_384R5 (j : Nat) :
    Path (Y (210+384*j)) 7 (1201+2187*j) 3 98
      "EOEEOOE" := by
  have book : Path 5690 7 1201 3 98
      "EOEEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (210+384*j)=5690+10368*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem transfer210_384 (clean : CleanOdd) (j : Nat) :
    Transfer (210+384*j) := by
  have p0 : Transfer (1272+2304*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p1 : Transfer (1908+3456*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p2 : Transfer (211+384*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p3 : Transfer (2530+4608*j) := by
    have eq : 2530+4608*j=34+192*(13+24*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (13+24*j)
  have p4 : Transfer (948+1728*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  intro hx
  have h0 := p0 (transport (r210_384L0 j) (r210_384R0 j) hx)
  have h1 := p1 (transport (r210_384L1 j) (r210_384R1 j) h0)
  have h2 := p2 (transport (r210_384L2 j) (r210_384R2 j) h1)
  have h3 := p3 (transport (r210_384L3 j) (r210_384R3 j) h2)
  have h4 := p4 (transport (r210_384L4 j) (r210_384R4 j) h3)
  exact transport (r210_384L5 j) (r210_384R5 j) h4

theorem r306_384L0 (j : Nat) :
    Path (X (306+384*j)) 7 (65+81*j) 2 40
      "EEEOOEE" := by
  have book : Path 920 7 65 2 40
      "EEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (306+384*j)=920+1152*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r306_384R0 (j : Nat) :
    Path (X (57+72*j)) 3 (65+81*j) 1 1
      "OEE" := by
  have book : Path 173 3 65 1 1
      "OEE" := by
    unfold Path
    decide +kernel
  rw [show X (57+72*j)=173+216*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r306_384L1 (j : Nat) :
    Path (Y (57+72*j)) 3 (5264+6561*j) 3 19
      "OOO" := by
  have book : Path 1559 3 5264 3 19
      "OOO" := by
    unfold Path
    decide +kernel
  rw [show Y (57+72*j)=1559+1944*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r306_384R1 (j : Nat) :
    Path (X (307+384*j)) 7 (5264+6561*j) 6 925
      "OOEOOOO" := by
  have book : Path 923 7 5264 6 925
      "OOEOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (307+384*j)=923+1152*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r306_384L2 (j : Nat) :
    Path (Y (307+384*j)) 7 (1754+2187*j) 3 169
      "OEEEEOO" := by
  have book : Path 8309 7 1754 3 169
      "OEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (307+384*j)=8309+10368*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r306_384R2 (j : Nat) :
    Path (X (1384+1728*j)) 6 (1754+2187*j) 3 98
      "EOEEOO" := by
  have book : Path 4154 6 1754 3 98
      "EOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (1384+1728*j)=4154+5184*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r306_384L3 (j : Nat) :
    Path (Y (1384+1728*j)) 6 (5258+6561*j) 2 20
      "EEOOEE" := by
  have book : Path 37388 6 5258 2 20
      "EEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1384+1728*j)=37388+46656*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r306_384R3 (j : Nat) :
    Path (X (1845+2304*j)) 8 (5258+6561*j) 5 557
      "OEOEOOEO" := by
  have book : Path 5537 8 5258 5 557
      "OEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1845+2304*j)=5537+6912*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r306_384L4 (j : Nat) :
    Path (Y (1845+2304*j)) 8 (47306+59049*j) 5 431
      "OOEOEOEO" := by
  have book : Path 49835 8 47306 5 431
      "OOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1845+2304*j)=49835+62208*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r306_384R4 (j : Nat) :
    Path (X (9843+12288*j)) 12 (47306+59049*j) 8 12485
      "OOEOOOEOEOEO" := by
  have book : Path 29531 12 47306 8 12485
      "OOEOOOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (9843+12288*j)=29531+36864*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r306_384L5 (j : Nat) :
    Path (Y (9843+12288*j)) 12 (584+729*j) 2 35
      "OEEEEOEEEEEE" := by
  have book : Path 265781 12 584 2 35
      "OEEEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (9843+12288*j)=265781+331776*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r306_384R5 (j : Nat) :
    Path (X (3682+4608*j)) 9 (584+729*j) 3 712
      "EEEOEEEOO" := by
  have book : Path 11048 9 584 3 712
      "EEEOEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (3682+4608*j)=11048+13824*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r306_384L6 (j : Nat) :
    Path (Y (3682+4608*j)) 9 (1748+2187*j) 2 70
      "EOEEEEOEE" := by
  have book : Path 99434 9 1748 2 70
      "EOEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3682+4608*j)=99434+124416*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r306_384R6 (j : Nat) :
    Path (Y (306+384*j)) 7 (1748+2187*j) 3 130
      "EOEEOEO" := by
  have book : Path 8282 7 1748 3 130
      "EOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (306+384*j)=8282+10368*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem transfer306_384 (clean : CleanOdd) (j : Nat) :
    Transfer (306+384*j) := by
  have p0 : Transfer (57+72*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p1 : Transfer (307+384*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p2 : Transfer (1384+1728*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p3 : Transfer (1845+2304*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p4 : Transfer (9843+12288*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p5 : Transfer (3682+4608*j) := by
    have eq : 3682+4608*j=34+192*(19+24*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (19+24*j)
  intro hx
  have h0 := p0 (transport (r306_384L0 j) (r306_384R0 j) hx)
  have h1 := p1 (transport (r306_384L1 j) (r306_384R1 j) h0)
  have h2 := p2 (transport (r306_384L2 j) (r306_384R2 j) h1)
  have h3 := p3 (transport (r306_384L3 j) (r306_384R3 j) h2)
  have h4 := p4 (transport (r306_384L4 j) (r306_384R4 j) h3)
  have h5 := p5 (transport (r306_384L5 j) (r306_384R5 j) h4)
  exact transport (r306_384L6 j) (r306_384R6 j) h5

end Base0Q12H3EvenRank2S5
