import Base0Q12H3EvenRank2S2

namespace Base0Q12H3EvenRank2S3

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

theorem r10_768L0 (j : Nat) :
    Path (X (10+768*j)) 8 (2+81*j) 2 224
      "EEEEEOEO" := by
  have book : Path 32 8 2 2 224
      "EEEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (10+768*j)=32+2304*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r10_768R0 (j : Nat) :
    Path (X (1+96*j)) 5 (2+81*j) 2 19
      "OEEEO" := by
  have book : Path 5 5 2 2 19
      "OEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (1+96*j)=5+288*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r10_768L1 (j : Nat) :
    Path (Y (1+96*j)) 5 (121+6561*j) 4 65
      "OOOOE" := by
  have book : Path 47 5 121 4 65
      "OOOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (1+96*j)=47+2592*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r10_768R1 (j : Nat) :
    Path (X (82+4608*j)) 9 (121+6561*j) 5 1688
      "EEEOOOOOE" := by
  have book : Path 248 9 121 5 1688
      "EEEOOOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (82+4608*j)=248+13824*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r10_768L2 (j : Nat) :
    Path (Y (82+4608*j)) 9 (118+6561*j) 3 98
      "EOEEOOEEE" := by
  have book : Path 2234 9 118 3 98
      "EOEEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (82+4608*j)=2234+124416*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r10_768R2 (j : Nat) :
    Path (X (1314+73728*j)) 13 (118+6561*j) 5 8264
      "EEEOEEOEOOEOE" := by
  have book : Path 3944 13 118 5 8264
      "EEEOEEOEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (1314+73728*j)=3944+221184*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r10_768L3 (j : Nat) :
    Path (Y (1314+73728*j)) 13 (13+729*j) 1 2
      "EOEEEEEEEEEEE" := by
  have book : Path 35498 13 13 1 2
      "EOEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1314+73728*j)=35498+1990656*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r10_768R3 (j : Nat) :
    Path (X (24+1536*j)) 9 (13+729*j) 4 662
      "EOEEEOOOE" := by
  have book : Path 74 9 13 4 662
      "EOEEEOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (24+1536*j)=74+4608*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r10_768L4 (j : Nat) :
    Path (Y (24+1536*j)) 9 (319+19683*j) 5 1004
      "EEOOOEOOE" := by
  have book : Path 668 9 319 5 1004
      "EEOOOEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (24+1536*j)=668+41472*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r10_768R4 (j : Nat) :
    Path (X (6346+393216*j)) 17 (319+19683*j) 7 171488
      "EEEEEOOEEOOOOEEOE" := by
  have book : Path 19040 17 319 7 171488
      "EEEEEOOEEOOOOEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (6346+393216*j)=19040+1179648*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r10_768L5 (j : Nat) :
    Path (Y (6346+393216*j)) 17 (2861+177147*j) 7 228298
      "EOEOEEEOEOEEOEEOO" := by
  have book : Path 171362 17 2861 7 228298
      "EOEOEEEOEOEEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (6346+393216*j)=171362+10616832*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r10_768R5 (j : Nat) :
    Path (X (3168+196608*j)) 16 (2861+177147*j) 9 391898
      "EOEOEEOEOOEOEOOO" := by
  have book : Path 9506 16 2861 9 391898
      "EOEOEEOEOOEOEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (3168+196608*j)=9506+589824*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r10_768L6 (j : Nat) :
    Path (Y (3168+196608*j)) 16 (107+6561*j) 4 82316
      "EEOEEOEEEEEEEEOO" := by
  have book : Path 85556 16 107 4 82316
      "EEOEEOEEEEEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (3168+196608*j)=85556+5308416*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r10_768R6 (j : Nat) :
    Path (X (1570+98304*j)) 15 (107+6561*j) 6 71128
      "EEEOEEOEEOOEEOO" := by
  have book : Path 4712 15 107 6 71128
      "EEEOEEOEEOOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (1570+98304*j)=4712+294912*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r10_768L7 (j : Nat) :
    Path (Y (1570+98304*j)) 15 (35+2187*j) 3 1810
      "EOEEEEEEOEOEEEE" := by
  have book : Path 42410 15 35 3 1810
      "EOEEEEEEOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1570+98304*j)=42410+2654208*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r10_768R7 (j : Nat) :
    Path (X (162+10368*j)) 7 (35+2187*j) 2 88
      "EEEOEEO" := by
  have book : Path 488 7 35 2 88
      "EEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (162+10368*j)=488+31104*j by
    unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r10_768L8 (j : Nat) :
    Path (Y (162+10368*j)) 7 (103+6561*j) 1 2
      "EOEEEEE" := by
  have book : Path 4394 7 103 1 2
      "EOEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (162+10368*j)=4394+279936*j by
    unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r10_768R8 (j : Nat) :
    Path (X (378+24576*j)) 13 (103+6561*j) 6 15632
      "EEEEOOOEOEOOE" := by
  have book : Path 1136 13 103 6 15632
      "EEEEOOOEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (378+24576*j)=1136+73728*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r10_768L9 (j : Nat) :
    Path (Y (378+24576*j)) 13 (8194+531441*j) 8 32462
      "EOEOOEOOEOOOE" := by
  have book : Path 10226 13 8194 8 32462
      "EOEOOEOOEOOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (378+24576*j)=10226+663552*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r10_768R9 (j : Nat) :
    Path (X (3408+221184*j)) 13 (8194+531441*j) 8 32462
      "EOEOOEOOEOOOE" := by
  have book : Path 10226 13 8194 8 32462
      "EOEOOEOOEOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (3408+221184*j)=10226+663552*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r10_768L10 (j : Nat) :
    Path (Y (3408+221184*j)) 13 (8191+531441*j) 6 6428
      "EEOEOEOOOOEEE" := by
  have book : Path 92036 13 8191 6 6428
      "EEOEOEOOOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3408+221184*j)=92036+5971968*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r10_768R10 (j : Nat) :
    Path (X (17256+1119744*j)) 9 (8191+531441*j) 4 422
      "EOEEOOEOE" := by
  have book : Path 51770 9 8191 4 422
      "EOEEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (17256+1119744*j)=51770+3359232*j by
    unfold X; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r10_768L11 (j : Nat) :
    Path (Y (17256+1119744*j)) 9 (24571+1594323*j) 3 188
      "EEOOEEEOE" := by
  have book : Path 465932 9 24571 3 188
      "EEOOEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (17256+1119744*j)=465932+30233088*j by
    unfold Y; omega]
  exact liftAffine (z:=59049) book (by decide) (by decide) j

theorem r10_768R11 (j : Nat) :
    Path (X (40903+2654208*j)) 15 (24571+1594323*j) 8 35657
      "OOOEEEOEOOEOEOE" := by
  have book : Path 122711 15 24571 8 35657
      "OOOEEEOEOOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (40903+2654208*j)=122711+7962624*j by
    unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r10_768L12 (j : Nat) :
    Path (Y (40903+2654208*j)) 15 (910+59049*j) 3 53
      "OEOEEOEEEEEEEEE" := by
  have book : Path 1104401 15 910 3 53
      "OEOEEOEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (40903+2654208*j)=1104401+71663616*j by
    unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r10_768R12 (j : Nat) :
    Path (X (163554+10616832*j)) 17 (910+59049*j) 5 44168
      "EEEOEEEEEOOEOOEEE" := by
  have book : Path 490664 17 910 5 44168
      "EEEOEEEEEOOEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (163554+10616832*j)=490664+31850496*j by
    unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r10_768L13 (j : Nat) :
    Path (Y (163554+10616832*j)) 17 (2729+177147*j) 4 1270
      "EOEEEEOOOEEEEEEEE" := by
  have book : Path 4415978 17 2729 4 1270
      "EOEEEEOOOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (163554+10616832*j)=4415978+286654464*j by
    unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r10_768R13 (j : Nat) :
    Path (X (4539+294912*j)) 15 (2729+177147*j) 8 69613
      "OOEEOEEOEOOEOEO" := by
  have book : Path 13619 15 2729 8 69613
      "OOEEOEEOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (4539+294912*j)=13619+884736*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r10_768L14 (j : Nat) :
    Path (Y (4539+294912*j)) 15 (101+6561*j) 3 97
      "OEEOEEOEEEEEEEE" := by
  have book : Path 122573 15 101 3 97
      "OEEOEEOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (4539+294912*j)=122573+7962624*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r10_768R14 (j : Nat) :
    Path (X (370+24576*j)) 13 (101+6561*j) 6 16744
      "EEEOOEOEEOOEO" := by
  have book : Path 1112 13 101 6 16744
      "EEEOOEOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (370+24576*j)=1112+73728*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r10_768L15 (j : Nat) :
    Path (Y (370+24576*j)) 13 (11+729*j) 2 22
      "EOEEOEEEEEEEE" := by
  have book : Path 10010 13 11 2 22
      "EOEEOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (370+24576*j)=10010+663552*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r10_768R15 (j : Nat) :
    Path (X (21+1536*j)) 9 (11+729*j) 4 367
      "OEOEOEEEO" := by
  have book : Path 65 9 11 4 367
      "OEOEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (21+1536*j)=65+4608*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r10_768L16 (j : Nat) :
    Path (Y (21+1536*j)) 9 (31+2187*j) 3 23
      "OOEOEEEEE" := by
  have book : Path 587 9 31 3 23
      "OOEOEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (21+1536*j)=587+41472*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r10_768R16 (j : Nat) :
    Path (Y (10+768*j)) 8 (31+2187*j) 3 106
      "EOEOEEOE" := by
  have book : Path 290 8 31 3 106
      "EOEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (10+768*j)=290+20736*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem transfer10_768 (clean : CleanOdd) (j : Nat) :
    Transfer (10+768*j) := by
  have p0 : Transfer (1+96*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p1 : Transfer (82+4608*j) := by
    have eq : 82+4608*j=82+288*(0+16*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer82_288 clean (0+16*j)
  have p2 : Transfer (1314+73728*j) := by
    have eq : 1314+73728*j=66+96*(13+768*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (13+768*j)
  have p3 : Transfer (24+1536*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p4 : Transfer (6346+393216*j) := by
    have eq : 6346+393216*j=202+768*(8+512*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S1.transfer202_768 clean (8+512*j)
  have p5 : Transfer (3168+196608*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p6 : Transfer (1570+98304*j) := by
    have eq : 1570+98304*j=34+192*(8+512*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (8+512*j)
  have p7 : Transfer (162+10368*j) := by
    have eq : 162+10368*j=66+96*(1+108*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (1+108*j)
  have p8 : Transfer (378+24576*j) := by
    by_cases hr0 : j%3=0
    ·
      have eq : 378+24576*j=378+1152*(0+64*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S2.transfer378_1152 clean (0+64*(j/3))
    by_cases hr1 : j%3=1
    ·
      have eq : 378+24576*j=762+1152*(21+64*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S2.transfer762_1152 clean (21+64*(j/3))
    by_cases hr2 : j%3=2
    ·
      have eq : 378+24576*j=1146+1152*(42+64*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S2.transfer1146_1152 clean (42+64*(j/3))
    · have bound : j%3<3 := Nat.mod_lt _ (by decide)
      omega
  have p9 : Transfer (3408+221184*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p10 : Transfer (17256+1119744*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p11 : Transfer (40903+2654208*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p12 : Transfer (163554+10616832*j) := by
    have eq : 163554+10616832*j=66+96*(1703+110592*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (1703+110592*j)
  have p13 : Transfer (4539+294912*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p14 : Transfer (370+24576*j) := by
    by_cases hr0 : j%3=0
    ·
      have eq : 370+24576*j=82+288*(1+256*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer82_288 clean (1+256*(j/3))
    by_cases hr1 : j%3=1
    ·
      have eq : 370+24576*j=754+1152*(21+64*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer754_1152 clean (21+64*(j/3))
    by_cases hr2 : j%3=2
    ·
      have eq : 370+24576*j=274+288*(171+256*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer274_288 clean (171+256*(j/3))
    · have bound : j%3<3 := Nat.mod_lt _ (by decide)
      omega
  have p15 : Transfer (21+1536*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  intro hx
  have h0 := p0 (transport (r10_768L0 j) (r10_768R0 j) hx)
  have h1 := p1 (transport (r10_768L1 j) (r10_768R1 j) h0)
  have h2 := p2 (transport (r10_768L2 j) (r10_768R2 j) h1)
  have h3 := p3 (transport (r10_768L3 j) (r10_768R3 j) h2)
  have h4 := p4 (transport (r10_768L4 j) (r10_768R4 j) h3)
  have h5 := p5 (transport (r10_768L5 j) (r10_768R5 j) h4)
  have h6 := p6 (transport (r10_768L6 j) (r10_768R6 j) h5)
  have h7 := p7 (transport (r10_768L7 j) (r10_768R7 j) h6)
  have h8 := p8 (transport (r10_768L8 j) (r10_768R8 j) h7)
  have h9 := p9 (transport (r10_768L9 j) (r10_768R9 j) h8)
  have h10 := p10 (transport (r10_768L10 j) (r10_768R10 j) h9)
  have h11 := p11 (transport (r10_768L11 j) (r10_768R11 j) h10)
  have h12 := p12 (transport (r10_768L12 j) (r10_768R12 j) h11)
  have h13 := p13 (transport (r10_768L13 j) (r10_768R13 j) h12)
  have h14 := p14 (transport (r10_768L14 j) (r10_768R14 j) h13)
  have h15 := p15 (transport (r10_768L15 j) (r10_768R15 j) h14)
  exact transport (r10_768L16 j) (r10_768R16 j) h15

theorem r586_768L0 (j : Nat) :
    Path (X (586+768*j)) 8 (188+243*j) 3 608
      "EEEEEOOO" := by
  have book : Path 1760 8 188 3 608
      "EEEEEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (586+768*j)=1760+2304*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r586_768R0 (j : Nat) :
    Path (X (4714+6144*j)) 11 (188+243*j) 3 3136
      "EEEEEEOEEOO" := by
  have book : Path 14144 11 188 3 3136
      "EEEEEEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (4714+6144*j)=14144+18432*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r586_768L1 (j : Nat) :
    Path (Y (4714+6144*j)) 11 (135944+177147*j) 7 12586
      "EOEOEOOEOOO" := by
  have book : Path 127298 11 135944 7 12586
      "EOEOEOOEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (4714+6144*j)=127298+165888*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r586_768R1 (j : Nat) :
    Path (X (42432+55296*j)) 11 (135944+177147*j) 7 12586
      "EOEOEOOEOOO" := by
  have book : Path 127298 11 135944 7 12586
      "EOEOEOOEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (42432+55296*j)=127298+165888*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r586_768L2 (j : Nat) :
    Path (Y (42432+55296*j)) 11 (5035+6561*j) 2 524
      "EEOEEEEEEOE" := by
  have book : Path 1145684 11 5035 2 524
      "EEOEEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (42432+55296*j)=1145684+1492992*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r586_768R2 (j : Nat) :
    Path (X (18850+24576*j)) 13 (5035+6561*j) 6 20312
      "EEEOEEOOEOOOE" := by
  have book : Path 56552 13 5035 6 20312
      "EEEOEEOOEOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (18850+24576*j)=56552+73728*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r586_768L3 (j : Nat) :
    Path (Y (18850+24576*j)) 13 (5033+6561*j) 4 3766
      "EOEEEEEOEOOEE" := by
  have book : Path 508970 13 5033 4 3766
      "EOEEEEEOEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (18850+24576*j)=508970+663552*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r586_768R3 (j : Nat) :
    Path (X (37698+49152*j)) 14 (5033+6561*j) 6 13688
      "EEEOEOOEOEOOEE" := by
  have book : Path 113096 14 5033 6 13688
      "EEEOEOOEOEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (37698+49152*j)=113096+147456*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r586_768L4 (j : Nat) :
    Path (Y (37698+49152*j)) 14 (15097+19683*j) 5 7810
      "EOEEEOEOEOEEOE" := by
  have book : Path 1017866 14 15097 5 7810
      "EOEEEOEOEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (37698+49152*j)=1017866+1327104*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r586_768R4 (j : Nat) :
    Path (X (47712+62208*j)) 8 (15097+19683*j) 3 106
      "EOEOEEOE" := by
  have book : Path 143138 8 15097 3 106
      "EOEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (47712+62208*j)=143138+186624*j by
    unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r586_768L5 (j : Nat) :
    Path (Y (47712+62208*j)) 8 (45290+59049*j) 2 44
      "EEOEEOEE" := by
  have book : Path 1288244 8 45290 2 44
      "EEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (47712+62208*j)=1288244+1679616*j by
    unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r586_768R5 (j : Nat) :
    Path (X (75396+98304*j)) 15 (45290+59049*j) 8 30130
      "EOOOEOEOEOEOOEE" := by
  have book : Path 226190 15 45290 8 30130
      "EOOOEOEOEOEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (75396+98304*j)=226190+294912*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r586_768L6 (j : Nat) :
    Path (Y (75396+98304*j)) 15 (560+729*j) 2 28672
      "EEEEEEEEEEEEOEO" := by
  have book : Path 2035712 15 560 2 28672
      "EEEEEEEEEEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (75396+98304*j)=2035712+2654208*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r586_768R6 (j : Nat) :
    Path (X (588+768*j)) 8 (560+729*j) 4 314
      "EOOEEOEO" := by
  have book : Path 1766 8 560 4 314
      "EOOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (588+768*j)=1766+2304*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r586_768L7 (j : Nat) :
    Path (Y (588+768*j)) 8 (559+729*j) 2 40
      "EEEOOEEE" := by
  have book : Path 15896 8 559 2 40
      "EEEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (588+768*j)=15896+20736*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r586_768R7 (j : Nat) :
    Path (X (56506+73728*j)) 13 (559+729*j) 3 2288
      "EEEEOOEEEEEOE" := by
  have book : Path 169520 13 559 3 2288
      "EEEEOOEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (56506+73728*j)=169520+221184*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r586_768L8 (j : Nat) :
    Path (Y (56506+73728*j)) 13 (15086+19683*j) 4 4270
      "EOEOOEEEEEEEO" := by
  have book : Path 1525682 13 15086 4 4270
      "EOEOOEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (56506+73728*j)=1525682+1990656*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r586_768R8 (j : Nat) :
    Path (X (3972+5184*j)) 6 (15086+19683*j) 4 146
      "EOOOEO" := by
  have book : Path 11918 6 15086 4 146
      "EOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (3972+5184*j)=11918+15552*j by
    unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r586_768L9 (j : Nat) :
    Path (Y (3972+5184*j)) 6 (1676+2187*j) 0 0
      "EEEEEE" := by
  have book : Path 107264 6 1676 0 0
      "EEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3972+5184*j)=107264+139968*j by
    unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r586_768R9 (j : Nat) :
    Path (X (4704+6144*j)) 11 (1676+2187*j) 5 2746
      "EOEOEEOEOEO" := by
  have book : Path 14114 11 1676 5 2746
      "EOEOEEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (4704+6144*j)=14114+18432*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r586_768L10 (j : Nat) :
    Path (Y (4704+6144*j)) 11 (1675+2187*j) 3 644
      "EEOEEOEEEOE" := by
  have book : Path 127028 11 1675 3 644
      "EEOEEOEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (4704+6144*j)=127028+165888*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r586_768R10 (j : Nat) :
    Path (X (1984+2592*j)) 5 (1675+2187*j) 2 14
      "EOEOE" := by
  have book : Path 5954 5 1675 2 14
      "EOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (1984+2592*j)=5954+7776*j by
    unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r586_768L11 (j : Nat) :
    Path (Y (1984+2592*j)) 5 (5024+6561*j) 1 4
      "EEOEE" := by
  have book : Path 53588 5 5024 1 4
      "EEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1984+2592*j)=53588+69984*j by
    unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r586_768R11 (j : Nat) :
    Path (X (18810+24576*j)) 13 (5024+6561*j) 6 17680
      "EEEEOOOEOEOEO" := by
  have book : Path 56432 13 5024 6 17680
      "EEEEOOOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (18810+24576*j)=56432+73728*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r586_768L12 (j : Nat) :
    Path (Y (18810+24576*j)) 13 (406775+531441*j) 8 34510
      "EOEOOEOOEOOEO" := by
  have book : Path 507890 13 406775 8 34510
      "EOEOOEOOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (18810+24576*j)=507890+663552*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r586_768R12 (j : Nat) :
    Path (X (190459+248832*j)) 10 (406775+531441*j) 6 2309
      "OOEEOEOOEO" := by
  have book : Path 571379 10 406775 6 2309
      "OOEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (190459+248832*j)=571379+746496*j by
    unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r586_768L13 (j : Nat) :
    Path (Y (190459+248832*j)) 10 (45197+59049*j) 2 11
      "OEEOEEEEEE" := by
  have book : Path 5142413 10 45197 2 11
      "OEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (190459+248832*j)=5142413+6718464*j by
    unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r586_768R13 (j : Nat) :
    Path (X (4701+6144*j)) 11 (45197+59049*j) 8 20551
      "OEOOEEOOOOO" := by
  have book : Path 14105 11 45197 8 20551
      "OEOOEEOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (4701+6144*j)=14105+18432*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r586_768L14 (j : Nat) :
    Path (Y (4701+6144*j)) 11 (15065+19683*j) 5 4999
      "OOEEEEEEOOO" := by
  have book : Path 126947 11 15065 5 4999
      "OOEEEEEEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (4701+6144*j)=126947+165888*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r586_768R14 (j : Nat) :
    Path (X (18802+24576*j)) 13 (15065+19683*j) 7 48184
      "EEEOOEOEEOOOO" := by
  have book : Path 56408 13 15065 7 48184
      "EEEOOEOEEOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (18802+24576*j)=56408+73728*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r586_768L15 (j : Nat) :
    Path (Y (18802+24576*j)) 13 (5021+6561*j) 4 10438
      "EOEEOEEEEEEOO" := by
  have book : Path 507674 13 5021 4 10438
      "EOEEOEEEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (18802+24576*j)=507674+663552*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r586_768R15 (j : Nat) :
    Path (X (150418+196608*j)) 16 (5021+6561*j) 6 90632
      "EEEOOOEEEOEEEEOO" := by
  have book : Path 451256 16 5021 6 90632
      "EEEOOOEEEOEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (150418+196608*j)=451256+589824*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r586_768L16 (j : Nat) :
    Path (Y (150418+196608*j)) 16 (15059+19683*j) 5 9266
      "EOEEOOOEEEEEEOEE" := by
  have book : Path 4061306 16 15059 5 9266
      "EOEEOOOEEEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (150418+196608*j)=4061306+5308416*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r586_768R16 (j : Nat) :
    Path (X (2643+3456*j)) 7 (15059+19683*j) 5 319
      "OOEOOEO" := by
  have book : Path 7931 7 15059 5 319
      "OOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (2643+3456*j)=7931+10368*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r586_768L17 (j : Nat) :
    Path (Y (2643+3456*j)) 7 (1673+2187*j) 1 1
      "OEEEEEE" := by
  have book : Path 71381 7 1673 1 1
      "OEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2643+3456*j)=71381+93312*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r586_768R17 (j : Nat) :
    Path (X (1320+1728*j)) 6 (1673+2187*j) 3 98
      "EOEEOO" := by
  have book : Path 3962 6 1673 3 98
      "EOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (1320+1728*j)=3962+5184*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r586_768L18 (j : Nat) :
    Path (Y (1320+1728*j)) 6 (5015+6561*j) 2 20
      "EEOOEE" := by
  have book : Path 35660 6 5015 2 20
      "EEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1320+1728*j)=35660+46656*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r586_768R18 (j : Nat) :
    Path (X (3520+4608*j)) 9 (5015+6561*j) 5 1114
      "EOEOEOOEO" := by
  have book : Path 10562 9 5015 5 1114
      "EOEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (3520+4608*j)=10562+13824*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r586_768L19 (j : Nat) :
    Path (Y (3520+4608*j)) 9 (557+729*j) 1 4
      "EEOEEEEEE" := by
  have book : Path 95060 9 557 1 4
      "EEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3520+4608*j)=95060+124416*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r586_768R19 (j : Nat) :
    Path (Y (586+768*j)) 8 (557+729*j) 2 14
      "EOEOEEEE" := by
  have book : Path 15842 8 557 2 14
      "EOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (586+768*j)=15842+20736*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem transfer586_768 (clean : CleanOdd) (j : Nat) :
    Transfer (586+768*j) := by
  have p0 : Transfer (4714+6144*j) := by
    have eq : 4714+6144*j=106+768*(6+8*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S1.transfer106_768 clean (6+8*j)
  have p1 : Transfer (42432+55296*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p2 : Transfer (18850+24576*j) := by
    have eq : 18850+24576*j=34+192*(98+128*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (98+128*j)
  have p3 : Transfer (37698+49152*j) := by
    have eq : 37698+49152*j=66+96*(392+512*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (392+512*j)
  have p4 : Transfer (47712+62208*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p5 : Transfer (75396+98304*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p6 : Transfer (588+768*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p7 : Transfer (56506+73728*j) := by
    have eq : 56506+73728*j=58+288*(196+256*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer58_288 clean (196+256*j)
  have p8 : Transfer (3972+5184*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p9 : Transfer (4704+6144*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p10 : Transfer (1984+2592*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p11 : Transfer (18810+24576*j) := by
    by_cases hr0 : j%3=0
    ·
      have eq : 18810+24576*j=378+1152*(16+64*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S2.transfer378_1152 clean (16+64*(j/3))
    by_cases hr1 : j%3=1
    ·
      have eq : 18810+24576*j=762+1152*(37+64*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S2.transfer762_1152 clean (37+64*(j/3))
    by_cases hr2 : j%3=2
    ·
      have eq : 18810+24576*j=1146+1152*(58+64*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S2.transfer1146_1152 clean (58+64*(j/3))
    · have bound : j%3<3 := Nat.mod_lt _ (by decide)
      omega
  have p12 : Transfer (190459+248832*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p13 : Transfer (4701+6144*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p14 : Transfer (18802+24576*j) := by
    by_cases hr0 : j%3=0
    ·
      have eq : 18802+24576*j=82+288*(65+256*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer82_288 clean (65+256*(j/3))
    by_cases hr1 : j%3=1
    ·
      have eq : 18802+24576*j=754+1152*(37+64*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer754_1152 clean (37+64*(j/3))
    by_cases hr2 : j%3=2
    ·
      have eq : 18802+24576*j=274+288*(235+256*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer274_288 clean (235+256*(j/3))
    · have bound : j%3<3 := Nat.mod_lt _ (by decide)
      omega
  have p15 : Transfer (150418+196608*j) := by
    by_cases hr0 : j%3=0
    ·
      have eq : 150418+196608*j=82+288*(522+2048*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer82_288 clean (522+2048*(j/3))
    by_cases hr1 : j%3=1
    ·
      have eq : 150418+196608*j=274+288*(1204+2048*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer274_288 clean (1204+2048*(j/3))
    by_cases hr2 : j%3=2
    ·
      have eq : 150418+196608*j=1042+1152*(471+512*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer1042_1152 clean (471+512*(j/3))
    · have bound : j%3<3 := Nat.mod_lt _ (by decide)
      omega
  have p16 : Transfer (2643+3456*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p17 : Transfer (1320+1728*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p18 : Transfer (3520+4608*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  intro hx
  have h0 := p0 (transport (r586_768L0 j) (r586_768R0 j) hx)
  have h1 := p1 (transport (r586_768L1 j) (r586_768R1 j) h0)
  have h2 := p2 (transport (r586_768L2 j) (r586_768R2 j) h1)
  have h3 := p3 (transport (r586_768L3 j) (r586_768R3 j) h2)
  have h4 := p4 (transport (r586_768L4 j) (r586_768R4 j) h3)
  have h5 := p5 (transport (r586_768L5 j) (r586_768R5 j) h4)
  have h6 := p6 (transport (r586_768L6 j) (r586_768R6 j) h5)
  have h7 := p7 (transport (r586_768L7 j) (r586_768R7 j) h6)
  have h8 := p8 (transport (r586_768L8 j) (r586_768R8 j) h7)
  have h9 := p9 (transport (r586_768L9 j) (r586_768R9 j) h8)
  have h10 := p10 (transport (r586_768L10 j) (r586_768R10 j) h9)
  have h11 := p11 (transport (r586_768L11 j) (r586_768R11 j) h10)
  have h12 := p12 (transport (r586_768L12 j) (r586_768R12 j) h11)
  have h13 := p13 (transport (r586_768L13 j) (r586_768R13 j) h12)
  have h14 := p14 (transport (r586_768L14 j) (r586_768R14 j) h13)
  have h15 := p15 (transport (r586_768L15 j) (r586_768R15 j) h14)
  have h16 := p16 (transport (r586_768L16 j) (r586_768R16 j) h15)
  have h17 := p17 (transport (r586_768L17 j) (r586_768R17 j) h16)
  have h18 := p18 (transport (r586_768L18 j) (r586_768R18 j) h17)
  exact transport (r586_768L19 j) (r586_768R19 j) h18

theorem r298_2304L0 (j : Nat) :
    Path (X (298+2304*j)) 8 (11+81*j) 1 128
      "EEEEEEEO" := by
  have book : Path 896 8 11 1 128
      "EEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (298+2304*j)=896+6912*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r298_2304R0 (j : Nat) :
    Path (X (202+1536*j)) 9 (11+81*j) 2 160
      "EEEEEOOEE" := by
  have book : Path 608 9 11 2 160
      "EEEEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (202+1536*j)=608+4608*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r298_2304L1 (j : Nat) :
    Path (Y (202+1536*j)) 9 (289+2187*j) 3 170
      "EOEOEEEOE" := by
  have book : Path 5474 9 289 3 170
      "EOEOEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (202+1536*j)=5474+41472*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r298_2304R1 (j : Nat) :
    Path (X (3243+24576*j)) 13 (289+2187*j) 5 2855
      "OOEEEOEOEEEOE" := by
  have book : Path 9731 13 289 5 2855
      "OOEEEOEOEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (3243+24576*j)=9731+73728*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r298_2304L2 (j : Nat) :
    Path (Y (3243+24576*j)) 13 (866+6561*j) 4 211
      "OEEOOEOEEEEEE" := by
  have book : Path 87581 13 866 4 211
      "OEEOOEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3243+24576*j)=87581+663552*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r298_2304R2 (j : Nat) :
    Path (X (1618+12288*j)) 12 (866+6561*j) 6 7112
      "EEEOOOOOEEEO" := by
  have book : Path 4856 12 866 6 7112
      "EEEOOOOOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (1618+12288*j)=4856+36864*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r298_2304L3 (j : Nat) :
    Path (Y (1618+12288*j)) 12 (2594+19683*j) 5 4466
      "EOEEOOEEEOEO" := by
  have book : Path 43706 12 2594 5 4466
      "EOEEOOEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1618+12288*j)=43706+331776*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r298_2304R3 (j : Nat) :
    Path (X (25890+196608*j)) 16 (2594+19683*j) 7 131720
      "EEEOEEOEOOEOEOEO" := by
  have book : Path 77672 16 2594 7 131720
      "EEEOEEOEOOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (25890+196608*j)=77672+589824*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r298_2304L4 (j : Nat) :
    Path (Y (25890+196608*j)) 16 (32+243*j) 1 2
      "EOEEEEEEEEEEEEEE" := by
  have book : Path 699050 16 32 1 2
      "EOEEEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (25890+196608*j)=699050+5308416*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r298_2304R4 (j : Nat) :
    Path (X (226+1728*j)) 6 (32+243*j) 1 8
      "EEEOEE" := by
  have book : Path 680 6 32 1 8
      "EEEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (226+1728*j)=680+5184*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r298_2304L5 (j : Nat) :
    Path (Y (226+1728*j)) 6 (287+2187*j) 1 2
      "EOEEEE" := by
  have book : Path 6122 6 287 1 2
      "EOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (226+1728*j)=6122+46656*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r298_2304R5 (j : Nat) :
    Path (X (600+4608*j)) 9 (287+2187*j) 4 982
      "EOEEEOEOO" := by
  have book : Path 1802 9 287 4 982
      "EOEEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (600+4608*j)=1802+13824*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r298_2304L6 (j : Nat) :
    Path (Y (600+4608*j)) 9 (2567+19683*j) 4 484
      "EEOOOEEEO" := by
  have book : Path 16220 9 2567 4 484
      "EEOOOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (600+4608*j)=16220+124416*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r298_2304R6 (j : Nat) :
    Path (X (900+6912*j)) 8 (2567+19683*j) 5 566
      "EOOOEOEO" := by
  have book : Path 2702 8 2567 5 566
      "EOOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (900+6912*j)=2702+20736*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r298_2304L7 (j : Nat) :
    Path (Y (900+6912*j)) 8 (95+729*j) 0 0
      "EEEEEEEE" := by
  have book : Path 24320 8 95 0 0
      "EEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (900+6912*j)=24320+186624*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r298_2304R7 (j : Nat) :
    Path (X (199+1536*j)) 9 (95+729*j) 4 121
      "OOOEEEOEE" := by
  have book : Path 599 9 95 4 121
      "OOOEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (199+1536*j)=599+4608*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r298_2304L8 (j : Nat) :
    Path (Y (199+1536*j)) 9 (854+6561*j) 4 415
      "OEOEEOEEO" := by
  have book : Path 5393 9 854 4 415
      "OEOEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (199+1536*j)=5393+41472*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r298_2304R8 (j : Nat) :
    Path (X (448+3456*j)) 7 (854+6561*j) 4 286
      "EOEOEOO" := by
  have book : Path 1346 7 854 4 286
      "EOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (448+3456*j)=1346+10368*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r298_2304L9 (j : Nat) :
    Path (Y (448+3456*j)) 7 (284+2187*j) 1 4
      "EEOEEEE" := by
  have book : Path 12116 7 284 1 4
      "EEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (448+3456*j)=12116+93312*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r298_2304R9 (j : Nat) :
    Path (X (1593+12288*j)) 12 (284+2187*j) 5 1481
      "OEEOEOEOEOEE" := by
  have book : Path 4781 12 284 5 1481
      "OEEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (1593+12288*j)=4781+36864*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r298_2304L10 (j : Nat) :
    Path (Y (1593+12288*j)) 12 (851+6561*j) 4 185
      "OOOEEEEOEEEE" := by
  have book : Path 43031 12 851 4 185
      "OOOEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1593+12288*j)=43031+331776*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r298_2304R10 (j : Nat) :
    Path (Y (298+2304*j)) 8 (851+6561*j) 3 74
      "EOEOEOEE" := by
  have book : Path 8066 8 851 3 74
      "EOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (298+2304*j)=8066+62208*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem transfer298_2304 (clean : CleanOdd) (j : Nat) :
    Transfer (298+2304*j) := by
  have p0 : Transfer (202+1536*j) := by
    have eq : 202+1536*j=202+768*(0+2*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S1.transfer202_768 clean (0+2*j)
  have p1 : Transfer (3243+24576*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p2 : Transfer (1618+12288*j) := by
    by_cases hr0 : j%3=0
    ·
      have eq : 1618+12288*j=466+1152*(1+32*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer466_1152 clean (1+32*(j/3))
    by_cases hr1 : j%3=1
    ·
      have eq : 1618+12288*j=82+288*(48+128*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer82_288 clean (48+128*(j/3))
    by_cases hr2 : j%3=2
    ·
      have eq : 1618+12288*j=274+288*(90+128*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer274_288 clean (90+128*(j/3))
    · have bound : j%3<3 := Nat.mod_lt _ (by decide)
      omega
  have p3 : Transfer (25890+196608*j) := by
    have eq : 25890+196608*j=66+96*(269+2048*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (269+2048*j)
  have p4 : Transfer (226+1728*j) := by
    have eq : 226+1728*j=34+192*(1+9*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (1+9*j)
  have p5 : Transfer (600+4608*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p6 : Transfer (900+6912*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p7 : Transfer (199+1536*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p8 : Transfer (448+3456*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p9 : Transfer (1593+12288*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  intro hx
  have h0 := p0 (transport (r298_2304L0 j) (r298_2304R0 j) hx)
  have h1 := p1 (transport (r298_2304L1 j) (r298_2304R1 j) h0)
  have h2 := p2 (transport (r298_2304L2 j) (r298_2304R2 j) h1)
  have h3 := p3 (transport (r298_2304L3 j) (r298_2304R3 j) h2)
  have h4 := p4 (transport (r298_2304L4 j) (r298_2304R4 j) h3)
  have h5 := p5 (transport (r298_2304L5 j) (r298_2304R5 j) h4)
  have h6 := p6 (transport (r298_2304L6 j) (r298_2304R6 j) h5)
  have h7 := p7 (transport (r298_2304L7 j) (r298_2304R7 j) h6)
  have h8 := p8 (transport (r298_2304L8 j) (r298_2304R8 j) h7)
  have h9 := p9 (transport (r298_2304L9 j) (r298_2304R9 j) h8)
  exact transport (r298_2304L10 j) (r298_2304R10 j) h9

theorem r1066_2304L0 (j : Nat) :
    Path (X (1066+2304*j)) 8 (38+81*j) 1 128
      "EEEEEEEO" := by
  have book : Path 3200 8 38 1 128
      "EEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (1066+2304*j)=3200+6912*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1066_2304R0 (j : Nat) :
    Path (X (178+384*j)) 7 (38+81*j) 2 40
      "EEEOOEE" := by
  have book : Path 536 7 38 2 40
      "EEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (178+384*j)=536+1152*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1066_2304L1 (j : Nat) :
    Path (Y (178+384*j)) 7 (1019+2187*j) 3 130
      "EOEEOEO" := by
  have book : Path 4826 7 1019 3 130
      "EOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (178+384*j)=4826+10368*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1066_2304R1 (j : Nat) :
    Path (X (1608+3456*j)) 7 (1019+2187*j) 3 130
      "EOEEOEO" := by
  have book : Path 4826 7 1019 3 130
      "EOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1608+3456*j)=4826+10368*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1066_2304L2 (j : Nat) :
    Path (Y (1608+3456*j)) 7 (9163+19683*j) 3 92
      "EEOOEOE" := by
  have book : Path 43436 7 9163 3 92
      "EEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (1608+3456*j)=43436+93312*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1066_2304R2 (j : Nat) :
    Path (X (5719+12288*j)) 12 (9163+19683*j) 7 4915
      "OOOEOEEOOEOE" := by
  have book : Path 17159 12 9163 7 4915
      "OOOEOEEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (5719+12288*j)=17159+36864*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1066_2304L3 (j : Nat) :
    Path (Y (5719+12288*j)) 12 (1018+2187*j) 3 37
      "OEOEOEEEEEEE" := by
  have book : Path 154433 12 1018 3 37
      "OEOEOEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (5719+12288*j)=154433+331776*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1066_2304R3 (j : Nat) :
    Path (X (22872+49152*j)) 14 (1018+2187*j) 5 4738
      "EOEEEOEOEOOEEE" := by
  have book : Path 68618 14 1018 5 4738
      "EOEEEOEOEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (22872+49152*j)=68618+147456*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1066_2304L4 (j : Nat) :
    Path (Y (22872+49152*j)) 14 (27479+59049*j) 6 11780
      "EEOOOEEEEOOOEE" := by
  have book : Path 617564 14 27479 6 11780
      "EEOOOEEEEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (22872+49152*j)=617564+1327104*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1066_2304R4 (j : Nat) :
    Path (X (7236+15552*j)) 6 (27479+59049*j) 4 146
      "EOOOEO" := by
  have book : Path 21710 6 27479 4 146
      "EOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (7236+15552*j)=21710+46656*j by
    unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1066_2304L5 (j : Nat) :
    Path (Y (7236+15552*j)) 6 (3053+6561*j) 0 0
      "EEEEEE" := by
  have book : Path 195392 6 3053 0 0
      "EEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (7236+15552*j)=195392+419904*j by
    unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r1066_2304R5 (j : Nat) :
    Path (X (535+1152*j)) 7 (3053+6561*j) 5 283
      "OOOEOEO" := by
  have book : Path 1607 7 3053 5 283
      "OOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (535+1152*j)=1607+3456*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1066_2304L6 (j : Nat) :
    Path (Y (535+1152*j)) 7 (9155+19683*j) 4 175
      "OEOEOEO" := by
  have book : Path 14465 7 9155 4 175
      "OEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (535+1152*j)=14465+31104*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1066_2304R6 (j : Nat) :
    Path (X (91426+196608*j)) 16 (9155+19683*j) 7 131720
      "EEEOEEOEOOEOEOEO" := by
  have book : Path 274280 16 9155 7 131720
      "EEEOEEOEOOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (91426+196608*j)=274280+589824*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1066_2304L7 (j : Nat) :
    Path (Y (91426+196608*j)) 16 (113+243*j) 1 2
      "EOEEEEEEEEEEEEEE" := by
  have book : Path 2468522 16 113 1 2
      "EOEEEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (91426+196608*j)=2468522+5308416*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1066_2304R7 (j : Nat) :
    Path (X (802+1728*j)) 6 (113+243*j) 1 8
      "EEEOEE" := by
  have book : Path 2408 6 113 1 8
      "EEEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (802+1728*j)=2408+5184*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1066_2304L8 (j : Nat) :
    Path (Y (802+1728*j)) 6 (1016+2187*j) 1 2
      "EOEEEE" := by
  have book : Path 21674 6 1016 1 2
      "EOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (802+1728*j)=21674+46656*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1066_2304R8 (j : Nat) :
    Path (X (2136+4608*j)) 9 (1016+2187*j) 4 982
      "EOEEEOEOO" := by
  have book : Path 6410 9 1016 4 982
      "EOEEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (2136+4608*j)=6410+13824*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1066_2304L9 (j : Nat) :
    Path (Y (2136+4608*j)) 9 (9128+19683*j) 4 484
      "EEOOOEEEO" := by
  have book : Path 57692 9 9128 4 484
      "EEOOOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (2136+4608*j)=57692+124416*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1066_2304R9 (j : Nat) :
    Path (X (3204+6912*j)) 8 (9128+19683*j) 5 566
      "EOOOEOEO" := by
  have book : Path 9614 8 9128 5 566
      "EOOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (3204+6912*j)=9614+20736*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1066_2304L10 (j : Nat) :
    Path (Y (3204+6912*j)) 8 (338+729*j) 0 0
      "EEEEEEEE" := by
  have book : Path 86528 8 338 0 0
      "EEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3204+6912*j)=86528+186624*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1066_2304R10 (j : Nat) :
    Path (X (711+1536*j)) 9 (338+729*j) 4 121
      "OOOEEEOEE" := by
  have book : Path 2135 9 338 4 121
      "OOOEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (711+1536*j)=2135+4608*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1066_2304L11 (j : Nat) :
    Path (Y (711+1536*j)) 9 (3041+6561*j) 4 415
      "OEOEEOEEO" := by
  have book : Path 19217 9 3041 4 415
      "OEOEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (711+1536*j)=19217+41472*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1066_2304R11 (j : Nat) :
    Path (X (1600+3456*j)) 7 (3041+6561*j) 4 286
      "EOEOEOO" := by
  have book : Path 4802 7 3041 4 286
      "EOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (1600+3456*j)=4802+10368*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1066_2304L12 (j : Nat) :
    Path (Y (1600+3456*j)) 7 (1013+2187*j) 1 4
      "EEOEEEE" := by
  have book : Path 43220 7 1013 1 4
      "EEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1600+3456*j)=43220+93312*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1066_2304R12 (j : Nat) :
    Path (X (5689+12288*j)) 12 (1013+2187*j) 5 1481
      "OEEOEOEOEOEE" := by
  have book : Path 17069 12 1013 5 1481
      "OEEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (5689+12288*j)=17069+36864*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1066_2304L13 (j : Nat) :
    Path (Y (5689+12288*j)) 12 (3038+6561*j) 4 185
      "OOOEEEEOEEEE" := by
  have book : Path 153623 12 3038 4 185
      "OOOEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (5689+12288*j)=153623+331776*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1066_2304R13 (j : Nat) :
    Path (Y (1066+2304*j)) 8 (3038+6561*j) 3 74
      "EOEOEOEE" := by
  have book : Path 28802 8 3038 3 74
      "EOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1066+2304*j)=28802+62208*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem transfer1066_2304 (clean : CleanOdd) (j : Nat) :
    Transfer (1066+2304*j) := by
  have p0 : Transfer (178+384*j) := by
    by_cases hr0 : j%3=0
    ·
      have eq : 178+384*j=178+1152*(0+1*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer178_1152 clean (0+1*(j/3))
    by_cases hr1 : j%3=1
    ·
      have eq : 178+384*j=274+288*(1+4*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer274_288 clean (1+4*(j/3))
    by_cases hr2 : j%3=2
    ·
      have eq : 178+384*j=82+288*(3+4*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer82_288 clean (3+4*(j/3))
    · have bound : j%3<3 := Nat.mod_lt _ (by decide)
      omega
  have p1 : Transfer (1608+3456*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p2 : Transfer (5719+12288*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p3 : Transfer (22872+49152*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p4 : Transfer (7236+15552*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p5 : Transfer (535+1152*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p6 : Transfer (91426+196608*j) := by
    have eq : 91426+196608*j=34+192*(476+1024*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (476+1024*j)
  have p7 : Transfer (802+1728*j) := by
    have eq : 802+1728*j=34+192*(4+9*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (4+9*j)
  have p8 : Transfer (2136+4608*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p9 : Transfer (3204+6912*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p10 : Transfer (711+1536*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p11 : Transfer (1600+3456*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p12 : Transfer (5689+12288*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  intro hx
  have h0 := p0 (transport (r1066_2304L0 j) (r1066_2304R0 j) hx)
  have h1 := p1 (transport (r1066_2304L1 j) (r1066_2304R1 j) h0)
  have h2 := p2 (transport (r1066_2304L2 j) (r1066_2304R2 j) h1)
  have h3 := p3 (transport (r1066_2304L3 j) (r1066_2304R3 j) h2)
  have h4 := p4 (transport (r1066_2304L4 j) (r1066_2304R4 j) h3)
  have h5 := p5 (transport (r1066_2304L5 j) (r1066_2304R5 j) h4)
  have h6 := p6 (transport (r1066_2304L6 j) (r1066_2304R6 j) h5)
  have h7 := p7 (transport (r1066_2304L7 j) (r1066_2304R7 j) h6)
  have h8 := p8 (transport (r1066_2304L8 j) (r1066_2304R8 j) h7)
  have h9 := p9 (transport (r1066_2304L9 j) (r1066_2304R9 j) h8)
  have h10 := p10 (transport (r1066_2304L10 j) (r1066_2304R10 j) h9)
  have h11 := p11 (transport (r1066_2304L11 j) (r1066_2304R11 j) h10)
  have h12 := p12 (transport (r1066_2304L12 j) (r1066_2304R12 j) h11)
  exact transport (r1066_2304L13 j) (r1066_2304R13 j) h12

theorem r1834_2304L0 (j : Nat) :
    Path (X (1834+2304*j)) 8 (65+81*j) 1 128
      "EEEEEEEO" := by
  have book : Path 5504 8 65 1 128
      "EEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (1834+2304*j)=5504+6912*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1834_2304R0 (j : Nat) :
    Path (X (76+96*j)) 5 (65+81*j) 2 10
      "EOOEE" := by
  have book : Path 230 5 65 2 10
      "EOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (76+96*j)=230+288*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1834_2304L1 (j : Nat) :
    Path (Y (76+96*j)) 5 (584+729*j) 2 40
      "EEEOO" := by
  have book : Path 2072 5 584 2 40
      "EEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (76+96*j)=2072+2592*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1834_2304R1 (j : Nat) :
    Path (X (19642+24576*j)) 13 (584+729*j) 4 10960
      "EEEEOOEEEEEOO" := by
  have book : Path 58928 13 584 4 10960
      "EEEEOOEEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (19642+24576*j)=58928+73728*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1834_2304L2 (j : Nat) :
    Path (Y (19642+24576*j)) 13 (1748+2187*j) 3 58
      "EOEOOEEEEEEEE" := by
  have book : Path 530354 13 1748 3 58
      "EOEOOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (19642+24576*j)=530354+663552*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1834_2304R2 (j : Nat) :
    Path (X (14722+18432*j)) 11 (1748+2187*j) 4 2296
      "EEEOEOEEOEO" := by
  have book : Path 44168 11 1748 4 2296
      "EEEOEOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (14722+18432*j)=44168+55296*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1834_2304L3 (j : Nat) :
    Path (Y (14722+18432*j)) 11 (47168+59049*j) 5 4162
      "EOEEEOOEEOO" := by
  have book : Path 397514 11 47168 5 4162
      "EOEEEOOEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (14722+18432*j)=397514+497664*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1834_2304R3 (j : Nat) :
    Path (X (117781+147456*j)) 14 (47168+59049*j) 7 34997
      "OEOEOEEEOOEEOO" := by
  have book : Path 353345 14 47168 7 34997
      "OEOEOEEEOOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (117781+147456*j)=353345+442368*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1834_2304L4 (j : Nat) :
    Path (Y (117781+147456*j)) 14 (15722+19683*j) 4 581
      "OOEOEEEEEOEEEE" := by
  have book : Path 3180107 14 15722 4 581
      "OOEOEEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (117781+147456*j)=3180107+3981312*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1834_2304R4 (j : Nat) :
    Path (X (942210+1179648*j)) 17 (15722+19683*j) 6 99256
      "EEEOEOEEEOOOEEEEO" := by
  have book : Path 2826632 17 15722 6 99256
      "EEEOEOEEEOOOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (942210+1179648*j)=2826632+3538944*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1834_2304L5 (j : Nat) :
    Path (Y (942210+1179648*j)) 17 (47164+59049*j) 5 35138
      "EOEEEOOEOEEEEEEOE" := by
  have book : Path 25439690 17 47164 5 35138
      "EOEEEOOEOEEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (942210+1179648*j)=25439690+31850496*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1834_2304R5 (j : Nat) :
    Path (X (176661+221184*j)) 13 (47164+59049*j) 6 8423
      "OEOEOEEEOEOOE" := by
  have book : Path 529985 13 47164 6 8423
      "OEOEOEEEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (176661+221184*j)=529985+663552*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1834_2304L6 (j : Nat) :
    Path (Y (176661+221184*j)) 13 (15721+19683*j) 3 23
      "OOEOEEEEEEEEE" := by
  have book : Path 4769867 13 15721 3 23
      "OOEOEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (176661+221184*j)=4769867+5971968*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1834_2304R6 (j : Nat) :
    Path (X (44164+55296*j)) 11 (15721+19683*j) 5 566
      "EOOOEOEOEEE" := by
  have book : Path 132494 11 15721 5 566
      "EOOOEOEOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (44164+55296*j)=132494+165888*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1834_2304L7 (j : Nat) :
    Path (Y (44164+55296*j)) 11 (1747+2187*j) 1 512
      "EEEEEEEEEOE" := by
  have book : Path 1192448 11 1747 1 512
      "EEEEEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (44164+55296*j)=1192448+1492992*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1834_2304R7 (j : Nat) :
    Path (X (19627+24576*j)) 13 (1747+2187*j) 5 2855
      "OOEEEOEOEEEOE" := by
  have book : Path 58883 13 1747 5 2855
      "OOEEEOEOEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (19627+24576*j)=58883+73728*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1834_2304L8 (j : Nat) :
    Path (Y (19627+24576*j)) 13 (5240+6561*j) 4 211
      "OEEOOEOEEEEEE" := by
  have book : Path 529949 13 5240 4 211
      "OEEOOEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (19627+24576*j)=529949+663552*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1834_2304R8 (j : Nat) :
    Path (X (156954+196608*j)) 16 (5240+6561*j) 6 148784
      "EEEEOEEEEOOOEOEO" := by
  have book : Path 470864 16 5240 6 148784
      "EEEEOEEEEOOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (156954+196608*j)=470864+589824*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1834_2304L9 (j : Nat) :
    Path (Y (156954+196608*j)) 16 (141419+177147*j) 7 15098
      "EOEOOOOEOEEEEOEE" := by
  have book : Path 4237778 16 141419 7 15098
      "EOEOOOOEOEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (156954+196608*j)=4237778+5308416*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1834_2304R9 (j : Nat) :
    Path (X (176571+221184*j)) 13 (141419+177147*j) 7 17743
      "OOEEOEEOEOOEO" := by
  have book : Path 529715 13 141419 7 17743
      "OOEEOEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (176571+221184*j)=529715+663552*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1834_2304L10 (j : Nat) :
    Path (Y (176571+221184*j)) 13 (15713+19683*j) 3 97
      "OEEOEEOEEEEEE" := by
  have book : Path 4767437 13 15713 3 97
      "OEEOEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (176571+221184*j)=4767437+5971968*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1834_2304R10 (j : Nat) :
    Path (X (49656+62208*j)) 8 (15713+19683*j) 3 338
      "EOEEEEOO" := by
  have book : Path 148970 8 15713 3 338
      "EOEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (49656+62208*j)=148970+186624*j by
    unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1834_2304L11 (j : Nat) :
    Path (Y (49656+62208*j)) 8 (424217+531441*j) 4 260
      "EEOOOOEE" := by
  have book : Path 1340732 8 424217 4 260
      "EEOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (49656+62208*j)=1340732+1679616*j by
    unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r1834_2304R11 (j : Nat) :
    Path (X (78468+98304*j)) 15 (424217+531441*j) 10 253762
      "EOOOEOEOEOOOOEO" := by
  have book : Path 235406 15 424217 10 253762
      "EOOOEOEOEOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (78468+98304*j)=235406+294912*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1834_2304L12 (j : Nat) :
    Path (Y (78468+98304*j)) 15 (194+243*j) 1 1024
      "EEEEEEEEEEOEEEE" := by
  have book : Path 2118656 15 194 1 1024
      "EEEEEEEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (78468+98304*j)=2118656+2654208*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1834_2304R12 (j : Nat) :
    Path (X (1378+1728*j)) 6 (194+243*j) 1 8
      "EEEOEE" := by
  have book : Path 4136 6 194 1 8
      "EEEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (1378+1728*j)=4136+5184*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1834_2304L13 (j : Nat) :
    Path (Y (1378+1728*j)) 6 (1745+2187*j) 1 2
      "EOEEEE" := by
  have book : Path 37226 6 1745 1 2
      "EOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1378+1728*j)=37226+46656*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1834_2304R13 (j : Nat) :
    Path (X (3672+4608*j)) 9 (1745+2187*j) 4 982
      "EOEEEOEOO" := by
  have book : Path 11018 9 1745 4 982
      "EOEEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (3672+4608*j)=11018+13824*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1834_2304L14 (j : Nat) :
    Path (Y (3672+4608*j)) 9 (15689+19683*j) 4 484
      "EEOOOEEEO" := by
  have book : Path 99164 9 15689 4 484
      "EEOOOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (3672+4608*j)=99164+124416*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1834_2304R14 (j : Nat) :
    Path (X (5508+6912*j)) 8 (15689+19683*j) 5 566
      "EOOOEOEO" := by
  have book : Path 16526 8 15689 5 566
      "EOOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (5508+6912*j)=16526+20736*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1834_2304L15 (j : Nat) :
    Path (Y (5508+6912*j)) 8 (581+729*j) 0 0
      "EEEEEEEE" := by
  have book : Path 148736 8 581 0 0
      "EEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (5508+6912*j)=148736+186624*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1834_2304R15 (j : Nat) :
    Path (X (9786+12288*j)) 12 (581+729*j) 4 1616
      "EEEEOOEOEOEE" := by
  have book : Path 29360 12 581 4 1616
      "EEEEOOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (9786+12288*j)=29360+36864*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1834_2304L16 (j : Nat) :
    Path (Y (9786+12288*j)) 12 (141092+177147*j) 7 15578
      "EOEOOEEOOEOO" := by
  have book : Path 264242 12 141092 7 15578
      "EOEOOEEOOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (9786+12288*j)=264242+331776*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1834_2304R16 (j : Nat) :
    Path (X (24772+31104*j)) 7 (141092+177147*j) 5 502
      "EOOOEOO" := by
  have book : Path 74318 7 141092 5 502
      "EOOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (24772+31104*j)=74318+93312*j by
    unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1834_2304L17 (j : Nat) :
    Path (Y (24772+31104*j)) 7 (15677+19683*j) 1 64
      "EEEEEEO" := by
  have book : Path 668864 7 15677 1 64
      "EEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (24772+31104*j)=668864+839808*j by
    unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r1834_2304R17 (j : Nat) :
    Path (X (8256+10368*j)) 7 (15677+19683*j) 4 286
      "EOEOEOO" := by
  have book : Path 24770 7 15677 4 286
      "EOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (8256+10368*j)=24770+31104*j by
    unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1834_2304L18 (j : Nat) :
    Path (Y (8256+10368*j)) 7 (5225+6561*j) 1 4
      "EEOEEEE" := by
  have book : Path 222932 7 5225 1 4
      "EEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (8256+10368*j)=222932+279936*j by
    unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r1834_2304R18 (j : Nat) :
    Path (Y (1834+2304*j)) 8 (5225+6561*j) 3 74
      "EOEOEOEE" := by
  have book : Path 49538 8 5225 3 74
      "EOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1834+2304*j)=49538+62208*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem transfer1834_2304 (clean : CleanOdd) (j : Nat) :
    Transfer (1834+2304*j) := by
  have p0 : Transfer (76+96*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p1 : Transfer (19642+24576*j) := by
    by_cases hr0 : j%3=0
    ·
      have eq : 19642+24576*j=58+288*(68+256*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer58_288 clean (68+256*(j/3))
    by_cases hr1 : j%3=1
    ·
      have eq : 19642+24576*j=154+288*(153+256*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer154_288 clean (153+256*(j/3))
    by_cases hr2 : j%3=2
    ·
      have eq : 19642+24576*j=250+288*(238+256*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer250_288 clean (238+256*(j/3))
    · have bound : j%3<3 := Nat.mod_lt _ (by decide)
      omega
  have p2 : Transfer (14722+18432*j) := by
    have eq : 14722+18432*j=34+96*(153+192*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S1.transfer34_96 clean (153+192*j)
  have p3 : Transfer (117781+147456*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p4 : Transfer (942210+1179648*j) := by
    have eq : 942210+1179648*j=66+96*(9814+12288*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (9814+12288*j)
  have p5 : Transfer (176661+221184*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p6 : Transfer (44164+55296*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p7 : Transfer (19627+24576*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p8 : Transfer (156954+196608*j) := by
    by_cases hr0 : j%3=0
    ·
      have eq : 156954+196608*j=282+1152*(136+512*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S1.transfer282_1152 clean (136+512*(j/3))
    by_cases hr1 : j%3=1
    ·
      have eq : 156954+196608*j=1050+1152*(306+512*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S1.transfer1050_1152 clean (306+512*(j/3))
    by_cases hr2 : j%3=2
    ·
      have eq : 156954+196608*j=666+1152*(477+512*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S1.transfer666_1152 clean (477+512*(j/3))
    · have bound : j%3<3 := Nat.mod_lt _ (by decide)
      omega
  have p9 : Transfer (176571+221184*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p10 : Transfer (49656+62208*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p11 : Transfer (78468+98304*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p12 : Transfer (1378+1728*j) := by
    have eq : 1378+1728*j=34+192*(7+9*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (7+9*j)
  have p13 : Transfer (3672+4608*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p14 : Transfer (5508+6912*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p15 : Transfer (9786+12288*j) := by
    by_cases hr0 : j%3=0
    ·
      have eq : 9786+12288*j=570+1152*(8+32*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S1.transfer570_1152 clean (8+32*(j/3))
    by_cases hr1 : j%3=1
    ·
      have eq : 9786+12288*j=186+1152*(19+32*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S1.transfer186_1152 clean (19+32*(j/3))
    by_cases hr2 : j%3=2
    ·
      have eq : 9786+12288*j=954+1152*(29+32*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S1.transfer954_1152 clean (29+32*(j/3))
    · have bound : j%3<3 := Nat.mod_lt _ (by decide)
      omega
  have p16 : Transfer (24772+31104*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p17 : Transfer (8256+10368*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  intro hx
  have h0 := p0 (transport (r1834_2304L0 j) (r1834_2304R0 j) hx)
  have h1 := p1 (transport (r1834_2304L1 j) (r1834_2304R1 j) h0)
  have h2 := p2 (transport (r1834_2304L2 j) (r1834_2304R2 j) h1)
  have h3 := p3 (transport (r1834_2304L3 j) (r1834_2304R3 j) h2)
  have h4 := p4 (transport (r1834_2304L4 j) (r1834_2304R4 j) h3)
  have h5 := p5 (transport (r1834_2304L5 j) (r1834_2304R5 j) h4)
  have h6 := p6 (transport (r1834_2304L6 j) (r1834_2304R6 j) h5)
  have h7 := p7 (transport (r1834_2304L7 j) (r1834_2304R7 j) h6)
  have h8 := p8 (transport (r1834_2304L8 j) (r1834_2304R8 j) h7)
  have h9 := p9 (transport (r1834_2304L9 j) (r1834_2304R9 j) h8)
  have h10 := p10 (transport (r1834_2304L10 j) (r1834_2304R10 j) h9)
  have h11 := p11 (transport (r1834_2304L11 j) (r1834_2304R11 j) h10)
  have h12 := p12 (transport (r1834_2304L12 j) (r1834_2304R12 j) h11)
  have h13 := p13 (transport (r1834_2304L13 j) (r1834_2304R13 j) h12)
  have h14 := p14 (transport (r1834_2304L14 j) (r1834_2304R14 j) h13)
  have h15 := p15 (transport (r1834_2304L15 j) (r1834_2304R15 j) h14)
  have h16 := p16 (transport (r1834_2304L16 j) (r1834_2304R16 j) h15)
  have h17 := p17 (transport (r1834_2304L17 j) (r1834_2304R17 j) h16)
  exact transport (r1834_2304L18 j) (r1834_2304R18 j) h17

theorem r138_384L0 (j : Nat) :
    Path (X (138+384*j)) 7 (10+27*j) 1 32
      "EEEEEOE" := by
  have book : Path 416 7 10 1 32
      "EEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (138+384*j)=416+1152*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r138_384R0 (j : Nat) :
    Path (X (34+96*j)) 5 (10+27*j) 1 8
      "EEEOE" := by
  have book : Path 104 5 10 1 8
      "EEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (34+96*j)=104+288*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r138_384L1 (j : Nat) :
    Path (Y (34+96*j)) 5 (88+243*j) 1 2
      "EOEEE" := by
  have book : Path 938 5 88 1 2
      "EOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (34+96*j)=938+2592*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r138_384R1 (j : Nat) :
    Path (X (277+768*j)) 8 (88+243*j) 3 37
      "OEOEOEEE" := by
  have book : Path 833 8 88 3 37
      "OEOEOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (277+768*j)=833+2304*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r138_384L2 (j : Nat) :
    Path (Y (277+768*j)) 8 (791+2187*j) 3 23
      "OOEOEEEE" := by
  have book : Path 7499 8 791 3 23
      "OOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (277+768*j)=7499+20736*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r138_384R2 (j : Nat) :
    Path (Y (138+384*j)) 7 (791+2187*j) 3 106
      "EOEOEEO" := by
  have book : Path 3746 7 791 3 106
      "EOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (138+384*j)=3746+10368*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem transfer138_384 (clean : CleanOdd) (j : Nat) :
    Transfer (138+384*j) := by
  have p0 : Transfer (34+96*j) := by
    have eq : 34+96*j=34+96*(0+1*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S1.transfer34_96 clean (0+1*j)
  have p1 : Transfer (277+768*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  intro hx
  have h0 := p0 (transport (r138_384L0 j) (r138_384R0 j) hx)
  have h1 := p1 (transport (r138_384L1 j) (r138_384R1 j) h0)
  exact transport (r138_384L2 j) (r138_384R2 j) h1

theorem r234_384L0 (j : Nat) :
    Path (X (234+384*j)) 7 (17+27*j) 1 64
      "EEEEEEO" := by
  have book : Path 704 7 17 1 64
      "EEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (234+384*j)=704+1152*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r234_384R0 (j : Nat) :
    Path (X (58+96*j)) 5 (17+27*j) 1 16
      "EEEEO" := by
  have book : Path 176 5 17 1 16
      "EEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (58+96*j)=176+288*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r234_384L1 (j : Nat) :
    Path (Y (58+96*j)) 5 (1340+2187*j) 3 58
      "EOEOO" := by
  have book : Path 1586 5 1340 3 58
      "EOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (58+96*j)=1586+2592*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r234_384R1 (j : Nat) :
    Path (X (469+768*j)) 8 (1340+2187*j) 5 653
      "OEOEOEOO" := by
  have book : Path 1409 8 1340 5 653
      "OEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (469+768*j)=1409+2304*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r234_384L2 (j : Nat) :
    Path (Y (469+768*j)) 8 (12041+19683*j) 5 527
      "OOEOEEOO" := by
  have book : Path 12683 8 12041 5 527
      "OOEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (469+768*j)=12683+20736*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r234_384R2 (j : Nat) :
    Path (X (7515+12288*j)) 12 (12041+19683*j) 7 9647
      "OOEEOOEOEEOO" := by
  have book : Path 22547 12 12041 7 9647
      "OOEEOOEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (7515+12288*j)=22547+36864*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r234_384L3 (j : Nat) :
    Path (Y (7515+12288*j)) 12 (4013+6561*j) 4 323
      "OEEOEOEOEEEE" := by
  have book : Path 202925 12 4013 4 323
      "OEEOEOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (7515+12288*j)=202925+331776*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r234_384R3 (j : Nat) :
    Path (Y (234+384*j)) 7 (4013+6561*j) 4 286
      "EOEOEOO" := by
  have book : Path 6338 7 4013 4 286
      "EOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (234+384*j)=6338+10368*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem transfer234_384 (clean : CleanOdd) (j : Nat) :
    Transfer (234+384*j) := by
  have p0 : Transfer (58+96*j) := by
    by_cases hr0 : j%3=0
    ·
      have eq : 58+96*j=58+288*(0+1*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer58_288 clean (0+1*(j/3))
    by_cases hr1 : j%3=1
    ·
      have eq : 58+96*j=154+288*(0+1*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer154_288 clean (0+1*(j/3))
    by_cases hr2 : j%3=2
    ·
      have eq : 58+96*j=250+288*(0+1*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer250_288 clean (0+1*(j/3))
    · have bound : j%3<3 := Nat.mod_lt _ (by decide)
      omega
  have p1 : Transfer (469+768*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p2 : Transfer (7515+12288*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  intro hx
  have h0 := p0 (transport (r234_384L0 j) (r234_384R0 j) hx)
  have h1 := p1 (transport (r234_384L1 j) (r234_384R1 j) h0)
  have h2 := p2 (transport (r234_384L2 j) (r234_384R2 j) h1)
  exact transport (r234_384L3 j) (r234_384R3 j) h2

theorem r330_384L0 (j : Nat) :
    Path (X (330+384*j)) 7 (71+81*j) 2 160
      "EEEEEOO" := by
  have book : Path 992 7 71 2 160
      "EEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (330+384*j)=992+1152*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r330_384R0 (j : Nat) :
    Path (X (82+96*j)) 5 (71+81*j) 2 40
      "EEEOO" := by
  have book : Path 248 5 71 2 40
      "EEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (82+96*j)=248+288*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r330_384L1 (j : Nat) :
    Path (Y (82+96*j)) 5 (629+729*j) 2 22
      "EOEEO" := by
  have book : Path 2234 5 629 2 22
      "EOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (82+96*j)=2234+2592*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r330_384R1 (j : Nat) :
    Path (X (744+864*j)) 5 (629+729*j) 2 22
      "EOEEO" := by
  have book : Path 2234 5 629 2 22
      "EOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (744+864*j)=2234+2592*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r330_384L2 (j : Nat) :
    Path (Y (744+864*j)) 5 (5656+6561*j) 2 20
      "EEOOE" := by
  have book : Path 20108 5 5656 2 20
      "EEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (744+864*j)=20108+23328*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r330_384R2 (j : Nat) :
    Path (X (2647+3072*j)) 10 (5656+6561*j) 6 1297
      "OOOEOEEOOE" := by
  have book : Path 7943 10 5656 6 1297
      "OOOEOEEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (2647+3072*j)=7943+9216*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r330_384L3 (j : Nat) :
    Path (Y (2647+3072*j)) 10 (1885+2187*j) 3 37
      "OEOEOEEEEE" := by
  have book : Path 71489 10 1885 3 37
      "OEOEOEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2647+3072*j)=71489+82944*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r330_384R3 (j : Nat) :
    Path (X (1984+2304*j)) 8 (1885+2187*j) 4 286
      "EOEOEOOE" := by
  have book : Path 5954 8 1885 4 286
      "EOEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (1984+2304*j)=5954+6912*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r330_384L4 (j : Nat) :
    Path (Y (1984+2304*j)) 8 (628+729*j) 1 4
      "EEOEEEEE" := by
  have book : Path 53588 8 628 1 4
      "EEOEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1984+2304*j)=53588+62208*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r330_384R4 (j : Nat) :
    Path (Y (330+384*j)) 7 (628+729*j) 2 14
      "EOEOEEE" := by
  have book : Path 8930 7 628 2 14
      "EOEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (330+384*j)=8930+10368*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem transfer330_384 (clean : CleanOdd) (j : Nat) :
    Transfer (330+384*j) := by
  have p0 : Transfer (82+96*j) := by
    by_cases hr0 : j%12=0
    ·
      have eq : 82+96*j=82+288*(0+4*(j/12)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer82_288 clean (0+4*(j/12))
    by_cases hr1 : j%12=1
    ·
      have eq : 82+96*j=178+1152*(0+1*(j/12)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer178_1152 clean (0+1*(j/12))
    by_cases hr2 : j%12=2
    ·
      have eq : 82+96*j=274+288*(0+4*(j/12)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer274_288 clean (0+4*(j/12))
    by_cases hr3 : j%12=3
    ·
      have eq : 82+96*j=82+288*(1+4*(j/12)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer82_288 clean (1+4*(j/12))
    by_cases hr4 : j%12=4
    ·
      have eq : 82+96*j=466+1152*(0+1*(j/12)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer466_1152 clean (0+1*(j/12))
    by_cases hr5 : j%12=5
    ·
      have eq : 82+96*j=274+288*(1+4*(j/12)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer274_288 clean (1+4*(j/12))
    by_cases hr6 : j%12=6
    ·
      have eq : 82+96*j=82+288*(2+4*(j/12)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer82_288 clean (2+4*(j/12))
    by_cases hr7 : j%12=7
    ·
      have eq : 82+96*j=754+1152*(0+1*(j/12)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer754_1152 clean (0+1*(j/12))
    by_cases hr8 : j%12=8
    ·
      have eq : 82+96*j=274+288*(2+4*(j/12)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer274_288 clean (2+4*(j/12))
    by_cases hr9 : j%12=9
    ·
      have eq : 82+96*j=82+288*(3+4*(j/12)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer82_288 clean (3+4*(j/12))
    by_cases hr10 : j%12=10
    ·
      have eq : 82+96*j=1042+1152*(0+1*(j/12)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer1042_1152 clean (0+1*(j/12))
    by_cases hr11 : j%12=11
    ·
      have eq : 82+96*j=274+288*(3+4*(j/12)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer274_288 clean (3+4*(j/12))
    · have bound : j%12<12 := Nat.mod_lt _ (by decide)
      omega
  have p1 : Transfer (744+864*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p2 : Transfer (2647+3072*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p3 : Transfer (1984+2304*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  intro hx
  have h0 := p0 (transport (r330_384L0 j) (r330_384R0 j) hx)
  have h1 := p1 (transport (r330_384L1 j) (r330_384R1 j) h0)
  have h2 := p2 (transport (r330_384L2 j) (r330_384R2 j) h1)
  have h3 := p3 (transport (r330_384L3 j) (r330_384R3 j) h2)
  exact transport (r330_384L4 j) (r330_384R4 j) h3

end Base0Q12H3EvenRank2S3
