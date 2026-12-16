import Base0Q12H3EvenRank2S1

namespace Base0Q12H3EvenRank2S2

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

theorem r378_1152L0 (j : Nat) :
    Path (X (378+1152*j)) 7 (242+729*j) 3 304
      "EEEEOOO" := by
  have book : Path 1136 7 242 3 304
      "EEEEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (378+1152*j)=1136+3456*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r378_1152R0 (j : Nat) :
    Path (X (504+1536*j)) 9 (242+729*j) 4 1270
      "EOEEEEOOO" := by
  have book : Path 1514 9 242 4 1270
      "EOEEEEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (504+1536*j)=1514+4608*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r378_1152L1 (j : Nat) :
    Path (Y (504+1536*j)) 9 (6470+19683*j) 5 1036
      "EEOOOOEEO" := by
  have book : Path 13628 9 6470 5 1036
      "EEOOOOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (504+1536*j)=13628+41472*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r378_1152R1 (j : Nat) :
    Path (X (756+2304*j)) 8 (6470+19683*j) 6 1490
      "EOOOOEOO" := by
  have book : Path 2270 8 6470 6 1490
      "EOOOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (756+2304*j)=2270+6912*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r378_1152L2 (j : Nat) :
    Path (Y (756+2304*j)) 8 (719+2187*j) 2 176
      "EEEEOEEO" := by
  have book : Path 20432 8 719 2 176
      "EEEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (756+2304*j)=20432+62208*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r378_1152R2 (j : Nat) :
    Path (X (754+2304*j)) 8 (719+2187*j) 4 680
      "EEEOOEOO" := by
  have book : Path 2264 8 719 4 680
      "EEEOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (754+2304*j)=2264+6912*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r378_1152L3 (j : Nat) :
    Path (Y (754+2304*j)) 8 (2150+6561*j) 3 194
      "EOEEOEEO" := by
  have book : Path 20378 8 2150 3 194
      "EOEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (754+2304*j)=20378+62208*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r378_1152R3 (j : Nat) :
    Path (X (8044+24576*j)) 13 (2150+6561*j) 6 19114
      "EOOEEEEOEOEOO" := by
  have book : Path 24134 13 2150 6 19114
      "EOOEEEEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (8044+24576*j)=24134+73728*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r378_1152L4 (j : Nat) :
    Path (Y (8044+24576*j)) 13 (19331+59049*j) 6 14920
      "EEEOOOOEEEEOO" := by
  have book : Path 217208 13 19331 6 14920
      "EEEOOOOEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (8044+24576*j)=217208+663552*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r378_1152R4 (j : Nat) :
    Path (X (144802+442368*j)) 14 (19331+59049*j) 6 35672
      "EEEOEEOOEOEEOO" := by
  have book : Path 434408 14 19331 6 35672
      "EEEOEEOOEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (144802+442368*j)=434408+1327104*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r378_1152L5 (j : Nat) :
    Path (Y (144802+442368*j)) 14 (6443+19683*j) 3 914
      "EOEEEEEOEOEEEE" := by
  have book : Path 3909674 14 6443 3 914
      "EOEEEEEOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (144802+442368*j)=3909674+11943936*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r378_1152R5 (j : Nat) :
    Path (X (128650+393216*j)) 17 (6443+19683*j) 7 419872
      "EEEEEOEEOOEOEOEOO" := by
  have book : Path 385952 17 6443 7 419872
      "EEEEEOEEOOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (128650+393216*j)=385952+1179648*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r378_1152L6 (j : Nat) :
    Path (Y (128650+393216*j)) 17 (57959+177147*j) 7 104458
      "EOEOEEOOOEEEEOEEO" := by
  have book : Path 3473570 17 57959 7 104458
      "EOEOEEOOOEEEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (128650+393216*j)=3473570+10616832*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r378_1152R6 (j : Nat) :
    Path (X (385941+1179648*j)) 17 (57959+177147*j) 8 312223
      "OEOEOEEOEEEOEOEOO" := by
  have book : Path 1157825 17 57959 8 312223
      "OEOEOEEOEEEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (385941+1179648*j)=1157825+3538944*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r378_1152L7 (j : Nat) :
    Path (Y (385941+1179648*j)) 17 (173870+531441*j) 7 14791
      "OOEOEEEOOEOEOEEEE" := by
  have book : Path 10420427 17 173870 7 14791
      "OOEOEEEOOEOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (385941+1179648*j)=10420427+31850496*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r378_1152R7 (j : Nat) :
    Path (X (128644+393216*j)) 17 (173870+531441*j) 10 471874
      "EOOOEOEOEOEOEOEOO" := by
  have book : Path 385934 17 173870 10 471874
      "EOOOEOEOEOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (128644+393216*j)=385934+1179648*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r378_1152L8 (j : Nat) :
    Path (Y (128644+393216*j)) 17 (80+243*j) 1 65536
      "EEEEEEEEEEEEEEEEO" := by
  have book : Path 3473408 17 80 1 65536
      "EEEEEEEEEEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (128644+393216*j)=3473408+10616832*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r378_1152R8 (j : Nat) :
    Path (X (2274+6912*j)) 8 (80+243*j) 1 8
      "EEEOEEEE" := by
  have book : Path 6824 8 80 1 8
      "EEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (2274+6912*j)=6824+20736*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r378_1152L9 (j : Nat) :
    Path (Y (2274+6912*j)) 8 (6479+19683*j) 3 338
      "EOEEEEOO" := by
  have book : Path 61418 8 6479 3 338
      "EOEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (2274+6912*j)=61418+186624*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r378_1152R9 (j : Nat) :
    Path (X (16162+49152*j)) 14 (6479+19683*j) 7 108680
      "EEEOEEOEOEOOOO" := by
  have book : Path 48488 14 6479 7 108680
      "EEEOEEOEOEOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (16162+49152*j)=48488+147456*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r378_1152L10 (j : Nat) :
    Path (Y (16162+49152*j)) 14 (2159+6561*j) 4 25142
      "EOEEEEEEEOEEOO" := by
  have book : Path 436394 14 2159 4 25142
      "EOEEEEEEEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (16162+49152*j)=436394+1327104*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r378_1152R10 (j : Nat) :
    Path (X (1704+5184*j)) 6 (2159+6561*j) 3 98
      "EOEEOO" := by
  have book : Path 5114 6 2159 3 98
      "EOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (1704+5184*j)=5114+15552*j by
    unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r378_1152L11 (j : Nat) :
    Path (Y (1704+5184*j)) 6 (6473+19683*j) 2 20
      "EEOOEE" := by
  have book : Path 46028 6 6473 2 20
      "EEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1704+5184*j)=46028+139968*j by
    unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r378_1152R11 (j : Nat) :
    Path (Y (378+1152*j)) 7 (6473+19683*j) 4 238
      "EOEOOEO" := by
  have book : Path 10226 7 6473 4 238
      "EOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (378+1152*j)=10226+31104*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem transfer378_1152 (clean : CleanOdd) (j : Nat) :
    Transfer (378+1152*j) := by
  have p0 : Transfer (504+1536*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p1 : Transfer (756+2304*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p2 : Transfer (754+2304*j) := by
    have eq : 754+2304*j=754+1152*(0+2*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer754_1152 clean (0+2*j)
  have p3 : Transfer (8044+24576*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p4 : Transfer (144802+442368*j) := by
    have eq : 144802+442368*j=34+192*(754+2304*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (754+2304*j)
  have p5 : Transfer (128650+393216*j) := by
    have eq : 128650+393216*j=394+768*(167+512*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer394_768 clean (167+512*j)
  have p6 : Transfer (385941+1179648*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p7 : Transfer (128644+393216*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p8 : Transfer (2274+6912*j) := by
    have eq : 2274+6912*j=66+96*(23+72*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (23+72*j)
  have p9 : Transfer (16162+49152*j) := by
    have eq : 16162+49152*j=34+192*(84+256*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (84+256*j)
  have p10 : Transfer (1704+5184*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  intro hx
  have h0 := p0 (transport (r378_1152L0 j) (r378_1152R0 j) hx)
  have h1 := p1 (transport (r378_1152L1 j) (r378_1152R1 j) h0)
  have h2 := p2 (transport (r378_1152L2 j) (r378_1152R2 j) h1)
  have h3 := p3 (transport (r378_1152L3 j) (r378_1152R3 j) h2)
  have h4 := p4 (transport (r378_1152L4 j) (r378_1152R4 j) h3)
  have h5 := p5 (transport (r378_1152L5 j) (r378_1152R5 j) h4)
  have h6 := p6 (transport (r378_1152L6 j) (r378_1152R6 j) h5)
  have h7 := p7 (transport (r378_1152L7 j) (r378_1152R7 j) h6)
  have h8 := p8 (transport (r378_1152L8 j) (r378_1152R8 j) h7)
  have h9 := p9 (transport (r378_1152L9 j) (r378_1152R9 j) h8)
  have h10 := p10 (transport (r378_1152L10 j) (r378_1152R10 j) h9)
  exact transport (r378_1152L11 j) (r378_1152R11 j) h10

theorem r762_1152L0 (j : Nat) :
    Path (X (762+1152*j)) 7 (485+729*j) 3 304
      "EEEEOOO" := by
  have book : Path 2288 7 485 3 304
      "EEEEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (762+1152*j)=2288+3456*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r762_1152R0 (j : Nat) :
    Path (X (4066+6144*j)) 11 (485+729*j) 4 5080
      "EEEOEEEEOOO" := by
  have book : Path 12200 11 485 4 5080
      "EEEOEEEEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (4066+6144*j)=12200+18432*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r762_1152L1 (j : Nat) :
    Path (Y (4066+6144*j)) 11 (13031+19683*j) 5 5602
      "EOEEEEOOEOO" := by
  have book : Path 109802 11 13031 5 5602
      "EOEEEEOOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (4066+6144*j)=109802+165888*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r762_1152R1 (j : Nat) :
    Path (X (1524+2304*j)) 8 (13031+19683*j) 6 1490
      "EOOOOEOO" := by
  have book : Path 4574 8 13031 6 1490
      "EOOOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (1524+2304*j)=4574+6912*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r762_1152L2 (j : Nat) :
    Path (Y (1524+2304*j)) 8 (1448+2187*j) 2 176
      "EEEEOEEO" := by
  have book : Path 41168 8 1448 2 176
      "EEEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1524+2304*j)=41168+62208*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r762_1152R2 (j : Nat) :
    Path (X (1522+2304*j)) 8 (1448+2187*j) 4 680
      "EEEOOEOO" := by
  have book : Path 4568 8 1448 4 680
      "EEEOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (1522+2304*j)=4568+6912*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r762_1152L3 (j : Nat) :
    Path (Y (1522+2304*j)) 8 (4337+6561*j) 3 194
      "EOEEOEEO" := by
  have book : Path 41114 8 4337 3 194
      "EOEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1522+2304*j)=41114+62208*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r762_1152R3 (j : Nat) :
    Path (X (16236+24576*j)) 13 (4337+6561*j) 6 19114
      "EOOEEEEOEOEOO" := by
  have book : Path 48710 13 4337 6 19114
      "EOOEEEEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (16236+24576*j)=48710+73728*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r762_1152L4 (j : Nat) :
    Path (Y (16236+24576*j)) 13 (39014+59049*j) 6 14920
      "EEEOOOOEEEEOO" := by
  have book : Path 438392 13 39014 6 14920
      "EEEOOOOEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (16236+24576*j)=438392+663552*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r762_1152R4 (j : Nat) :
    Path (X (292258+442368*j)) 14 (39014+59049*j) 6 35672
      "EEEOEEOOEOEEOO" := by
  have book : Path 876776 14 39014 6 35672
      "EEEOEEOOEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (292258+442368*j)=876776+1327104*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r762_1152L5 (j : Nat) :
    Path (Y (292258+442368*j)) 14 (13004+19683*j) 3 914
      "EOEEEEEOEOEEEE" := by
  have book : Path 7890986 14 13004 3 914
      "EOEEEEEOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (292258+442368*j)=7890986+11943936*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r762_1152R5 (j : Nat) :
    Path (X (389602+589824*j)) 16 (13004+19683*j) 6 169112
      "EEEOEEEEOEOEOEOO" := by
  have book : Path 1168808 16 13004 6 169112
      "EEEOEEEEOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (389602+589824*j)=1168808+1769472*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r762_1152L6 (j : Nat) :
    Path (Y (389602+589824*j)) 16 (39005+59049*j) 5 48098
      "EOEEEEOOEEEEOEEO" := by
  have book : Path 10519274 16 39005 5 48098
      "EOEEEEOOEEEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (389602+589824*j)=10519274+15925248*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r762_1152R6 (j : Nat) :
    Path (X (64929+98304*j)) 15 (39005+59049*j) 8 105211
      "OEEEOOEOEOEOEOO" := by
  have book : Path 194789 15 39005 8 105211
      "OEEEOOEOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (64929+98304*j)=194789+294912*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r762_1152L7 (j : Nat) :
    Path (Y (64929+98304*j)) 15 (39002+59049*j) 6 5449
      "OOOOEEEEOEEEOEE" := by
  have book : Path 1753103 15 39002 6 5449
      "OOOOEEEEOEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (64929+98304*j)=1753103+2654208*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r762_1152R7 (j : Nat) :
    Path (X (92448+139968*j)) 6 (39002+59049*j) 2 14
      "EOEOEE" := by
  have book : Path 277346 6 39002 2 14
      "EOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (92448+139968*j)=277346+419904*j by
    unfold X; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r762_1152L8 (j : Nat) :
    Path (Y (92448+139968*j)) 6 (351017+531441*j) 2 44
      "EEOEEO" := by
  have book : Path 2496116 6 351017 2 44
      "EEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (92448+139968*j)=2496116+3779136*j by
    unfold Y; omega]
  exact liftAffine (z:=59049) book (by decide) (by decide) j

theorem r762_1152R8 (j : Nat) :
    Path (X (259716+393216*j)) 17 (351017+531441*j) 10 471874
      "EOOOEOEOEOEOEOEOO" := by
  have book : Path 779150 17 351017 10 471874
      "EOOOEOEOEOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (259716+393216*j)=779150+1179648*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r762_1152L9 (j : Nat) :
    Path (Y (259716+393216*j)) 17 (161+243*j) 1 65536
      "EEEEEEEEEEEEEEEEO" := by
  have book : Path 7012352 17 161 1 65536
      "EEEEEEEEEEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (259716+393216*j)=7012352+10616832*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r762_1152R9 (j : Nat) :
    Path (X (4069+6144*j)) 11 (161+243*j) 3 85
      "OEOEEEOEEEE" := by
  have book : Path 12209 11 161 3 85
      "OEOEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (4069+6144*j)=12209+18432*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r762_1152L10 (j : Nat) :
    Path (Y (4069+6144*j)) 11 (4346+6561*j) 4 85
      "OOEOOEEEEEE" := by
  have book : Path 109883 11 4346 4 85
      "OOEOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (4069+6144*j)=109883+165888*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r762_1152R10 (j : Nat) :
    Path (X (3432+5184*j)) 6 (4346+6561*j) 3 98
      "EOEEOO" := by
  have book : Path 10298 6 4346 3 98
      "EOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (3432+5184*j)=10298+15552*j by
    unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r762_1152L11 (j : Nat) :
    Path (Y (3432+5184*j)) 6 (13034+19683*j) 2 20
      "EEOOEE" := by
  have book : Path 92684 6 13034 2 20
      "EEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3432+5184*j)=92684+139968*j by
    unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r762_1152R11 (j : Nat) :
    Path (Y (762+1152*j)) 7 (13034+19683*j) 4 238
      "EOEOOEO" := by
  have book : Path 20594 7 13034 4 238
      "EOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (762+1152*j)=20594+31104*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem transfer762_1152 (clean : CleanOdd) (j : Nat) :
    Transfer (762+1152*j) := by
  have p0 : Transfer (4066+6144*j) := by
    have eq : 4066+6144*j=34+192*(21+32*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (21+32*j)
  have p1 : Transfer (1524+2304*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p2 : Transfer (1522+2304*j) := by
    have eq : 1522+2304*j=82+288*(5+8*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer82_288 clean (5+8*j)
  have p3 : Transfer (16236+24576*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p4 : Transfer (292258+442368*j) := by
    have eq : 292258+442368*j=34+192*(1522+2304*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (1522+2304*j)
  have p5 : Transfer (389602+589824*j) := by
    have eq : 389602+589824*j=34+192*(2029+3072*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (2029+3072*j)
  have p6 : Transfer (64929+98304*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p7 : Transfer (92448+139968*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p8 : Transfer (259716+393216*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p9 : Transfer (4069+6144*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p10 : Transfer (3432+5184*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  intro hx
  have h0 := p0 (transport (r762_1152L0 j) (r762_1152R0 j) hx)
  have h1 := p1 (transport (r762_1152L1 j) (r762_1152R1 j) h0)
  have h2 := p2 (transport (r762_1152L2 j) (r762_1152R2 j) h1)
  have h3 := p3 (transport (r762_1152L3 j) (r762_1152R3 j) h2)
  have h4 := p4 (transport (r762_1152L4 j) (r762_1152R4 j) h3)
  have h5 := p5 (transport (r762_1152L5 j) (r762_1152R5 j) h4)
  have h6 := p6 (transport (r762_1152L6 j) (r762_1152R6 j) h5)
  have h7 := p7 (transport (r762_1152L7 j) (r762_1152R7 j) h6)
  have h8 := p8 (transport (r762_1152L8 j) (r762_1152R8 j) h7)
  have h9 := p9 (transport (r762_1152L9 j) (r762_1152R9 j) h8)
  have h10 := p10 (transport (r762_1152L10 j) (r762_1152R10 j) h9)
  exact transport (r762_1152L11 j) (r762_1152R11 j) h10

theorem r1146_1152L0 (j : Nat) :
    Path (X (1146+1152*j)) 7 (728+729*j) 3 304
      "EEEEOOO" := by
  have book : Path 3440 7 728 3 304
      "EEEEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (1146+1152*j)=3440+3456*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1146_1152R0 (j : Nat) :
    Path (X (2296+2304*j)) 8 (728+729*j) 3 338
      "EOEEEEOO" := by
  have book : Path 6890 8 728 3 338
      "EOEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (2296+2304*j)=6890+6912*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1146_1152L1 (j : Nat) :
    Path (Y (2296+2304*j)) 8 (19622+19683*j) 4 260
      "EEOOOOEE" := by
  have book : Path 62012 8 19622 4 260
      "EEOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2296+2304*j)=62012+62208*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1146_1152R1 (j : Nat) :
    Path (X (3444+3456*j)) 7 (19622+19683*j) 5 454
      "EOOOOEO" := by
  have book : Path 10334 7 19622 5 454
      "EOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (3444+3456*j)=10334+10368*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1146_1152L2 (j : Nat) :
    Path (Y (3444+3456*j)) 7 (2180+2187*j) 1 16
      "EEEEOEE" := by
  have book : Path 93008 7 2180 1 16
      "EEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3444+3456*j)=93008+93312*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1146_1152R2 (j : Nat) :
    Path (X (9178+9216*j)) 10 (2180+2187*j) 4 1904
      "EEEEOEOOEO" := by
  have book : Path 27536 10 2180 4 1904
      "EEEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (9178+9216*j)=27536+27648*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1146_1152L3 (j : Nat) :
    Path (Y (9178+9216*j)) 10 (58811+59049*j) 5 746
      "EOEOOOEOEE" := by
  have book : Path 247826 10 58811 5 746
      "EOEOOOEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (9178+9216*j)=247826+248832*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1146_1152R3 (j : Nat) :
    Path (X (61956+62208*j)) 8 (58811+59049*j) 4 146
      "EOOOEOEE" := by
  have book : Path 185870 8 58811 4 146
      "EOOOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (61956+62208*j)=185870+186624*j by
    unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1146_1152L4 (j : Nat) :
    Path (Y (61956+62208*j)) 8 (19604+19683*j) 1 128
      "EEEEEEEO" := by
  have book : Path 1672832 8 19604 1 128
      "EEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (61956+62208*j)=1672832+1679616*j by
    unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r1146_1152R4 (j : Nat) :
    Path (X (73426+73728*j)) 13 (19604+19683*j) 6 11848
      "EEEOOOOEEEOEO" := by
  have book : Path 220280 13 19604 6 11848
      "EEEOOOOEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (73426+73728*j)=220280+221184*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1146_1152L5 (j : Nat) :
    Path (Y (73426+73728*j)) 13 (58808+59049*j) 5 2290
      "EOEEOOEOEEOEE" := by
  have book : Path 1982522 13 58808 5 2290
      "EOEEOOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (73426+73728*j)=1982522+1990656*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1146_1152R5 (j : Nat) :
    Path (X (48949+49152*j)) 14 (58808+59049*j) 8 33983
      "OEOEOOEOEOEOEO" := by
  have book : Path 146849 14 58808 8 33983
      "OEOEOOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (48949+49152*j)=146849+147456*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1146_1152L6 (j : Nat) :
    Path (Y (48949+49152*j)) 14 (529256+531441*j) 8 30581
      "OOEOEOEOEOEOEO" := by
  have book : Path 1321643 14 529256 8 30581
      "OOEOEOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (48949+49152*j)=1321643+1327104*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1146_1152R6 (j : Nat) :
    Path (X (391597+393216*j)) 17 (529256+531441*j) 10 290575
      "OEOOOEOEOEOEOEOEO" := by
  have book : Path 1174793 17 529256 10 290575
      "OEOOOEOEOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (391597+393216*j)=1174793+1179648*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1146_1152L7 (j : Nat) :
    Path (Y (391597+393216*j)) 17 (1157478497+1162261467*j) 15 33349711
      "OOEEOOOOOOOOOOOOO" := by
  have book : Path 10573139 17 1157478497 15 33349711
      "OOEEOOOOOOOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (391597+393216*j)=10573139+10616832*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1146_1152R7 (j : Nat) :
    Path (X (3853909989+3869835264*j)) 16 (1157478497+1162261467*j) 8 452783
      "OEOEEEOEEEEOOOOO" := by
  have book : Path 11561729969 16 1157478497 8 452783
      "OEOEEEOEEEEOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (3853909989+3869835264*j)=11561729969+11609505792*j by
    unfold X; omega]
  exact liftAffine (z:=177147) book (by decide) (by decide) j

theorem r1146_1152L8 (j : Nat) :
    Path (Y (3853909989+3869835264*j)) 16 (1157478491+1162261467*j) 6 58109
      "OOEOOEEEEEEEEOEO" := by
  have book : Path 104055569723 16 1157478491 6 58109
      "OOEOOEEEEEEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (3853909989+3869835264*j)=104055569723+104485552128*j by
    unfold Y; omega]
  exact liftAffine (z:=1594323) book (by decide) (by decide) j

theorem r1146_1152R8 (j : Nat) :
    Path (X (541956091+544195584*j)) 10 (1157478491+1162261467*j) 6 2309
      "OOEEOEOOEO" := by
  have book : Path 1625868275 10 1157478491 6 2309
      "OOEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (541956091+544195584*j)=1625868275+1632586752*j by
    unfold X; omega]
  exact liftAffine (z:=1594323) book (by decide) (by decide) j

theorem r1146_1152L9 (j : Nat) :
    Path (Y (541956091+544195584*j)) 10 (128608721+129140163*j) 2 11
      "OEEOEEEEEE" := by
  have book : Path 14632814477 10 128608721 2 11
      "OEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (541956091+544195584*j)=14632814477+14693280768*j by
    unfold Y; omega]
  exact liftAffine (z:=14348907) book (by decide) (by decide) j

theorem r1146_1152R9 (j : Nat) :
    Path (X (7929850+7962624*j)) 15 (128608721+129140163*j) 11 2801584
      "EEEEOOOOOOOOOOO" := by
  have book : Path 23789552 15 128608721 11 2801584
      "EEEEOOOOOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (7929850+7962624*j)=23789552+23887872*j by
    unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1146_1152L10 (j : Nat) :
    Path (Y (7929850+7962624*j)) 15 (1587761+1594323*j) 5 1738
      "EOEOOEOEEEOEEEE" := by
  have book : Path 214105970 15 1587761 5 1738
      "EOEOOEOEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (7929850+7962624*j)=214105970+214990848*j by
    unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r1146_1152R10 (j : Nat) :
    Path (X (97897+98304*j)) 15 (1587761+1594323*j) 11 918577
      "OEEOOOEEOOOOOOO" := by
  have book : Path 293693 15 1587761 11 918577
      "OEEOOOEEOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (97897+98304*j)=293693+294912*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1146_1152L11 (j : Nat) :
    Path (Y (97897+98304*j)) 15 (58805+59049*j) 6 1009
      "OOOEOOEEOEEEEEE" := by
  have book : Path 2643239 15 58805 6 1009
      "OOOEOOEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (97897+98304*j)=2643239+2654208*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1146_1152R11 (j : Nat) :
    Path (X (5286360+5308416*j)) 16 (58805+59049*j) 5 87554
      "EOEEEOEEEOEEEEOO" := by
  have book : Path 15859082 16 58805 5 87554
      "EOEEEOEEEOEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (5286360+5308416*j)=15859082+15925248*j by
    unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1146_1152L12 (j : Nat) :
    Path (Y (5286360+5308416*j)) 16 (176411+177147*j) 4 356
      "EEOOOEEOEEEEEEEE" := by
  have book : Path 142731740 16 176411 4 356
      "EEOOOEEOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (5286360+5308416*j)=142731740+143327232*j by
    unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r1146_1152R12 (j : Nat) :
    Path (X (1174732+1179648*j)) 17 (176411+177147*j) 8 279514
      "EOOEEOEEOEEOEOOEO" := by
  have book : Path 3524198 17 176411 8 279514
      "EOOEEOEEOEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1174732+1179648*j)=3524198+3538944*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1146_1152L13 (j : Nat) :
    Path (Y (1174732+1179648*j)) 17 (19601+19683*j) 4 1768
      "EEEOOEEOEEOEEEEEE" := by
  have book : Path 31717784 17 19601 4 1768
      "EEEOOEEOEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1174732+1179648*j)=31717784+31850496*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1146_1152R13 (j : Nat) :
    Path (X (12232+12288*j)) 12 (19601+19683*j) 7 27170
      "EOEEOEOEOOOO" := by
  have book : Path 36698 12 19601 7 27170
      "EOEEOEOEOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (12232+12288*j)=36698+36864*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1146_1152L14 (j : Nat) :
    Path (Y (12232+12288*j)) 12 (19595+19683*j) 5 2108
      "EEOOEOEEOOEE" := by
  have book : Path 330284 12 19595 5 2108
      "EEOOEOEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (12232+12288*j)=330284+331776*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1146_1152R14 (j : Nat) :
    Path (Y (1146+1152*j)) 7 (19595+19683*j) 4 238
      "EOEOOEO" := by
  have book : Path 30962 7 19595 4 238
      "EOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1146+1152*j)=30962+31104*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem transfer1146_1152 (clean : CleanOdd) (j : Nat) :
    Transfer (1146+1152*j) := by
  have p0 : Transfer (2296+2304*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p1 : Transfer (3444+3456*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p2 : Transfer (9178+9216*j) := by
    have eq : 9178+9216*j=250+288*(31+32*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer250_288 clean (31+32*j)
  have p3 : Transfer (61956+62208*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p4 : Transfer (73426+73728*j) := by
    have eq : 73426+73728*j=274+288*(254+256*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer274_288 clean (254+256*j)
  have p5 : Transfer (48949+49152*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p6 : Transfer (391597+393216*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p7 : Transfer (3853909989+3869835264*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p8 : Transfer (541956091+544195584*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p9 : Transfer (7929850+7962624*j) := by
    have eq : 7929850+7962624*j=58+288*(27534+27648*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer58_288 clean (27534+27648*j)
  have p10 : Transfer (97897+98304*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p11 : Transfer (5286360+5308416*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p12 : Transfer (1174732+1179648*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p13 : Transfer (12232+12288*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  intro hx
  have h0 := p0 (transport (r1146_1152L0 j) (r1146_1152R0 j) hx)
  have h1 := p1 (transport (r1146_1152L1 j) (r1146_1152R1 j) h0)
  have h2 := p2 (transport (r1146_1152L2 j) (r1146_1152R2 j) h1)
  have h3 := p3 (transport (r1146_1152L3 j) (r1146_1152R3 j) h2)
  have h4 := p4 (transport (r1146_1152L4 j) (r1146_1152R4 j) h3)
  have h5 := p5 (transport (r1146_1152L5 j) (r1146_1152R5 j) h4)
  have h6 := p6 (transport (r1146_1152L6 j) (r1146_1152R6 j) h5)
  have h7 := p7 (transport (r1146_1152L7 j) (r1146_1152R7 j) h6)
  have h8 := p8 (transport (r1146_1152L8 j) (r1146_1152R8 j) h7)
  have h9 := p9 (transport (r1146_1152L9 j) (r1146_1152R9 j) h8)
  have h10 := p10 (transport (r1146_1152L10 j) (r1146_1152R10 j) h9)
  have h11 := p11 (transport (r1146_1152L11 j) (r1146_1152R11 j) h10)
  have h12 := p12 (transport (r1146_1152L12 j) (r1146_1152R12 j) h11)
  have h13 := p13 (transport (r1146_1152L13 j) (r1146_1152R13 j) h12)
  exact transport (r1146_1152L14 j) (r1146_1152R14 j) h13

end Base0Q12H3EvenRank2S2
