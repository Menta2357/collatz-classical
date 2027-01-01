import Base0Q12H3EvenRank2S7

namespace Base0Q12H3EvenRank2S8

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

theorem r8874_24576L0 (j : Nat) :
    Path (X (8874+24576*j)) 13 (10+27*j) 1 2048
      "EEEEEEEEEEEOE" := by
  have book : Path 26624 13 10 1 2048
      "EEEEEEEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (8874+24576*j)=26624+73728*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r8874_24576R0 (j : Nat) :
    Path (X (2218+6144*j)) 11 (10+27*j) 1 512
      "EEEEEEEEEOE" := by
  have book : Path 6656 11 10 1 512
      "EEEEEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (2218+6144*j)=6656+18432*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r8874_24576L1 (j : Nat) :
    Path (Y (2218+6144*j)) 11 (7109+19683*j) 5 2074
      "EOEOEOEOEEO" := by
  have book : Path 59906 11 7109 5 2074
      "EOEOEOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (2218+6144*j)=59906+165888*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r8874_24576R1 (j : Nat) :
    Path (X (35499+98304*j)) 15 (7109+19683*j) 7 34399
      "OOEEEOEOEOEOEEO" := by
  have book : Path 106499 15 7109 7 34399
      "OOEEEOEOEOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (35499+98304*j)=106499+294912*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r8874_24576L2 (j : Nat) :
    Path (Y (35499+98304*j)) 15 (7108+19683*j) 5 1145
      "OEEOOEOEEOEEEEE" := by
  have book : Path 958493 15 7108 5 1145
      "OEEOOEOEEOEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (35499+98304*j)=958493+2654208*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r8874_24576R2 (j : Nat) :
    Path (Y (8874+24576*j)) 13 (7108+19683*j) 5 1562
      "EOEOEOEOEOEEE" := by
  have book : Path 239618 13 7108 5 1562
      "EOEOEOEOEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (8874+24576*j)=239618+663552*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem transfer8874_24576 (clean : CleanOdd) (j : Nat) :
    Transfer (8874+24576*j) := by
  have p0 : Transfer (2218+6144*j) := by
    have eq : 2218+6144*j=2218+6144*(0+1*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S6.transfer2218_6144 clean (0+1*j)
  have p1 : Transfer (35499+98304*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  intro hx
  have h0 := p0 (transport (r8874_24576L0 j) (r8874_24576R0 j) hx)
  have h1 := p1 (transport (r8874_24576L1 j) (r8874_24576R1 j) h0)
  exact transport (r8874_24576L2 j) (r8874_24576R2 j) h1

theorem r15018_24576L0 (j : Nat) :
    Path (X (15018+24576*j)) 13 (17+27*j) 1 4096
      "EEEEEEEEEEEEO" := by
  have book : Path 45056 13 17 1 4096
      "EEEEEEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (15018+24576*j)=45056+73728*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r15018_24576R0 (j : Nat) :
    Path (X (3754+6144*j)) 11 (17+27*j) 1 1024
      "EEEEEEEEEEO" := by
  have book : Path 11264 11 17 1 1024
      "EEEEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (3754+6144*j)=11264+18432*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r15018_24576L1 (j : Nat) :
    Path (Y (3754+6144*j)) 11 (36089+59049*j) 6 5710
      "EOEOEOEOEOO" := by
  have book : Path 101378 11 36089 6 5710
      "EOEOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (3754+6144*j)=101378+165888*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r15018_24576R1 (j : Nat) :
    Path (X (60075+98304*j)) 15 (36089+59049*j) 8 95005
      "OOEEEOEOEOEOEOO" := by
  have book : Path 180227 15 36089 8 95005
      "OOEEEOEOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (60075+98304*j)=180227+294912*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r15018_24576L2 (j : Nat) :
    Path (Y (60075+98304*j)) 15 (108260+177147*j) 7 51265
      "OEEOOEOEEOEEEOO" := by
  have book : Path 1622045 15 108260 7 51265
      "OEEOOEOEEOEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (60075+98304*j)=1622045+2654208*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r15018_24576R2 (j : Nat) :
    Path (Y (15018+24576*j)) 13 (108260+177147*j) 7 24298
      "EOEOEOEOEOEOO" := by
  have book : Path 405506 13 108260 7 24298
      "EOEOEOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (15018+24576*j)=405506+663552*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem transfer15018_24576 (clean : CleanOdd) (j : Nat) :
    Transfer (15018+24576*j) := by
  have p0 : Transfer (3754+6144*j) := by
    have eq : 3754+6144*j=3754+6144*(0+1*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S6.transfer3754_6144 clean (0+1*j)
  have p1 : Transfer (60075+98304*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  intro hx
  have h0 := p0 (transport (r15018_24576L0 j) (r15018_24576R0 j) hx)
  have h1 := p1 (transport (r15018_24576L1 j) (r15018_24576R1 j) h0)
  exact transport (r15018_24576L2 j) (r15018_24576R2 j) h1

theorem r21162_24576L0 (j : Nat) :
    Path (X (21162+24576*j)) 13 (71+81*j) 2 10240
      "EEEEEEEEEEEOO" := by
  have book : Path 63488 13 71 2 10240
      "EEEEEEEEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (21162+24576*j)=63488+73728*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r21162_24576R0 (j : Nat) :
    Path (X (5290+6144*j)) 11 (71+81*j) 2 2560
      "EEEEEEEEEOO" := by
  have book : Path 15872 11 71 2 2560
      "EEEEEEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (5290+6144*j)=15872+18432*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r21162_24576L1 (j : Nat) :
    Path (Y (5290+6144*j)) 11 (5650+6561*j) 4 350
      "EOEOEOEOEEE" := by
  have book : Path 142850 11 5650 4 350
      "EOEOEOEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (5290+6144*j)=142850+165888*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r21162_24576R1 (j : Nat) :
    Path (X (1523746+1769472*j)) 16 (5650+6561*j) 4 7960
      "EEEOEEOEEEOEOEEE" := by
  have book : Path 4571240 16 5650 4 7960
      "EEEOEEOEEEOEOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (1523746+1769472*j)=4571240+5308416*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r21162_24576L2 (j : Nat) :
    Path (Y (1523746+1769472*j)) 16 (50849+59049*j) 4 5942
      "EOEEEEEEOOEOEEEE" := by
  have book : Path 41141162 16 50849 4 5942
      "EOEEEEEEOOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1523746+1769472*j)=41141162+47775744*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r21162_24576R2 (j : Nat) :
    Path (Y (21162+24576*j)) 13 (50849+59049*j) 6 8782
      "EOEOEOEOEOEEO" := by
  have book : Path 571394 13 50849 6 8782
      "EOEOEOEOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (21162+24576*j)=571394+663552*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem transfer21162_24576 (clean : CleanOdd) (j : Nat) :
    Transfer (21162+24576*j) := by
  have p0 : Transfer (5290+6144*j) := by
    have eq : 5290+6144*j=5290+6144*(0+1*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S6.transfer5290_6144 clean (0+1*j)
  have p1 : Transfer (1523746+1769472*j) := by
    have eq : 1523746+1769472*j=34+192*(7936+9216*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (7936+9216*j)
  intro hx
  have h0 := p0 (transport (r21162_24576L0 j) (r21162_24576R0 j) hx)
  have h1 := p1 (transport (r21162_24576L1 j) (r21162_24576R1 j) h0)
  exact transport (r21162_24576L2 j) (r21162_24576R2 j) h1

theorem r92842_196608L0 (j : Nat) :
    Path (X (92842+196608*j)) 16 (13+27*j) 1 16384
      "EEEEEEEEEEEEEEOE" := by
  have book : Path 278528 16 13 1 16384
      "EEEEEEEEEEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (92842+196608*j)=278528+589824*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r92842_196608R0 (j : Nat) :
    Path (X (5802+12288*j)) 12 (13+27*j) 1 1024
      "EEEEEEEEEEOE" := by
  have book : Path 17408 12 13 1 1024
      "EEEEEEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (5802+12288*j)=17408+36864*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r92842_196608L1 (j : Nat) :
    Path (Y (5802+12288*j)) 12 (27886+59049*j) 6 5710
      "EOEOEOEOEOOE" := by
  have book : Path 156674 12 27886 6 5710
      "EOEOEOEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (5802+12288*j)=156674+331776*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r92842_196608R1 (j : Nat) :
    Path (X (29376+62208*j)) 8 (27886+59049*j) 4 286
      "EOEOEOOE" := by
  have book : Path 88130 8 27886 4 286
      "EOEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (29376+62208*j)=88130+186624*j by
    unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r92842_196608L2 (j : Nat) :
    Path (Y (29376+62208*j)) 8 (9295+19683*j) 1 4
      "EEOEEEEE" := by
  have book : Path 793172 8 9295 1 4
      "EEOEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (29376+62208*j)=793172+1679616*j by
    unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r92842_196608R2 (j : Nat) :
    Path (X (557058+1179648*j)) 17 (9295+19683*j) 6 26936
      "EEEOEOEOEOEOEOEEE" := by
  have book : Path 1671176 17 9295 6 26936
      "EEEOEOEOEOEOEOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (557058+1179648*j)=1671176+3538944*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r92842_196608L3 (j : Nat) :
    Path (Y (557058+1179648*j)) 17 (250960+531441*j) 7 67538
      "EOEEEOOOEOEEOEEOE" := by
  have book : Path 15040586 17 250960 7 67538
      "EOEEEOOOEOEEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (557058+1179648*j)=15040586+31850496*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r92842_196608R3 (j : Nat) :
    Path (Y (92842+196608*j)) 16 (250960+531441*j) 8 101566
      "EOEOEOEOEOEOEOOE" := by
  have book : Path 2506754 16 250960 8 101566
      "EOEOEOEOEOEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (92842+196608*j)=2506754+5308416*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem transfer92842_196608 (clean : CleanOdd) (j : Nat) :
    Transfer (92842+196608*j) := by
  have p0 : Transfer (5802+12288*j) := by
    have eq : 5802+12288*j=5802+6144*(0+2*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S7.transfer5802_6144 clean (0+2*j)
  have p1 : Transfer (29376+62208*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p2 : Transfer (557058+1179648*j) := by
    have eq : 557058+1179648*j=66+96*(5802+12288*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (5802+12288*j)
  intro hx
  have h0 := p0 (transport (r92842_196608L0 j) (r92842_196608R0 j) hx)
  have h1 := p1 (transport (r92842_196608L1 j) (r92842_196608R1 j) h0)
  have h2 := p2 (transport (r92842_196608L2 j) (r92842_196608R2 j) h1)
  exact transport (r92842_196608L3 j) (r92842_196608R3 j) h2

theorem r191146_196608L0 (j : Nat) :
    Path (X (191146+196608*j)) 16 (80+81*j) 2 81920
      "EEEEEEEEEEEEEEOO" := by
  have book : Path 573440 16 80 2 81920
      "EEEEEEEEEEEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (191146+196608*j)=573440+589824*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r191146_196608R0 (j : Nat) :
    Path (X (11946+12288*j)) 12 (80+81*j) 2 5120
      "EEEEEEEEEEOO" := by
  have book : Path 35840 12 80 2 5120
      "EEEEEEEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (11946+12288*j)=35840+36864*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r191146_196608L1 (j : Nat) :
    Path (Y (11946+12288*j)) 12 (172232+177147*j) 7 19178
      "EOEOEOEOEOOO" := by
  have book : Path 322562 12 172232 7 19178
      "EOEOEOEOEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (11946+12288*j)=322562+331776*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r191146_196608R1 (j : Nat) :
    Path (X (60480+62208*j)) 8 (172232+177147*j) 5 986
      "EOEOEOOO" := by
  have book : Path 181442 8 172232 5 986
      "EOEOEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (60480+62208*j)=181442+186624*j by
    unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r191146_196608L2 (j : Nat) :
    Path (Y (60480+62208*j)) 8 (57410+59049*j) 2 140
      "EEOEEEEO" := by
  have book : Path 1632980 8 57410 2 140
      "EEOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (60480+62208*j)=1632980+1679616*j by
    unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r191146_196608R2 (j : Nat) :
    Path (X (1146882+1179648*j)) 17 (57410+59049*j) 7 146344
      "EEEOEOEOEOEOEOEEO" := by
  have book : Path 3440648 17 57410 7 146344
      "EEEOEOEOEOEOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (1146882+1179648*j)=3440648+3538944*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r191146_196608L3 (j : Nat) :
    Path (Y (1146882+1179648*j)) 17 (1550042+1594323*j) 8 268150
      "EOEEEOOOEOEEOEEOO" := by
  have book : Path 30965834 17 1550042 8 268150
      "EOEEEOOOEOEEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (1146882+1179648*j)=30965834+31850496*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r191146_196608R3 (j : Nat) :
    Path (Y (191146+196608*j)) 16 (1550042+1594323*j) 9 337466
      "EOEOEOEOEOEOEOOO" := by
  have book : Path 5160962 16 1550042 9 337466
      "EOEOEOEOEOEOEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (191146+196608*j)=5160962+5308416*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem transfer191146_196608 (clean : CleanOdd) (j : Nat) :
    Transfer (191146+196608*j) := by
  have p0 : Transfer (11946+12288*j) := by
    have eq : 11946+12288*j=5802+6144*(1+2*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S7.transfer5802_6144 clean (1+2*j)
  have p1 : Transfer (60480+62208*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p2 : Transfer (1146882+1179648*j) := by
    have eq : 1146882+1179648*j=66+96*(11946+12288*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (11946+12288*j)
  intro hx
  have h0 := p0 (transport (r191146_196608L0 j) (r191146_196608R0 j) hx)
  have h1 := p1 (transport (r191146_196608L1 j) (r191146_196608R1 j) h0)
  have h2 := p2 (transport (r191146_196608L2 j) (r191146_196608R2 j) h1)
  exact transport (r191146_196608L3 j) (r191146_196608R3 j) h2

end Base0Q12H3EvenRank2S8
