import Base0Q12H3EvenRank2S6

namespace Base0Q12H3EvenRank2S7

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

theorem r1194_3072L0 (j : Nat) :
    Path (X (1194+3072*j)) 10 (11+27*j) 1 512
      "EEEEEEEEEO" := by
  have book : Path 3584 10 11 1 512
      "EEEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (1194+3072*j)=3584+9216*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1194_3072R0 (j : Nat) :
    Path (X (298+768*j)) 8 (11+27*j) 1 128
      "EEEEEEEO" := by
  have book : Path 896 8 11 1 128
      "EEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (298+768*j)=896+2304*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1194_3072L1 (j : Nat) :
    Path (Y (298+768*j)) 8 (851+2187*j) 3 74
      "EOEOEOEE" := by
  have book : Path 8066 8 851 3 74
      "EOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (298+768*j)=8066+20736*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1194_3072R1 (j : Nat) :
    Path (X (2389+6144*j)) 11 (851+2187*j) 5 781
      "OEOEOEOEOEE" := by
  have book : Path 7169 11 851 5 781
      "OEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (2389+6144*j)=7169+18432*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1194_3072L2 (j : Nat) :
    Path (Y (2389+6144*j)) 11 (2552+6561*j) 4 133
      "OOEOEEOEEEE" := by
  have book : Path 64523 11 2552 4 133
      "OOEOEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2389+6144*j)=64523+165888*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1194_3072R2 (j : Nat) :
    Path (Y (1194+3072*j)) 10 (2552+6561*j) 4 350
      "EOEOEOEOEE" := by
  have book : Path 32258 10 2552 4 350
      "EOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1194+3072*j)=32258+82944*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem transfer1194_3072 (clean : CleanOdd) (j : Nat) :
    Transfer (1194+3072*j) := by
  have p0 : Transfer (298+768*j) := by
    by_cases hr0 : j%3=0
    ·
      have eq : 298+768*j=298+2304*(0+1*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S3.transfer298_2304 clean (0+1*(j/3))
    by_cases hr1 : j%3=1
    ·
      have eq : 298+768*j=1066+2304*(0+1*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S3.transfer1066_2304 clean (0+1*(j/3))
    by_cases hr2 : j%3=2
    ·
      have eq : 298+768*j=1834+2304*(0+1*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S3.transfer1834_2304 clean (0+1*(j/3))
    · have bound : j%3<3 := Nat.mod_lt _ (by decide)
      omega
  have p1 : Transfer (2389+6144*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  intro hx
  have h0 := p0 (transport (r1194_3072L0 j) (r1194_3072R0 j) hx)
  have h1 := p1 (transport (r1194_3072L1 j) (r1194_3072R1 j) h0)
  exact transport (r1194_3072L2 j) (r1194_3072R2 j) h1

theorem r5802_6144L0 (j : Nat) :
    Path (X (5802+6144*j)) 11 (26+27*j) 1 1024
      "EEEEEEEEEEO" := by
  have book : Path 17408 11 26 1 1024
      "EEEEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (5802+6144*j)=17408+18432*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r5802_6144R0 (j : Nat) :
    Path (X (1450+1536*j)) 9 (26+27*j) 1 256
      "EEEEEEEEO" := by
  have book : Path 4352 9 26 1 256
      "EEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (1450+1536*j)=4352+4608*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r5802_6144L1 (j : Nat) :
    Path (Y (1450+1536*j)) 9 (18593+19683*j) 5 1306
      "EOEOEOEOO" := by
  have book : Path 39170 9 18593 5 1306
      "EOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (1450+1536*j)=39170+41472*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r5802_6144R1 (j : Nat) :
    Path (X (23211+24576*j)) 13 (18593+19683*j) 7 22111
      "OOEEEOEOEOEOO" := by
  have book : Path 69635 13 18593 7 22111
      "OOEEEOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (23211+24576*j)=69635+73728*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r5802_6144L2 (j : Nat) :
    Path (Y (23211+24576*j)) 13 (55772+59049*j) 6 7531
      "OEEOOEOEEOEEO" := by
  have book : Path 626717 13 55772 6 7531
      "OEEOOEOEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (23211+24576*j)=626717+663552*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r5802_6144R2 (j : Nat) :
    Path (Y (5802+6144*j)) 11 (55772+59049*j) 6 5710
      "EOEOEOEOEOO" := by
  have book : Path 156674 11 55772 6 5710
      "EOEOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (5802+6144*j)=156674+165888*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem transfer5802_6144 (clean : CleanOdd) (j : Nat) :
    Transfer (5802+6144*j) := by
  have p0 : Transfer (1450+1536*j) := by
    have eq : 1450+1536*j=1450+1536*(0+1*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S4.transfer1450_1536 clean (0+1*j)
  have p1 : Transfer (23211+24576*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  intro hx
  have h0 := p0 (transport (r5802_6144L0 j) (r5802_6144R0 j) hx)
  have h1 := p1 (transport (r5802_6144L1 j) (r5802_6144R1 j) h0)
  exact transport (r5802_6144L2 j) (r5802_6144R2 j) h1

theorem r6826_24576L0 (j : Nat) :
    Path (X (6826+24576*j)) 13 (8+27*j) 1 4096
      "EEEEEEEEEEEEO" := by
  have book : Path 20480 13 8 1 4096
      "EEEEEEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (6826+24576*j)=20480+73728*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r6826_24576R0 (j : Nat) :
    Path (X (426+1536*j)) 9 (8+27*j) 1 256
      "EEEEEEEEO" := by
  have book : Path 1280 9 8 1 256
      "EEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (426+1536*j)=1280+4608*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r6826_24576L1 (j : Nat) :
    Path (Y (426+1536*j)) 9 (5471+19683*j) 5 1306
      "EOEOEOEOO" := by
  have book : Path 11522 9 5471 5 1306
      "EOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (426+1536*j)=11522+41472*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r6826_24576R1 (j : Nat) :
    Path (X (2880+10368*j)) 7 (5471+19683*j) 4 286
      "EOEOEOO" := by
  have book : Path 8642 7 5471 4 286
      "EOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (2880+10368*j)=8642+31104*j by
    unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r6826_24576L2 (j : Nat) :
    Path (Y (2880+10368*j)) 7 (1823+6561*j) 1 4
      "EEOEEEE" := by
  have book : Path 77780 7 1823 1 4
      "EEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2880+10368*j)=77780+279936*j by
    unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r6826_24576R2 (j : Nat) :
    Path (X (54616+196608*j)) 16 (1823+6561*j) 6 25478
      "EOEEEOEOEOEOEOEE" := by
  have book : Path 163850 16 1823 6 25478
      "EOEEEOEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (54616+196608*j)=163850+589824*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r6826_24576L3 (j : Nat) :
    Path (Y (54616+196608*j)) 16 (5468+19683*j) 5 10412
      "EEOOOEEEEOEEEOEE" := by
  have book : Path 1474652 16 5468 5 10412
      "EEOOOEEEEOEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (54616+196608*j)=1474652+5308416*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r6826_24576R3 (j : Nat) :
    Path (X (12960+46656*j)) 6 (5468+19683*j) 2 14
      "EOEOEE" := by
  have book : Path 38882 6 5468 2 14
      "EOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (12960+46656*j)=38882+139968*j by
    unfold X; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r6826_24576L4 (j : Nat) :
    Path (Y (12960+46656*j)) 6 (49211+177147*j) 2 44
      "EEOEEO" := by
  have book : Path 349940 6 49211 2 44
      "EEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (12960+46656*j)=349940+1259712*j by
    unfold Y; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem r6826_24576R4 (j : Nat) :
    Path (Y (6826+24576*j)) 13 (49211+177147*j) 7 24298
      "EOEOEOEOEOEOO" := by
  have book : Path 184322 13 49211 7 24298
      "EOEOEOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (6826+24576*j)=184322+663552*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem transfer6826_24576 (clean : CleanOdd) (j : Nat) :
    Transfer (6826+24576*j) := by
  have p0 : Transfer (426+1536*j) := by
    by_cases hr0 : j%3=0
    ·
      have eq : 426+1536*j=426+4608*(0+1*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S6.transfer426_4608 clean (0+1*(j/3))
    by_cases hr1 : j%3=1
    ·
      have eq : 426+1536*j=1962+4608*(0+1*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S6.transfer1962_4608 clean (0+1*(j/3))
    by_cases hr2 : j%3=2
    ·
      have eq : 426+1536*j=3498+4608*(0+1*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S6.transfer3498_4608 clean (0+1*(j/3))
    · have bound : j%3<3 := Nat.mod_lt _ (by decide)
      omega
  have p1 : Transfer (2880+10368*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p2 : Transfer (54616+196608*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p3 : Transfer (12960+46656*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  intro hx
  have h0 := p0 (transport (r6826_24576L0 j) (r6826_24576R0 j) hx)
  have h1 := p1 (transport (r6826_24576L1 j) (r6826_24576R1 j) h0)
  have h2 := p2 (transport (r6826_24576L2 j) (r6826_24576R2 j) h1)
  have h3 := p3 (transport (r6826_24576L3 j) (r6826_24576R3 j) h2)
  exact transport (r6826_24576L4 j) (r6826_24576R4 j) h3

theorem r12970_24576L0 (j : Nat) :
    Path (X (12970+24576*j)) 13 (44+81*j) 2 10240
      "EEEEEEEEEEEOO" := by
  have book : Path 38912 13 44 2 10240
      "EEEEEEEEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (12970+24576*j)=38912+73728*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r12970_24576R0 (j : Nat) :
    Path (X (810+1536*j)) 9 (44+81*j) 2 640
      "EEEEEEEOO" := by
  have book : Path 2432 9 44 2 640
      "EEEEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (810+1536*j)=2432+4608*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r12970_24576L1 (j : Nat) :
    Path (Y (810+1536*j)) 9 (3464+6561*j) 4 478
      "EOEOEOEEO" := by
  have book : Path 21890 9 3464 4 478
      "EOEOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (810+1536*j)=21890+41472*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r12970_24576R1 (j : Nat) :
    Path (X (5472+10368*j)) 7 (3464+6561*j) 3 106
      "EOEOEEO" := by
  have book : Path 16418 7 3464 3 106
      "EOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (5472+10368*j)=16418+31104*j by
    unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r12970_24576L2 (j : Nat) :
    Path (Y (5472+10368*j)) 7 (10390+19683*j) 2 44
      "EEOEEOE" := by
  have book : Path 147764 7 10390 2 44
      "EEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (5472+10368*j)=147764+279936*j by
    unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r12970_24576R2 (j : Nat) :
    Path (X (77826+147456*j)) 14 (10390+19683*j) 6 22840
      "EEEOEOEOEOEOOE" := by
  have book : Path 233480 14 10390 6 22840
      "EEEOEOEOEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (77826+147456*j)=233480+442368*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r12970_24576L3 (j : Nat) :
    Path (Y (77826+147456*j)) 14 (31166+59049*j) 5 2498
      "EOEEEOOOEOEEEE" := by
  have book : Path 2101322 14 31166 5 2498
      "EOEEEOOOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (77826+147456*j)=2101322+3981312*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r12970_24576R3 (j : Nat) :
    Path (Y (12970+24576*j)) 13 (31166+59049*j) 6 8782
      "EOEOEOEOEOEEO" := by
  have book : Path 350210 13 31166 6 8782
      "EOEOEOEOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (12970+24576*j)=350210+663552*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem transfer12970_24576 (clean : CleanOdd) (j : Nat) :
    Transfer (12970+24576*j) := by
  have p0 : Transfer (810+1536*j) := by
    by_cases hr0 : j%3=0
    ·
      have eq : 810+1536*j=810+4608*(0+1*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S6.transfer810_4608 clean (0+1*(j/3))
    by_cases hr1 : j%3=1
    ·
      have eq : 810+1536*j=2346+4608*(0+1*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S6.transfer2346_4608 clean (0+1*(j/3))
    by_cases hr2 : j%3=2
    ·
      have eq : 810+1536*j=3882+4608*(0+1*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S6.transfer3882_4608 clean (0+1*(j/3))
    · have bound : j%3<3 := Nat.mod_lt _ (by decide)
      omega
  have p1 : Transfer (5472+10368*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p2 : Transfer (77826+147456*j) := by
    have eq : 77826+147456*j=66+96*(810+1536*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (810+1536*j)
  intro hx
  have h0 := p0 (transport (r12970_24576L0 j) (r12970_24576R0 j) hx)
  have h1 := p1 (transport (r12970_24576L1 j) (r12970_24576R1 j) h0)
  have h2 := p2 (transport (r12970_24576L2 j) (r12970_24576R2 j) h1)
  exact transport (r12970_24576L3 j) (r12970_24576R3 j) h2

theorem r19114_49152L0 (j : Nat) :
    Path (X (19114+49152*j)) 14 (11+27*j) 1 8192
      "EEEEEEEEEEEEEO" := by
  have book : Path 57344 14 11 1 8192
      "EEEEEEEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (19114+49152*j)=57344+147456*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r19114_49152R0 (j : Nat) :
    Path (X (298+768*j)) 8 (11+27*j) 1 128
      "EEEEEEEO" := by
  have book : Path 896 8 11 1 128
      "EEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (298+768*j)=896+2304*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r19114_49152L1 (j : Nat) :
    Path (Y (298+768*j)) 8 (851+2187*j) 3 74
      "EOEOEOEE" := by
  have book : Path 8066 8 851 3 74
      "EOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (298+768*j)=8066+20736*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r19114_49152R1 (j : Nat) :
    Path (X (2016+5184*j)) 6 (851+2187*j) 2 14
      "EOEOEE" := by
  have book : Path 6050 6 851 2 14
      "EOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (2016+5184*j)=6050+15552*j by
    unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r19114_49152L2 (j : Nat) :
    Path (Y (2016+5184*j)) 6 (7658+19683*j) 2 44
      "EEOEEO" := by
  have book : Path 54452 6 7658 2 44
      "EEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (2016+5184*j)=54452+139968*j by
    unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r19114_49152R2 (j : Nat) :
    Path (X (19116+49152*j)) 14 (7658+19683*j) 7 44222
      "EOOEEEOEOEOEOO" := by
  have book : Path 57350 14 7658 7 44222
      "EOOEEEOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (19116+49152*j)=57350+147456*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r19114_49152L3 (j : Nat) :
    Path (Y (19116+49152*j)) 14 (22967+59049*j) 6 16520
      "EEEOOOEOEEOEEO" := by
  have book : Path 516152 14 22967 6 16520
      "EEEOOOEOEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (19116+49152*j)=516152+1327104*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r19114_49152R3 (j : Nat) :
    Path (X (12096+31104*j)) 7 (22967+59049*j) 4 286
      "EOEOEOO" := by
  have book : Path 36290 7 22967 4 286
      "EOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (12096+31104*j)=36290+93312*j by
    unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r19114_49152L4 (j : Nat) :
    Path (Y (12096+31104*j)) 7 (7655+19683*j) 1 4
      "EEOEEEE" := by
  have book : Path 326612 7 7655 1 4
      "EEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (12096+31104*j)=326612+839808*j by
    unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r19114_49152R4 (j : Nat) :
    Path (X (76459+196608*j)) 16 (7655+19683*j) 7 26207
      "OOEEEOEOEOEOEOEE" := by
  have book : Path 229379 16 7655 7 26207
      "OOEEEOEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (76459+196608*j)=229379+589824*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r19114_49152L5 (j : Nat) :
    Path (Y (76459+196608*j)) 16 (22964+59049*j) 6 11627
      "OEEOOEOEEOEEEOEE" := by
  have book : Path 2064413 16 22964 6 11627
      "OEEOOEOEEOEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (76459+196608*j)=2064413+5308416*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r19114_49152R5 (j : Nat) :
    Path (Y (19114+49152*j)) 14 (22964+59049*j) 6 6734
      "EOEOEOEOEOEOEE" := by
  have book : Path 516098 14 22964 6 6734
      "EOEOEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (19114+49152*j)=516098+1327104*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem transfer19114_49152 (clean : CleanOdd) (j : Nat) :
    Transfer (19114+49152*j) := by
  have p0 : Transfer (298+768*j) := by
    by_cases hr0 : j%3=0
    ·
      have eq : 298+768*j=298+2304*(0+1*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S3.transfer298_2304 clean (0+1*(j/3))
    by_cases hr1 : j%3=1
    ·
      have eq : 298+768*j=1066+2304*(0+1*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S3.transfer1066_2304 clean (0+1*(j/3))
    by_cases hr2 : j%3=2
    ·
      have eq : 298+768*j=1834+2304*(0+1*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S3.transfer1834_2304 clean (0+1*(j/3))
    · have bound : j%3<3 := Nat.mod_lt _ (by decide)
      omega
  have p1 : Transfer (2016+5184*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p2 : Transfer (19116+49152*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p3 : Transfer (12096+31104*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p4 : Transfer (76459+196608*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  intro hx
  have h0 := p0 (transport (r19114_49152L0 j) (r19114_49152R0 j) hx)
  have h1 := p1 (transport (r19114_49152L1 j) (r19114_49152R1 j) h0)
  have h2 := p2 (transport (r19114_49152L2 j) (r19114_49152R2 j) h1)
  have h3 := p3 (transport (r19114_49152L3 j) (r19114_49152R3 j) h2)
  have h4 := p4 (transport (r19114_49152L4 j) (r19114_49152R4 j) h3)
  exact transport (r19114_49152L5 j) (r19114_49152R5 j) h4

end Base0Q12H3EvenRank2S7
