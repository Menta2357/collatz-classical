import Base0Q12H3EvenBase96

namespace Base0Q12H3EvenBasesRest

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

theorem r432_864L0 (j : Nat) :
    Path (X (432+864*j)) 5 (1097+2187*j) 3 58
      "EOEOO" := by
  have book : Path 1298 5 1097 3 58
      "EOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (432+864*j)=1298+2592*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r432_864R0 (j : Nat) :
    Path (X (865+1728*j)) 6 (1097+2187*j) 3 89
      "OEEEOO" := by
  have book : Path 2597 6 1097 3 89
      "OEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (865+1728*j)=2597+5184*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r432_864L1 (j : Nat) :
    Path (Y (865+1728*j)) 6 (29585+59049*j) 4 65
      "OOOOEE" := by
  have book : Path 23375 6 29585 4 65
      "OOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (865+1728*j)=23375+46656*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r432_864R1 (j : Nat) :
    Path (X (6925+13824*j)) 9 (29585+59049*j) 6 1087
      "OEOOOOOEE" := by
  have book : Path 20777 9 29585 6 1087
      "OEOOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (6925+13824*j)=20777+41472*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r432_864L2 (j : Nat) :
    Path (Y (6925+13824*j)) 9 (88751+177147*j) 5 727
      "OOEEOEOEO" := by
  have book : Path 186995 9 88751 5 727
      "OOEEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (6925+13824*j)=186995+373248*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r432_864R2 (j : Nat) :
    Path (X (3151960+6291456*j)) 21 (88751+177147*j) 9 4211746
      "EOEEEOEOOEEEEOEOOEOEO" := by
  have book : Path 9455882 21 88751 9 4211746
      "EOEEEOEOOEEEEOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (3151960+6291456*j)=9455882+18874368*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r432_864L3 (j : Nat) :
    Path (Y (3151960+6291456*j)) 21 (3287+6561*j) 4 484
      "EEOOOEEEOEEEEEEEEEEEE" := by
  have book : Path 85102940 21 3287 4 484
      "EEOOOEEEOEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3151960+6291456*j)=85102940+169869312*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r432_864R3 (j : Nat) :
    Path (Y (432+864*j)) 5 (3287+6561*j) 2 28
      "EEOEO" := by
  have book : Path 11684 5 3287 2 28
      "EEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (432+864*j)=11684+23328*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem transfer432_864 (clean : CleanOdd) (j : Nat) :
    Transfer (432+864*j) := by
  have p0 : Transfer (865+1728*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p1 : Transfer (6925+13824*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p2 : Transfer (3151960+6291456*j) := by
    have eq : (3151960+6291456*j)=88+96*(32832+65536*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenStage1.transfer88_96 clean (32832+65536*j) (by intro q h; unfold Base0Corte58Q12.aQ at h; omega)
  intro hx
  have h0 := p0 (transport (r432_864L0 j) (r432_864R0 j) hx)
  have h1 := p1 (transport (r432_864L1 j) (r432_864R1 j) h0)
  have h2 := p2 (transport (r432_864L2 j) (r432_864R2 j) h1)
  exact transport (r432_864L3 j) (r432_864R3 j) h2

theorem r192_1152L0 (j : Nat) :
    Path (X (192+1152*j)) 7 (368+2187*j) 4 286
      "EOEOEOO" := by
  have book : Path 578 7 368 4 286
      "EOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (192+1152*j)=578+3456*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r192_1152R0 (j : Nat) :
    Path (X (385+2304*j)) 8 (368+2187*j) 4 491
      "OEEEOEOO" := by
  have book : Path 1157 8 368 4 491
      "OEEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (385+2304*j)=1157+6912*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r192_1152L1 (j : Nat) :
    Path (Y (385+2304*j)) 8 (9887+59049*j) 5 227
      "OOOOEOEE" := by
  have book : Path 10415 8 9887 5 227
      "OOOOEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (385+2304*j)=10415+62208*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r192_1152R1 (j : Nat) :
    Path (X (32917+196608*j)) 16 (9887+59049*j) 8 35999
      "OEOEOEEOOOOOEEEE" := by
  have book : Path 98753 16 9887 8 35999
      "OEOEOEEOOOOOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (32917+196608*j)=98753+589824*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r192_1152L2 (j : Nat) :
    Path (Y (32917+196608*j)) 16 (3296+19683*j) 5 33359
      "OOEOEEEOEEEEEEEO" := by
  have book : Path 888779 16 3296 5 33359
      "OOEOEEEOEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (32917+196608*j)=888779+5308416*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r192_1152R2 (j : Nat) :
    Path (X (32904+196608*j)) 16 (3296+19683*j) 7 119138
      "EOEEOEEOEEOOEOEO" := by
  have book : Path 98714 16 3296 7 119138
      "EOEEOEEOEEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (32904+196608*j)=98714+589824*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r192_1152L3 (j : Nat) :
    Path (Y (32904+196608*j)) 16 (29648+177147*j) 7 19292
      "EEOOEOOOOEEEEOEE" := by
  have book : Path 888428 16 29648 7 19292
      "EEOOEOOOOEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (32904+196608*j)=888428+5308416*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r192_1152R3 (j : Nat) :
    Path (X (20821+124416*j)) 9 (29648+177147*j) 5 781
      "OEOEOEOEO" := by
  have book : Path 62465 9 29648 5 781
      "OEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (20821+124416*j)=62465+373248*j by
    unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r192_1152L4 (j : Nat) :
    Path (Y (20821+124416*j)) 9 (88940+531441*j) 4 133
      "OOEOEEOEE" := by
  have book : Path 562187 9 88940 4 133
      "OOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (20821+124416*j)=562187+3359232*j by
    unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r192_1152R4 (j : Nat) :
    Path (X (197416+1179648*j)) 17 (88940+531441*j) 9 286930
      "EOEEOOOEOEOEOEOEO" := by
  have book : Path 592250 17 88940 9 286930
      "EOEEOOOEOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (197416+1179648*j)=592250+3538944*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r192_1152L5 (j : Nat) :
    Path (Y (197416+1179648*j)) 17 (64835801+387420489*j) 13 14749276
      "EEOOEEOOOOOOOOOOO" := by
  have book : Path 5330252 17 64835801 13 14749276
      "EEOOEEOOOOOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (197416+1179648*j)=5330252+31850496*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r192_1152R5 (j : Nat) :
    Path (X (296124+1769472*j)) 16 (64835801+387420489*j) 14 13751930
      "EOOEOOOOOOOOOOOO" := by
  have book : Path 888374 16 64835801 14 13751930
      "EOOEOOOOOOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (296124+1769472*j)=888374+5308416*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r192_1152L6 (j : Nat) :
    Path (Y (296124+1769472*j)) 16 (21611933+129140163*j) 11 4185992
      "EEEOEEOOOOOOOOOO" := by
  have book : Path 7995368 16 21611933 11 4185992
      "EEEOEEOOOOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (296124+1769472*j)=7995368+47775744*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r192_1152R6 (j : Nat) :
    Path (X (107937765+644972544*j)) 15 (21611933+129140163*j) 7 140005
      "OEOEEEOEEEEOOOO" := by
  have book : Path 323813297 15 21611933 7 140005
      "OEOEEEOEEEEOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (107937765+644972544*j)=323813297+1934917632*j by
    unfold X; omega]
  exact liftAffine (z:=59049) book (by decide) (by decide) j

theorem r192_1152L7 (j : Nat) :
    Path (Y (107937765+644972544*j)) 15 (21611929+129140163*j) 5 8447
      "OOEOOEEEEEEEEOE" := by
  have book : Path 2914319675 15 21611929 5 8447
      "OOEOOEEEEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (107937765+644972544*j)=2914319675+17414258688*j by
    unfold Y; omega]
  exact liftAffine (z:=531441) book (by decide) (by decide) j

theorem r192_1152R7 (j : Nat) :
    Path (X (1078160244+6442450944*j)) 31 (21611929+129140163*j) 15 883779254
      "EOOOOEOEOEOEOEOEEOOOEOEEEEOEEOE" := by
  have book : Path 3234480734 31 21611929 15 883779254
      "EOOOOEOEOEOEOEOEEOOOEOEEEEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (1078160244+6442450944*j)=3234480734+19327352832*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r192_1152L8 (j : Nat) :
    Path (Y (1078160244+6442450944*j)) 31 (122+729*j) 2 65584
      "EEEEOEEEEEEEEEEEOEEEEEEEEEEEEEE" := by
  have book : Path 29110326608 31 122 2 65584
      "EEEEOEEEEEEEEEEEOEEEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1078160244+6442450944*j)=29110326608+173946175488*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r192_1152R8 (j : Nat) :
    Path (Y (192+1152*j)) 7 (122+729*j) 1 4
      "EEOEEEE" := by
  have book : Path 5204 7 122 1 4
      "EEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (192+1152*j)=5204+31104*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem transfer192_1152 (clean : CleanOdd) (j : Nat) :
    Transfer (192+1152*j) := by
  have p0 : Transfer (385+2304*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p1 : Transfer (32917+196608*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p2 : Transfer (32904+196608*j) := by
    have eq : (32904+196608*j)=72+96*(342+2048*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenStage2.transfer72_96 clean (342+2048*j)
  have p3 : Transfer (20821+124416*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p4 : Transfer (197416+1179648*j) := by
    have eq : (197416+1179648*j)=40+96*(2056+12288*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenStage1.transfer40_96 clean (2056+12288*j)
  have p5 : Transfer (296124+1769472*j) := by
    have eq : (296124+1769472*j)=60+288*(1028+6144*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenStage2Rest.transfer60_288 clean (1028+6144*j)
  have p6 : Transfer (107937765+644972544*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p7 : Transfer (1078160244+6442450944*j) := by
    have eq : (1078160244+6442450944*j)=84+96*(11230835+67108864*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenStage1.transfer84_96 clean (11230835+67108864*j)
  intro hx
  have h0 := p0 (transport (r192_1152L0 j) (r192_1152R0 j) hx)
  have h1 := p1 (transport (r192_1152L1 j) (r192_1152R1 j) h0)
  have h2 := p2 (transport (r192_1152L2 j) (r192_1152R2 j) h1)
  have h3 := p3 (transport (r192_1152L3 j) (r192_1152R3 j) h2)
  have h4 := p4 (transport (r192_1152L4 j) (r192_1152R4 j) h3)
  have h5 := p5 (transport (r192_1152L5 j) (r192_1152R5 j) h4)
  have h6 := p6 (transport (r192_1152L6 j) (r192_1152R6 j) h5)
  have h7 := p7 (transport (r192_1152L7 j) (r192_1152R7 j) h6)
  exact transport (r192_1152L8 j) (r192_1152R8 j) h7

theorem r576_1152L0 (j : Nat) :
    Path (X (576+1152*j)) 7 (1097+2187*j) 4 286
      "EOEOEOO" := by
  have book : Path 1730 7 1097 4 286
      "EOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (576+1152*j)=1730+3456*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r576_1152R0 (j : Nat) :
    Path (X (432+864*j)) 5 (1097+2187*j) 3 58
      "EOEOO" := by
  have book : Path 1298 5 1097 3 58
      "EOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (432+864*j)=1298+2592*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r576_1152L1 (j : Nat) :
    Path (Y (432+864*j)) 5 (3287+6561*j) 2 28
      "EEOEO" := by
  have book : Path 11684 5 3287 2 28
      "EEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (432+864*j)=11684+23328*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r576_1152R1 (j : Nat) :
    Path (X (2307+4608*j)) 9 (3287+6561*j) 5 655
      "OOEOEEOEO" := by
  have book : Path 6923 9 3287 5 655
      "OOEOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (2307+4608*j)=6923+13824*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r576_1152L2 (j : Nat) :
    Path (Y (2307+4608*j)) 9 (3286+6561*j) 3 89
      "OEEEOOEEE" := by
  have book : Path 62309 9 3286 3 89
      "OEEEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2307+4608*j)=62309+124416*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r576_1152R2 (j : Nat) :
    Path (X (13845+27648*j)) 10 (3286+6561*j) 4 367
      "OEOEOEEEOE" := by
  have book : Path 41537 10 3286 4 367
      "OEOEOEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (13845+27648*j)=41537+82944*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r576_1152L3 (j : Nat) :
    Path (Y (13845+27648*j)) 10 (9857+19683*j) 3 23
      "OOEOEEEEEE" := by
  have book : Path 373835 10 9857 3 23
      "OOEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (13845+27648*j)=373835+746496*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r576_1152R3 (j : Nat) :
    Path (X (24609+49152*j)) 14 (9857+19683*j) 7 33065
      "OEEEOOEEOOEOEO" := by
  have book : Path 73829 14 9857 7 33065
      "OEEEOOEEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (24609+49152*j)=73829+147456*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r576_1152L4 (j : Nat) :
    Path (Y (24609+49152*j)) 14 (266087+531441*j) 8 27665
      "OOOOEEEOEOEOEO" := by
  have book : Path 664463 14 266087 8 27665
      "OOOOEEEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (24609+49152*j)=664463+1327104*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r576_1152R4 (j : Nat) :
    Path (X (590632+1179648*j)) 17 (266087+531441*j) 9 286930
      "EOEEOOOEOEOEOEOEO" := by
  have book : Path 1771898 17 266087 9 286930
      "EOEEOOOEOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (590632+1179648*j)=1771898+3538944*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r576_1152L5 (j : Nat) :
    Path (Y (590632+1179648*j)) 17 (193975964+387420489*j) 13 14749276
      "EEOOEEOOOOOOOOOOO" := by
  have book : Path 15947084 17 193975964 13 14749276
      "EEOOEEOOOOOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (590632+1179648*j)=15947084+31850496*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r576_1152R5 (j : Nat) :
    Path (X (1453178853+2902376448*j)) 14 (193975964+387420489*j) 6 41207
      "OEOEEEOEEEEOOO" := by
  have book : Path 4359536561 14 193975964 6 41207
      "OEOEEEOEEEEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (1453178853+2902376448*j)=4359536561+8707129344*j by
    unfold X; omega]
  exact liftAffine (z:=531441) book (by decide) (by decide) j

theorem r576_1152L6 (j : Nat) :
    Path (Y (1453178853+2902376448*j)) 14 (581927885+1162261467*j) 5 8447
      "OOEOOEEEEEEEEO" := by
  have book : Path 39235829051 14 581927885 5 8447
      "OOEOOEEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1453178853+2902376448*j)=39235829051+78364164096*j by
    unfold Y; omega]
  exact liftAffine (z:=4782969) book (by decide) (by decide) j

theorem r576_1152R6 (j : Nat) :
    Path (X (204353275+408146688*j)) 8 (581927885+1162261467*j) 5 599
      "OOEEOEOO" := by
  have book : Path 613059827 8 581927885 5 599
      "OOEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (204353275+408146688*j)=613059827+1224440064*j by
    unfold X; omega]
  exact liftAffine (z:=4782969) book (by decide) (by decide) j

theorem r576_1152L7 (j : Nat) :
    Path (Y (204353275+408146688*j)) 8 (193975961+387420489*j) 2 11
      "OEEOEEEE" := by
  have book : Path 5517538445 8 193975961 2 11
      "OEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (204353275+408146688*j)=5517538445+11019960576*j by
    unfold Y; omega]
  exact liftAffine (z:=43046721) book (by decide) (by decide) j

theorem r576_1152R7 (j : Nat) :
    Path (X (3269652411+6530347008*j)) 12 (193975961+387420489*j) 4 221
      "OOEEOEEOEEEE" := by
  have book : Path 9808957235 12 193975961 4 221
      "OOEEOEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (3269652411+6530347008*j)=9808957235+19591041024*j by
    unfold X; omega]
  exact liftAffine (z:=4782969) book (by decide) (by decide) j

theorem r576_1152L8 (j : Nat) :
    Path (Y (3269652411+6530347008*j)) 12 (15712052840+31381059609*j) 6 12347
      "OEEOEEOEEOOO" := by
  have book : Path 88280615117 12 15712052840 6 12347
      "OEEOEEOEEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (3269652411+6530347008*j)=88280615117+176319369216*j by
    unfold Y; omega]
  exact liftAffine (z:=43046721) book (by decide) (by decide) j

theorem r576_1152R8 (j : Nat) :
    Path (X (39235828939+78364164096*j)) 14 (15712052840+31381059609*j) 7 57407
      "OOEEEEEOOEEOOO" := by
  have book : Path 117707486819 14 15712052840 7 57407
      "OOEEEEEOOEEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (39235828939+78364164096*j)=117707486819+235092492288*j by
    unfold X; omega]
  exact liftAffine (z:=14348907) book (by decide) (by decide) j

theorem r576_1152L9 (j : Nat) :
    Path (Y (39235828939+78364164096*j)) 14 (424225426589+847288609443*j) 8 45923
      "OEEOOOOEEEOEOO" := by
  have book : Path 1059367381373 14 424225426589 8 45923
      "OEEOOOOEEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (39235828939+78364164096*j)=1059367381373+2115832430592*j by
    unfold Y; omega]
  exact liftAffine (z:=129140163) book (by decide) (by decide) j

theorem r576_1152R9 (j : Nat) :
    Path (X (2383576608096+4760622968832*j)) 12 (424225426589+847288609443*j) 5 6074
      "EOEOEEOEEEOO" := by
  have book : Path 7150729824290 12 424225426589 5 6074
      "EOEOEEOEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (2383576608096+4760622968832*j)=7150729824290+14281868906496*j by
    unfold X; omega]
  exact liftAffine (z:=3486784401) book (by decide) (by decide) j

theorem r576_1152L10 (j : Nat) :
    Path (Y (2383576608096+4760622968832*j)) 12 (1272676279763+2541865828329*j) 4 1676
      "EEOEEOEEOOEE" := by
  have book : Path 64356568418612 12 1272676279763 4 1676
      "EEOEEOEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2383576608096+4760622968832*j)=64356568418612+128536820158464*j by
    unfold Y; omega]
  exact liftAffine (z:=31381059609) book (by decide) (by decide) j

theorem r576_1152R10 (j : Nat) :
    Path (X (422791622847348+844424930131968*j)) 48 (1272676279763+2541865828329*j) 24 15384919874402
      "EOOOOEOEOEOEOEOEOEOEOEOEOEOEOEOOOOOEOEOOEEEEEEEE" := by
  have book : Path 1268374868542046 48 1272676279763 24 15384919874402
      "EOOOOEOEOEOEOEOEOEOEOEOEOEOEOEOOOOOEOEOOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (422791622847348+844424930131968*j)=1268374868542046+2533274790395904*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r576_1152L11 (j : Nat) :
    Path (Y (422791622847348+844424930131968*j)) 48 (365+729*j) 2 2147483696
      "EEEEOEEEEEEEEEEEEEEEEEEEEEEEEEEOEEEEEEEEEEEEEEEE" := by
  have book : Path 11415373816878416 48 365 2 2147483696
      "EEEEOEEEEEEEEEEEEEEEEEEEEEEEEEEOEEEEEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (422791622847348+844424930131968*j)=11415373816878416+22799473113563136*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r576_1152R11 (j : Nat) :
    Path (Y (576+1152*j)) 7 (365+729*j) 1 4
      "EEOEEEE" := by
  have book : Path 15572 7 365 1 4
      "EEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (576+1152*j)=15572+31104*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem transfer576_1152 (clean : CleanOdd) (j : Nat) :
    Transfer (576+1152*j) := by
  have p0 : Transfer (432+864*j) := by
    have eq : (432+864*j)=432+864*(0+1*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenBasesRest.transfer432_864 clean (0+1*j)
  have p1 : Transfer (2307+4608*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p2 : Transfer (13845+27648*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p3 : Transfer (24609+49152*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p4 : Transfer (590632+1179648*j) := by
    have eq : (590632+1179648*j)=40+96*(6152+12288*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenStage1.transfer40_96 clean (6152+12288*j)
  have p5 : Transfer (1453178853+2902376448*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p6 : Transfer (204353275+408146688*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p7 : Transfer (3269652411+6530347008*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p8 : Transfer (39235828939+78364164096*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p9 : Transfer (2383576608096+4760622968832*j) := by
    have eq : (2383576608096+4760622968832*j)=96+192*(12414461500+24794911296*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenBase96.transfer96_192 clean (12414461500+24794911296*j)
  have p10 : Transfer (422791622847348+844424930131968*j) := by
    have eq : (422791622847348+844424930131968*j)=84+96*(4404079404659+8796093022208*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenStage1.transfer84_96 clean (4404079404659+8796093022208*j)
  intro hx
  have h0 := p0 (transport (r576_1152L0 j) (r576_1152R0 j) hx)
  have h1 := p1 (transport (r576_1152L1 j) (r576_1152R1 j) h0)
  have h2 := p2 (transport (r576_1152L2 j) (r576_1152R2 j) h1)
  have h3 := p3 (transport (r576_1152L3 j) (r576_1152R3 j) h2)
  have h4 := p4 (transport (r576_1152L4 j) (r576_1152R4 j) h3)
  have h5 := p5 (transport (r576_1152L5 j) (r576_1152R5 j) h4)
  have h6 := p6 (transport (r576_1152L6 j) (r576_1152R6 j) h5)
  have h7 := p7 (transport (r576_1152L7 j) (r576_1152R7 j) h6)
  have h8 := p8 (transport (r576_1152L8 j) (r576_1152R8 j) h7)
  have h9 := p9 (transport (r576_1152L9 j) (r576_1152R9 j) h8)
  have h10 := p10 (transport (r576_1152L10 j) (r576_1152R10 j) h9)
  exact transport (r576_1152L11 j) (r576_1152R11 j) h10

theorem r960_1152L0 (j : Nat) :
    Path (X (960+1152*j)) 7 (1826+2187*j) 4 286
      "EOEOEOO" := by
  have book : Path 2882 7 1826 4 286
      "EOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (960+1152*j)=2882+3456*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r960_1152R0 (j : Nat) :
    Path (X (1921+2304*j)) 8 (1826+2187*j) 4 491
      "OEEEOEOO" := by
  have book : Path 5765 8 1826 4 491
      "OEEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (1921+2304*j)=5765+6912*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r960_1152L1 (j : Nat) :
    Path (Y (1921+2304*j)) 8 (49253+59049*j) 5 227
      "OOOOEOEE" := by
  have book : Path 51887 8 49253 5 227
      "OOOOEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1921+2304*j)=51887+62208*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r960_1152R1 (j : Nat) :
    Path (X (163989+196608*j)) 16 (49253+59049*j) 8 35999
      "OEOEOEEOOOOOEEEE" := by
  have book : Path 491969 16 49253 8 35999
      "OEOEOEEOOOOOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (163989+196608*j)=491969+589824*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r960_1152L2 (j : Nat) :
    Path (Y (163989+196608*j)) 16 (16418+19683*j) 5 33359
      "OOEOEEEOEEEEEEEO" := by
  have book : Path 4427723 16 16418 5 33359
      "OOEOEEEOEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (163989+196608*j)=4427723+5308416*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r960_1152R2 (j : Nat) :
    Path (X (40993+49152*j)) 14 (16418+19683*j) 7 33065
      "OEEEOOEEOOEOEO" := by
  have book : Path 122981 14 16418 7 33065
      "OEEEOOEEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (40993+49152*j)=122981+147456*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r960_1152L3 (j : Nat) :
    Path (Y (40993+49152*j)) 14 (443234+531441*j) 8 27665
      "OOOOEEEOEOEOEO" := by
  have book : Path 1106831 14 443234 8 27665
      "OOOOEEEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (40993+49152*j)=1106831+1327104*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r960_1152R3 (j : Nat) :
    Path (X (983848+1179648*j)) 17 (443234+531441*j) 9 286930
      "EOEEOOOEOEOEOEOEO" := by
  have book : Path 2951546 17 443234 9 286930
      "EOEEOOOEOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (983848+1179648*j)=2951546+3538944*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r960_1152L4 (j : Nat) :
    Path (Y (983848+1179648*j)) 17 (323116127+387420489*j) 13 14749276
      "EEOOEEOOOOOOOOOOO" := by
  have book : Path 26563916 17 323116127 13 14749276
      "EEOOEEOOOOOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (983848+1179648*j)=26563916+31850496*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r960_1152R4 (j : Nat) :
    Path (X (1475772+1769472*j)) 16 (323116127+387420489*j) 14 13751930
      "EOOEOOOOOOOOOOOO" := by
  have book : Path 4427318 16 323116127 14 13751930
      "EOOEOOOOOOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (1475772+1769472*j)=4427318+5308416*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r960_1152L5 (j : Nat) :
    Path (Y (1475772+1769472*j)) 16 (107705375+129140163*j) 11 4185992
      "EEEOEEOOOOOOOOOO" := by
  have book : Path 39845864 16 107705375 11 4185992
      "EEEOEEOOOOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (1475772+1769472*j)=39845864+47775744*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r960_1152R5 (j : Nat) :
    Path (X (537919461+644972544*j)) 15 (107705375+129140163*j) 7 140005
      "OEOEEEOEEEEOOOO" := by
  have book : Path 1613758385 15 107705375 7 140005
      "OEOEEEOEEEEOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (537919461+644972544*j)=1613758385+1934917632*j by
    unfold X; omega]
  exact liftAffine (z:=59049) book (by decide) (by decide) j

theorem r960_1152L6 (j : Nat) :
    Path (Y (537919461+644972544*j)) 15 (107705371+129140163*j) 5 8447
      "OOEOOEEEEEEEEOE" := by
  have book : Path 14523825467 15 107705371 5 8447
      "OOEOOEEEEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (537919461+644972544*j)=14523825467+17414258688*j by
    unfold Y; omega]
  exact liftAffine (z:=531441) book (by decide) (by decide) j

theorem r960_1152R6 (j : Nat) :
    Path (X (5373127540+6442450944*j)) 31 (107705371+129140163*j) 15 883779254
      "EOOOOEOEOEOEOEOEEOOOEOEEEEOEEOE" := by
  have book : Path 16119382622 31 107705371 15 883779254
      "EOOOOEOEOEOEOEOEEOOOEOEEEEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (5373127540+6442450944*j)=16119382622+19327352832*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r960_1152L7 (j : Nat) :
    Path (Y (5373127540+6442450944*j)) 31 (608+729*j) 2 65584
      "EEEEOEEEEEEEEEEEOEEEEEEEEEEEEEE" := by
  have book : Path 145074443600 31 608 2 65584
      "EEEEOEEEEEEEEEEEOEEEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (5373127540+6442450944*j)=145074443600+173946175488*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r960_1152R7 (j : Nat) :
    Path (Y (960+1152*j)) 7 (608+729*j) 1 4
      "EEOEEEE" := by
  have book : Path 25940 7 608 1 4
      "EEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (960+1152*j)=25940+31104*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem transfer960_1152 (clean : CleanOdd) (j : Nat) :
    Transfer (960+1152*j) := by
  have p0 : Transfer (1921+2304*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p1 : Transfer (163989+196608*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p2 : Transfer (40993+49152*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p3 : Transfer (983848+1179648*j) := by
    have eq : (983848+1179648*j)=40+96*(10248+12288*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenStage1.transfer40_96 clean (10248+12288*j)
  have p4 : Transfer (1475772+1769472*j) := by
    have eq : (1475772+1769472*j)=60+288*(5124+6144*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenStage2Rest.transfer60_288 clean (5124+6144*j)
  have p5 : Transfer (537919461+644972544*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p6 : Transfer (5373127540+6442450944*j) := by
    have eq : (5373127540+6442450944*j)=52+96*(55970078+67108864*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenStage1.transfer52_96 clean (55970078+67108864*j)
  intro hx
  have h0 := p0 (transport (r960_1152L0 j) (r960_1152R0 j) hx)
  have h1 := p1 (transport (r960_1152L1 j) (r960_1152R1 j) h0)
  have h2 := p2 (transport (r960_1152L2 j) (r960_1152R2 j) h1)
  have h3 := p3 (transport (r960_1152L3 j) (r960_1152R3 j) h2)
  have h4 := p4 (transport (r960_1152L4 j) (r960_1152R4 j) h3)
  have h5 := p5 (transport (r960_1152L5 j) (r960_1152R5 j) h4)
  have h6 := p6 (transport (r960_1152L6 j) (r960_1152R6 j) h5)
  exact transport (r960_1152L7 j) (r960_1152R7 j) h6

end Base0Q12H3EvenBasesRest
