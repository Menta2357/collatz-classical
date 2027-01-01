import Base0Q12H3EvenRank2S0

namespace Base0Q12H3EvenRank2S1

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

theorem r34_96L0 (j : Nat) :
    Path (X (34+96*j)) 5 (10+27*j) 1 8
      "EEEOE" := by
  have book : Path 104 5 10 1 8
      "EEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (34+96*j)=104+288*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r34_96R0 (j : Nat) :
    Path (X (568+1536*j)) 9 (10+27*j) 1 2
      "EOEEEEEEE" := by
  have book : Path 1706 9 10 1 2
      "EOEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (568+1536*j)=1706+4608*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r34_96L1 (j : Nat) :
    Path (Y (568+1536*j)) 9 (65609+177147*j) 7 8236
      "EEOOOOOOO" := by
  have book : Path 15356 9 65609 7 8236
      "EEOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (568+1536*j)=15356+41472*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r34_96R1 (j : Nat) :
    Path (X (27298+73728*j)) 13 (65609+177147*j) 8 149272
      "EEEOEEOOOOOOO" := by
  have book : Path 81896 13 65609 8 149272
      "EEEOEEOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (27298+73728*j)=81896+221184*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r34_96L2 (j : Nat) :
    Path (Y (27298+73728*j)) 13 (21865+59049*j) 5 11042
      "EOEEEEEOOEOOE" := by
  have book : Path 737066 13 21865 5 11042
      "EOEEEEEOOEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (27298+73728*j)=737066+1990656*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r34_96R2 (j : Nat) :
    Path (X (436770+1179648*j)) 17 (21865+59049*j) 7 236936
      "EEEOEEOEEOEOOEOOE" := by
  have book : Path 1310312 17 21865 7 236936
      "EEEOEEOEEOEOOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (436770+1179648*j)=1310312+3538944*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r34_96L3 (j : Nat) :
    Path (Y (436770+1179648*j)) 17 (7289+19683*j) 4 166198
      "EOEEEEEEOEEEEEEOO" := by
  have book : Path 11792810 17 7289 4 166198
      "EOEEEEEEOEEEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (436770+1179648*j)=11792810+31850496*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r34_96R3 (j : Nat) :
    Path (X (9090+24576*j)) 13 (7289+19683*j) 7 67624
      "EEEOEOEEOOOOO" := by
  have book : Path 27272 13 7289 7 67624
      "EEEOEOEEOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (9090+24576*j)=27272+73728*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r34_96L4 (j : Nat) :
    Path (Y (9090+24576*j)) 13 (809+2187*j) 3 178
      "EOEEEOOEEEEEE" := by
  have book : Path 245450 13 809 3 178
      "EOEEEOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (9090+24576*j)=245450+663552*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r34_96R4 (j : Nat) :
    Path (X (4537+12288*j)) 12 (809+2187*j) 5 5705
      "OEEOEOEEEEOO" := by
  have book : Path 13613 12 809 5 5705
      "OEEOEOEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (4537+12288*j)=13613+36864*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r34_96L5 (j : Nat) :
    Path (Y (4537+12288*j)) 12 (2423+6561*j) 4 569
      "OOOEEEEEEOEE" := by
  have book : Path 122519 12 2423 4 569
      "OOOEEEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (4537+12288*j)=122519+331776*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r34_96R5 (j : Nat) :
    Path (X (13602+36864*j)) 12 (2423+6561*j) 5 8264
      "EEEOEEOEOOEO" := by
  have book : Path 40808 12 2423 5 8264
      "EEEOEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (13602+36864*j)=40808+110592*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r34_96L6 (j : Nat) :
    Path (Y (13602+36864*j)) 12 (269+729*j) 1 2
      "EOEEEEEEEEEE" := by
  have book : Path 367274 12 269 1 2
      "EOEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (13602+36864*j)=367274+995328*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r34_96R6 (j : Nat) :
    Path (X (105+288*j)) 5 (269+729*j) 3 49
      "OEEOO" := by
  have book : Path 317 5 269 3 49
      "OEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (105+288*j)=317+864*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r34_96L7 (j : Nat) :
    Path (Y (105+288*j)) 5 (7229+19683*j) 4 73
      "OOOEO" := by
  have book : Path 2855 5 7229 4 73
      "OOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (105+288*j)=2855+7776*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r34_96R7 (j : Nat) :
    Path (X (951+2592*j)) 5 (7229+19683*j) 4 73
      "OOOEO" := by
  have book : Path 2855 5 7229 4 73
      "OOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (951+2592*j)=2855+7776*j by
    unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r34_96L8 (j : Nat) :
    Path (Y (951+2592*j)) 5 (21683+59049*j) 3 37
      "OEOEO" := by
  have book : Path 25697 5 21683 3 37
      "OEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (951+2592*j)=25697+69984*j by
    unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r34_96R8 (j : Nat) :
    Path (X (144376+393216*j)) 17 (21683+59049*j) 8 268246
      "EOEEEEOOOOEEOEOEO" := by
  have book : Path 433130 17 21683 8 268246
      "EOEEEEOOOOEEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (144376+393216*j)=433130+1179648*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r34_96L9 (j : Nat) :
    Path (Y (144376+393216*j)) 17 (47416346+129140163*j) 13 10025356
      "EEOOOOEEOOOOOOOOO" := by
  have book : Path 3898172 17 47416346 13 10025356
      "EEOOOOEEOOOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (144376+393216*j)=3898172+10616832*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r34_96R9 (j : Nat) :
    Path (X (216564+589824*j)) 16 (47416346+129140163*j) 14 11389970
      "EOOOOEOOOOOOOOOO" := by
  have book : Path 649694 16 47416346 14 11389970
      "EOOOOEOOOOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (216564+589824*j)=649694+1769472*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r34_96L10 (j : Nat) :
    Path (Y (216564+589824*j)) 16 (803+2187*j) 2 176
      "EEEEOEEOEEEEEEEE" := by
  have book : Path 5847248 16 803 2 176
      "EEEEOEEOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (216564+589824*j)=5847248+15925248*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r34_96R10 (j : Nat) :
    Path (X (6754+18432*j)) 11 (803+2187*j) 4 3160
      "EEEOEEEOOEO" := by
  have book : Path 20264 11 803 4 3160
      "EEEOEEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (6754+18432*j)=20264+55296*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r34_96L11 (j : Nat) :
    Path (Y (6754+18432*j)) 11 (2405+6561*j) 3 1234
      "EOEEEEOEEEO" := by
  have book : Path 182378 11 2405 3 1234
      "EOEEEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (6754+18432*j)=182378+497664*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r34_96R11 (j : Nat) :
    Path (X (13506+36864*j)) 12 (2405+6561*j) 5 4520
      "EEEOEOOOEEEO" := by
  have book : Path 40520 12 2405 5 4520
      "EEEOEOOOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (13506+36864*j)=40520+110592*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r34_96L12 (j : Nat) :
    Path (Y (13506+36864*j)) 12 (2404+6561*j) 3 370
      "EOEEEOEEOEEE" := by
  have book : Path 364682 12 2404 3 370
      "EOEEEOEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (13506+36864*j)=364682+995328*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r34_96R12 (j : Nat) :
    Path (X (2848+7776*j)) 5 (2404+6561*j) 2 14
      "EOEOE" := by
  have book : Path 8546 5 2404 2 14
      "EOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (2848+7776*j)=8546+23328*j by
    unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r34_96L13 (j : Nat) :
    Path (Y (2848+7776*j)) 5 (7211+19683*j) 1 4
      "EEOEE" := by
  have book : Path 76916 5 7211 1 4
      "EEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2848+7776*j)=76916+209952*j by
    unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r34_96R13 (j : Nat) :
    Path (X (18001+49152*j)) 14 (7211+19683*j) 7 36089
      "OEEEEOOOEOEOEO" := by
  have book : Path 54005 14 7211 7 36089
      "OEEEEOOOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (18001+49152*j)=54005+147456*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r34_96L14 (j : Nat) :
    Path (Y (18001+49152*j)) 14 (1751750+4782969*j) 10 82697
      "OOOOOEOOOEEEOO" := by
  have book : Path 486047 14 1751750 10 82697
      "OOOOOEOOOEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (18001+49152*j)=486047+1327104*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r34_96R14 (j : Nat) :
    Path (X (162015+442368*j)) 14 (1751750+4782969*j) 10 82697
      "OOOOOEOOOEEEOO" := by
  have book : Path 486047 14 1751750 10 82697
      "OOOOOEOOOEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (162015+442368*j)=486047+1327104*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r34_96L15 (j : Nat) :
    Path (Y (162015+442368*j)) 14 (64880+177147*j) 5 8645
      "OEOOEEOEEEEEEO" := by
  have book : Path 4374425 14 64880 5 8645
      "OEOOEEOEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (162015+442368*j)=4374425+11943936*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r34_96R15 (j : Nat) :
    Path (X (91128+248832*j)) 10 (64880+177147*j) 5 4322
      "EOEEEEOOOO" := by
  have book : Path 273386 10 64880 5 4322
      "EOEEEEOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (91128+248832*j)=273386+746496*j by
    unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r34_96L16 (j : Nat) :
    Path (Y (91128+248832*j)) 10 (1751651+4782969*j) 6 3620
      "EEOOOOEEOO" := by
  have book : Path 2460476 10 1751651 6 3620
      "EEOOOOEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (91128+248832*j)=2460476+6718464*j by
    unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r34_96R16 (j : Nat) :
    Path (X (144004+393216*j)) 17 (1751651+4782969*j) 12 2447698
      "EOOOEOEOEOOOOEOOO" := by
  have book : Path 432014 17 1751651 12 2447698
      "EOOOEOEOEOOOOEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (144004+393216*j)=432014+1179648*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r34_96L17 (j : Nat) :
    Path (Y (144004+393216*j)) 17 (89+243*j) 1 1024
      "EEEEEEEEEEOEEEEEE" := by
  have book : Path 3888128 17 89 1 1024
      "EEEEEEEEEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (144004+393216*j)=3888128+10616832*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r34_96R17 (j : Nat) :
    Path (X (418+1152*j)) 7 (89+243*j) 2 88
      "EEEOEEO" := by
  have book : Path 1256 7 89 2 88
      "EEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (418+1152*j)=1256+3456*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r34_96L18 (j : Nat) :
    Path (Y (418+1152*j)) 7 (265+729*j) 1 2
      "EOEEEEE" := by
  have book : Path 11306 7 265 1 2
      "EOEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (418+1152*j)=11306+31104*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r34_96R18 (j : Nat) :
    Path (X (4450+12288*j)) 12 (265+729*j) 4 3928
      "EEEOEEEOEOOE" := by
  have book : Path 13352 12 265 4 3928
      "EEEOEEEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (4450+12288*j)=13352+36864*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r34_96L19 (j : Nat) :
    Path (Y (4450+12288*j)) 12 (2377+6561*j) 4 2422
      "EOEEEEOEOEOE" := by
  have book : Path 120170 12 2377 4 2422
      "EOEEEEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (4450+12288*j)=120170+331776*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r34_96R19 (j : Nat) :
    Path (X (1668+4608*j)) 9 (2377+6561*j) 5 566
      "EOOOEOEOE" := by
  have book : Path 5006 9 2377 5 566
      "EOOOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (1668+4608*j)=5006+13824*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r34_96L20 (j : Nat) :
    Path (Y (1668+4608*j)) 9 (88+243*j) 0 0
      "EEEEEEEEE" := by
  have book : Path 45056 9 88 0 0
      "EEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1668+4608*j)=45056+124416*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r34_96R20 (j : Nat) :
    Path (Y (34+96*j)) 5 (88+243*j) 1 2
      "EOEEE" := by
  have book : Path 938 5 88 1 2
      "EOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (34+96*j)=938+2592*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem transfer34_96 (clean : CleanOdd) (j : Nat) :
    Transfer (34+96*j) := by
  have p0 : Transfer (568+1536*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p1 : Transfer (27298+73728*j) := by
    have eq : 27298+73728*j=34+192*(142+384*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (142+384*j)
  have p2 : Transfer (436770+1179648*j) := by
    have eq : 436770+1179648*j=66+96*(4549+12288*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (4549+12288*j)
  have p3 : Transfer (9090+24576*j) := by
    have eq : 9090+24576*j=66+96*(94+256*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (94+256*j)
  have p4 : Transfer (4537+12288*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p5 : Transfer (13602+36864*j) := by
    have eq : 13602+36864*j=66+96*(141+384*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (141+384*j)
  have p6 : Transfer (105+288*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p7 : Transfer (951+2592*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p8 : Transfer (144376+393216*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p9 : Transfer (216564+589824*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p10 : Transfer (6754+18432*j) := by
    have eq : 6754+18432*j=34+192*(35+96*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (35+96*j)
  have p11 : Transfer (13506+36864*j) := by
    have eq : 13506+36864*j=66+96*(140+384*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (140+384*j)
  have p12 : Transfer (2848+7776*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p13 : Transfer (18001+49152*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p14 : Transfer (162015+442368*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p15 : Transfer (91128+248832*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p16 : Transfer (144004+393216*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p17 : Transfer (418+1152*j) := by
    have eq : 418+1152*j=34+192*(2+6*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (2+6*j)
  have p18 : Transfer (4450+12288*j) := by
    have eq : 4450+12288*j=34+192*(23+64*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (23+64*j)
  have p19 : Transfer (1668+4608*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  intro hx
  have h0 := p0 (transport (r34_96L0 j) (r34_96R0 j) hx)
  have h1 := p1 (transport (r34_96L1 j) (r34_96R1 j) h0)
  have h2 := p2 (transport (r34_96L2 j) (r34_96R2 j) h1)
  have h3 := p3 (transport (r34_96L3 j) (r34_96R3 j) h2)
  have h4 := p4 (transport (r34_96L4 j) (r34_96R4 j) h3)
  have h5 := p5 (transport (r34_96L5 j) (r34_96R5 j) h4)
  have h6 := p6 (transport (r34_96L6 j) (r34_96R6 j) h5)
  have h7 := p7 (transport (r34_96L7 j) (r34_96R7 j) h6)
  have h8 := p8 (transport (r34_96L8 j) (r34_96R8 j) h7)
  have h9 := p9 (transport (r34_96L9 j) (r34_96R9 j) h8)
  have h10 := p10 (transport (r34_96L10 j) (r34_96R10 j) h9)
  have h11 := p11 (transport (r34_96L11 j) (r34_96R11 j) h10)
  have h12 := p12 (transport (r34_96L12 j) (r34_96R12 j) h11)
  have h13 := p13 (transport (r34_96L13 j) (r34_96R13 j) h12)
  have h14 := p14 (transport (r34_96L14 j) (r34_96R14 j) h13)
  have h15 := p15 (transport (r34_96L15 j) (r34_96R15 j) h14)
  have h16 := p16 (transport (r34_96L16 j) (r34_96R16 j) h15)
  have h17 := p17 (transport (r34_96L17 j) (r34_96R17 j) h16)
  have h18 := p18 (transport (r34_96L18 j) (r34_96R18 j) h17)
  have h19 := p19 (transport (r34_96L19 j) (r34_96R19 j) h18)
  exact transport (r34_96L20 j) (r34_96R20 j) h19

theorem r106_768L0 (j : Nat) :
    Path (X (106+768*j)) 8 (4+27*j) 1 64
      "EEEEEEOE" := by
  have book : Path 320 8 4 1 64
      "EEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (106+768*j)=320+2304*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r106_768R0 (j : Nat) :
    Path (X (226+1536*j)) 9 (4+27*j) 1 8
      "EEEOEEEEE" := by
  have book : Path 680 9 4 1 8
      "EEEOEEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (226+1536*j)=680+4608*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r106_768L1 (j : Nat) :
    Path (Y (226+1536*j)) 9 (971+6561*j) 4 1270
      "EOEEEEOOO" := by
  have book : Path 6122 9 971 4 1270
      "EOEEEEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (226+1536*j)=6122+41472*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r106_768R1 (j : Nat) :
    Path (X (450+3072*j)) 10 (971+6561*j) 6 8696
      "EEEOEOOOOO" := by
  have book : Path 1352 10 971 6 8696
      "EEEOEOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (450+3072*j)=1352+9216*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r106_768L2 (j : Nat) :
    Path (Y (450+3072*j)) 10 (107+729*j) 2 38
      "EOEEEOEEEE" := by
  have book : Path 12170 10 107 2 38
      "EOEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (450+3072*j)=12170+82944*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r106_768R2 (j : Nat) :
    Path (X (13+96*j)) 5 (107+729*j) 4 103
      "OEOOO" := by
  have book : Path 41 5 107 4 103
      "OEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (13+96*j)=41+288*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r106_768L3 (j : Nat) :
    Path (Y (13+96*j)) 5 (314+2187*j) 3 31
      "OOEEO" := by
  have book : Path 371 5 314 3 31
      "OOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (13+96*j)=371+2592*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r106_768R3 (j : Nat) :
    Path (X (1314+9216*j)) 10 (314+2187*j) 4 2072
      "EEEOEEOEOO" := by
  have book : Path 3944 10 314 4 2072
      "EEEOEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (1314+9216*j)=3944+27648*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r106_768L4 (j : Nat) :
    Path (Y (1314+9216*j)) 10 (104+729*j) 1 2
      "EOEEEEEEEE" := by
  have book : Path 35498 10 104 1 2
      "EOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1314+9216*j)=35498+248832*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r106_768R4 (j : Nat) :
    Path (X (738+5184*j)) 6 (104+729*j) 1 8
      "EEEOEE" := by
  have book : Path 2216 6 104 1 8
      "EEEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (738+5184*j)=2216+15552*j by
    unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r106_768L5 (j : Nat) :
    Path (Y (738+5184*j)) 6 (935+6561*j) 1 2
      "EOEEEE" := by
  have book : Path 19946 6 935 1 2
      "EOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (738+5184*j)=19946+139968*j by
    unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r106_768R5 (j : Nat) :
    Path (X (3490+24576*j)) 13 (935+6561*j) 6 25432
      "EEEOEEOOEOEOO" := by
  have book : Path 10472 13 935 6 25432
      "EEEOEEOOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (3490+24576*j)=10472+73728*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r106_768L6 (j : Nat) :
    Path (Y (3490+24576*j)) 13 (2798+19683*j) 5 18466
      "EOEEEEEOEOEOO" := by
  have book : Path 94250 13 2798 5 18466
      "EOEEEEEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (3490+24576*j)=94250+663552*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r106_768R6 (j : Nat) :
    Path (X (3489+24576*j)) 13 (2798+19683*j) 7 25513
      "OEEEOOEOEOEOO" := by
  have book : Path 10469 13 2798 7 25513
      "OEEEOOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (3489+24576*j)=10469+73728*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r106_768L7 (j : Nat) :
    Path (Y (3489+24576*j)) 13 (2795+19683*j) 5 451
      "OOOOEEEEOEEEE" := by
  have book : Path 94223 13 2795 5 451
      "OOOOEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3489+24576*j)=94223+663552*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r106_768R7 (j : Nat) :
    Path (X (6624+46656*j)) 6 (2795+19683*j) 2 14
      "EOEOEE" := by
  have book : Path 19874 6 2795 2 14
      "EOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (6624+46656*j)=19874+139968*j by
    unfold X; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r106_768L8 (j : Nat) :
    Path (Y (6624+46656*j)) 6 (25154+177147*j) 2 44
      "EEOEEO" := by
  have book : Path 178868 6 25154 2 44
      "EEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (6624+46656*j)=178868+1259712*j by
    unfold Y; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem r106_768R8 (j : Nat) :
    Path (X (13956+98304*j)) 15 (25154+177147*j) 9 119062
      "EOOOEOEOEOEOEOO" := by
  have book : Path 41870 15 25154 9 119062
      "EOOOEOEOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (13956+98304*j)=41870+294912*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r106_768L9 (j : Nat) :
    Path (Y (13956+98304*j)) 15 (35+243*j) 1 16384
      "EEEEEEEEEEEEEEO" := by
  have book : Path 376832 15 35 1 16384
      "EEEEEEEEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (13956+98304*j)=376832+2654208*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r106_768R9 (j : Nat) :
    Path (X (162+1152*j)) 7 (35+243*j) 2 88
      "EEEOEEO" := by
  have book : Path 488 7 35 2 88
      "EEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (162+1152*j)=488+3456*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r106_768L10 (j : Nat) :
    Path (Y (162+1152*j)) 7 (103+729*j) 1 2
      "EOEEEEE" := by
  have book : Path 4394 7 103 1 2
      "EOEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (162+1152*j)=4394+31104*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r106_768R10 (j : Nat) :
    Path (X (1720+12288*j)) 12 (103+729*j) 4 3766
      "EOEEEEEOEOOE" := by
  have book : Path 5162 12 103 4 3766
      "EOEEEEEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (1720+12288*j)=5162+36864*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r106_768L11 (j : Nat) :
    Path (Y (1720+12288*j)) 12 (8270+59049*j) 6 4580
      "EEOOOOOEEEEO" := by
  have book : Path 46460 12 8270 6 4580
      "EEOOOOOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1720+12288*j)=46460+331776*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r106_768R11 (j : Nat) :
    Path (X (2580+18432*j)) 11 (8270+59049*j) 7 5206
      "EOOOOOEOEEO" := by
  have book : Path 7742 11 8270 7 5206
      "EOOOOOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (2580+18432*j)=7742+55296*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r106_768L12 (j : Nat) :
    Path (Y (2580+18432*j)) 11 (919+6561*j) 3 752
      "EEEEOOEEEOE" := by
  have book : Path 69680 11 919 3 752
      "EEEEOOEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (2580+18432*j)=69680+497664*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r106_768R12 (j : Nat) :
    Path (X (859+6144*j)) 11 (919+6561*j) 6 2021
      "OOEEOOEOEOE" := by
  have book : Path 2579 11 919 6 2021
      "OOEEOOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (859+6144*j)=2579+18432*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r106_768L13 (j : Nat) :
    Path (Y (859+6144*j)) 11 (2755+19683*j) 5 1481
      "OEEOEOEOEOE" := by
  have book : Path 23213 11 2755 5 1481
      "OEEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (859+6144*j)=23213+165888*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r106_768R13 (j : Nat) :
    Path (X (7737+55296*j)) 11 (2755+19683*j) 5 1481
      "OEEOEOEOEOE" := by
  have book : Path 23213 11 2755 5 1481
      "OEEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (7737+55296*j)=23213+165888*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r106_768L14 (j : Nat) :
    Path (Y (7737+55296*j)) 11 (8263+59049*j) 4 185
      "OOOEEEEOEEE" := by
  have book : Path 208919 11 8263 4 185
      "OOOEEEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (7737+55296*j)=208919+1492992*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r106_768R14 (j : Nat) :
    Path (X (11605+82944*j)) 10 (8263+59049*j) 5 781
      "OEOEOEOEOE" := by
  have book : Path 34817 10 8263 5 781
      "OEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (11605+82944*j)=34817+248832*j by
    unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r106_768L15 (j : Nat) :
    Path (Y (11605+82944*j)) 10 (24787+177147*j) 4 133
      "OOEOEEOEEE" := by
  have book : Path 313355 10 24787 4 133
      "OOEOEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (11605+82944*j)=313355+2239488*j by
    unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r106_768R15 (j : Nat) :
    Path (X (27508+196608*j)) 16 (24787+177147*j) 9 81574
      "EOOOOEOEOEOEOEOE" := by
  have book : Path 82526 16 24787 9 81574
      "EOOOOEOEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (27508+196608*j)=82526+589824*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r106_768L16 (j : Nat) :
    Path (Y (27508+196608*j)) 16 (34+243*j) 1 16
      "EEEEOEEEEEEEEEEE" := by
  have book : Path 742736 16 34 1 16
      "EEEEOEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (27508+196608*j)=742736+5308416*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r106_768R16 (j : Nat) :
    Path (X (856+6144*j)) 11 (34+243*j) 3 242
      "EOEEEOEOEEE" := by
  have book : Path 2570 11 34 3 242
      "EOEEEOEOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (856+6144*j)=2570+18432*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r106_768L17 (j : Nat) :
    Path (Y (856+6144*j)) 11 (305+2187*j) 3 76
      "EEOOOEEEEEE" := by
  have book : Path 23132 11 305 3 76
      "EEOOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (856+6144*j)=23132+165888*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r106_768R17 (j : Nat) :
    Path (X (480+3456*j)) 7 (305+2187*j) 3 106
      "EOEOEEO" := by
  have book : Path 1442 7 305 3 106
      "EOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (480+3456*j)=1442+10368*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r106_768L18 (j : Nat) :
    Path (Y (480+3456*j)) 7 (913+6561*j) 2 44
      "EEOEEOE" := by
  have book : Path 12980 7 913 2 44
      "EEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (480+3456*j)=12980+93312*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r106_768R18 (j : Nat) :
    Path (Y (106+768*j)) 8 (913+6561*j) 4 286
      "EOEOEOOE" := by
  have book : Path 2882 8 913 4 286
      "EOEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (106+768*j)=2882+20736*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem transfer106_768 (clean : CleanOdd) (j : Nat) :
    Transfer (106+768*j) := by
  have p0 : Transfer (226+1536*j) := by
    have eq : 226+1536*j=34+192*(1+8*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (1+8*j)
  have p1 : Transfer (450+3072*j) := by
    have eq : 450+3072*j=66+96*(4+32*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (4+32*j)
  have p2 : Transfer (13+96*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p3 : Transfer (1314+9216*j) := by
    have eq : 1314+9216*j=66+96*(13+96*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (13+96*j)
  have p4 : Transfer (738+5184*j) := by
    have eq : 738+5184*j=66+96*(7+54*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (7+54*j)
  have p5 : Transfer (3490+24576*j) := by
    have eq : 3490+24576*j=34+192*(18+128*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (18+128*j)
  have p6 : Transfer (3489+24576*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p7 : Transfer (6624+46656*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p8 : Transfer (13956+98304*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p9 : Transfer (162+1152*j) := by
    have eq : 162+1152*j=66+96*(1+12*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (1+12*j)
  have p10 : Transfer (1720+12288*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p11 : Transfer (2580+18432*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p12 : Transfer (859+6144*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p13 : Transfer (7737+55296*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p14 : Transfer (11605+82944*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p15 : Transfer (27508+196608*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p16 : Transfer (856+6144*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p17 : Transfer (480+3456*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  intro hx
  have h0 := p0 (transport (r106_768L0 j) (r106_768R0 j) hx)
  have h1 := p1 (transport (r106_768L1 j) (r106_768R1 j) h0)
  have h2 := p2 (transport (r106_768L2 j) (r106_768R2 j) h1)
  have h3 := p3 (transport (r106_768L3 j) (r106_768R3 j) h2)
  have h4 := p4 (transport (r106_768L4 j) (r106_768R4 j) h3)
  have h5 := p5 (transport (r106_768L5 j) (r106_768R5 j) h4)
  have h6 := p6 (transport (r106_768L6 j) (r106_768R6 j) h5)
  have h7 := p7 (transport (r106_768L7 j) (r106_768R7 j) h6)
  have h8 := p8 (transport (r106_768L8 j) (r106_768R8 j) h7)
  have h9 := p9 (transport (r106_768L9 j) (r106_768R9 j) h8)
  have h10 := p10 (transport (r106_768L10 j) (r106_768R10 j) h9)
  have h11 := p11 (transport (r106_768L11 j) (r106_768R11 j) h10)
  have h12 := p12 (transport (r106_768L12 j) (r106_768R12 j) h11)
  have h13 := p13 (transport (r106_768L13 j) (r106_768R13 j) h12)
  have h14 := p14 (transport (r106_768L14 j) (r106_768R14 j) h13)
  have h15 := p15 (transport (r106_768L15 j) (r106_768R15 j) h14)
  have h16 := p16 (transport (r106_768L16 j) (r106_768R16 j) h15)
  have h17 := p17 (transport (r106_768L17 j) (r106_768R17 j) h16)
  exact transport (r106_768L18 j) (r106_768R18 j) h17

theorem r202_768L0 (j : Nat) :
    Path (X (202+768*j)) 8 (22+81*j) 2 160
      "EEEEEOOE" := by
  have book : Path 608 8 22 2 160
      "EEEEEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (202+768*j)=608+2304*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r202_768R0 (j : Nat) :
    Path (X (25+96*j)) 5 (22+81*j) 2 11
      "OEEOE" := by
  have book : Path 77 5 22 2 11
      "OEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (25+96*j)=77+288*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r202_768L1 (j : Nat) :
    Path (Y (25+96*j)) 5 (587+2187*j) 3 19
      "OOOEE" := by
  have book : Path 695 5 587 3 19
      "OOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (25+96*j)=695+2592*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r202_768R1 (j : Nat) :
    Path (X (616+2304*j)) 8 (587+2187*j) 4 422
      "EOEEOOEO" := by
  have book : Path 1850 8 587 4 422
      "EOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (616+2304*j)=1850+6912*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r202_768L2 (j : Nat) :
    Path (Y (616+2304*j)) 8 (1757+6561*j) 3 188
      "EEOOEEEO" := by
  have book : Path 16652 8 1757 3 188
      "EEOOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (616+2304*j)=16652+62208*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r202_768R2 (j : Nat) :
    Path (X (26296+98304*j)) 15 (1757+6561*j) 6 62566
      "EOEEEEEOEOOEOEO" := by
  have book : Path 78890 15 1757 6 62566
      "EOEEEEEOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (26296+98304*j)=78890+294912*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r202_768L3 (j : Nat) :
    Path (Y (26296+98304*j)) 15 (15796+59049*j) 6 4580
      "EEOOOOOEEEEOEEE" := by
  have book : Path 710012 15 15796 6 4580
      "EEOOOOOEEEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (26296+98304*j)=710012+2654208*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r202_768R3 (j : Nat) :
    Path (X (39444+147456*j)) 14 (15796+59049*j) 7 5206
      "EOOOOOEOEEOEEE" := by
  have book : Path 118334 14 15796 7 5206
      "EOOOOOEOEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (39444+147456*j)=118334+442368*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r202_768L4 (j : Nat) :
    Path (Y (39444+147456*j)) 14 (15797+59049*j) 5 21104
      "EEEEOOEEEOEOEO" := by
  have book : Path 1065008 14 15797 5 21104
      "EEEEOOEEEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (39444+147456*j)=1065008+3981312*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r202_768R4 (j : Nat) :
    Path (X (6573+24576*j)) 13 (15797+59049*j) 8 19543
      "OEOOOEOEOEOEO" := by
  have book : Path 19721 13 15797 8 19543
      "OEOOOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (6573+24576*j)=19721+73728*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r202_768L5 (j : Nat) :
    Path (Y (6573+24576*j)) 13 (3838184+14348907*j) 11 405151
      "OOEEOOOOOOOOO" := by
  have book : Path 177491 13 3838184 11 405151
      "OOEEOOOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (6573+24576*j)=177491+663552*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r202_768R5 (j : Nat) :
    Path (X (315537+1179648*j)) 17 (3838184+14348907*j) 12 9493915
      "OEEEEOEOOOOOOOOOO" := by
  have book : Path 946613 17 3838184 12 9493915
      "OEEEEOEOOOOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (315537+1179648*j)=946613+3538944*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r202_768L6 (j : Nat) :
    Path (Y (315537+1179648*j)) 17 (426458+1594323*j) 8 138817
      "OOOOOEEEEEEOEEOEO" := by
  have book : Path 8519519 17 426458 8 138817
      "OOOOOEEEEEEOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (315537+1179648*j)=8519519+31850496*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r202_768R6 (j : Nat) :
    Path (X (199675+746496*j)) 10 (426458+1594323*j) 6 2309
      "OOEEOEOOEO" := by
  have book : Path 599027 10 426458 6 2309
      "OOEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (199675+746496*j)=599027+2239488*j by
    unfold X; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r202_768L7 (j : Nat) :
    Path (Y (199675+746496*j)) 10 (47384+177147*j) 2 11
      "OEEOEEEEEE" := by
  have book : Path 5391245 10 47384 2 11
      "OEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (199675+746496*j)=5391245+20155392*j by
    unfold Y; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem r202_768R7 (j : Nat) :
    Path (X (105160+393216*j)) 17 (47384+177147*j) 9 1083442
      "EOEEOEOEEOEEOOOOO" := by
  have book : Path 315482 17 47384 9 1083442
      "EOEEOEOEEOEEOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (105160+393216*j)=315482+1179648*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r202_768L8 (j : Nat) :
    Path (Y (105160+393216*j)) 17 (5264+19683*j) 5 3388
      "EEOOEOEEEOOEEEEEE" := by
  have book : Path 2839340 17 5264 5 3388
      "EEOOEOEEEOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (105160+393216*j)=2839340+10616832*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r202_768R8 (j : Nat) :
    Path (X (6562+24576*j)) 13 (5264+19683*j) 7 65032
      "EEEOEEOOEOOOO" := by
  have book : Path 19688 13 5264 7 65032
      "EEEOEEOOEOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (6562+24576*j)=19688+73728*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r202_768L9 (j : Nat) :
    Path (Y (6562+24576*j)) 13 (5258+19683*j) 5 15394
      "EOEEEEEOEOOEO" := by
  have book : Path 177194 13 5258 5 15394
      "EOEEEEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (6562+24576*j)=177194+663552*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r202_768R9 (j : Nat) :
    Path (X (13122+49152*j)) 14 (5258+19683*j) 7 49256
      "EEEOEOOEOEOOEO" := by
  have book : Path 39368 14 5258 7 49256
      "EEEOEOOEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (13122+49152*j)=39368+147456*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r202_768L10 (j : Nat) :
    Path (Y (13122+49152*j)) 14 (15767+59049*j) 6 31622
      "EOEEEOEOEOEEOO" := by
  have book : Path 354314 14 15767 6 31622
      "EOEEEOEOEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (13122+49152*j)=354314+1327104*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r202_768R10 (j : Nat) :
    Path (X (12456+46656*j)) 6 (15767+59049*j) 3 98
      "EOEEOO" := by
  have book : Path 37370 6 15767 3 98
      "EOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (12456+46656*j)=37370+139968*j by
    unfold X; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r202_768L11 (j : Nat) :
    Path (Y (12456+46656*j)) 6 (47297+177147*j) 2 20
      "EEOOEE" := by
  have book : Path 336332 6 47297 2 20
      "EEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (12456+46656*j)=336332+1259712*j by
    unfold Y; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem r202_768R11 (j : Nat) :
    Path (X (26244+98304*j)) 15 (47297+177147*j) 9 106774
      "EOOOEOEOEOEOOEO" := by
  have book : Path 78734 15 47297 9 106774
      "EOOOEOEOEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (26244+98304*j)=78734+294912*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r202_768L12 (j : Nat) :
    Path (Y (26244+98304*j)) 15 (65+243*j) 1 4096
      "EEEEEEEEEEEEOEE" := by
  have book : Path 708608 15 65 1 4096
      "EEEEEEEEEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (26244+98304*j)=708608+2654208*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r202_768R12 (j : Nat) :
    Path (X (610+2304*j)) 8 (65+243*j) 2 152
      "EEEOEEEO" := by
  have book : Path 1832 8 65 2 152
      "EEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (610+2304*j)=1832+6912*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r202_768L13 (j : Nat) :
    Path (Y (610+2304*j)) 8 (580+2187*j) 2 70
      "EOEEEEOE" := by
  have book : Path 16490 8 580 2 70
      "EOEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (610+2304*j)=16490+62208*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r202_768R13 (j : Nat) :
    Path (X (1624+6144*j)) 11 (580+2187*j) 5 3458
      "EOEEEOEOOOE" := by
  have book : Path 4874 11 580 5 3458
      "EOEEEOEOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (1624+6144*j)=4874+18432*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r202_768L14 (j : Nat) :
    Path (Y (1624+6144*j)) 11 (5206+19683*j) 5 1964
      "EEOOOEEEOOE" := by
  have book : Path 43868 11 5206 5 1964
      "EEOOOEEEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (1624+6144*j)=43868+165888*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r202_768R14 (j : Nat) :
    Path (X (2436+9216*j)) 10 (5206+19683*j) 6 1954
      "EOOOEOEOOE" := by
  have book : Path 7310 10 5206 6 1954
      "EOOOEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (2436+9216*j)=7310+27648*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r202_768L15 (j : Nat) :
    Path (Y (2436+9216*j)) 10 (193+729*j) 1 256
      "EEEEEEEEOE" := by
  have book : Path 65792 10 193 1 256
      "EEEEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (2436+9216*j)=65792+248832*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r202_768R15 (j : Nat) :
    Path (X (6496+24576*j)) 13 (193+729*j) 4 2366
      "EOEOEEOEEEEOE" := by
  have book : Path 19490 13 193 4 2366
      "EOEOEEOEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (6496+24576*j)=19490+73728*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r202_768L16 (j : Nat) :
    Path (Y (6496+24576*j)) 13 (5204+19683*j) 5 6052
      "EEOEEOEEOOOEE" := by
  have book : Path 175412 13 5204 5 6052
      "EEOEEOEEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (6496+24576*j)=175412+663552*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r202_768R16 (j : Nat) :
    Path (X (1623+6144*j)) 11 (5204+19683*j) 7 4915
      "OOOEOEEOOEO" := by
  have book : Path 4871 11 5204 7 4915
      "OOOEOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1623+6144*j)=4871+18432*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r202_768L17 (j : Nat) :
    Path (Y (1623+6144*j)) 11 (578+2187*j) 3 37
      "OEOEOEEEEEE" := by
  have book : Path 43841 11 578 3 37
      "OEOEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1623+6144*j)=43841+165888*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r202_768R17 (j : Nat) :
    Path (Y (202+768*j)) 8 (578+2187*j) 3 170
      "EOEOEEEO" := by
  have book : Path 5474 8 578 3 170
      "EOEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (202+768*j)=5474+20736*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem transfer202_768 (clean : CleanOdd) (j : Nat) :
    Transfer (202+768*j) := by
  have p0 : Transfer (25+96*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p1 : Transfer (616+2304*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p2 : Transfer (26296+98304*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p3 : Transfer (39444+147456*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p4 : Transfer (6573+24576*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p5 : Transfer (315537+1179648*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p6 : Transfer (199675+746496*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p7 : Transfer (105160+393216*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p8 : Transfer (6562+24576*j) := by
    have eq : 6562+24576*j=34+192*(34+128*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (34+128*j)
  have p9 : Transfer (13122+49152*j) := by
    have eq : 13122+49152*j=66+96*(136+512*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (136+512*j)
  have p10 : Transfer (12456+46656*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p11 : Transfer (26244+98304*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p12 : Transfer (610+2304*j) := by
    have eq : 610+2304*j=34+192*(3+12*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (3+12*j)
  have p13 : Transfer (1624+6144*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p14 : Transfer (2436+9216*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p15 : Transfer (6496+24576*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p16 : Transfer (1623+6144*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  intro hx
  have h0 := p0 (transport (r202_768L0 j) (r202_768R0 j) hx)
  have h1 := p1 (transport (r202_768L1 j) (r202_768R1 j) h0)
  have h2 := p2 (transport (r202_768L2 j) (r202_768R2 j) h1)
  have h3 := p3 (transport (r202_768L3 j) (r202_768R3 j) h2)
  have h4 := p4 (transport (r202_768L4 j) (r202_768R4 j) h3)
  have h5 := p5 (transport (r202_768L5 j) (r202_768R5 j) h4)
  have h6 := p6 (transport (r202_768L6 j) (r202_768R6 j) h5)
  have h7 := p7 (transport (r202_768L7 j) (r202_768R7 j) h6)
  have h8 := p8 (transport (r202_768L8 j) (r202_768R8 j) h7)
  have h9 := p9 (transport (r202_768L9 j) (r202_768R9 j) h8)
  have h10 := p10 (transport (r202_768L10 j) (r202_768R10 j) h9)
  have h11 := p11 (transport (r202_768L11 j) (r202_768R11 j) h10)
  have h12 := p12 (transport (r202_768L12 j) (r202_768R12 j) h11)
  have h13 := p13 (transport (r202_768L13 j) (r202_768R13 j) h12)
  have h14 := p14 (transport (r202_768L14 j) (r202_768R14 j) h13)
  have h15 := p15 (transport (r202_768L15 j) (r202_768R15 j) h14)
  have h16 := p16 (transport (r202_768L16 j) (r202_768R16 j) h15)
  exact transport (r202_768L17 j) (r202_768R17 j) h16

theorem r490_768L0 (j : Nat) :
    Path (X (490+768*j)) 8 (53+81*j) 2 320
      "EEEEEEOO" := by
  have book : Path 1472 8 53 2 320
      "EEEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (490+768*j)=1472+2304*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r490_768R0 (j : Nat) :
    Path (X (994+1536*j)) 9 (53+81*j) 2 280
      "EEEOEEEEO" := by
  have book : Path 2984 9 53 2 280
      "EEEOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (994+1536*j)=2984+4608*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r490_768L1 (j : Nat) :
    Path (Y (994+1536*j)) 9 (1417+2187*j) 3 338
      "EOEEEEOOE" := by
  have book : Path 26858 9 1417 3 338
      "EOEEEEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (994+1536*j)=26858+41472*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r490_768R1 (j : Nat) :
    Path (X (372+576*j)) 6 (1417+2187*j) 4 130
      "EOOOOE" := by
  have book : Path 1118 6 1417 4 130
      "EOOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (372+576*j)=1118+1728*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r490_768L2 (j : Nat) :
    Path (Y (372+576*j)) 6 (472+729*j) 1 16
      "EEEEOE" := by
  have book : Path 10064 6 472 1 16
      "EEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (372+576*j)=10064+15552*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r490_768R2 (j : Nat) :
    Path (X (744+1152*j)) 7 (472+729*j) 3 98
      "EOEEOOE" := by
  have book : Path 2234 7 472 3 98
      "EOEEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (744+1152*j)=2234+3456*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r490_768L3 (j : Nat) :
    Path (Y (744+1152*j)) 7 (1414+2187*j) 2 20
      "EEOOEEE" := by
  have book : Path 20108 7 1414 2 20
      "EEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (744+1152*j)=20108+31104*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r490_768R3 (j : Nat) :
    Path (X (1984+3072*j)) 10 (1414+2187*j) 5 1114
      "EOEOEOOEOE" := by
  have book : Path 5954 10 1414 5 1114
      "EOEOEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (1984+3072*j)=5954+9216*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r490_768L4 (j : Nat) :
    Path (Y (1984+3072*j)) 10 (157+243*j) 1 4
      "EEOEEEEEEE" := by
  have book : Path 53588 10 157 1 4
      "EEOEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1984+3072*j)=53588+82944*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r490_768R4 (j : Nat) :
    Path (X (7906+12288*j)) 12 (157+243*j) 3 2632
      "EEEOEEEEEOOE" := by
  have book : Path 23720 12 157 3 2632
      "EEEOEEEEEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (7906+12288*j)=23720+36864*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r490_768L5 (j : Nat) :
    Path (Y (7906+12288*j)) 12 (4222+6561*j) 4 1270
      "EOEEEEOOOEEE" := by
  have book : Path 213482 12 4222 4 1270
      "EOEEEEOOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (7906+12288*j)=213482+331776*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r490_768R5 (j : Nat) :
    Path (X (15810+24576*j)) 13 (4222+6561*j) 6 8696
      "EEEOEOOOOOEEE" := by
  have book : Path 47432 13 4222 6 8696
      "EEEOEOOOOOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (15810+24576*j)=47432+73728*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r490_768L6 (j : Nat) :
    Path (Y (15810+24576*j)) 13 (469+729*j) 2 38
      "EOEEEOEEEEEEE" := by
  have book : Path 426890 13 469 2 38
      "EOEEEOEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (15810+24576*j)=426890+663552*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r490_768R6 (j : Nat) :
    Path (X (5922+9216*j)) 10 (469+729*j) 3 520
      "EEEOEEOEOE" := by
  have book : Path 17768 10 469 3 520
      "EEEOEEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (5922+9216*j)=17768+27648*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r490_768L7 (j : Nat) :
    Path (Y (5922+9216*j)) 10 (1406+2187*j) 2 518
      "EOEEEEEEEO" := by
  have book : Path 159914 10 1406 2 518
      "EOEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (5922+9216*j)=159914+248832*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r490_768R7 (j : Nat) :
    Path (X (31576+49152*j)) 14 (1406+2187*j) 5 16514
      "EOEEEOEOEEEOEO" := by
  have book : Path 94730 14 1406 5 16514
      "EOEEEOEOEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (31576+49152*j)=94730+147456*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r490_768L8 (j : Nat) :
    Path (Y (31576+49152*j)) 14 (1405+2187*j) 3 76
      "EEOOOEEEEEEEEE" := by
  have book : Path 852572 14 1405 3 76
      "EEOOOEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (31576+49152*j)=852572+1327104*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r490_768R8 (j : Nat) :
    Path (X (15778+24576*j)) 13 (1405+2187*j) 5 7112
      "EEEOEEOOEOEOE" := by
  have book : Path 47336 13 1405 5 7112
      "EEEOEEOOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (15778+24576*j)=47336+73728*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r490_768L9 (j : Nat) :
    Path (Y (15778+24576*j)) 13 (4213+6561*j) 4 4790
      "EOEEEEEOEOEOE" := by
  have book : Path 426026 13 4213 4 4790
      "EOEEEEEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (15778+24576*j)=426026+663552*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r490_768R9 (j : Nat) :
    Path (X (11833+18432*j)) 11 (4213+6561*j) 5 1481
      "OEEOEOEOEOE" := by
  have book : Path 35501 11 4213 5 1481
      "OEEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (11833+18432*j)=35501+55296*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r490_768L10 (j : Nat) :
    Path (Y (11833+18432*j)) 11 (12637+19683*j) 4 185
      "OOOEEEEOEEE" := by
  have book : Path 319511 11 12637 4 185
      "OOOEEEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (11833+18432*j)=319511+497664*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r490_768R10 (j : Nat) :
    Path (X (17749+27648*j)) 10 (12637+19683*j) 5 781
      "OEOEOEOEOE" := by
  have book : Path 53249 10 12637 5 781
      "OEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (17749+27648*j)=53249+82944*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r490_768L11 (j : Nat) :
    Path (Y (17749+27648*j)) 10 (37909+59049*j) 4 133
      "OOEOEEOEEE" := by
  have book : Path 479243 10 37909 4 133
      "OOEOEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (17749+27648*j)=479243+746496*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r490_768R11 (j : Nat) :
    Path (X (63108+98304*j)) 15 (37909+59049*j) 8 34226
      "EOOOEOEOEOEOEOE" := by
  have book : Path 189326 15 37909 8 34226
      "EOOOEOEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (63108+98304*j)=189326+294912*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r490_768L12 (j : Nat) :
    Path (Y (63108+98304*j)) 15 (52+81*j) 0 0
      "EEEEEEEEEEEEEEE" := by
  have book : Path 1703936 15 52 0 0
      "EEEEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (63108+98304*j)=1703936+2654208*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r490_768R12 (j : Nat) :
    Path (X (738+1152*j)) 7 (52+81*j) 1 8
      "EEEOEEE" := by
  have book : Path 2216 7 52 1 8
      "EEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (738+1152*j)=2216+3456*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r490_768L13 (j : Nat) :
    Path (Y (738+1152*j)) 7 (1403+2187*j) 2 70
      "EOEEEEO" := by
  have book : Path 19946 7 1403 2 70
      "EOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (738+1152*j)=19946+31104*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r490_768R13 (j : Nat) :
    Path (X (3936+6144*j)) 11 (1403+2187*j) 5 3514
      "EOEOEEOEEOO" := by
  have book : Path 11810 11 1403 5 3514
      "EOEOEEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (3936+6144*j)=11810+18432*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r490_768L14 (j : Nat) :
    Path (Y (3936+6144*j)) 11 (4205+6561*j) 4 2188
      "EEOEEOEEOEO" := by
  have book : Path 106292 11 4205 4 2188
      "EEOEEOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (3936+6144*j)=106292+165888*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r490_768R14 (j : Nat) :
    Path (X (11808+18432*j)) 11 (4205+6561*j) 5 3322
      "EOEOEEEOOEO" := by
  have book : Path 35426 11 4205 5 3322
      "EOEOEEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (11808+18432*j)=35426+55296*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r490_768L15 (j : Nat) :
    Path (Y (11808+18432*j)) 11 (12611+19683*j) 4 1612
      "EEOEEOOEEEO" := by
  have book : Path 318836 11 12611 4 1612
      "EEOEEOOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (11808+18432*j)=318836+497664*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r490_768R15 (j : Nat) :
    Path (X (35424+55296*j)) 11 (12611+19683*j) 5 2746
      "EOEOEEOEOEO" := by
  have book : Path 106274 11 12611 5 2746
      "EOEOEEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (35424+55296*j)=106274+165888*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r490_768L16 (j : Nat) :
    Path (Y (35424+55296*j)) 11 (12610+19683*j) 3 644
      "EEOEEOEEEOE" := by
  have book : Path 956468 11 12610 3 644
      "EEOEEOEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (35424+55296*j)=956468+1492992*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r490_768R16 (j : Nat) :
    Path (X (14944+23328*j)) 5 (12610+19683*j) 2 14
      "EOEOE" := by
  have book : Path 44834 5 12610 2 14
      "EOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (14944+23328*j)=44834+69984*j by
    unfold X; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r490_768L17 (j : Nat) :
    Path (Y (14944+23328*j)) 5 (37829+59049*j) 1 4
      "EEOEE" := by
  have book : Path 403508 5 37829 1 4
      "EEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (14944+23328*j)=403508+629856*j by
    unfold Y; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem r490_768R17 (j : Nat) :
    Path (X (1700322+2654208*j)) 15 (37829+59049*j) 5 45448
      "EEEOEEEEOEOEOEO" := by
  have book : Path 5100968 15 37829 5 45448
      "EEEOEEEEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1700322+2654208*j)=5100968+7962624*j by
    unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r490_768L18 (j : Nat) :
    Path (Y (1700322+2654208*j)) 15 (113483+177147*j) 4 5110
      "EOEEEEOOEEEEOEE" := by
  have book : Path 45908714 15 113483 4 5110
      "EOEEEEOOEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1700322+2654208*j)=45908714+71663616*j by
    unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r490_768R18 (j : Nat) :
    Path (X (125947+196608*j)) 16 (113483+177147*j) 9 138119
      "OOEEOEOOEOEOEOEO" := by
  have book : Path 377843 16 113483 9 138119
      "OOEEOEOOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (125947+196608*j)=377843+589824*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r490_768L19 (j : Nat) :
    Path (Y (125947+196608*j)) 16 (467+729*j) 2 11
      "OEEOEEEEEEEEEEEE" := by
  have book : Path 3400589 16 467 2 11
      "OEEOEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (125947+196608*j)=3400589+5308416*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r490_768R19 (j : Nat) :
    Path (X (736+1152*j)) 7 (467+729*j) 3 106
      "EOEOEEO" := by
  have book : Path 2210 7 467 3 106
      "EOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (736+1152*j)=2210+3456*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r490_768L20 (j : Nat) :
    Path (Y (736+1152*j)) 7 (1399+2187*j) 2 44
      "EEOEEOE" := by
  have book : Path 19892 7 1399 2 44
      "EEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (736+1152*j)=19892+31104*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r490_768R20 (j : Nat) :
    Path (X (31416+49152*j)) 14 (1399+2187*j) 5 18466
      "EOEEEEEOEOEOOE" := by
  have book : Path 94250 14 1399 5 18466
      "EOEEEEEOEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (31416+49152*j)=94250+147456*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r490_768L21 (j : Nat) :
    Path (Y (31416+49152*j)) 14 (1019060+1594323*j) 9 134924
      "EEOOOOOEEEOOOO" := by
  have book : Path 848252 14 1019060 9 134924
      "EEOOOOOEEEOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (31416+49152*j)=848252+1327104*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r490_768R21 (j : Nat) :
    Path (X (2544772+3981312*j)) 14 (1019060+1594323*j) 7 25574
      "EOOOEOEOEEEEOO" := by
  have book : Path 7634318 14 1019060 7 25574
      "EOOOEOEOEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (2544772+3981312*j)=7634318+11943936*j by
    unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r490_768L22 (j : Nat) :
    Path (Y (2544772+3981312*j)) 14 (12581+19683*j) 1 512
      "EEEEEEEEEOEEEE" := by
  have book : Path 68708864 14 12581 1 512
      "EEEEEEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2544772+3981312*j)=68708864+107495424*j by
    unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r490_768R22 (j : Nat) :
    Path (Y (490+768*j)) 8 (12581+19683*j) 5 986
      "EOEOEOOO" := by
  have book : Path 13250 8 12581 5 986
      "EOEOEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (490+768*j)=13250+20736*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem transfer490_768 (clean : CleanOdd) (j : Nat) :
    Transfer (490+768*j) := by
  have p0 : Transfer (994+1536*j) := by
    have eq : 994+1536*j=34+192*(5+8*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (5+8*j)
  have p1 : Transfer (372+576*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p2 : Transfer (744+1152*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p3 : Transfer (1984+3072*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p4 : Transfer (7906+12288*j) := by
    have eq : 7906+12288*j=34+192*(41+64*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (41+64*j)
  have p5 : Transfer (15810+24576*j) := by
    have eq : 15810+24576*j=66+96*(164+256*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (164+256*j)
  have p6 : Transfer (5922+9216*j) := by
    have eq : 5922+9216*j=66+96*(61+96*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (61+96*j)
  have p7 : Transfer (31576+49152*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p8 : Transfer (15778+24576*j) := by
    have eq : 15778+24576*j=34+192*(82+128*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (82+128*j)
  have p9 : Transfer (11833+18432*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p10 : Transfer (17749+27648*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p11 : Transfer (63108+98304*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p12 : Transfer (738+1152*j) := by
    have eq : 738+1152*j=66+96*(7+12*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (7+12*j)
  have p13 : Transfer (3936+6144*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p14 : Transfer (11808+18432*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p15 : Transfer (35424+55296*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p16 : Transfer (14944+23328*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p17 : Transfer (1700322+2654208*j) := by
    have eq : 1700322+2654208*j=66+96*(17711+27648*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (17711+27648*j)
  have p18 : Transfer (125947+196608*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p19 : Transfer (736+1152*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p20 : Transfer (31416+49152*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p21 : Transfer (2544772+3981312*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  intro hx
  have h0 := p0 (transport (r490_768L0 j) (r490_768R0 j) hx)
  have h1 := p1 (transport (r490_768L1 j) (r490_768R1 j) h0)
  have h2 := p2 (transport (r490_768L2 j) (r490_768R2 j) h1)
  have h3 := p3 (transport (r490_768L3 j) (r490_768R3 j) h2)
  have h4 := p4 (transport (r490_768L4 j) (r490_768R4 j) h3)
  have h5 := p5 (transport (r490_768L5 j) (r490_768R5 j) h4)
  have h6 := p6 (transport (r490_768L6 j) (r490_768R6 j) h5)
  have h7 := p7 (transport (r490_768L7 j) (r490_768R7 j) h6)
  have h8 := p8 (transport (r490_768L8 j) (r490_768R8 j) h7)
  have h9 := p9 (transport (r490_768L9 j) (r490_768R9 j) h8)
  have h10 := p10 (transport (r490_768L10 j) (r490_768R10 j) h9)
  have h11 := p11 (transport (r490_768L11 j) (r490_768R11 j) h10)
  have h12 := p12 (transport (r490_768L12 j) (r490_768R12 j) h11)
  have h13 := p13 (transport (r490_768L13 j) (r490_768R13 j) h12)
  have h14 := p14 (transport (r490_768L14 j) (r490_768R14 j) h13)
  have h15 := p15 (transport (r490_768L15 j) (r490_768R15 j) h14)
  have h16 := p16 (transport (r490_768L16 j) (r490_768R16 j) h15)
  have h17 := p17 (transport (r490_768L17 j) (r490_768R17 j) h16)
  have h18 := p18 (transport (r490_768L18 j) (r490_768R18 j) h17)
  have h19 := p19 (transport (r490_768L19 j) (r490_768R19 j) h18)
  have h20 := p20 (transport (r490_768L20 j) (r490_768R20 j) h19)
  have h21 := p21 (transport (r490_768L21 j) (r490_768R21 j) h20)
  exact transport (r490_768L22 j) (r490_768R22 j) h21

theorem r90_1152L0 (j : Nat) :
    Path (X (90+1152*j)) 7 (20+243*j) 2 112
      "EEEEOEO" := by
  have book : Path 272 7 20 2 112
      "EEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (90+1152*j)=272+3456*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r90_1152R0 (j : Nat) :
    Path (X (738+9216*j)) 10 (20+243*j) 2 536
      "EEEOEEEEEO" := by
  have book : Path 2216 10 20 2 536
      "EEEOEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (738+9216*j)=2216+27648*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r90_1152L1 (j : Nat) :
    Path (Y (738+9216*j)) 10 (1579+19683*j) 4 1270
      "EOEEEEOOOE" := by
  have book : Path 19946 10 1579 4 1270
      "EOEEEEOOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (738+9216*j)=19946+248832*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r90_1152R1 (j : Nat) :
    Path (X (276+3456*j)) 7 (1579+19683*j) 5 422
      "EOOOOOE" := by
  have book : Path 830 7 1579 5 422
      "EOOOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (276+3456*j)=830+10368*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r90_1152L2 (j : Nat) :
    Path (Y (276+3456*j)) 7 (526+6561*j) 2 80
      "EEEEOOE" := by
  have book : Path 7472 7 526 2 80
      "EEEEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (276+3456*j)=7472+93312*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r90_1152R2 (j : Nat) :
    Path (X (103+1296*j)) 4 (526+6561*j) 3 19
      "OOOE" := by
  have book : Path 311 4 526 3 19
      "OOOE" := by
    unfold Path
    decide +kernel
  rw [show X (103+1296*j)=311+3888*j by
    unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r90_1152L3 (j : Nat) :
    Path (Y (103+1296*j)) 4 (1576+19683*j) 2 7
      "OEOE" := by
  have book : Path 2801 4 1576 2 7
      "OEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (103+1296*j)=2801+34992*j by
    unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r90_1152R3 (j : Nat) :
    Path (X (17698+221184*j)) 13 (1576+19683*j) 5 8264
      "EEEOEEOEOOEOE" := by
  have book : Path 53096 13 1576 5 8264
      "EEEOEEOEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (17698+221184*j)=53096+663552*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r90_1152L4 (j : Nat) :
    Path (Y (17698+221184*j)) 13 (175+2187*j) 1 2
      "EOEEEEEEEEEEE" := by
  have book : Path 477866 13 175 1 2
      "EOEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (17698+221184*j)=477866+5971968*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r90_1152R4 (j : Nat) :
    Path (X (1954+24576*j)) 13 (175+2187*j) 5 8648
      "EEEOEEOOEEOOE" := by
  have book : Path 5864 13 175 5 8648
      "EEEOEEOOEEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (1954+24576*j)=5864+73728*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r90_1152L5 (j : Nat) :
    Path (Y (1954+24576*j)) 13 (58+729*j) 2 134
      "EOEEEEEOEEEEE" := by
  have book : Path 52778 13 58 2 134
      "EOEEEEEOEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1954+24576*j)=52778+663552*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r90_1152R5 (j : Nat) :
    Path (X (546+6912*j)) 8 (58+729*j) 2 88
      "EEEOEEOE" := by
  have book : Path 1640 8 58 2 88
      "EEEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (546+6912*j)=1640+20736*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r90_1152L6 (j : Nat) :
    Path (Y (546+6912*j)) 8 (173+2187*j) 1 2
      "EOEEEEEE" := by
  have book : Path 14762 8 173 1 2
      "EOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (546+6912*j)=14762+186624*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r90_1152R6 (j : Nat) :
    Path (X (544+6912*j)) 8 (173+2187*j) 3 170
      "EOEOEEEO" := by
  have book : Path 1634 8 173 3 170
      "EOEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (544+6912*j)=1634+20736*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r90_1152L7 (j : Nat) :
    Path (Y (544+6912*j)) 8 (1552+19683*j) 3 196
      "EEOEEOOE" := by
  have book : Path 14708 8 1552 3 196
      "EEOEEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (544+6912*j)=14708+186624*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r90_1152R7 (j : Nat) :
    Path (Y (90+1152*j)) 7 (1552+19683*j) 4 206
      "EOEOOOE" := by
  have book : Path 2450 7 1552 4 206
      "EOEOOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (90+1152*j)=2450+31104*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem transfer90_1152 (clean : CleanOdd) (j : Nat) :
    Transfer (90+1152*j) := by
  have p0 : Transfer (738+9216*j) := by
    have eq : 738+9216*j=66+96*(7+96*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (7+96*j)
  have p1 : Transfer (276+3456*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p2 : Transfer (103+1296*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p3 : Transfer (17698+221184*j) := by
    have eq : 17698+221184*j=34+192*(92+1152*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (92+1152*j)
  have p4 : Transfer (1954+24576*j) := by
    have eq : 1954+24576*j=34+192*(10+128*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (10+128*j)
  have p5 : Transfer (546+6912*j) := by
    have eq : 546+6912*j=66+96*(5+72*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (5+72*j)
  have p6 : Transfer (544+6912*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  intro hx
  have h0 := p0 (transport (r90_1152L0 j) (r90_1152R0 j) hx)
  have h1 := p1 (transport (r90_1152L1 j) (r90_1152R1 j) h0)
  have h2 := p2 (transport (r90_1152L2 j) (r90_1152R2 j) h1)
  have h3 := p3 (transport (r90_1152L3 j) (r90_1152R3 j) h2)
  have h4 := p4 (transport (r90_1152L4 j) (r90_1152R4 j) h3)
  have h5 := p5 (transport (r90_1152L5 j) (r90_1152R5 j) h4)
  have h6 := p6 (transport (r90_1152L6 j) (r90_1152R6 j) h5)
  exact transport (r90_1152L7 j) (r90_1152R7 j) h6

theorem r186_1152L0 (j : Nat) :
    Path (X (186+1152*j)) 7 (40+243*j) 2 80
      "EEEEOOE" := by
  have book : Path 560 7 40 2 80
      "EEEEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (186+1152*j)=560+3456*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r186_1152R0 (j : Nat) :
    Path (X (1506+9216*j)) 10 (40+243*j) 2 280
      "EEEOEEEEOE" := by
  have book : Path 4520 10 40 2 280
      "EEEOEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (1506+9216*j)=4520+27648*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r186_1152L1 (j : Nat) :
    Path (Y (1506+9216*j)) 10 (1073+6561*j) 3 338
      "EOEEEEOOEE" := by
  have book : Path 40682 10 1073 3 338
      "EOEEEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1506+9216*j)=40682+248832*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r186_1152R1 (j : Nat) :
    Path (X (16056+98304*j)) 15 (1073+6561*j) 6 44134
      "EOEEEEEOEOOOOEE" := by
  have book : Path 48170 15 1073 6 44134
      "EOEEEEEOEOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (16056+98304*j)=48170+294912*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r186_1152L2 (j : Nat) :
    Path (Y (16056+98304*j)) 15 (3215+19683*j) 5 844
      "EEOOOOOEEEEEEEE" := by
  have book : Path 433532 15 3215 5 844
      "EEOOOOOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (16056+98304*j)=433532+2654208*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r186_1152R2 (j : Nat) :
    Path (X (4011+24576*j)) 13 (3215+19683*j) 7 16735
      "OOEEEOEOOEOEO" := by
  have book : Path 12035 13 3215 7 16735
      "OOEEEOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (4011+24576*j)=12035+73728*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r186_1152L3 (j : Nat) :
    Path (Y (4011+24576*j)) 13 (28919+177147*j) 7 15169
      "OEEOOEOEOEOEO" := by
  have book : Path 108317 13 28919 7 15169
      "OEEOOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (4011+24576*j)=108317+663552*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r186_1152R3 (j : Nat) :
    Path (X (18052+110592*j)) 12 (28919+177147*j) 7 8678
      "EOOOEOEOEOEO" := by
  have book : Path 54158 12 28919 7 8678
      "EOOOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (18052+110592*j)=54158+331776*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r186_1152L4 (j : Nat) :
    Path (Y (18052+110592*j)) 12 (119+729*j) 0 0
      "EEEEEEEEEEEE" := by
  have book : Path 487424 12 119 0 0
      "EEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (18052+110592*j)=487424+2985984*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r186_1152R4 (j : Nat) :
    Path (X (1122+6912*j)) 8 (119+729*j) 2 152
      "EEEOEEEO" := by
  have book : Path 3368 8 119 2 152
      "EEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (1122+6912*j)=3368+20736*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r186_1152L5 (j : Nat) :
    Path (Y (1122+6912*j)) 8 (1066+6561*j) 2 70
      "EOEEEEOE" := by
  have book : Path 30314 8 1066 2 70
      "EOEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (1122+6912*j)=30314+186624*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r186_1152R5 (j : Nat) :
    Path (X (1992+12288*j)) 12 (1066+6561*j) 6 8374
      "EOEEOEOEOOOE" := by
  have book : Path 5978 12 1066 6 8374
      "EOEEOEOEOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (1992+12288*j)=5978+36864*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r186_1152L6 (j : Nat) :
    Path (Y (1992+12288*j)) 12 (9578+59049*j) 6 8372
      "EEOOEOEEOOEO" := by
  have book : Path 53804 12 9578 6 8372
      "EEOOEOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1992+12288*j)=53804+331776*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r186_1152R6 (j : Nat) :
    Path (X (95650+589824*j)) 16 (9578+59049*j) 7 139784
      "EEEOEEOOEOEEOOEO" := by
  have book : Path 286952 16 9578 7 139784
      "EEEOEEOOEOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (95650+589824*j)=286952+1769472*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r186_1152L7 (j : Nat) :
    Path (Y (95650+589824*j)) 16 (1064+6561*j) 3 914
      "EOEEEEEOEOEEEEEE" := by
  have book : Path 2582570 16 1064 3 914
      "EOEEEEEOEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (95650+589824*j)=2582570+15925248*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r186_1152R7 (j : Nat) :
    Path (Y (186+1152*j)) 7 (1064+6561*j) 3 58
      "EOEOOEE" := by
  have book : Path 5042 7 1064 3 58
      "EOEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (186+1152*j)=5042+31104*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem transfer186_1152 (clean : CleanOdd) (j : Nat) :
    Transfer (186+1152*j) := by
  have p0 : Transfer (1506+9216*j) := by
    have eq : 1506+9216*j=66+96*(15+96*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (15+96*j)
  have p1 : Transfer (16056+98304*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p2 : Transfer (4011+24576*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p3 : Transfer (18052+110592*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p4 : Transfer (1122+6912*j) := by
    have eq : 1122+6912*j=66+96*(11+72*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (11+72*j)
  have p5 : Transfer (1992+12288*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p6 : Transfer (95650+589824*j) := by
    have eq : 95650+589824*j=34+192*(498+3072*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (498+3072*j)
  intro hx
  have h0 := p0 (transport (r186_1152L0 j) (r186_1152R0 j) hx)
  have h1 := p1 (transport (r186_1152L1 j) (r186_1152R1 j) h0)
  have h2 := p2 (transport (r186_1152L2 j) (r186_1152R2 j) h1)
  have h3 := p3 (transport (r186_1152L3 j) (r186_1152R3 j) h2)
  have h4 := p4 (transport (r186_1152L4 j) (r186_1152R4 j) h3)
  have h5 := p5 (transport (r186_1152L5 j) (r186_1152R5 j) h4)
  have h6 := p6 (transport (r186_1152L6 j) (r186_1152R6 j) h5)
  exact transport (r186_1152L7 j) (r186_1152R7 j) h6

theorem r282_1152L0 (j : Nat) :
    Path (X (282+1152*j)) 7 (20+81*j) 1 16
      "EEEEOEE" := by
  have book : Path 848 7 20 1 16
      "EEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (282+1152*j)=848+3456*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r282_1152R0 (j : Nat) :
    Path (X (1506+6144*j)) 11 (20+81*j) 2 280
      "EEEOEEEEOEE" := by
  have book : Path 4520 11 20 2 280
      "EEEOEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (1506+6144*j)=4520+18432*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r282_1152L1 (j : Nat) :
    Path (Y (1506+6144*j)) 11 (1610+6561*j) 4 2038
      "EOEEEEOOEEO" := by
  have book : Path 40682 11 1610 4 2038
      "EOEEEEOOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1506+6144*j)=40682+165888*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r282_1152R1 (j : Nat) :
    Path (X (1128+4608*j)) 9 (1610+6561*j) 5 1522
      "EOEEOOEOO" := by
  have book : Path 3386 9 1610 5 1522
      "EOEEOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (1128+4608*j)=3386+13824*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r282_1152L2 (j : Nat) :
    Path (Y (1128+4608*j)) 9 (4823+19683*j) 4 820
      "EEOOEEEOO" := by
  have book : Path 30476 9 4823 4 820
      "EEOOEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (1128+4608*j)=30476+124416*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r282_1152R2 (j : Nat) :
    Path (X (2256+9216*j)) 10 (4823+19683*j) 6 3422
      "EOEOOEOEOO" := by
  have book : Path 6770 10 4823 6 3422
      "EOEOOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (2256+9216*j)=6770+27648*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r282_1152L3 (j : Nat) :
    Path (Y (2256+9216*j)) 10 (14462+59049*j) 5 2612
      "EEOEOEOEOO" := by
  have book : Path 60932 10 14462 5 2612
      "EEOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (2256+9216*j)=60932+248832*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r282_1152R3 (j : Nat) :
    Path (X (36108+147456*j)) 14 (14462+59049*j) 7 36446
      "EOOEEOOEEEOEOO" := by
  have book : Path 108326 14 14462 7 36446
      "EOOEEOOEEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (36108+147456*j)=108326+442368*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r282_1152L4 (j : Nat) :
    Path (Y (36108+147456*j)) 14 (4820+19683*j) 4 1064
      "EEEOOEOEEOEEEE" := by
  have book : Path 974936 14 4820 4 1064
      "EEEOOEOEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (36108+147456*j)=974936+3981312*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r282_1152R4 (j : Nat) :
    Path (X (11424+46656*j)) 6 (4820+19683*j) 2 14
      "EOEOEE" := by
  have book : Path 34274 6 4820 2 14
      "EOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (11424+46656*j)=34274+139968*j by
    unfold X; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r282_1152L5 (j : Nat) :
    Path (Y (11424+46656*j)) 6 (43379+177147*j) 2 44
      "EEOEEO" := by
  have book : Path 308468 6 43379 2 44
      "EEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (11424+46656*j)=308468+1259712*j by
    unfold Y; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem r282_1152R5 (j : Nat) :
    Path (X (18052+73728*j)) 13 (43379+177147*j) 8 30130
      "EOOOEOEOEOEOO" := by
  have book : Path 54158 13 43379 8 30130
      "EOOOEOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (18052+73728*j)=54158+221184*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r282_1152L6 (j : Nat) :
    Path (Y (18052+73728*j)) 13 (179+729*j) 1 4096
      "EEEEEEEEEEEEO" := by
  have book : Path 487424 13 179 1 4096
      "EEEEEEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (18052+73728*j)=487424+1990656*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r282_1152R6 (j : Nat) :
    Path (X (1696+6912*j)) 8 (179+729*j) 2 14
      "EOEOEEEE" := by
  have book : Path 5090 8 179 2 14
      "EOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (1696+6912*j)=5090+20736*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r282_1152L7 (j : Nat) :
    Path (Y (1696+6912*j)) 8 (14498+59049*j) 4 716
      "EEOEEOOO" := by
  have book : Path 45812 8 14498 4 716
      "EEOEEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (1696+6912*j)=45812+186624*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r282_1152R7 (j : Nat) :
    Path (Y (282+1152*j)) 7 (14498+59049*j) 5 682
      "EOEOOOO" := by
  have book : Path 7634 7 14498 5 682
      "EOEOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (282+1152*j)=7634+31104*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem transfer282_1152 (clean : CleanOdd) (j : Nat) :
    Transfer (282+1152*j) := by
  have p0 : Transfer (1506+6144*j) := by
    have eq : 1506+6144*j=66+96*(15+64*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (15+64*j)
  have p1 : Transfer (1128+4608*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p2 : Transfer (2256+9216*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p3 : Transfer (36108+147456*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p4 : Transfer (11424+46656*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p5 : Transfer (18052+73728*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p6 : Transfer (1696+6912*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  intro hx
  have h0 := p0 (transport (r282_1152L0 j) (r282_1152R0 j) hx)
  have h1 := p1 (transport (r282_1152L1 j) (r282_1152R1 j) h0)
  have h2 := p2 (transport (r282_1152L2 j) (r282_1152R2 j) h1)
  have h3 := p3 (transport (r282_1152L3 j) (r282_1152R3 j) h2)
  have h4 := p4 (transport (r282_1152L4 j) (r282_1152R4 j) h3)
  have h5 := p5 (transport (r282_1152L5 j) (r282_1152R5 j) h4)
  have h6 := p6 (transport (r282_1152L6 j) (r282_1152R6 j) h5)
  exact transport (r282_1152L7 j) (r282_1152R7 j) h6

theorem r474_1152L0 (j : Nat) :
    Path (X (474+1152*j)) 7 (101+243*j) 2 112
      "EEEEOEO" := by
  have book : Path 1424 7 101 2 112
      "EEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (474+1152*j)=1424+3456*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r474_1152R0 (j : Nat) :
    Path (X (3810+9216*j)) 10 (101+243*j) 2 536
      "EEEOEEEEEO" := by
  have book : Path 11432 10 101 2 536
      "EEEOEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (3810+9216*j)=11432+27648*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r474_1152L1 (j : Nat) :
    Path (Y (3810+9216*j)) 10 (8140+19683*j) 4 1270
      "EOEEEEOOOE" := by
  have book : Path 102890 10 8140 4 1270
      "EOEEEEOOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (3810+9216*j)=102890+248832*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r474_1152R1 (j : Nat) :
    Path (X (2539+6144*j)) 11 (8140+19683*j) 7 7967
      "OOEEEOOOOOE" := by
  have book : Path 7619 11 8140 7 7967
      "OOEEEOOOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (2539+6144*j)=7619+18432*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r474_1152L2 (j : Nat) :
    Path (Y (2539+6144*j)) 11 (8137+19683*j) 5 1337
      "OEEOOEEOEOE" := by
  have book : Path 68573 11 8137 5 1337
      "OEEOOEEOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (2539+6144*j)=68573+165888*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r474_1152R2 (j : Nat) :
    Path (X (91426+221184*j)) 13 (8137+19683*j) 5 8264
      "EEEOEEOEOOEOE" := by
  have book : Path 274280 13 8137 5 8264
      "EEEOEEOEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (91426+221184*j)=274280+663552*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r474_1152L3 (j : Nat) :
    Path (Y (91426+221184*j)) 13 (904+2187*j) 1 2
      "EOEEEEEEEEEEE" := by
  have book : Path 2468522 13 904 1 2
      "EOEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (91426+221184*j)=2468522+5971968*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r474_1152R3 (j : Nat) :
    Path (X (2536+6144*j)) 11 (904+2187*j) 5 2162
      "EOEEOOEEOOE" := by
  have book : Path 7610 11 904 5 2162
      "EOEEOOEEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (2536+6144*j)=7610+18432*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r474_1152L4 (j : Nat) :
    Path (Y (2536+6144*j)) 11 (301+729*j) 2 20
      "EEOOEEEEEEE" := by
  have book : Path 68492 11 301 2 20
      "EEOOEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2536+6144*j)=68492+165888*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r474_1152R4 (j : Nat) :
    Path (X (2850+6912*j)) 8 (301+729*j) 2 88
      "EEEOEEOE" := by
  have book : Path 8552 8 301 2 88
      "EEEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (2850+6912*j)=8552+20736*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r474_1152L5 (j : Nat) :
    Path (Y (2850+6912*j)) 8 (902+2187*j) 1 2
      "EOEEEEEE" := by
  have book : Path 76970 8 902 1 2
      "EOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2850+6912*j)=76970+186624*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r474_1152R5 (j : Nat) :
    Path (X (2848+6912*j)) 8 (902+2187*j) 3 170
      "EOEOEEEO" := by
  have book : Path 8546 8 902 3 170
      "EOEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (2848+6912*j)=8546+20736*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r474_1152L6 (j : Nat) :
    Path (Y (2848+6912*j)) 8 (8113+19683*j) 3 196
      "EEOEEOOE" := by
  have book : Path 76916 8 8113 3 196
      "EEOEEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (2848+6912*j)=76916+186624*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r474_1152R6 (j : Nat) :
    Path (Y (474+1152*j)) 7 (8113+19683*j) 4 206
      "EOEOOOE" := by
  have book : Path 12818 7 8113 4 206
      "EOEOOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (474+1152*j)=12818+31104*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem transfer474_1152 (clean : CleanOdd) (j : Nat) :
    Transfer (474+1152*j) := by
  have p0 : Transfer (3810+9216*j) := by
    have eq : 3810+9216*j=66+96*(39+96*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (39+96*j)
  have p1 : Transfer (2539+6144*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p2 : Transfer (91426+221184*j) := by
    have eq : 91426+221184*j=34+192*(476+1152*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (476+1152*j)
  have p3 : Transfer (2536+6144*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p4 : Transfer (2850+6912*j) := by
    have eq : 2850+6912*j=66+96*(29+72*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (29+72*j)
  have p5 : Transfer (2848+6912*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  intro hx
  have h0 := p0 (transport (r474_1152L0 j) (r474_1152R0 j) hx)
  have h1 := p1 (transport (r474_1152L1 j) (r474_1152R1 j) h0)
  have h2 := p2 (transport (r474_1152L2 j) (r474_1152R2 j) h1)
  have h3 := p3 (transport (r474_1152L3 j) (r474_1152R3 j) h2)
  have h4 := p4 (transport (r474_1152L4 j) (r474_1152R4 j) h3)
  have h5 := p5 (transport (r474_1152L5 j) (r474_1152R5 j) h4)
  exact transport (r474_1152L6 j) (r474_1152R6 j) h5

theorem r570_1152L0 (j : Nat) :
    Path (X (570+1152*j)) 7 (121+243*j) 2 80
      "EEEEOOE" := by
  have book : Path 1712 7 121 2 80
      "EEEEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (570+1152*j)=1712+3456*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r570_1152R0 (j : Nat) :
    Path (X (4578+9216*j)) 10 (121+243*j) 2 280
      "EEEOEEEEOE" := by
  have book : Path 13736 10 121 2 280
      "EEEOEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (4578+9216*j)=13736+27648*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r570_1152L1 (j : Nat) :
    Path (Y (4578+9216*j)) 10 (3260+6561*j) 3 338
      "EOEEEEOOEE" := by
  have book : Path 123626 10 3260 3 338
      "EOEEEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (4578+9216*j)=123626+248832*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r570_1152R1 (j : Nat) :
    Path (X (3432+6912*j)) 8 (3260+6561*j) 4 422
      "EOEEOOEO" := by
  have book : Path 10298 8 3260 4 422
      "EOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (3432+6912*j)=10298+20736*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r570_1152L2 (j : Nat) :
    Path (Y (3432+6912*j)) 8 (9776+19683*j) 3 188
      "EEOOEEEO" := by
  have book : Path 92684 8 9776 3 188
      "EEOOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (3432+6912*j)=92684+186624*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r570_1152R2 (j : Nat) :
    Path (X (97632+196608*j)) 16 (9776+19683*j) 7 112010
      "EOEOEEOEEEOOEOEO" := by
  have book : Path 292898 16 9776 7 112010
      "EOEOEEOEEEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (97632+196608*j)=292898+589824*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r570_1152L3 (j : Nat) :
    Path (Y (97632+196608*j)) 16 (29324+59049*j) 6 72428
      "EEOEEOEEOOEEEOEO" := by
  have book : Path 2636084 16 29324 6 72428
      "EEOEEOEEOOEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (97632+196608*j)=2636084+5308416*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r570_1152R3 (j : Nat) :
    Path (X (109836+221184*j)) 13 (29324+59049*j) 6 9418
      "EOOEEOOEEEOEO" := by
  have book : Path 329510 13 29324 6 9418
      "EOOEEOOEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (109836+221184*j)=329510+663552*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r570_1152L4 (j : Nat) :
    Path (Y (109836+221184*j)) 13 (29323+59049*j) 4 1064
      "EEEOOEOEEOEEE" := by
  have book : Path 2965592 13 29323 4 1064
      "EEEOOEOEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (109836+221184*j)=2965592+5971968*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r570_1152R4 (j : Nat) :
    Path (X (34752+69984*j)) 5 (29323+59049*j) 2 14
      "EOEOE" := by
  have book : Path 104258 5 29323 2 14
      "EOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (34752+69984*j)=104258+209952*j by
    unfold X; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r570_1152L5 (j : Nat) :
    Path (Y (34752+69984*j)) 5 (87968+177147*j) 1 4
      "EEOEE" := by
  have book : Path 938324 5 87968 1 4
      "EEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (34752+69984*j)=938324+1889568*j by
    unfold Y; omega]
  exact liftAffine (z:=59049) book (by decide) (by decide) j

theorem r570_1152R5 (j : Nat) :
    Path (X (54916+110592*j)) 12 (87968+177147*j) 7 8678
      "EOOOEOEOEOEO" := by
  have book : Path 164750 12 87968 7 8678
      "EOOOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (54916+110592*j)=164750+331776*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r570_1152L6 (j : Nat) :
    Path (Y (54916+110592*j)) 12 (362+729*j) 0 0
      "EEEEEEEEEEEE" := by
  have book : Path 1482752 12 362 0 0
      "EEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (54916+110592*j)=1482752+2985984*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r570_1152R6 (j : Nat) :
    Path (X (3426+6912*j)) 8 (362+729*j) 2 152
      "EEEOEEEO" := by
  have book : Path 10280 8 362 2 152
      "EEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (3426+6912*j)=10280+20736*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r570_1152L7 (j : Nat) :
    Path (Y (3426+6912*j)) 8 (3253+6561*j) 2 70
      "EOEEEEOE" := by
  have book : Path 92522 8 3253 2 70
      "EOEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (3426+6912*j)=92522+186624*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r570_1152R7 (j : Nat) :
    Path (X (24354+49152*j)) 14 (3253+6561*j) 6 33496
      "EEEOEEOEOEOOOE" := by
  have book : Path 73064 14 3253 6 33496
      "EEEOEEOEOEOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (24354+49152*j)=73064+147456*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r570_1152L8 (j : Nat) :
    Path (Y (24354+49152*j)) 14 (1084+2187*j) 3 5650
      "EOEEEEEEEOEEOE" := by
  have book : Path 657578 14 1084 3 5650
      "EOEEEEEEEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (24354+49152*j)=657578+1327104*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r570_1152R8 (j : Nat) :
    Path (X (3424+6912*j)) 8 (1084+2187*j) 3 106
      "EOEOEEOE" := by
  have book : Path 10274 8 1084 3 106
      "EOEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (3424+6912*j)=10274+20736*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r570_1152L9 (j : Nat) :
    Path (Y (3424+6912*j)) 8 (3251+6561*j) 2 44
      "EEOEEOEE" := by
  have book : Path 92468 8 3251 2 44
      "EEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3424+6912*j)=92468+186624*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r570_1152R9 (j : Nat) :
    Path (Y (570+1152*j)) 7 (3251+6561*j) 3 58
      "EOEOOEE" := by
  have book : Path 15410 7 3251 3 58
      "EOEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (570+1152*j)=15410+31104*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem transfer570_1152 (clean : CleanOdd) (j : Nat) :
    Transfer (570+1152*j) := by
  have p0 : Transfer (4578+9216*j) := by
    have eq : 4578+9216*j=66+96*(47+96*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (47+96*j)
  have p1 : Transfer (3432+6912*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p2 : Transfer (97632+196608*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p3 : Transfer (109836+221184*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p4 : Transfer (34752+69984*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p5 : Transfer (54916+110592*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p6 : Transfer (3426+6912*j) := by
    have eq : 3426+6912*j=66+96*(35+72*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (35+72*j)
  have p7 : Transfer (24354+49152*j) := by
    have eq : 24354+49152*j=66+96*(253+512*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (253+512*j)
  have p8 : Transfer (3424+6912*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  intro hx
  have h0 := p0 (transport (r570_1152L0 j) (r570_1152R0 j) hx)
  have h1 := p1 (transport (r570_1152L1 j) (r570_1152R1 j) h0)
  have h2 := p2 (transport (r570_1152L2 j) (r570_1152R2 j) h1)
  have h3 := p3 (transport (r570_1152L3 j) (r570_1152R3 j) h2)
  have h4 := p4 (transport (r570_1152L4 j) (r570_1152R4 j) h3)
  have h5 := p5 (transport (r570_1152L5 j) (r570_1152R5 j) h4)
  have h6 := p6 (transport (r570_1152L6 j) (r570_1152R6 j) h5)
  have h7 := p7 (transport (r570_1152L7 j) (r570_1152R7 j) h6)
  have h8 := p8 (transport (r570_1152L8 j) (r570_1152R8 j) h7)
  exact transport (r570_1152L9 j) (r570_1152R9 j) h8

theorem r666_1152L0 (j : Nat) :
    Path (X (666+1152*j)) 7 (47+81*j) 1 16
      "EEEEOEE" := by
  have book : Path 2000 7 47 1 16
      "EEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (666+1152*j)=2000+3456*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r666_1152R0 (j : Nat) :
    Path (X (27+48*j)) 4 (47+81*j) 2 5
      "OOEE" := by
  have book : Path 83 4 47 2 5
      "OOEE" := by
    unfold Path
    decide +kernel
  rw [show X (27+48*j)=83+144*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r666_1152L1 (j : Nat) :
    Path (Y (27+48*j)) 4 (422+729*j) 2 11
      "OEEO" := by
  have book : Path 749 4 422 2 11
      "OEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (27+48*j)=749+1296*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r666_1152R1 (j : Nat) :
    Path (X (4000+6912*j)) 8 (422+729*j) 2 14
      "EOEOEEEE" := by
  have book : Path 12002 8 422 2 14
      "EOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (4000+6912*j)=12002+20736*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r666_1152L2 (j : Nat) :
    Path (Y (4000+6912*j)) 8 (34181+59049*j) 4 716
      "EEOEEOOO" := by
  have book : Path 108020 8 34181 4 716
      "EEOEEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (4000+6912*j)=108020+186624*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r666_1152R2 (j : Nat) :
    Path (Y (666+1152*j)) 7 (34181+59049*j) 5 682
      "EOEOOOO" := by
  have book : Path 18002 7 34181 5 682
      "EOEOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (666+1152*j)=18002+31104*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem transfer666_1152 (clean : CleanOdd) (j : Nat) :
    Transfer (666+1152*j) := by
  have p0 : Transfer (27+48*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p1 : Transfer (4000+6912*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  intro hx
  have h0 := p0 (transport (r666_1152L0 j) (r666_1152R0 j) hx)
  have h1 := p1 (transport (r666_1152L1 j) (r666_1152R1 j) h0)
  exact transport (r666_1152L2 j) (r666_1152R2 j) h1

theorem r858_1152L0 (j : Nat) :
    Path (X (858+1152*j)) 7 (182+243*j) 2 112
      "EEEEOEO" := by
  have book : Path 2576 7 182 2 112
      "EEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (858+1152*j)=2576+3456*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r858_1152R0 (j : Nat) :
    Path (X (6882+9216*j)) 10 (182+243*j) 2 536
      "EEEOEEEEEO" := by
  have book : Path 20648 10 182 2 536
      "EEEOEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (6882+9216*j)=20648+27648*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r858_1152L1 (j : Nat) :
    Path (Y (6882+9216*j)) 10 (14701+19683*j) 4 1270
      "EOEEEEOOOE" := by
  have book : Path 185834 10 14701 4 1270
      "EOEEEEOOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (6882+9216*j)=185834+248832*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r858_1152R1 (j : Nat) :
    Path (X (4587+6144*j)) 11 (14701+19683*j) 7 7967
      "OOEEEOOOOOE" := by
  have book : Path 13763 11 14701 7 7967
      "OOEEEOOOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (4587+6144*j)=13763+18432*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r858_1152L2 (j : Nat) :
    Path (Y (4587+6144*j)) 11 (14698+19683*j) 5 1337
      "OEEOOEEOEOE" := by
  have book : Path 123869 11 14698 5 1337
      "OEEOOEEOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (4587+6144*j)=123869+165888*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r858_1152R2 (j : Nat) :
    Path (X (165154+221184*j)) 13 (14698+19683*j) 5 8264
      "EEEOEEOEOOEOE" := by
  have book : Path 495464 13 14698 5 8264
      "EEEOEEOEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (165154+221184*j)=495464+663552*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r858_1152L3 (j : Nat) :
    Path (Y (165154+221184*j)) 13 (1633+2187*j) 1 2
      "EOEEEEEEEEEEE" := by
  have book : Path 4459178 13 1633 1 2
      "EOEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (165154+221184*j)=4459178+5971968*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r858_1152R3 (j : Nat) :
    Path (X (4584+6144*j)) 11 (1633+2187*j) 5 2162
      "EOEEOOEEOOE" := by
  have book : Path 13754 11 1633 5 2162
      "EOEEOOEEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (4584+6144*j)=13754+18432*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r858_1152L4 (j : Nat) :
    Path (Y (4584+6144*j)) 11 (544+729*j) 2 20
      "EEOOEEEEEEE" := by
  have book : Path 123788 11 544 2 20
      "EEOOEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (4584+6144*j)=123788+165888*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r858_1152R4 (j : Nat) :
    Path (X (5154+6912*j)) 8 (544+729*j) 2 88
      "EEEOEEOE" := by
  have book : Path 15464 8 544 2 88
      "EEEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (5154+6912*j)=15464+20736*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r858_1152L5 (j : Nat) :
    Path (Y (5154+6912*j)) 8 (1631+2187*j) 1 2
      "EOEEEEEE" := by
  have book : Path 139178 8 1631 1 2
      "EOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (5154+6912*j)=139178+186624*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r858_1152R5 (j : Nat) :
    Path (X (5152+6912*j)) 8 (1631+2187*j) 3 170
      "EOEOEEEO" := by
  have book : Path 15458 8 1631 3 170
      "EOEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (5152+6912*j)=15458+20736*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r858_1152L6 (j : Nat) :
    Path (Y (5152+6912*j)) 8 (14674+19683*j) 3 196
      "EEOEEOOE" := by
  have book : Path 139124 8 14674 3 196
      "EEOEEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (5152+6912*j)=139124+186624*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r858_1152R6 (j : Nat) :
    Path (Y (858+1152*j)) 7 (14674+19683*j) 4 206
      "EOEOOOE" := by
  have book : Path 23186 7 14674 4 206
      "EOEOOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (858+1152*j)=23186+31104*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem transfer858_1152 (clean : CleanOdd) (j : Nat) :
    Transfer (858+1152*j) := by
  have p0 : Transfer (6882+9216*j) := by
    have eq : 6882+9216*j=66+96*(71+96*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (71+96*j)
  have p1 : Transfer (4587+6144*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p2 : Transfer (165154+221184*j) := by
    have eq : 165154+221184*j=34+192*(860+1152*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (860+1152*j)
  have p3 : Transfer (4584+6144*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p4 : Transfer (5154+6912*j) := by
    have eq : 5154+6912*j=66+96*(53+72*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (53+72*j)
  have p5 : Transfer (5152+6912*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  intro hx
  have h0 := p0 (transport (r858_1152L0 j) (r858_1152R0 j) hx)
  have h1 := p1 (transport (r858_1152L1 j) (r858_1152R1 j) h0)
  have h2 := p2 (transport (r858_1152L2 j) (r858_1152R2 j) h1)
  have h3 := p3 (transport (r858_1152L3 j) (r858_1152R3 j) h2)
  have h4 := p4 (transport (r858_1152L4 j) (r858_1152R4 j) h3)
  have h5 := p5 (transport (r858_1152L5 j) (r858_1152R5 j) h4)
  exact transport (r858_1152L6 j) (r858_1152R6 j) h5

theorem r954_1152L0 (j : Nat) :
    Path (X (954+1152*j)) 7 (202+243*j) 2 80
      "EEEEOOE" := by
  have book : Path 2864 7 202 2 80
      "EEEEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (954+1152*j)=2864+3456*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r954_1152R0 (j : Nat) :
    Path (X (7650+9216*j)) 10 (202+243*j) 2 280
      "EEEOEEEEOE" := by
  have book : Path 22952 10 202 2 280
      "EEEOEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (7650+9216*j)=22952+27648*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r954_1152L1 (j : Nat) :
    Path (Y (7650+9216*j)) 10 (5447+6561*j) 3 338
      "EOEEEEOOEE" := by
  have book : Path 206570 10 5447 3 338
      "EOEEEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (7650+9216*j)=206570+248832*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r954_1152R1 (j : Nat) :
    Path (X (81592+98304*j)) 15 (5447+6561*j) 6 44134
      "EOEEEEEOEOOOOEE" := by
  have book : Path 244778 15 5447 6 44134
      "EOEEEEEOEOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (81592+98304*j)=244778+294912*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r954_1152L2 (j : Nat) :
    Path (Y (81592+98304*j)) 15 (16337+19683*j) 5 844
      "EEOOOOOEEEEEEEE" := by
  have book : Path 2203004 15 16337 5 844
      "EEOOOOOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (81592+98304*j)=2203004+2654208*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r954_1152R2 (j : Nat) :
    Path (X (20395+24576*j)) 13 (16337+19683*j) 7 16735
      "OOEEEOEOOEOEO" := by
  have book : Path 61187 13 16337 7 16735
      "OOEEEOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (20395+24576*j)=61187+73728*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r954_1152L3 (j : Nat) :
    Path (Y (20395+24576*j)) 13 (147017+177147*j) 7 15169
      "OEEOOEOEOEOEO" := by
  have book : Path 550685 13 147017 7 15169
      "OEEOOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (20395+24576*j)=550685+663552*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r954_1152R3 (j : Nat) :
    Path (X (163165+196608*j)) 16 (147017+177147*j) 9 136661
      "OEOOEEOOEOEOEOEO" := by
  have book : Path 489497 16 147017 9 136661
      "OEOOEEOOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (163165+196608*j)=489497+589824*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r954_1152L4 (j : Nat) :
    Path (Y (163165+196608*j)) 16 (605+729*j) 2 5
      "OOEEEEEEEEEEEEEE" := by
  have book : Path 4405475 16 605 2 5
      "OOEEEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (163165+196608*j)=4405475+5308416*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r954_1152R4 (j : Nat) :
    Path (X (5730+6912*j)) 8 (605+729*j) 2 152
      "EEEOEEEO" := by
  have book : Path 17192 8 605 2 152
      "EEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (5730+6912*j)=17192+20736*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r954_1152L5 (j : Nat) :
    Path (Y (5730+6912*j)) 8 (5440+6561*j) 2 70
      "EOEEEEOE" := by
  have book : Path 154730 8 5440 2 70
      "EOEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (5730+6912*j)=154730+186624*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r954_1152R5 (j : Nat) :
    Path (X (40738+49152*j)) 14 (5440+6561*j) 6 33496
      "EEEOEEOEOEOOOE" := by
  have book : Path 122216 14 5440 6 33496
      "EEEOEEOEOEOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (40738+49152*j)=122216+147456*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r954_1152L6 (j : Nat) :
    Path (Y (40738+49152*j)) 14 (1813+2187*j) 3 5650
      "EOEEEEEEEOEEOE" := by
  have book : Path 1099946 14 1813 3 5650
      "EOEEEEEEEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (40738+49152*j)=1099946+1327104*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r954_1152R6 (j : Nat) :
    Path (X (5728+6912*j)) 8 (1813+2187*j) 3 106
      "EOEOEEOE" := by
  have book : Path 17186 8 1813 3 106
      "EOEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (5728+6912*j)=17186+20736*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r954_1152L7 (j : Nat) :
    Path (Y (5728+6912*j)) 8 (5438+6561*j) 2 44
      "EEOEEOEE" := by
  have book : Path 154676 8 5438 2 44
      "EEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (5728+6912*j)=154676+186624*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r954_1152R7 (j : Nat) :
    Path (Y (954+1152*j)) 7 (5438+6561*j) 3 58
      "EOEOOEE" := by
  have book : Path 25778 7 5438 3 58
      "EOEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (954+1152*j)=25778+31104*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem transfer954_1152 (clean : CleanOdd) (j : Nat) :
    Transfer (954+1152*j) := by
  have p0 : Transfer (7650+9216*j) := by
    have eq : 7650+9216*j=66+96*(79+96*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (79+96*j)
  have p1 : Transfer (81592+98304*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p2 : Transfer (20395+24576*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p3 : Transfer (163165+196608*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p4 : Transfer (5730+6912*j) := by
    have eq : 5730+6912*j=66+96*(59+72*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (59+72*j)
  have p5 : Transfer (40738+49152*j) := by
    have eq : 40738+49152*j=34+192*(212+256*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (212+256*j)
  have p6 : Transfer (5728+6912*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  intro hx
  have h0 := p0 (transport (r954_1152L0 j) (r954_1152R0 j) hx)
  have h1 := p1 (transport (r954_1152L1 j) (r954_1152R1 j) h0)
  have h2 := p2 (transport (r954_1152L2 j) (r954_1152R2 j) h1)
  have h3 := p3 (transport (r954_1152L3 j) (r954_1152R3 j) h2)
  have h4 := p4 (transport (r954_1152L4 j) (r954_1152R4 j) h3)
  have h5 := p5 (transport (r954_1152L5 j) (r954_1152R5 j) h4)
  have h6 := p6 (transport (r954_1152L6 j) (r954_1152R6 j) h5)
  exact transport (r954_1152L7 j) (r954_1152R7 j) h6

theorem r1050_1152L0 (j : Nat) :
    Path (X (1050+1152*j)) 7 (74+81*j) 1 16
      "EEEEOEE" := by
  have book : Path 3152 7 74 1 16
      "EEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (1050+1152*j)=3152+3456*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1050_1152R0 (j : Nat) :
    Path (X (43+48*j)) 4 (74+81*j) 2 5
      "OOEE" := by
  have book : Path 131 4 74 2 5
      "OOEE" := by
    unfold Path
    decide +kernel
  rw [show X (43+48*j)=131+144*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1050_1152L1 (j : Nat) :
    Path (Y (43+48*j)) 4 (665+729*j) 2 11
      "OEEO" := by
  have book : Path 1181 4 665 2 11
      "OEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (43+48*j)=1181+1296*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1050_1152R1 (j : Nat) :
    Path (X (6304+6912*j)) 8 (665+729*j) 2 14
      "EOEOEEEE" := by
  have book : Path 18914 8 665 2 14
      "EOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (6304+6912*j)=18914+20736*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1050_1152L2 (j : Nat) :
    Path (Y (6304+6912*j)) 8 (53864+59049*j) 4 716
      "EEOEEOOO" := by
  have book : Path 170228 8 53864 4 716
      "EEOEEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (6304+6912*j)=170228+186624*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1050_1152R2 (j : Nat) :
    Path (Y (1050+1152*j)) 7 (53864+59049*j) 5 682
      "EOEOOOO" := by
  have book : Path 28370 7 53864 5 682
      "EOEOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (1050+1152*j)=28370+31104*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem transfer1050_1152 (clean : CleanOdd) (j : Nat) :
    Transfer (1050+1152*j) := by
  have p0 : Transfer (43+48*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p1 : Transfer (6304+6912*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  intro hx
  have h0 := p0 (transport (r1050_1152L0 j) (r1050_1152R0 j) hx)
  have h1 := p1 (transport (r1050_1152L1 j) (r1050_1152R1 j) h0)
  exact transport (r1050_1152L2 j) (r1050_1152R2 j) h1

end Base0Q12H3EvenRank2S1
