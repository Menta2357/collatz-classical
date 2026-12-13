import Base0Q12H3EvenStage2

namespace Base0Q12H3EvenStage2Rest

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

theorem r112_288L0 (j : Nat) :
    Path (X (112+288*j)) 5 (287+729*j) 3 58
      "EOEOO" := by
  have book : Path 338 5 287 3 58
      "EOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (112+288*j)=338+864*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r112_288R0 (j : Nat) :
    Path (X (300+768*j)) 8 (287+729*j) 4 410
      "EOOEEEOO" := by
  have book : Path 902 8 287 4 410
      "EOOEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (300+768*j)=902+2304*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r112_288L1 (j : Nat) :
    Path (Y (300+768*j)) 8 (857+2187*j) 3 152
      "EEEOOOEE" := by
  have book : Path 8120 8 857 3 152
      "EEEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (300+768*j)=8120+20736*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r112_288R1 (j : Nat) :
    Path (Y (112+288*j)) 5 (857+2187*j) 2 28
      "EEOEO" := by
  have book : Path 3044 5 857 2 28
      "EEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (112+288*j)=3044+7776*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem transfer112_288 (clean : CleanOdd) (j : Nat) :
    Transfer (112+288*j) := by
  have p0 : Transfer (300+768*j) := by
    have eq : (300+768*j)=12+96*(3+8*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenStage1.transfer12_96 clean (3+8*j) (by intro q h; unfold Base0Corte58Q12.aQ at h; omega)
  intro hx
  have h0 := p0 (transport (r112_288L0 j) (r112_288R0 j) hx)
  exact transport (r112_288L1 j) (r112_288R1 j) h0

theorem r208_288L0 (j : Nat) :
    Path (X (208+288*j)) 5 (530+729*j) 3 58
      "EOEOO" := by
  have book : Path 626 5 530 3 58
      "EOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (208+288*j)=626+864*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r208_288R0 (j : Nat) :
    Path (X (556+768*j)) 8 (530+729*j) 4 410
      "EOOEEEOO" := by
  have book : Path 1670 8 530 4 410
      "EOOEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (556+768*j)=1670+2304*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r208_288L1 (j : Nat) :
    Path (Y (556+768*j)) 8 (1586+2187*j) 3 152
      "EEEOOOEE" := by
  have book : Path 15032 8 1586 3 152
      "EEEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (556+768*j)=15032+20736*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r208_288R1 (j : Nat) :
    Path (Y (208+288*j)) 5 (1586+2187*j) 2 28
      "EEOEO" := by
  have book : Path 5636 5 1586 2 28
      "EEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (208+288*j)=5636+7776*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem transfer208_288 (clean : CleanOdd) (j : Nat) :
    Transfer (208+288*j) := by
  have p0 : Transfer (556+768*j) := by
    have eq : (556+768*j)=76+96*(5+8*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenStage1.transfer76_96 clean (5+8*j)
  intro hx
  have h0 := p0 (transport (r208_288L0 j) (r208_288R0 j) hx)
  exact transport (r208_288L1 j) (r208_288R1 j) h0

theorem r28_288L0 (j : Nat) :
    Path (X (28+288*j)) 5 (74+729*j) 3 46
      "EOOEO" := by
  have book : Path 86 5 74 3 46
      "EOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (28+288*j)=86+864*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r28_288R0 (j : Nat) :
    Path (X (76+768*j)) 8 (74+729*j) 4 314
      "EOOEEOEO" := by
  have book : Path 230 8 74 4 314
      "EOOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (76+768*j)=230+2304*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r28_288L1 (j : Nat) :
    Path (Y (76+768*j)) 8 (73+729*j) 2 40
      "EEEOOEEE" := by
  have book : Path 2072 8 73 2 40
      "EEEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (76+768*j)=2072+20736*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r28_288R1 (j : Nat) :
    Path (Y (28+288*j)) 5 (73+729*j) 1 8
      "EEEOE" := by
  have book : Path 776 5 73 1 8
      "EEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (28+288*j)=776+7776*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem transfer28_288 (clean : CleanOdd) (j : Nat) :
    Transfer (28+288*j) := by
  have p0 : Transfer (76+768*j) := by
    have eq : (76+768*j)=76+96*(0+8*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenStage1.transfer76_96 clean (0+8*j)
  intro hx
  have h0 := p0 (transport (r28_288L0 j) (r28_288R0 j) hx)
  exact transport (r28_288L1 j) (r28_288R1 j) h0

theorem r220_288L0 (j : Nat) :
    Path (X (220+288*j)) 5 (560+729*j) 3 46
      "EOOEO" := by
  have book : Path 662 5 560 3 46
      "EOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (220+288*j)=662+864*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r220_288R0 (j : Nat) :
    Path (X (588+768*j)) 8 (560+729*j) 4 314
      "EOOEEOEO" := by
  have book : Path 1766 8 560 4 314
      "EOOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (588+768*j)=1766+2304*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r220_288L1 (j : Nat) :
    Path (Y (588+768*j)) 8 (559+729*j) 2 40
      "EEEOOEEE" := by
  have book : Path 15896 8 559 2 40
      "EEEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (588+768*j)=15896+20736*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r220_288R1 (j : Nat) :
    Path (Y (220+288*j)) 5 (559+729*j) 1 8
      "EEEOE" := by
  have book : Path 5960 5 559 1 8
      "EEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (220+288*j)=5960+7776*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem transfer220_288 (clean : CleanOdd) (j : Nat) :
    Transfer (220+288*j) := by
  have p0 : Transfer (588+768*j) := by
    have eq : (588+768*j)=12+96*(6+8*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenStage1.transfer12_96 clean (6+8*j) (by intro q h; unfold Base0Corte58Q12.aQ at h; omega)
  intro hx
  have h0 := p0 (transport (r220_288L0 j) (r220_288R0 j) hx)
  exact transport (r220_288L1 j) (r220_288R1 j) h0

theorem r48_288L0 (j : Nat) :
    Path (X (48+288*j)) 5 (125+729*j) 3 58
      "EOEOO" := by
  have book : Path 146 5 125 3 58
      "EOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (48+288*j)=146+864*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r48_288R0 (j : Nat) :
    Path (X (97+576*j)) 6 (125+729*j) 3 89
      "OEEEOO" := by
  have book : Path 293 6 125 3 89
      "OEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (97+576*j)=293+1728*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r48_288L1 (j : Nat) :
    Path (Y (97+576*j)) 6 (3341+19683*j) 4 65
      "OOOOEE" := by
  have book : Path 2639 6 3341 4 65
      "OOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (97+576*j)=2639+15552*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r48_288R1 (j : Nat) :
    Path (X (2344+13824*j)) 9 (3341+19683*j) 5 1330
      "EOEEOOOEO" := by
  have book : Path 7034 9 3341 5 1330
      "EOEEOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (2344+13824*j)=7034+41472*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r48_288L2 (j : Nat) :
    Path (Y (2344+13824*j)) 9 (30050+177147*j) 5 1756
      "EEOOEEOOO" := by
  have book : Path 63308 9 30050 5 1756
      "EEOOEEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (2344+13824*j)=63308+373248*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r48_288R2 (j : Nat) :
    Path (X (2083+12288*j)) 12 (30050+177147*j) 9 46367
      "OOEOEOOEOOOO" := by
  have book : Path 6251 12 30050 9 46367
      "OOEOEOOEOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (2083+12288*j)=6251+36864*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r48_288L3 (j : Nat) :
    Path (Y (2083+12288*j)) 12 (371+2187*j) 3 569
      "OEEEOEEEEOEE" := by
  have book : Path 56261 12 371 3 569
      "OEEEOEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2083+12288*j)=56261+331776*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r48_288R3 (j : Nat) :
    Path (Y (48+288*j)) 5 (371+2187*j) 2 28
      "EEOEO" := by
  have book : Path 1316 5 371 2 28
      "EEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (48+288*j)=1316+7776*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem transfer48_288 (clean : CleanOdd) (j : Nat) :
    Transfer (48+288*j) := by
  have p0 : Transfer (97+576*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p1 : Transfer (2344+13824*j) := by
    have eq : (2344+13824*j)=40+96*(24+144*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenStage1.transfer40_96 clean (24+144*j)
  have p2 : Transfer (2083+12288*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  intro hx
  have h0 := p0 (transport (r48_288L0 j) (r48_288R0 j) hx)
  have h1 := p1 (transport (r48_288L1 j) (r48_288R1 j) h0)
  have h2 := p2 (transport (r48_288L2 j) (r48_288R2 j) h1)
  exact transport (r48_288L3 j) (r48_288R3 j) h2

theorem r240_288L0 (j : Nat) :
    Path (X (240+288*j)) 5 (611+729*j) 3 58
      "EOEOO" := by
  have book : Path 722 5 611 3 58
      "EOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (240+288*j)=722+864*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r240_288R0 (j : Nat) :
    Path (X (481+576*j)) 6 (611+729*j) 3 89
      "OEEEOO" := by
  have book : Path 1445 6 611 3 89
      "OEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (481+576*j)=1445+1728*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r240_288L1 (j : Nat) :
    Path (Y (481+576*j)) 6 (16463+19683*j) 4 65
      "OOOOEE" := by
  have book : Path 13007 6 16463 4 65
      "OOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (481+576*j)=13007+15552*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r240_288R1 (j : Nat) :
    Path (X (11560+13824*j)) 9 (16463+19683*j) 5 1330
      "EOEEOOOEO" := by
  have book : Path 34682 9 16463 5 1330
      "EOEEOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (11560+13824*j)=34682+41472*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r240_288L2 (j : Nat) :
    Path (Y (11560+13824*j)) 9 (148148+177147*j) 5 1756
      "EEOOEEOOO" := by
  have book : Path 312140 9 148148 5 1756
      "EEOOEEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (11560+13824*j)=312140+373248*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r240_288R2 (j : Nat) :
    Path (X (10275+12288*j)) 12 (148148+177147*j) 9 46367
      "OOEOEOOEOOOO" := by
  have book : Path 30827 12 148148 9 46367
      "OOEOEOOEOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (10275+12288*j)=30827+36864*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r240_288L3 (j : Nat) :
    Path (Y (10275+12288*j)) 12 (1829+2187*j) 3 569
      "OEEEOEEEEOEE" := by
  have book : Path 277445 12 1829 3 569
      "OEEEOEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (10275+12288*j)=277445+331776*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r240_288R3 (j : Nat) :
    Path (Y (240+288*j)) 5 (1829+2187*j) 2 28
      "EEOEO" := by
  have book : Path 6500 5 1829 2 28
      "EEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (240+288*j)=6500+7776*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem transfer240_288 (clean : CleanOdd) (j : Nat) :
    Transfer (240+288*j) := by
  have p0 : Transfer (481+576*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p1 : Transfer (11560+13824*j) := by
    have eq : (11560+13824*j)=40+96*(120+144*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenStage1.transfer40_96 clean (120+144*j)
  have p2 : Transfer (10275+12288*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  intro hx
  have h0 := p0 (transport (r240_288L0 j) (r240_288R0 j) hx)
  have h1 := p1 (transport (r240_288L1 j) (r240_288R1 j) h0)
  have h2 := p2 (transport (r240_288L2 j) (r240_288R2 j) h1)
  exact transport (r240_288L3 j) (r240_288R3 j) h2

theorem r60_288L0 (j : Nat) :
    Path (X (60+288*j)) 5 (155+729*j) 3 46
      "EOOEO" := by
  have book : Path 182 5 155 3 46
      "EOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (60+288*j)=182+864*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r60_288R0 (j : Nat) :
    Path (X (121+576*j)) 6 (155+729*j) 3 65
      "OEEOEO" := by
  have book : Path 365 6 155 3 65
      "OEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (121+576*j)=365+1728*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r60_288L1 (j : Nat) :
    Path (Y (121+576*j)) 6 (1387+6561*j) 3 19
      "OOOEEE" := by
  have book : Path 3287 6 1387 3 19
      "OOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (121+576*j)=3287+15552*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r60_288R1 (j : Nat) :
    Path (X (2920+13824*j)) 9 (1387+6561*j) 4 422
      "EOEEOOEOE" := by
  have book : Path 8762 9 1387 4 422
      "EOEEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (2920+13824*j)=8762+41472*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r60_288L2 (j : Nat) :
    Path (Y (2920+13824*j)) 9 (4159+19683*j) 3 188
      "EEOOEEEOE" := by
  have book : Path 78860 9 4159 3 188
      "EEOOEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (2920+13824*j)=78860+373248*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r60_288R2 (j : Nat) :
    Path (X (2595+12288*j)) 12 (4159+19683*j) 7 5095
      "OOEOEOOEOEOE" := by
  have book : Path 7787 12 4159 7 5095
      "OOEOEOOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (2595+12288*j)=7787+36864*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r60_288L3 (j : Nat) :
    Path (Y (2595+12288*j)) 12 (154+729*j) 2 19
      "OEEEOEEEEEEE" := by
  have book : Path 70085 12 154 2 19
      "OEEEOEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2595+12288*j)=70085+331776*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r60_288R3 (j : Nat) :
    Path (Y (60+288*j)) 5 (154+729*j) 1 8
      "EEEOE" := by
  have book : Path 1640 5 154 1 8
      "EEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (60+288*j)=1640+7776*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem transfer60_288 (clean : CleanOdd) (j : Nat) :
    Transfer (60+288*j) := by
  have p0 : Transfer (121+576*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p1 : Transfer (2920+13824*j) := by
    have eq : (2920+13824*j)=40+96*(30+144*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenStage1.transfer40_96 clean (30+144*j)
  have p2 : Transfer (2595+12288*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  intro hx
  have h0 := p0 (transport (r60_288L0 j) (r60_288R0 j) hx)
  have h1 := p1 (transport (r60_288L1 j) (r60_288R1 j) h0)
  have h2 := p2 (transport (r60_288L2 j) (r60_288R2 j) h1)
  exact transport (r60_288L3 j) (r60_288R3 j) h2

theorem r156_288L0 (j : Nat) :
    Path (X (156+288*j)) 5 (398+729*j) 3 46
      "EOOEO" := by
  have book : Path 470 5 398 3 46
      "EOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (156+288*j)=470+864*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r156_288R0 (j : Nat) :
    Path (X (313+576*j)) 6 (398+729*j) 3 65
      "OEEOEO" := by
  have book : Path 941 6 398 3 65
      "OEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (313+576*j)=941+1728*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r156_288L1 (j : Nat) :
    Path (Y (313+576*j)) 6 (3574+6561*j) 3 19
      "OOOEEE" := by
  have book : Path 8471 6 3574 3 19
      "OOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (313+576*j)=8471+15552*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r156_288R1 (j : Nat) :
    Path (X (26769+49152*j)) 14 (3574+6561*j) 6 11155
      "OEEEEOEOOOOEEE" := by
  have book : Path 80309 14 3574 6 11155
      "OEEEEOEOOOOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (26769+49152*j)=80309+147456*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r156_288L2 (j : Nat) :
    Path (Y (26769+49152*j)) 14 (10720+19683*j) 5 211
      "OOOOOEEEEEEEEE" := by
  have book : Path 722783 14 10720 5 211
      "OOOOOEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (26769+49152*j)=722783+1327104*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r156_288R2 (j : Nat) :
    Path (X (6691+12288*j)) 12 (10720+19683*j) 7 5095
      "OOEOEOOEOEOE" := by
  have book : Path 20075 12 10720 7 5095
      "OOEOEOOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (6691+12288*j)=20075+36864*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r156_288L3 (j : Nat) :
    Path (Y (6691+12288*j)) 12 (397+729*j) 2 19
      "OEEEOEEEEEEE" := by
  have book : Path 180677 12 397 2 19
      "OEEEOEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (6691+12288*j)=180677+331776*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r156_288R3 (j : Nat) :
    Path (Y (156+288*j)) 5 (397+729*j) 1 8
      "EEEOE" := by
  have book : Path 4232 5 397 1 8
      "EEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (156+288*j)=4232+7776*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem transfer156_288 (clean : CleanOdd) (j : Nat) :
    Transfer (156+288*j) := by
  have p0 : Transfer (313+576*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p1 : Transfer (26769+49152*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p2 : Transfer (6691+12288*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  intro hx
  have h0 := p0 (transport (r156_288L0 j) (r156_288R0 j) hx)
  have h1 := p1 (transport (r156_288L1 j) (r156_288R1 j) h0)
  have h2 := p2 (transport (r156_288L2 j) (r156_288R2 j) h1)
  exact transport (r156_288L3 j) (r156_288R3 j) h2

theorem r480_768L0 (j : Nat) :
    Path (X (480+768*j)) 8 (458+729*j) 4 446
      "EOEOEEOO" := by
  have book : Path 1442 8 458 4 446
      "EOEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (480+768*j)=1442+2304*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r480_768R0 (j : Nat) :
    Path (X (721+1152*j)) 7 (458+729*j) 3 169
      "OEEEEOO" := by
  have book : Path 2165 7 458 3 169
      "OEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (721+1152*j)=2165+3456*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r480_768L1 (j : Nat) :
    Path (Y (721+1152*j)) 7 (110990+177147*j) 6 697
      "OOOOOEO" := by
  have book : Path 19487 7 110990 6 697
      "OOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (721+1152*j)=19487+31104*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r480_768R1 (j : Nat) :
    Path (X (12991+20736*j)) 8 (110990+177147*j) 6 665
      "OOOOOOEE" := by
  have book : Path 38975 8 110990 6 665
      "OOOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (12991+20736*j)=38975+62208*j by
    unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r480_768L2 (j : Nat) :
    Path (Y (12991+20736*j)) 8 (332966+531441*j) 5 485
      "OEOOEOEO" := by
  have book : Path 350777 8 332966 5 485
      "OEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (12991+20736*j)=350777+559872*j by
    unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r480_768R2 (j : Nat) :
    Path (X (207867+331776*j)) 12 (332966+531441*j) 7 8975
      "OOEEOEOOEOEO" := by
  have book : Path 623603 12 332966 7 8975
      "OOEEOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (207867+331776*j)=623603+995328*j by
    unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r480_768L3 (j : Nat) :
    Path (Y (207867+331776*j)) 12 (12332+19683*j) 2 11
      "OEEOEEEEEEEE" := by
  have book : Path 5612429 12 12332 2 11
      "OEEOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (207867+331776*j)=5612429+8957952*j by
    unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r480_768R3 (j : Nat) :
    Path (X (2164+3456*j)) 7 (12332+19683*j) 5 454
      "EOOOOEO" := by
  have book : Path 6494 7 12332 5 454
      "EOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (2164+3456*j)=6494+10368*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r480_768L4 (j : Nat) :
    Path (Y (2164+3456*j)) 7 (1370+2187*j) 1 16
      "EEEEOEE" := by
  have book : Path 58448 7 1370 1 16
      "EEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2164+3456*j)=58448+93312*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r480_768R4 (j : Nat) :
    Path (Y (480+768*j)) 8 (1370+2187*j) 3 260
      "EEOEEOEO" := by
  have book : Path 12980 8 1370 3 260
      "EEOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (480+768*j)=12980+20736*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem transfer480_768 (clean : CleanOdd) (j : Nat) :
    Transfer (480+768*j) := by
  have p0 : Transfer (721+1152*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p1 : Transfer (12991+20736*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p2 : Transfer (207867+331776*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p3 : Transfer (2164+3456*j) := by
    have eq : (2164+3456*j)=52+96*(22+36*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenStage1.transfer52_96 clean (22+36*j)
  intro hx
  have h0 := p0 (transport (r480_768L0 j) (r480_768R0 j) hx)
  have h1 := p1 (transport (r480_768L1 j) (r480_768R1 j) h0)
  have h2 := p2 (transport (r480_768L2 j) (r480_768R2 j) h1)
  have h3 := p3 (transport (r480_768L3 j) (r480_768R3 j) h2)
  exact transport (r480_768L4 j) (r480_768R4 j) h3

theorem r672_768L0 (j : Nat) :
    Path (X (672+768*j)) 8 (71+81*j) 2 14
      "EOEOEEEE" := by
  have book : Path 2018 8 71 2 14
      "EOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (672+768*j)=2018+2304*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r672_768R0 (j : Nat) :
    Path (X (504+576*j)) 6 (71+81*j) 1 2
      "EOEEEE" := by
  have book : Path 1514 6 71 1 2
      "EOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (504+576*j)=1514+1728*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r672_768L1 (j : Nat) :
    Path (Y (504+576*j)) 6 (17252+19683*j) 4 260
      "EEOOOO" := by
  have book : Path 13628 6 17252 4 260
      "EEOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (504+576*j)=13628+15552*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r672_768R1 (j : Nat) :
    Path (X (1550808+1769472*j)) 16 (17252+19683*j) 5 87554
      "EOEEEOEEEOEEEEOO" := by
  have book : Path 4652426 16 17252 5 87554
      "EOEEEOEEEOEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (1550808+1769472*j)=4652426+5308416*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r672_768L2 (j : Nat) :
    Path (Y (1550808+1769472*j)) 16 (51752+59049*j) 4 356
      "EEOOOEEOEEEEEEEE" := by
  have book : Path 41871836 16 51752 4 356
      "EEOOOEEOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1550808+1769472*j)=41871836+47775744*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r672_768R2 (j : Nat) :
    Path (X (129228+147456*j)) 14 (51752+59049*j) 7 35486
      "EOOEEOEEOEOOEO" := by
  have book : Path 387686 14 51752 7 35486
      "EOOEEOEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (129228+147456*j)=387686+442368*j by
    unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r672_768L3 (j : Nat) :
    Path (Y (129228+147456*j)) 14 (5750+6561*j) 3 248
      "EEEOOEEOEEEEEE" := by
  have book : Path 3489176 14 5750 3 248
      "EEEOOEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (129228+147456*j)=3489176+3981312*j by
    unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r672_768R3 (j : Nat) :
    Path (Y (672+768*j)) 8 (5750+6561*j) 4 716
      "EEOEEOOO" := by
  have book : Path 18164 8 5750 4 716
      "EEOEEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (672+768*j)=18164+20736*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem transfer672_768 (clean : CleanOdd) (j : Nat) :
    Transfer (672+768*j) := by
  have p0 : Transfer (504+576*j) := by
    have eq : (504+576*j)=24+96*(5+6*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenStage1.transfer24_96 clean (5+6*j)
  have p1 : Transfer (1550808+1769472*j) := by
    have eq : (1550808+1769472*j)=24+96*(16154+18432*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenStage1.transfer24_96 clean (16154+18432*j)
  have p2 : Transfer (129228+147456*j) := by
    have eq : (129228+147456*j)=12+96*(1346+1536*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenStage1.transfer12_96 clean (1346+1536*j) (by intro q h; unfold Base0Corte58Q12.aQ at h; omega)
  intro hx
  have h0 := p0 (transport (r672_768L0 j) (r672_768R0 j) hx)
  have h1 := p1 (transport (r672_768L1 j) (r672_768R1 j) h0)
  have h2 := p2 (transport (r672_768L2 j) (r672_768R2 j) h1)
  exact transport (r672_768L3 j) (r672_768R3 j) h2

end Base0Q12H3EvenStage2Rest
