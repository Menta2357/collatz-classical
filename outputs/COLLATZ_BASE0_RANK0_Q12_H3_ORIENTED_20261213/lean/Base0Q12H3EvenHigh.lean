import Base0Q12H3EvenRank2Selector

namespace Base0Q12H3EvenHigh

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

theorem r30L0 (j : Nat) :
    Path (X (30+96*j)) 5 (80+243*j) 3 76 "EEOOO" := by
  have book : Path 92 5 80 3 76 "EEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (30+96*j)=92+288*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r30R0 (j : Nat) :
    Path (X (994+3072*j)) 10 (80+243*j) 3 1352 "EEEOEEEEOO" := by
  have book : Path 2984 10 80 3 1352 "EEEOEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (994+3072*j)=2984+9216*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r30L1 (j : Nat) :
    Path (Y (994+3072*j)) 10 (2126+6561*j) 4 1526 "EOEEEEOOEO" := by
  have book : Path 26858 10 2126 4 1526 "EOEEEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (994+3072*j)=26858+82944*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r30R1 (j : Nat) :
    Path (X (372+1152*j)) 7 (2126+6561*j) 5 454 "EOOOOEO" := by
  have book : Path 1118 7 2126 5 454 "EOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (372+1152*j)=1118+3456*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r30L2 (j : Nat) :
    Path (Y (372+1152*j)) 7 (236+729*j) 1 16 "EEEEOEE" := by
  have book : Path 10064 7 236 1 16 "EEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (372+1152*j)=10064+31104*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r30R2 (j : Nat) :
    Path (X (61+192*j)) 6 (236+729*j) 4 119 "OEOOEO" := by
  have book : Path 185 6 236 4 119 "OEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (61+192*j)=185+576*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r30L3 (j : Nat) :
    Path (Y (61+192*j)) 6 (704+2187*j) 3 47 "OOEEEO" := by
  have book : Path 1667 6 704 3 47 "OOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (61+192*j)=1667+5184*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r30R3 (j : Nat) :
    Path (X (5922+18432*j)) 11 (704+2187*j) 4 2584 "EEEOEEOEOEO" := by
  have book : Path 17768 11 704 4 2584 "EEEOEEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (5922+18432*j)=17768+55296*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r30L4 (j : Nat) :
    Path (Y (5922+18432*j)) 11 (703+2187*j) 2 518 "EOEEEEEEEOE" := by
  have book : Path 159914 11 703 2 518 "EOEEEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (5922+18432*j)=159914+497664*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r30R4 (j : Nat) :
    Path (X (832+2592*j)) 5 (703+2187*j) 2 14 "EOEOE" := by
  have book : Path 2498 5 703 2 14 "EOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (832+2592*j)=2498+7776*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r30L5 (j : Nat) :
    Path (Y (832+2592*j)) 5 (2108+6561*j) 1 4 "EEOEE" := by
  have book : Path 22484 5 2108 1 4 "EEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (832+2592*j)=22484+69984*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r30R5 (j : Nat) :
    Path (X (63114+196608*j)) 16 (2108+6561*j) 6 118112 "EEEEEOEEOOEOEOEO" := by
  have book : Path 189344 16 2108 6 118112 "EEEEEOEEOOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (63114+196608*j)=189344+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r30L6 (j : Nat) :
    Path (Y (63114+196608*j)) 16 (18956+59049*j) 6 12974 "EOEOEEOOOEEEEOEE" := by
  have book : Path 1704098 16 18956 6 12974 "EOEOEEOOOEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (63114+196608*j)=1704098+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r30R6 (j : Nat) :
    Path (X (17749+55296*j)) 11 (18956+59049*j) 6 3367 "OEOEOEOEOEO" := by
  have book : Path 53249 11 18956 6 3367 "OEOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (17749+55296*j)=53249+165888*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r30L7 (j : Nat) :
    Path (Y (17749+55296*j)) 11 (56864+177147*j) 5 1423 "OOEOEEOEEEO" := by
  have book : Path 479243 11 56864 5 1423 "OOEOEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (17749+55296*j)=479243+1492992*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r30R7 (j : Nat) :
    Path (X (63108+196608*j)) 16 (56864+177147*j) 9 135446 "EOOOEOEOEOEOEOEO" := by
  have book : Path 189326 16 56864 9 135446 "EOOOEOEOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (63108+196608*j)=189326+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r30L8 (j : Nat) :
    Path (Y (63108+196608*j)) 16 (26+81*j) 0 0 "EEEEEEEEEEEEEEEE" := by
  have book : Path 1703936 16 26 0 0 "EEEEEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (63108+196608*j)=1703936+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r30R8 (j : Nat) :
    Path (X (738+2304*j)) 8 (26+81*j) 1 8 "EEEOEEEE" := by
  have book : Path 2216 8 26 1 8 "EEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (738+2304*j)=2216+6912*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r30L9 (j : Nat) :
    Path (Y (738+2304*j)) 8 (2105+6561*j) 3 338 "EOEEEEOO" := by
  have book : Path 19946 8 2105 3 338 "EOEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (738+2304*j)=19946+62208*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r30R9 (j : Nat) :
    Path (Y (30+96*j)) 5 (2105+6561*j) 4 130 "EOOOO" := by
  have book : Path 830 5 2105 4 130 "EOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (30+96*j)=830+2592*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem transfer30_96 (clean : CleanOdd) (j : Nat) :
    Transfer (30+96*j) := by
  have p0 : Transfer (994+3072*j) := by
    have eq : 994+3072*j=34+192*(5+16*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (5+16*j)
  have p1 : Transfer (372+1152*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p2 : Transfer (61+192*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p3 : Transfer (5922+18432*j) := by
    have eq : 5922+18432*j=66+96*(61+192*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (61+192*j)
  have p4 : Transfer (832+2592*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p5 : Transfer (63114+196608*j) := by
    have eq : 63114+196608*j=138+384*(164+512*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S3.transfer138_384 clean (164+512*j)
  have p6 : Transfer (17749+55296*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p7 : Transfer (63108+196608*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p8 : Transfer (738+2304*j) := by
    have eq : 738+2304*j=66+96*(7+24*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (7+24*j)
  intro hx
  have h0 := p0 (transport (r30L0 j) (r30R0 j) hx)
  have h1 := p1 (transport (r30L1 j) (r30R1 j) h0)
  have h2 := p2 (transport (r30L2 j) (r30R2 j) h1)
  have h3 := p3 (transport (r30L3 j) (r30R3 j) h2)
  have h4 := p4 (transport (r30L4 j) (r30R4 j) h3)
  have h5 := p5 (transport (r30L5 j) (r30R5 j) h4)
  have h6 := p6 (transport (r30L6 j) (r30R6 j) h5)
  have h7 := p7 (transport (r30L7 j) (r30R7 j) h6)
  have h8 := p8 (transport (r30L8 j) (r30R8 j) h7)
  exact transport (r30L9 j) (r30R9 j) h8

theorem r78L0 (j : Nat) :
    Path (X (78+96*j)) 5 (67+81*j) 2 20 "EEOOE" := by
  have book : Path 236 5 67 2 20 "EEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (78+96*j)=236+288*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r78R0 (j : Nat) :
    Path (X (2530+3072*j)) 10 (67+81*j) 2 280 "EEEOEEEEOE" := by
  have book : Path 7592 10 67 2 280 "EEEOEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (2530+3072*j)=7592+9216*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r78L1 (j : Nat) :
    Path (Y (2530+3072*j)) 10 (1802+2187*j) 3 338 "EOEEEEOOEE" := by
  have book : Path 68330 10 1802 3 338 "EOEEEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2530+3072*j)=68330+82944*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r78R1 (j : Nat) :
    Path (X (1896+2304*j)) 8 (1802+2187*j) 4 422 "EOEEOOEO" := by
  have book : Path 5690 8 1802 4 422 "EOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1896+2304*j)=5690+6912*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r78L2 (j : Nat) :
    Path (Y (1896+2304*j)) 8 (5402+6561*j) 3 188 "EEOOEEEO" := by
  have book : Path 51212 8 5402 3 188 "EEOOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1896+2304*j)=51212+62208*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r78R2 (j : Nat) :
    Path (X (5056+6144*j)) 11 (5402+6561*j) 6 4366 "EOEOEOOEOEO" := by
  have book : Path 15170 11 5402 6 4366 "EOEOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (5056+6144*j)=15170+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r78L3 (j : Nat) :
    Path (Y (5056+6144*j)) 11 (200+243*j) 1 4 "EEOEEEEEEEE" := by
  have book : Path 136532 11 200 1 4 "EEOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (5056+6144*j)=136532+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r78R3 (j : Nat) :
    Path (X (1890+2304*j)) 8 (200+243*j) 2 152 "EEEOEEEO" := by
  have book : Path 5672 8 200 2 152 "EEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (1890+2304*j)=5672+6912*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r78L4 (j : Nat) :
    Path (Y (1890+2304*j)) 8 (1795+2187*j) 2 70 "EOEEEEOE" := by
  have book : Path 51050 8 1795 2 70 "EOEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (1890+2304*j)=51050+62208*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r78R4 (j : Nat) :
    Path (Y (78+96*j)) 5 (1795+2187*j) 3 38 "EOOOE" := by
  have book : Path 2126 5 1795 3 38 "EOOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (78+96*j)=2126+2592*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem transfer78_96 (clean : CleanOdd) (j : Nat) :
    Transfer (78+96*j) := by
  have p0 : Transfer (2530+3072*j) := by
    have eq : 2530+3072*j=34+192*(13+16*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (13+16*j)
  have p1 : Transfer (1896+2304*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p2 : Transfer (5056+6144*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p3 : Transfer (1890+2304*j) := by
    have eq : 1890+2304*j=66+96*(19+24*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (19+24*j)
  intro hx
  have h0 := p0 (transport (r78L0 j) (r78R0 j) hx)
  have h1 := p1 (transport (r78L1 j) (r78R1 j) h0)
  have h2 := p2 (transport (r78L2 j) (r78R2 j) h1)
  have h3 := p3 (transport (r78L3 j) (r78R3 j) h2)
  exact transport (r78L4 j) (r78R4 j) h3

theorem r54L0 (j : Nat) :
    Path (X (54+96*j)) 5 (47+81*j) 2 28 "EEOEO" := by
  have book : Path 164 5 47 2 28 "EEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (54+96*j)=164+288*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r54R0 (j : Nat) :
    Path (X (1762+3072*j)) 10 (47+81*j) 2 536 "EEEOEEEEEO" := by
  have book : Path 5288 10 47 2 536 "EEEOEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (1762+3072*j)=5288+9216*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r54L1 (j : Nat) :
    Path (Y (1762+3072*j)) 10 (3766+6561*j) 4 1270 "EOEEEEOOOE" := by
  have book : Path 47594 10 3766 4 1270 "EOEEEEOOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (1762+3072*j)=47594+82944*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r54R1 (j : Nat) :
    Path (X (3522+6144*j)) 11 (3766+6561*j) 6 8696 "EEEOEOOOOOE" := by
  have book : Path 10568 11 3766 6 8696 "EEEOEOOOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (3522+6144*j)=10568+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r54L2 (j : Nat) :
    Path (Y (3522+6144*j)) 11 (418+729*j) 2 38 "EOEEEOEEEEE" := by
  have book : Path 95114 11 418 2 38 "EOEEEOEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3522+6144*j)=95114+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r54R2 (j : Nat) :
    Path (X (2634+4608*j)) 9 (418+729*j) 3 608 "EEEEEOOOE" := by
  have book : Path 7904 9 418 3 608 "EEEEEOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (2634+4608*j)=7904+13824*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r54L3 (j : Nat) :
    Path (Y (2634+4608*j)) 9 (3752+6561*j) 3 298 "EOEOEEEEO" := by
  have book : Path 71138 9 3752 3 298 "EOEOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (2634+4608*j)=71138+124416*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r54R3 (j : Nat) :
    Path (X (1755+3072*j)) 10 (3752+6561*j) 6 2405 "OOEEOOEEOO" := by
  have book : Path 5267 10 3752 6 2405 "OOEEOOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (1755+3072*j)=5267+9216*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r54L4 (j : Nat) :
    Path (Y (1755+3072*j)) 10 (1250+2187*j) 3 65 "OEEOEOEEEE" := by
  have book : Path 47405 10 1250 3 65 "OEEOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1755+3072*j)=47405+82944*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r54R4 (j : Nat) :
    Path (X (84234+147456*j)) 14 (1250+2187*j) 4 10976 "EEEEEOEOOEEEEO" := by
  have book : Path 252704 14 1250 4 10976 "EEEEEOEOOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (84234+147456*j)=252704+442368*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r54L5 (j : Nat) :
    Path (Y (84234+147456*j)) 14 (3748+6561*j) 3 106 "EOEOEEOEEEEEEE" := by
  have book : Path 2274338 14 3748 3 106 "EOEOEEOEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (84234+147456*j)=2274338+3981312*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r54R5 (j : Nat) :
    Path (X (5262+9216*j)) 10 (3748+6561*j) 5 1468 "EEOOEOEOOE" := by
  have book : Path 15788 10 3748 5 1468 "EEOOEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (5262+9216*j)=15788+27648*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r54L6 (j : Nat) :
    Path (Y (5262+9216*j)) 10 (11240+19683*j) 4 146 "EOOOEOEEEE" := by
  have book : Path 142094 10 11240 4 146 "EOOOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (5262+9216*j)=142094+248832*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r54R6 (j : Nat) :
    Path (X (17760+31104*j)) 7 (11240+19683*j) 3 106 "EOEOEEO" := by
  have book : Path 53282 7 11240 3 106 "EOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (17760+31104*j)=53282+93312*j by unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r54L7 (j : Nat) :
    Path (Y (17760+31104*j)) 7 (33718+59049*j) 2 44 "EEOEEOE" := by
  have book : Path 479540 7 33718 2 44 "EEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (17760+31104*j)=479540+839808*j by unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r54R7 (j : Nat) :
    Path (X (2273322+3981312*j)) 14 (33718+59049*j) 4 18304 "EEEEEEEOEOEOOE" := by
  have book : Path 6819968 14 33718 4 18304 "EEEEEEEOEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (2273322+3981312*j)=6819968+11943936*j by unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r54L8 (j : Nat) :
    Path (Y (2273322+3981312*j)) 14 (303452+531441*j) 4 734 "EOEOEOEEEOEEEE" := by
  have book : Path 61379714 14 303452 4 734 "EOEOEOEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2273322+3981312*j)=61379714+107495424*j by unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r54R8 (j : Nat) :
    Path (X (112260+196608*j)) 16 (303452+531441*j) 10 389954 "EOOOEOEOEOEOEOOO" := by
  have book : Path 336782 16 303452 10 389954 "EOOOEOEOEOEOEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (112260+196608*j)=336782+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r54L9 (j : Nat) :
    Path (Y (112260+196608*j)) 16 (139+243*j) 1 16384 "EEEEEEEEEEEEEEOE" := by
  have book : Path 3031040 16 139 1 16384 "EEEEEEEEEEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (112260+196608*j)=3031040+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r54R9 (j : Nat) :
    Path (X (1314+2304*j)) 8 (139+243*j) 2 88 "EEEOEEOE" := by
  have book : Path 3944 8 139 2 88 "EEEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (1314+2304*j)=3944+6912*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r54L10 (j : Nat) :
    Path (Y (1314+2304*j)) 8 (416+729*j) 1 2 "EOEEEEEE" := by
  have book : Path 35498 8 416 1 2 "EOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1314+2304*j)=35498+62208*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r54R10 (j : Nat) :
    Path (Y (54+96*j)) 5 (416+729*j) 2 10 "EOOEE" := by
  have book : Path 1478 5 416 2 10 "EOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (54+96*j)=1478+2592*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem transfer54_96 (clean : CleanOdd) (j : Nat) :
    Transfer (54+96*j) := by
  have p0 : Transfer (1762+3072*j) := by
    have eq : 1762+3072*j=34+192*(9+16*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (9+16*j)
  have p1 : Transfer (3522+6144*j) := by
    have eq : 3522+6144*j=66+96*(36+64*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (36+64*j)
  have p2 : Transfer (2634+4608*j) := by
    have eq : 2634+4608*j=330+384*(6+12*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S3.transfer330_384 clean (6+12*j)
  have p3 : Transfer (1755+3072*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p4 : Transfer (84234+147456*j) := by
    have eq : 84234+147456*j=138+384*(219+384*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S3.transfer138_384 clean (219+384*j)
  have p5 : Transfer (5262+9216*j) := by
    have eq : 5262+9216*j=78+96*(54+96*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenHigh.transfer78_96 clean (54+96*j)
  have p6 : Transfer (17760+31104*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p7 : Transfer (2273322+3981312*j) := by
    have eq : 2273322+3981312*j=42+1536*(1480+2592*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S6.transfer42_1536 clean (1480+2592*j)
  have p8 : Transfer (112260+196608*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p9 : Transfer (1314+2304*j) := by
    have eq : 1314+2304*j=66+96*(13+24*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (13+24*j)
  intro hx
  have h0 := p0 (transport (r54L0 j) (r54R0 j) hx)
  have h1 := p1 (transport (r54L1 j) (r54R1 j) h0)
  have h2 := p2 (transport (r54L2 j) (r54R2 j) h1)
  have h3 := p3 (transport (r54L3 j) (r54R3 j) h2)
  have h4 := p4 (transport (r54L4 j) (r54R4 j) h3)
  have h5 := p5 (transport (r54L5 j) (r54R5 j) h4)
  have h6 := p6 (transport (r54L6 j) (r54R6 j) h5)
  have h7 := p7 (transport (r54L7 j) (r54R7 j) h6)
  have h8 := p8 (transport (r54L8 j) (r54R8 j) h7)
  have h9 := p9 (transport (r54L9 j) (r54R9 j) h8)
  exact transport (r54L10 j) (r54R10 j) h9

end Base0Q12H3EvenHigh
