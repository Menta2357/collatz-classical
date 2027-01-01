import Base0Rank2Extension

/-! Generated from the pinned final rank-2 rows by generar.py. -/
namespace Base0Rank2Last

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768Complete (Removed support32 liftAffine)
open CollatzResidualBase0Inversion95 (Nexo Monks)
open Base0Rank2Partial (Outside01)
open Base0Variable620 (Path)

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

private theorem eligible {i : Nat} (ternary : (i+1)%3≠0)
    (reserve : (i+1)%8192≠0)
    (zeroGuard : ∀ b, i=4*b → (9*b+1)%8≠0 ∧ (9*b+1)%16≠2)
    (oneGuard : ∀ b, i=4*b+1 → (81*b+25)%128≠0 ∧ (81*b+25)%256≠32) : Eligible0 i := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    omega
  · rintro ⟨m, hm⟩
    omega
  · rintro (⟨b,k,d,entry,book,guard⟩ | ⟨b,k,d,entry,book,guard⟩)
    · obtain ⟨noEight,noTwo⟩ := zeroGuard b entry
      cases k with
      | zero =>
        simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul] at book guard
        apply noTwo
        rw [book]
        change (2*d)%(2*8)=2*1
        rw [Nat.mul_mod_mul_left, guard]
      | succ k =>
        have multiple : 2*4^(k+1)*d=8*(4^k*d) := by
          rw [Nat.pow_succ, show (8 : Nat) = 2*4 by decide]
          ac_rfl
        rw [multiple] at book
        exact noEight (by rw [book, Nat.mul_mod_right])
    · obtain ⟨no128,no32⟩ := oneGuard b entry
      cases k with
      | zero =>
        simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul] at book guard
        apply no32
        rw [book]
        change (32*d)%(32*8)=32*1
        rw [Nat.mul_mod_mul_left, guard]
      | succ k =>
        have multiple : 32*4^(k+1)*d=128*(4^k*d) := by
          rw [Nat.pow_succ, show (128 : Nat) = 32*4 by decide]
          ac_rfl
        rw [multiple] at book
        exact no128 (by rw [book, Nat.mul_mod_right])

private theorem exterior (rem : Outside01) {i : Nat}
    (low : LowRank i) (admissible : Eligible0 i)
    (no15 : i%32≠15) (no28 : i%32≠28) (no84 : i%128≠84)
    (noFour : i%4≠2) : Transfer i := by
  by_cases direct : Base0Direct27.Direct i
  · exact Base0Direct27.transfer i direct
  · have noSix : i%32≠6 := by omega
    refine rem i low admissible (fun hit => no28 (support32 hit)) no15 direct
      (fun hit => no84 (CollatzResidualBase0Six84.nexo_in_phase84 hit))
      (fun hit => no84 (CollatzResidualBase0Six84.monks_in_phase84 hit))
      ?_ no84 noSix (by omega) noFour
    rintro ⟨j,rfl⟩
    exact noSix (by omega)

private theorem transport {x y m k l ox oy bx by' : Nat} {wx wy : String}
    (left : Path x k m ox bx wx) (right : Path y l m oy by' wy)
    (hx : Converges x) : Converges y := by
  have reached := (converges_shift x k).mpr hx
  rw [left.1] at reached
  exact (converges_shift y l).mp (by rwa [right.1])

-- Supplement 1, progression 42+1536*j.

theorem r42L0 (j : Nat) :
    Path (X (42+1536*j)) 9 (1+27*j) 1 128 "EEEEEEEOE" := by
  have book : Path 128 9 1 1 128 "EEEEEEEOE" := by unfold Path; decide +kernel
  rw [show X (42+1536*j) = 128+4608*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r42R0 (j : Nat) :
    Path (X (1+48*j)) 4 (1+27*j) 1 1 "OEEE" := by
  have book : Path 5 4 1 1 1 "OEEE" := by unfold Path; decide +kernel
  rw [show X (1+48*j) = 5+144*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r42L1 (j : Nat) :
    Path (Y (1+48*j)) 4 (242+6561*j) 4 65 "OOOO" := by
  have book : Path 47 4 242 4 65 "OOOO" := by unfold Path; decide +kernel
  rw [show Y (1+48*j) = 47+1296*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r42R1 (j : Nat) :
    Path (X (82+2304*j)) 8 (242+6561*j) 5 1688 "EEEOOOOO" := by
  have book : Path 248 8 242 5 1688 "EEEOOOOO" := by unfold Path; decide +kernel
  rw [show X (82+2304*j) = 248+6912*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r42L2 (j : Nat) :
    Path (Y (82+2304*j)) 8 (236+6561*j) 3 98 "EOEEOOEE" := by
  have book : Path 2234 8 236 3 98 "EOEEOOEE" := by unfold Path; decide +kernel
  rw [show Y (82+2304*j) = 2234+62208*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r42R2 (j : Nat) :
    Path (X (1314+36864*j)) 12 (236+6561*j) 5 8264 "EEEOEEOEOOEO" := by
  have book : Path 3944 12 236 5 8264 "EEEOEEOEOOEO" := by unfold Path; decide +kernel
  rw [show X (1314+36864*j) = 3944+110592*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r42L3 (j : Nat) :
    Path (Y (1314+36864*j)) 12 (26+729*j) 1 2 "EOEEEEEEEEEE" := by
  have book : Path 35498 12 26 1 2 "EOEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (1314+36864*j) = 35498+995328*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r42R3 (j : Nat) :
    Path (X (24+768*j)) 8 (26+729*j) 4 662 "EOEEEOOO" := by
  have book : Path 74 8 26 4 662 "EOEEEOOO" := by unfold Path; decide +kernel
  rw [show X (24+768*j) = 74+2304*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r42L4 (j : Nat) :
    Path (Y (24+768*j)) 8 (638+19683*j) 5 1004 "EEOOOEOO" := by
  have book : Path 668 8 638 5 1004 "EEOOOEOO" := by unfold Path; decide +kernel
  rw [show Y (24+768*j) = 668+20736*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r42R4 (j : Nat) :
    Path (X (6346+196608*j)) 16 (638+19683*j) 7 171488 "EEEEEOOEEOOOOEEO" := by
  have book : Path 19040 16 638 7 171488 "EEEEEOOEEOOOOEEO" := by unfold Path; decide +kernel
  rw [show X (6346+196608*j) = 19040+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r42L5 (j : Nat) :
    Path (Y (6346+196608*j)) 16 (1907+59049*j) 6 54254 "EOEOEEEOEOEEOEEO" := by
  have book : Path 171362 16 1907 6 54254 "EOEOEEEOEOEEOEEO" := by unfold Path; decide +kernel
  rw [show Y (6346+196608*j) = 171362+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r42R5 (j : Nat) :
    Path (X (3168+98304*j)) 15 (1907+59049*j) 8 119710 "EOEOEEOEOOEOEOO" := by
  have book : Path 9506 15 1907 8 119710 "EOEOEEOEOOEOEOO" := by unfold Path; decide +kernel
  rw [show X (3168+98304*j) = 9506+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r42L6 (j : Nat) :
    Path (Y (3168+98304*j)) 15 (71+2187*j) 3 16516 "EEOEEOEEEEEEEEO" := by
  have book : Path 85556 15 71 3 16516 "EEOEEOEEEEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (3168+98304*j) = 85556+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r42R6 (j : Nat) :
    Path (X (96+3072*j)) 10 (71+2187*j) 5 2234 "EOEOEEOEOO" := by
  have book : Path 290 10 71 5 2234 "EOEOEEOEOO" := by unfold Path; decide +kernel
  rw [show X (96+3072*j) = 290+9216*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r42L7 (j : Nat) :
    Path (Y (96+3072*j)) 10 (23+729*j) 2 44 "EEOEEOEEEE" := by
  have book : Path 2612 10 23 2 44 "EEOEEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (96+3072*j) = 2612+82944*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r42R7 (j : Nat) :
    Path (X (2314+73728*j)) 13 (23+729*j) 3 928 "EEEEEOEOOEEEE" := by
  have book : Path 6944 13 23 3 928 "EEEEEOEOOEEEE" := by unfold Path; decide +kernel
  rw [show X (2314+73728*j) = 6944+221184*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r42L8 (j : Nat) :
    Path (Y (2314+73728*j)) 13 (206+6561*j) 3 106 "EOEOEEOEEEEEE" := by
  have book : Path 62498 13 206 3 106 "EOEOEEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (2314+73728*j) = 62498+1990656*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r42R8 (j : Nat) :
    Path (X (378+12288*j)) 12 (206+6561*j) 6 15632 "EEEEOOOEOEOO" := by
  have book : Path 1136 12 206 6 15632 "EEEEOOOEOEOO" := by unfold Path; decide +kernel
  rw [show X (378+12288*j) = 1136+36864*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r42L9 (j : Nat) :
    Path (Y (378+12288*j)) 12 (16388+531441*j) 8 32462 "EOEOOEOOEOOO" := by
  have book : Path 10226 12 16388 8 32462 "EOEOOEOOEOOO" := by unfold Path; decide +kernel
  rw [show Y (378+12288*j) = 10226+331776*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r42R9 (j : Nat) :
    Path (X (109090+3538944*j)) 17 (16388+531441*j) 8 776344 "EEEOEEOEEOEOOEOOO" := by
  have book : Path 327272 17 16388 8 776344 "EEEOEEOEEOEOOEOOO" := by unfold Path; decide +kernel
  rw [show X (109090+3538944*j) = 327272+10616832*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r42L10 (j : Nat) :
    Path (Y (109090+3538944*j)) 17 (607+19683*j) 3 33554 "EOEEEEEEOEEEEEEOE" := by
  have book : Path 2945450 17 607 3 33554 "EOEEEEEEOEEEEEEOE" := by unfold Path; decide +kernel
  rw [show Y (109090+3538944*j) = 2945450+95551488*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r42R10 (j : Nat) :
    Path (X (12082+393216*j)) 17 (607+19683*j) 7 286328 "EEEOOEEOEEEEOOOOE" := by
  have book : Path 36248 17 607 7 286328 "EEEOOEEOEEEEOOOOE" := by unfold Path; decide +kernel
  rw [show X (12082+393216*j) = 36248+1179648*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r42L11 (j : Nat) :
    Path (Y (12082+393216*j)) 17 (605+19683*j) 5 23698 "EOEEOEOEEEEOEEOEE" := by
  have book : Path 326234 17 605 5 23698 "EOEEOEOEEEEOEEOEE" := by unfold Path; decide +kernel
  rw [show Y (12082+393216*j) = 326234+10616832*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r42R11 (j : Nat) :
    Path (X (12066+393216*j)) 17 (605+19683*j) 7 129160 "EEEOEEOEOEOOEOOEE" := by
  have book : Path 36200 17 605 7 129160 "EEEOEEOEOEOOEOOEE" := by unfold Path; decide +kernel
  rw [show X (12066+393216*j) = 36200+1179648*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r42L12 (j : Nat) :
    Path (Y (12066+393216*j)) 17 (202+6561*j) 4 86582 "EOEEEEEEEOEEEEOOE" := by
  have book : Path 325802 17 202 4 86582 "EOEEEEEEEOEEEEOOE" := by unfold Path; decide +kernel
  rw [show Y (12066+393216*j) = 325802+10616832*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r42R12 (j : Nat) :
    Path (X (52+1728*j)) 6 (202+6561*j) 4 130 "EOOOOE" := by
  have book : Path 158 6 202 4 130 "EOOOOE" := by unfold Path; decide +kernel
  rw [show X (52+1728*j) = 158+5184*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r42L13 (j : Nat) :
    Path (Y (52+1728*j)) 6 (67+2187*j) 1 16 "EEEEOE" := by
  have book : Path 1424 6 67 1 16 "EEEEOE" := by unfold Path; decide +kernel
  rw [show Y (52+1728*j) = 1424+46656*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r42R13 (j : Nat) :
    Path (X (370+12288*j)) 12 (67+2187*j) 5 4216 "EEEOOEOEEOOE" := by
  have book : Path 1112 12 67 5 4216 "EEEOOEOEEOOE" := by unfold Path; decide +kernel
  rw [show X (370+12288*j) = 1112+36864*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r42L14 (j : Nat) :
    Path (Y (370+12288*j)) 12 (22+729*j) 2 22 "EOEEOEEEEEEE" := by
  have book : Path 10010 12 22 2 22 "EOEEOEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (370+12288*j) = 10010+331776*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r42R14 (j : Nat) :
    Path (X (88+3072*j)) 10 (22+729*j) 4 982 "EOEEEOEOOE" := by
  have book : Path 266 10 22 4 982 "EOEEEOEOOE" := by unfold Path; decide +kernel
  rw [show X (88+3072*j) = 266+9216*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r42L15 (j : Nat) :
    Path (Y (88+3072*j)) 10 (190+6561*j) 4 484 "EEOOOEEEOE" := by
  have book : Path 2396 10 190 4 484 "EEOOOEEEOE" := by unfold Path; decide +kernel
  rw [show Y (88+3072*j) = 2396+82944*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r42R15 (j : Nat) :
    Path (X (132+4608*j)) 9 (190+6561*j) 5 566 "EOOOEOEOE" := by
  have book : Path 398 9 190 5 566 "EOOOEOEOE" := by unfold Path; decide +kernel
  rw [show X (132+4608*j) = 398+13824*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r42L16 (j : Nat) :
    Path (Y (132+4608*j)) 9 (7+243*j) 0 0 "EEEEEEEEE" := by
  have book : Path 3584 9 7 0 0 "EEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (132+4608*j) = 3584+124416*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r42R16 (j : Nat) :
    Path (X (21+768*j)) 8 (7+243*j) 3 37 "OEOEOEEE" := by
  have book : Path 65 8 7 3 37 "OEOEOEEE" := by unfold Path; decide +kernel
  rw [show X (21+768*j) = 65+2304*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r42L17 (j : Nat) :
    Path (Y (21+768*j)) 8 (62+2187*j) 3 23 "OOEOEEEE" := by
  have book : Path 587 8 62 3 23 "OOEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (21+768*j) = 587+20736*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r42R17 (j : Nat) :
    Path (X (96+3456*j)) 7 (62+2187*j) 3 106 "EOEOEEO" := by
  have book : Path 290 7 62 3 106 "EOEOEEO" := by unfold Path; decide +kernel
  rw [show X (96+3456*j) = 290+10368*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r42L18 (j : Nat) :
    Path (Y (96+3456*j)) 7 (184+6561*j) 2 44 "EEOEEOE" := by
  have book : Path 2612 7 184 2 44 "EEOEEOE" := by unfold Path; decide +kernel
  rw [show Y (96+3456*j) = 2612+93312*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r42R18 (j : Nat) :
    Path (X (192+6912*j)) 8 (184+6561*j) 4 286 "EOEOEOOE" := by
  have book : Path 578 8 184 4 286 "EOEOEOOE" := by unfold Path; decide +kernel
  rw [show X (192+6912*j) = 578+20736*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r42L19 (j : Nat) :
    Path (Y (192+6912*j)) 8 (61+2187*j) 1 4 "EEOEEEEE" := by
  have book : Path 5204 8 61 1 4 "EEOEEEEE" := by unfold Path; decide +kernel
  rw [show Y (192+6912*j) = 5204+186624*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r42R19 (j : Nat) :
    Path (Y (42+1536*j)) 9 (61+2187*j) 3 74 "EOEOEOEEE" := by
  have book : Path 1154 9 61 3 74 "EOEOEOEEE" := by unfold Path; decide +kernel
  rw [show Y (42+1536*j) = 1154+41472*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid42_0 (rem : Outside01) (j : Nat) : Transfer (1+48*j) := by
  refine exterior rem ⟨0, 3+48*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=0+12*j by omega]
    constructor <;> omega

private theorem paid42_1 (rem : Outside01) (j : Nat) : Transfer (82+2304*j) := by
  rw [show 82+2304*j=82+96*(0+24*j) by omega]
  exact Base0Rank2Partial.transfer82mod96 rem (0+24*j)

private theorem paid42_2 (rem : Outside01) (j : Nat) : Transfer (1314+36864*j) := by
  rw [show 1314+36864*j=66+96*(13+384*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (13+384*j)

private theorem paid42_3 (rem : Outside01) (j : Nat) : Transfer (24+768*j) := by
  refine exterior rem ⟨1, 13+384*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=6+192*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid42_4 (rem : Outside01) (j : Nat) : Transfer (6346+196608*j) := by
  rw [show 6346+196608*j=202+768*(8+256*j) by omega]
  exact Base0Rank2Extension.transfer202 rem (8+256*j)

private theorem paid42_5 (rem : Outside01) (j : Nat) : Transfer (3168+98304*j) := by
  refine exterior rem ⟨1, 1585+49152*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=792+24576*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid42_6 (rem : Outside01) (j : Nat) : Transfer (96+3072*j) := by
  refine exterior rem ⟨1, 49+1536*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=24+768*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid42_7 (rem : Outside01) (j : Nat) : Transfer (2314+73728*j) := by
  rw [show 2314+73728*j=10+768*(3+96*j) by omega]
  exact Base0Rank2Extension.transfer10 rem (3+96*j)

private theorem paid42_8 (rem : Outside01) (j : Nat) : Transfer (378+12288*j) := by
  rw [show 378+12288*j=90+96*(3+128*j) by omega]
  exact Base0Rank2Extension.transfer90mod96 rem (3+128*j)

private theorem paid42_9 (rem : Outside01) (j : Nat) : Transfer (109090+3538944*j) := by
  rw [show 109090+3538944*j=34+96*(1136+36864*j) by omega]
  exact Base0Rank2Extension.transfer34mod96 rem (1136+36864*j)

private theorem paid42_10 (rem : Outside01) (j : Nat) : Transfer (12082+393216*j) := by
  rw [show 12082+393216*j=82+96*(125+4096*j) by omega]
  exact Base0Rank2Partial.transfer82mod96 rem (125+4096*j)

private theorem paid42_11 (rem : Outside01) (j : Nat) : Transfer (12066+393216*j) := by
  rw [show 12066+393216*j=66+96*(125+4096*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (125+4096*j)

private theorem paid42_12 (rem : Outside01) (j : Nat) : Transfer (52+1728*j) := by
  refine exterior rem ⟨1, 27+864*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=13+432*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid42_13 (rem : Outside01) (j : Nat) : Transfer (370+12288*j) := by
  rw [show 370+12288*j=82+96*(3+128*j) by omega]
  exact Base0Rank2Partial.transfer82mod96 rem (3+128*j)

private theorem paid42_14 (rem : Outside01) (j : Nat) : Transfer (88+3072*j) := by
  refine exterior rem ⟨1, 45+1536*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=22+768*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid42_15 (rem : Outside01) (j : Nat) : Transfer (132+4608*j) := by
  refine exterior rem ⟨1, 67+2304*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=33+1152*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid42_16 (rem : Outside01) (j : Nat) : Transfer (21+768*j) := by
  refine exterior rem ⟨0, 23+768*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=5+192*j by omega]
    constructor <;> omega

private theorem paid42_17 (rem : Outside01) (j : Nat) : Transfer (96+3456*j) := by
  refine exterior rem ⟨1, 49+1728*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=24+864*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid42_18 (rem : Outside01) (j : Nat) : Transfer (192+6912*j) := by
  refine exterior rem ⟨1, 97+3456*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=48+1728*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

theorem transfer42 (rem : Outside01) (j : Nat) : Transfer (42+1536*j) := by
  intro hx
  have h0 := paid42_0 rem j (transport (r42L0 j) (r42R0 j) hx)
  have h1 := paid42_1 rem j (transport (r42L1 j) (r42R1 j) h0)
  have h2 := paid42_2 rem j (transport (r42L2 j) (r42R2 j) h1)
  have h3 := paid42_3 rem j (transport (r42L3 j) (r42R3 j) h2)
  have h4 := paid42_4 rem j (transport (r42L4 j) (r42R4 j) h3)
  have h5 := paid42_5 rem j (transport (r42L5 j) (r42R5 j) h4)
  have h6 := paid42_6 rem j (transport (r42L6 j) (r42R6 j) h5)
  have h7 := paid42_7 rem j (transport (r42L7 j) (r42R7 j) h6)
  have h8 := paid42_8 rem j (transport (r42L8 j) (r42R8 j) h7)
  have h9 := paid42_9 rem j (transport (r42L9 j) (r42R9 j) h8)
  have h10 := paid42_10 rem j (transport (r42L10 j) (r42R10 j) h9)
  have h11 := paid42_11 rem j (transport (r42L11 j) (r42R11 j) h10)
  have h12 := paid42_12 rem j (transport (r42L12 j) (r42R12 j) h11)
  have h13 := paid42_13 rem j (transport (r42L13 j) (r42R13 j) h12)
  have h14 := paid42_14 rem j (transport (r42L14 j) (r42R14 j) h13)
  have h15 := paid42_15 rem j (transport (r42L15 j) (r42R15 j) h14)
  have h16 := paid42_16 rem j (transport (r42L16 j) (r42R16 j) h15)
  have h17 := paid42_17 rem j (transport (r42L17 j) (r42R17 j) h16)
  have h18 := paid42_18 rem j (transport (r42L18 j) (r42R18 j) h17)
  exact transport (r42L19 j) (r42R19 j) h18

-- Supplement 1, progression 2218+6144*j.

theorem r2218L0 (j : Nat) :
    Path (X (2218+6144*j)) 11 (10+27*j) 1 512 "EEEEEEEEEOE" := by
  have book : Path 6656 11 10 1 512 "EEEEEEEEEOE" := by unfold Path; decide +kernel
  rw [show X (2218+6144*j) = 6656+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r2218R0 (j : Nat) :
    Path (X (138+384*j)) 7 (10+27*j) 1 32 "EEEEEOE" := by
  have book : Path 416 7 10 1 32 "EEEEEOE" := by unfold Path; decide +kernel
  rw [show X (138+384*j) = 416+1152*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r2218L1 (j : Nat) :
    Path (Y (138+384*j)) 7 (791+2187*j) 3 106 "EOEOEEO" := by
  have book : Path 3746 7 791 3 106 "EOEOEEO" := by unfold Path; decide +kernel
  rw [show Y (138+384*j) = 3746+10368*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r2218R1 (j : Nat) :
    Path (X (1248+3456*j)) 7 (791+2187*j) 3 106 "EOEOEEO" := by
  have book : Path 3746 7 791 3 106 "EOEOEEO" := by unfold Path; decide +kernel
  rw [show X (1248+3456*j) = 3746+10368*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r2218L2 (j : Nat) :
    Path (Y (1248+3456*j)) 7 (2371+6561*j) 2 44 "EEOEEOE" := by
  have book : Path 33716 7 2371 2 44 "EEOEEOE" := by unfold Path; decide +kernel
  rw [show Y (1248+3456*j) = 33716+93312*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r2218R2 (j : Nat) :
    Path (X (2496+6912*j)) 8 (2371+6561*j) 4 286 "EOEOEOOE" := by
  have book : Path 7490 8 2371 4 286 "EOEOEOOE" := by unfold Path; decide +kernel
  rw [show X (2496+6912*j) = 7490+20736*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r2218L3 (j : Nat) :
    Path (Y (2496+6912*j)) 8 (790+2187*j) 1 4 "EEOEEEEE" := by
  have book : Path 67412 8 790 1 4 "EEOEEEEE" := by unfold Path; decide +kernel
  rw [show Y (2496+6912*j) = 67412+186624*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r2218R3 (j : Nat) :
    Path (X (71008+196608*j)) 16 (790+2187*j) 5 8122 "EOEOEEOEEEOEOEEE" := by
  have book : Path 213026 16 790 5 8122 "EOEOEEOEEEOEOEEE" := by unfold Path; decide +kernel
  rw [show X (71008+196608*j) = 213026+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r2218L4 (j : Nat) :
    Path (Y (71008+196608*j)) 16 (7109+19683*j) 5 7076 "EEOEEOEEOOEOEEEE" := by
  have book : Path 1917236 16 7109 5 7076 "EEOEEOEEOOEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (71008+196608*j) = 1917236+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r2218R4 (j : Nat) :
    Path (Y (2218+6144*j)) 11 (7109+19683*j) 5 2074 "EOEOEOEOEEO" := by
  have book : Path 59906 11 7109 5 2074 "EOEOEOEOEEO" := by unfold Path; decide +kernel
  rw [show Y (2218+6144*j) = 59906+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid2218_0 (rem : Outside01) (j : Nat) : Transfer (138+384*j) := by
  rw [show 138+384*j=138+384*(0+1*j) by omega]
  exact Base0Rank2Extension.transfer138 rem (0+1*j)

private theorem paid2218_1 (rem : Outside01) (j : Nat) : Transfer (1248+3456*j) := by
  refine exterior rem ⟨1, 625+1728*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=312+864*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid2218_2 (rem : Outside01) (j : Nat) : Transfer (2496+6912*j) := by
  refine exterior rem ⟨1, 1249+3456*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=624+1728*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid2218_3 (rem : Outside01) (j : Nat) : Transfer (71008+196608*j) := by
  refine exterior rem ⟨1, 35505+98304*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=17752+49152*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

theorem transfer2218 (rem : Outside01) (j : Nat) : Transfer (2218+6144*j) := by
  intro hx
  have h0 := paid2218_0 rem j (transport (r2218L0 j) (r2218R0 j) hx)
  have h1 := paid2218_1 rem j (transport (r2218L1 j) (r2218R1 j) h0)
  have h2 := paid2218_2 rem j (transport (r2218L2 j) (r2218R2 j) h1)
  have h3 := paid2218_3 rem j (transport (r2218L3 j) (r2218R3 j) h2)
  exact transport (r2218L4 j) (r2218R4 j) h3

-- Supplement 1, progression 3754+6144*j.

theorem r3754L0 (j : Nat) :
    Path (X (3754+6144*j)) 11 (17+27*j) 1 1024 "EEEEEEEEEEO" := by
  have book : Path 11264 11 17 1 1024 "EEEEEEEEEEO" := by unfold Path; decide +kernel
  rw [show X (3754+6144*j) = 11264+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r3754R0 (j : Nat) :
    Path (X (234+384*j)) 7 (17+27*j) 1 64 "EEEEEEO" := by
  have book : Path 704 7 17 1 64 "EEEEEEO" := by unfold Path; decide +kernel
  rw [show X (234+384*j) = 704+1152*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r3754L1 (j : Nat) :
    Path (Y (234+384*j)) 7 (4013+6561*j) 4 286 "EOEOEOO" := by
  have book : Path 6338 7 4013 4 286 "EOEOEOO" := by unfold Path; decide +kernel
  rw [show Y (234+384*j) = 6338+10368*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3754R1 (j : Nat) :
    Path (X (2112+3456*j)) 7 (4013+6561*j) 4 286 "EOEOEOO" := by
  have book : Path 6338 7 4013 4 286 "EOEOEOO" := by unfold Path; decide +kernel
  rw [show X (2112+3456*j) = 6338+10368*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3754L2 (j : Nat) :
    Path (Y (2112+3456*j)) 7 (1337+2187*j) 1 4 "EEOEEEE" := by
  have book : Path 57044 7 1337 1 4 "EEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (2112+3456*j) = 57044+93312*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r3754R2 (j : Nat) :
    Path (X (30040+49152*j)) 14 (1337+2187*j) 5 5762 "EOEEEOEOEOEOEE" := by
  have book : Path 90122 14 1337 5 5762 "EOEEEOEOEOEOEE" := by unfold Path; decide +kernel
  rw [show X (30040+49152*j) = 90122+147456*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r3754L3 (j : Nat) :
    Path (Y (30040+49152*j)) 14 (4010+6561*j) 4 740 "EEOOOEEEEOEEEE" := by
  have book : Path 811100 14 4010 4 740 "EEOOOEEEEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (30040+49152*j) = 811100+1327104*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3754R3 (j : Nat) :
    Path (X (9504+15552*j)) 6 (4010+6561*j) 2 14 "EOEOEE" := by
  have book : Path 28514 6 4010 2 14 "EOEOEE" := by unfold Path; decide +kernel
  rw [show X (9504+15552*j) = 28514+46656*j by unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r3754L4 (j : Nat) :
    Path (Y (9504+15552*j)) 6 (36089+59049*j) 2 44 "EEOEEO" := by
  have book : Path 256628 6 36089 2 44 "EEOEEO" := by unfold Path; decide +kernel
  rw [show Y (9504+15552*j) = 256628+419904*j by unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r3754R4 (j : Nat) :
    Path (Y (3754+6144*j)) 11 (36089+59049*j) 6 5710 "EOEOEOEOEOO" := by
  have book : Path 101378 11 36089 6 5710 "EOEOEOEOEOO" := by unfold Path; decide +kernel
  rw [show Y (3754+6144*j) = 101378+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid3754_0 (rem : Outside01) (j : Nat) : Transfer (234+384*j) := by
  rw [show 234+384*j=234+384*(0+1*j) by omega]
  exact Base0Rank2Extension.transfer234 rem (0+1*j)

private theorem paid3754_1 (rem : Outside01) (j : Nat) : Transfer (2112+3456*j) := by
  refine exterior rem ⟨1, 1057+1728*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=528+864*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid3754_2 (rem : Outside01) (j : Nat) : Transfer (30040+49152*j) := by
  refine exterior rem ⟨1, 15021+24576*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=7510+12288*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid3754_3 (rem : Outside01) (j : Nat) : Transfer (9504+15552*j) := by
  refine exterior rem ⟨1, 4753+7776*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=2376+3888*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

theorem transfer3754 (rem : Outside01) (j : Nat) : Transfer (3754+6144*j) := by
  intro hx
  have h0 := paid3754_0 rem j (transport (r3754L0 j) (r3754R0 j) hx)
  have h1 := paid3754_1 rem j (transport (r3754L1 j) (r3754R1 j) h0)
  have h2 := paid3754_2 rem j (transport (r3754L2 j) (r3754R2 j) h1)
  have h3 := paid3754_3 rem j (transport (r3754L3 j) (r3754R3 j) h2)
  exact transport (r3754L4 j) (r3754R4 j) h3

-- Supplement 1, progression 5290+6144*j.

theorem r5290L0 (j : Nat) :
    Path (X (5290+6144*j)) 11 (71+81*j) 2 2560 "EEEEEEEEEOO" := by
  have book : Path 15872 11 71 2 2560 "EEEEEEEEEOO" := by unfold Path; decide +kernel
  rw [show X (5290+6144*j) = 15872+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r5290R0 (j : Nat) :
    Path (X (330+384*j)) 7 (71+81*j) 2 160 "EEEEEOO" := by
  have book : Path 992 7 71 2 160 "EEEEEOO" := by unfold Path; decide +kernel
  rw [show X (330+384*j) = 992+1152*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r5290L1 (j : Nat) :
    Path (Y (330+384*j)) 7 (628+729*j) 2 14 "EOEOEEE" := by
  have book : Path 8930 7 628 2 14 "EOEOEEE" := by unfold Path; decide +kernel
  rw [show Y (330+384*j) = 8930+10368*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r5290R1 (j : Nat) :
    Path (X (2976+3456*j)) 7 (628+729*j) 2 14 "EOEOEEE" := by
  have book : Path 8930 7 628 2 14 "EOEOEEE" := by unfold Path; decide +kernel
  rw [show X (2976+3456*j) = 8930+10368*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r5290L2 (j : Nat) :
    Path (Y (2976+3456*j)) 7 (16955+19683*j) 3 196 "EEOEEOO" := by
  have book : Path 80372 7 16955 3 196 "EEOEEOO" := by unfold Path; decide +kernel
  rw [show Y (2976+3456*j) = 80372+93312*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r5290R2 (j : Nat) :
    Path (X (5952+6912*j)) 8 (16955+19683*j) 5 986 "EOEOEOOO" := by
  have book : Path 17858 8 16955 5 986 "EOEOEOOO" := by unfold Path; decide +kernel
  rw [show X (5952+6912*j) = 17858+20736*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r5290L3 (j : Nat) :
    Path (Y (5952+6912*j)) 8 (5651+6561*j) 2 140 "EEOEEEEO" := by
  have book : Path 160724 8 5651 2 140 "EEOEEEEO" := by unfold Path; decide +kernel
  rw [show Y (5952+6912*j) = 160724+186624*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r5290R3 (j : Nat) :
    Path (X (10581+12288*j)) 12 (5651+6561*j) 6 4391 "OEOEOEOEOEEO" := by
  have book : Path 31745 12 5651 6 4391 "OEOEOEOEOEEO" := by unfold Path; decide +kernel
  rw [show X (10581+12288*j) = 31745+36864*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r5290L4 (j : Nat) :
    Path (Y (10581+12288*j)) 12 (5650+6561*j) 4 133 "OOEOEEOEEEEE" := by
  have book : Path 285707 12 5650 4 133 "OOEOEEOEEEEE" := by unfold Path; decide +kernel
  rw [show Y (10581+12288*j) = 285707+331776*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r5290R4 (j : Nat) :
    Path (Y (5290+6144*j)) 11 (5650+6561*j) 4 350 "EOEOEOEOEEE" := by
  have book : Path 142850 11 5650 4 350 "EOEOEOEOEEE" := by unfold Path; decide +kernel
  rw [show Y (5290+6144*j) = 142850+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid5290_0 (rem : Outside01) (j : Nat) : Transfer (330+384*j) := by
  rw [show 330+384*j=330+384*(0+1*j) by omega]
  exact Base0Rank2Extension.transfer330 rem (0+1*j)

private theorem paid5290_1 (rem : Outside01) (j : Nat) : Transfer (2976+3456*j) := by
  refine exterior rem ⟨1, 1489+1728*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=744+864*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid5290_2 (rem : Outside01) (j : Nat) : Transfer (5952+6912*j) := by
  refine exterior rem ⟨1, 2977+3456*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1488+1728*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid5290_3 (rem : Outside01) (j : Nat) : Transfer (10581+12288*j) := by
  refine exterior rem ⟨0, 10583+12288*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=2645+3072*j by omega]
    constructor <;> omega

theorem transfer5290 (rem : Outside01) (j : Nat) : Transfer (5290+6144*j) := by
  intro hx
  have h0 := paid5290_0 rem j (transport (r5290L0 j) (r5290R0 j) hx)
  have h1 := paid5290_1 rem j (transport (r5290L1 j) (r5290R1 j) h0)
  have h2 := paid5290_2 rem j (transport (r5290L2 j) (r5290R2 j) h1)
  have h3 := paid5290_3 rem j (transport (r5290L3 j) (r5290R3 j) h2)
  exact transport (r5290L4 j) (r5290R4 j) h3

-- Supplement 1, progression 426+4608*j.

theorem r426L0 (j : Nat) :
    Path (X (426+4608*j)) 9 (8+81*j) 1 256 "EEEEEEEEO" := by
  have book : Path 1280 9 8 1 256 "EEEEEEEEO" := by unfold Path; decide +kernel
  rw [show X (426+4608*j) = 1280+13824*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r426R0 (j : Nat) :
    Path (X (906+9216*j)) 10 (8+81*j) 1 32 "EEEEEOEEEE" := by
  have book : Path 2720 10 8 1 32 "EEEEEOEEEE" := by unfold Path; decide +kernel
  rw [show X (906+9216*j) = 2720+27648*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r426L1 (j : Nat) :
    Path (Y (906+9216*j)) 10 (1937+19683*j) 4 446 "EOEOEEOOEE" := by
  have book : Path 24482 10 1937 4 446 "EOEOEEOOEE" := by unfold Path; decide +kernel
  rw [show Y (906+9216*j) = 24482+248832*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r426R1 (j : Nat) :
    Path (X (339+3456*j)) 7 (1937+19683*j) 5 319 "OOEOOEO" := by
  have book : Path 1019 7 1937 5 319 "OOEOOEO" := by unfold Path; decide +kernel
  rw [show X (339+3456*j) = 1019+10368*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r426L2 (j : Nat) :
    Path (Y (339+3456*j)) 7 (215+2187*j) 1 1 "OEEEEEE" := by
  have book : Path 9173 7 215 1 1 "OEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (339+3456*j) = 9173+93312*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r426R2 (j : Nat) :
    Path (X (168+1728*j)) 6 (215+2187*j) 3 98 "EOEEOO" := by
  have book : Path 506 6 215 3 98 "EOEEOO" := by unfold Path; decide +kernel
  rw [show X (168+1728*j) = 506+5184*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r426L3 (j : Nat) :
    Path (Y (168+1728*j)) 6 (641+6561*j) 2 20 "EEOOEE" := by
  have book : Path 4556 6 641 2 20 "EEOOEE" := by unfold Path; decide +kernel
  rw [show Y (168+1728*j) = 4556+46656*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r426R3 (j : Nat) :
    Path (X (448+4608*j)) 9 (641+6561*j) 5 1114 "EOEOEOOEO" := by
  have book : Path 1346 9 641 5 1114 "EOEOEOOEO" := by unfold Path; decide +kernel
  rw [show X (448+4608*j) = 1346+13824*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r426L4 (j : Nat) :
    Path (Y (448+4608*j)) 9 (71+729*j) 1 4 "EEOEEEEEE" := by
  have book : Path 12116 9 71 1 4 "EEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (448+4608*j) = 12116+124416*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r426R4 (j : Nat) :
    Path (X (72+768*j)) 8 (71+729*j) 4 518 "EOEEOEOO" := by
  have book : Path 218 8 71 4 518 "EOEEOEOO" := by unfold Path; decide +kernel
  rw [show X (72+768*j) = 218+2304*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r426L5 (j : Nat) :
    Path (Y (72+768*j)) 8 (623+6561*j) 4 404 "EEOOEOEO" := by
  have book : Path 1964 8 623 4 404 "EEOOEOEO" := by unfold Path; decide +kernel
  rw [show Y (72+768*j) = 1964+20736*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r426R5 (j : Nat) :
    Path (X (9306+98304*j)) 15 (623+6561*j) 6 60784 "EEEEOEOEEOOEOEO" := by
  have book : Path 27920 15 623 6 60784 "EEEEOEOEEOOEOEO" := by unfold Path; decide +kernel
  rw [show X (9306+98304*j) = 27920+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r426L6 (j : Nat) :
    Path (Y (9306+98304*j)) 15 (5591+59049*j) 6 21310 "EOEOOOEEEEOEEEO" := by
  have book : Path 251282 15 5591 6 21310 "EOEOOOEEEEOEEEO" := by unfold Path; decide +kernel
  rw [show Y (9306+98304*j) = 251282+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r426R6 (j : Nat) :
    Path (X (3925+41472*j)) 9 (5591+59049*j) 5 781 "OEOEOEOEO" := by
  have book : Path 11777 9 5591 5 781 "OEOEOEOEO" := by unfold Path; decide +kernel
  rw [show X (3925+41472*j) = 11777+124416*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r426L7 (j : Nat) :
    Path (Y (3925+41472*j)) 9 (16769+177147*j) 4 133 "OOEOEEOEE" := by
  have book : Path 105995 9 16769 4 133 "OOEOEEOEE" := by unfold Path; decide +kernel
  rw [show Y (3925+41472*j) = 105995+1119744*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r426R7 (j : Nat) :
    Path (X (13956+147456*j)) 14 (16769+177147*j) 8 34226 "EOOOEOEOEOEOEO" := by
  have book : Path 41870 14 16769 8 34226 "EOOOEOEOEOEOEO" := by unfold Path; decide +kernel
  rw [show X (13956+147456*j) = 41870+442368*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r426L8 (j : Nat) :
    Path (Y (13956+147456*j)) 14 (23+243*j) 0 0 "EEEEEEEEEEEEEE" := by
  have book : Path 376832 14 23 0 0 "EEEEEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (13956+147456*j) = 376832+3981312*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r426R8 (j : Nat) :
    Path (X (2314+24576*j)) 13 (23+243*j) 3 928 "EEEEEOEOOEEEE" := by
  have book : Path 6944 13 23 3 928 "EEEEEOEOOEEEE" := by unfold Path; decide +kernel
  rw [show X (2314+24576*j) = 6944+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r426L9 (j : Nat) :
    Path (Y (2314+24576*j)) 13 (206+2187*j) 3 106 "EOEOEEOEEEEEE" := by
  have book : Path 62498 13 206 3 106 "EOEOEEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (2314+24576*j) = 62498+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r426R9 (j : Nat) :
    Path (X (4578+49152*j)) 14 (206+2187*j) 5 37256 "EEEOEEEEOEOEOO" := by
  have book : Path 13736 14 206 5 37256 "EEEOEEEEOEOEOO" := by unfold Path; decide +kernel
  rw [show X (4578+49152*j) = 13736+147456*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r426L10 (j : Nat) :
    Path (Y (4578+49152*j)) 14 (1835+19683*j) 5 23522 "EOEEEEOOEEEEOO" := by
  have book : Path 123626 14 1835 5 23522 "EOEEEEOOEEEEOO" := by unfold Path; decide +kernel
  rw [show Y (4578+49152*j) = 123626+1327104*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r426R10 (j : Nat) :
    Path (X (3432+36864*j)) 12 (1835+19683*j) 6 8918 "EOEEOOEOEEOO" := by
  have book : Path 10298 12 1835 6 8918 "EOEEOOEOEEOO" := by unfold Path; decide +kernel
  rw [show X (3432+36864*j) = 10298+110592*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r426L11 (j : Nat) :
    Path (Y (3432+36864*j)) 12 (611+6561*j) 3 188 "EEOOEEEOEEEE" := by
  have book : Path 92684 12 611 3 188 "EEOOEEEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (3432+36864*j) = 92684+995328*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r426R11 (j : Nat) :
    Path (X (1138+12288*j)) 12 (611+6561*j) 6 12392 "EEEOOEOEOEOO" := by
  have book : Path 3416 12 611 6 12392 "EEEOOEOEOEOO" := by unfold Path; decide +kernel
  rw [show X (1138+12288*j) = 3416+36864*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r426L12 (j : Nat) :
    Path (Y (1138+12288*j)) 12 (1826+19683*j) 5 8018 "EOEEOEEEOEOO" := by
  have book : Path 30746 12 1826 5 8018 "EOEEOEEEOEOO" := by unfold Path; decide +kernel
  rw [show Y (1138+12288*j) = 30746+331776*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r426R12 (j : Nat) :
    Path (X (9106+98304*j)) 15 (1826+19683*j) 7 85528 "EEEOOOEEEOEOEOO" := by
  have book : Path 27320 15 1826 7 85528 "EEEOOOEEEOEOEOO" := by unfold Path; decide +kernel
  rw [show X (9106+98304*j) = 27320+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r426L13 (j : Nat) :
    Path (Y (9106+98304*j)) 15 (5471+59049*j) 6 25750 "EOEEOOOEEEEOEEO" := by
  have book : Path 245882 15 5471 6 25750 "EOEEOOOEEEEOEEO" := by unfold Path; decide +kernel
  rw [show Y (9106+98304*j) = 245882+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r426R13 (j : Nat) :
    Path (Y (426+4608*j)) 9 (5471+59049*j) 5 1306 "EOEOEOEOO" := by
  have book : Path 11522 9 5471 5 1306 "EOEOEOEOO" := by unfold Path; decide +kernel
  rw [show Y (426+4608*j) = 11522+124416*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid426_0 (rem : Outside01) (j : Nat) : Transfer (906+9216*j) := by
  rw [show 906+9216*j=138+384*(2+24*j) by omega]
  exact Base0Rank2Extension.transfer138 rem (2+24*j)

private theorem paid426_1 (rem : Outside01) (j : Nat) : Transfer (339+3456*j) := by
  refine exterior rem ⟨0, 341+3456*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    exfalso
    omega

private theorem paid426_2 (rem : Outside01) (j : Nat) : Transfer (168+1728*j) := by
  refine exterior rem ⟨1, 85+864*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=42+432*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid426_3 (rem : Outside01) (j : Nat) : Transfer (448+4608*j) := by
  refine exterior rem ⟨1, 225+2304*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=112+1152*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid426_4 (rem : Outside01) (j : Nat) : Transfer (72+768*j) := by
  refine exterior rem ⟨1, 37+384*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=18+192*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid426_5 (rem : Outside01) (j : Nat) : Transfer (9306+98304*j) := by
  rw [show 9306+98304*j=90+96*(96+1024*j) by omega]
  exact Base0Rank2Extension.transfer90mod96 rem (96+1024*j)

private theorem paid426_6 (rem : Outside01) (j : Nat) : Transfer (3925+41472*j) := by
  refine exterior rem ⟨0, 3927+41472*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=981+10368*j by omega]
    constructor <;> omega

private theorem paid426_7 (rem : Outside01) (j : Nat) : Transfer (13956+147456*j) := by
  refine exterior rem ⟨1, 6979+73728*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=3489+36864*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid426_8 (rem : Outside01) (j : Nat) : Transfer (2314+24576*j) := by
  rw [show 2314+24576*j=10+768*(3+32*j) by omega]
  exact Base0Rank2Extension.transfer10 rem (3+32*j)

private theorem paid426_9 (rem : Outside01) (j : Nat) : Transfer (4578+49152*j) := by
  rw [show 4578+49152*j=66+96*(47+512*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (47+512*j)

private theorem paid426_10 (rem : Outside01) (j : Nat) : Transfer (3432+36864*j) := by
  refine exterior rem ⟨1, 1717+18432*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=858+9216*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid426_11 (rem : Outside01) (j : Nat) : Transfer (1138+12288*j) := by
  rw [show 1138+12288*j=82+96*(11+128*j) by omega]
  exact Base0Rank2Partial.transfer82mod96 rem (11+128*j)

private theorem paid426_12 (rem : Outside01) (j : Nat) : Transfer (9106+98304*j) := by
  rw [show 9106+98304*j=82+96*(94+1024*j) by omega]
  exact Base0Rank2Partial.transfer82mod96 rem (94+1024*j)

theorem transfer426 (rem : Outside01) (j : Nat) : Transfer (426+4608*j) := by
  intro hx
  have h0 := paid426_0 rem j (transport (r426L0 j) (r426R0 j) hx)
  have h1 := paid426_1 rem j (transport (r426L1 j) (r426R1 j) h0)
  have h2 := paid426_2 rem j (transport (r426L2 j) (r426R2 j) h1)
  have h3 := paid426_3 rem j (transport (r426L3 j) (r426R3 j) h2)
  have h4 := paid426_4 rem j (transport (r426L4 j) (r426R4 j) h3)
  have h5 := paid426_5 rem j (transport (r426L5 j) (r426R5 j) h4)
  have h6 := paid426_6 rem j (transport (r426L6 j) (r426R6 j) h5)
  have h7 := paid426_7 rem j (transport (r426L7 j) (r426R7 j) h6)
  have h8 := paid426_8 rem j (transport (r426L8 j) (r426R8 j) h7)
  have h9 := paid426_9 rem j (transport (r426L9 j) (r426R9 j) h8)
  have h10 := paid426_10 rem j (transport (r426L10 j) (r426R10 j) h9)
  have h11 := paid426_11 rem j (transport (r426L11 j) (r426R11 j) h10)
  have h12 := paid426_12 rem j (transport (r426L12 j) (r426R12 j) h11)
  exact transport (r426L13 j) (r426R13 j) h12

-- Supplement 1, progression 810+4608*j.

theorem r810L0 (j : Nat) :
    Path (X (810+4608*j)) 9 (44+243*j) 2 640 "EEEEEEEOO" := by
  have book : Path 2432 9 44 2 640 "EEEEEEEOO" := by unfold Path; decide +kernel
  rw [show X (810+4608*j) = 2432+13824*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r810R0 (j : Nat) :
    Path (X (546+3072*j)) 10 (44+243*j) 3 776 "EEEOEEOEEO" := by
  have book : Path 1640 10 44 3 776 "EEEOEEOEEO" := by unfold Path; decide +kernel
  rw [show X (546+3072*j) = 1640+9216*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r810L1 (j : Nat) :
    Path (Y (546+3072*j)) 10 (130+729*j) 2 262 "EOEEEEEEOE" := by
  have book : Path 14762 10 130 2 262 "EOEEEEEEOE" := by unfold Path; decide +kernel
  rw [show Y (546+3072*j) = 14762+82944*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r810R1 (j : Nat) :
    Path (X (544+3072*j)) 10 (130+729*j) 4 766 "EOEOEEEOOE" := by
  have book : Path 1634 10 130 4 766 "EOEOEEEOOE" := by unfold Path; decide +kernel
  rw [show X (544+3072*j) = 1634+9216*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r810L2 (j : Nat) :
    Path (Y (544+3072*j)) 10 (388+2187*j) 3 196 "EEOEEOOEEE" := by
  have book : Path 14708 10 388 3 196 "EEOEEOOEEE" := by unfold Path; decide +kernel
  rw [show Y (544+3072*j) = 14708+82944*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r810R2 (j : Nat) :
    Path (X (1632+9216*j)) 10 (388+2187*j) 4 574 "EOEOEEOEOE" := by
  have book : Path 4898 10 388 4 574 "EOEOEEOEOE" := by unfold Path; decide +kernel
  rw [show X (1632+9216*j) = 4898+27648*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r810L3 (j : Nat) :
    Path (Y (1632+9216*j)) 10 (1163+6561*j) 3 644 "EEOEEOEEEO" := by
  have book : Path 44084 10 1163 3 644 "EEOEEOEEEO" := by unfold Path; decide +kernel
  rw [show Y (1632+9216*j) = 44084+248832*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r810R3 (j : Nat) :
    Path (X (3672+20736*j)) 8 (1163+6561*j) 3 242 "EOEEEOEO" := by
  have book : Path 11018 8 1163 3 242 "EOEEEOEO" := by unfold Path; decide +kernel
  rw [show X (3672+20736*j) = 11018+62208*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r810L4 (j : Nat) :
    Path (Y (3672+20736*j)) 8 (10459+59049*j) 3 76 "EEOOOEEE" := by
  have book : Path 99164 8 10459 3 76 "EEOOOEEE" := by unfold Path; decide +kernel
  rw [show Y (3672+20736*j) = 99164+559872*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r810R4 (j : Nat) :
    Path (X (5508+31104*j)) 7 (10459+59049*j) 4 146 "EOOOEOE" := by
  have book : Path 16526 7 10459 4 146 "EOOOEOE" := by unfold Path; decide +kernel
  rw [show X (5508+31104*j) = 16526+93312*j by unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r810L5 (j : Nat) :
    Path (Y (5508+31104*j)) 7 (1162+6561*j) 0 0 "EEEEEEE" := by
  have book : Path 148736 7 1162 0 0 "EEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (5508+31104*j) = 148736+839808*j by unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r810R5 (j : Nat) :
    Path (X (34786+196608*j)) 16 (1162+6561*j) 6 74392 "EEEOEEEEOOOEOEOE" := by
  have book : Path 104360 16 1162 6 74392 "EEEOEEEEOOOEOEOE" := by unfold Path; decide +kernel
  rw [show X (34786+196608*j) = 104360+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r810L6 (j : Nat) :
    Path (Y (34786+196608*j)) 16 (94034+531441*j) 8 245462 "EOEEEEOOEOOEOOEO" := by
  have book : Path 939242 16 94034 8 245462 "EOEEEEOOEOOEOOEO" := by unfold Path; decide +kernel
  rw [show Y (34786+196608*j) = 939242+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r810R6 (j : Nat) :
    Path (X (13044+73728*j)) 13 (94034+531441*j) 9 52006 "EOOOOEOOEOOEO" := by
  have book : Path 39134 13 94034 9 52006 "EOOOOEOOEOOEO" := by unfold Path; decide +kernel
  rw [show X (13044+73728*j) = 39134+221184*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r810L7 (j : Nat) :
    Path (Y (13044+73728*j)) 13 (94040+531441*j) 7 96784 "EEEEOEEOOOOOO" := by
  have book : Path 352208 13 94040 7 96784 "EEEEOEEOOOOOO" := by unfold Path; decide +kernel
  rw [show Y (13044+73728*j) = 352208+1990656*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r810R7 (j : Nat) :
    Path (X (52170+294912*j)) 15 (94040+531441*j) 9 877024 "EEEEEOOEOOOOOOO" := by
  have book : Path 156512 15 94040 9 877024 "EEEEEOOEOOOOOOO" := by unfold Path; decide +kernel
  rw [show X (52170+294912*j) = 156512+884736*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r810L8 (j : Nat) :
    Path (Y (52170+294912*j)) 15 (3482+19683*j) 4 766 "EOEOEEEOOEEEEEE" := by
  have book : Path 1408610 15 3482 4 766 "EOEOEEEOOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (52170+294912*j) = 1408610+7962624*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r810R8 (j : Nat) :
    Path (X (6514+36864*j)) 12 (3482+19683*j) 6 14696 "EEEOOEOEEOOO" := by
  have book : Path 19544 12 3482 6 14696 "EEEOOEOEEOOO" := by unfold Path; decide +kernel
  rw [show X (6514+36864*j) = 19544+110592*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r810L9 (j : Nat) :
    Path (Y (6514+36864*j)) 12 (1160+6561*j) 3 2114 "EOEEOEEEEEEO" := by
  have book : Path 175898 12 1160 3 2114 "EOEEOEEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (6514+36864*j) = 175898+995328*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r810R9 (j : Nat) :
    Path (X (1624+9216*j)) 10 (1160+6561*j) 5 3458 "EOEEEOEOOO" := by
  have book : Path 4874 10 1160 5 3458 "EOEEEOEOOO" := by unfold Path; decide +kernel
  rw [show X (1624+9216*j) = 4874+27648*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r810L10 (j : Nat) :
    Path (Y (1624+9216*j)) 10 (10412+59049*j) 5 1964 "EEOOOEEEOO" := by
  have book : Path 43868 10 10412 5 1964 "EEOOOEEEOO" := by unfold Path; decide +kernel
  rw [show Y (1624+9216*j) = 43868+248832*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r810R10 (j : Nat) :
    Path (X (2436+13824*j)) 9 (10412+59049*j) 6 1954 "EOOOEOEOO" := by
  have book : Path 7310 9 10412 6 1954 "EOOOEOEOO" := by unfold Path; decide +kernel
  rw [show X (2436+13824*j) = 7310+41472*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r810L11 (j : Nat) :
    Path (Y (2436+13824*j)) 9 (386+2187*j) 1 256 "EEEEEEEEO" := by
  have book : Path 65792 9 386 1 256 "EEEEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (2436+13824*j) = 65792+373248*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r810R11 (j : Nat) :
    Path (X (17314+98304*j)) 15 (386+2187*j) 5 26056 "EEEOEEOOEEEOEEO" := by
  have book : Path 51944 15 386 5 26056 "EEEOEEOOEEEOEEO" := by unfold Path; decide +kernel
  rw [show X (17314+98304*j) = 51944+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r810L12 (j : Nat) :
    Path (Y (17314+98304*j)) 15 (1156+6561*j) 4 12470 "EOEEEEEOEEOEEOE" := by
  have book : Path 467498 15 1156 4 12470 "EOEEEEEOEEOEEOE" := by unfold Path; decide +kernel
  rw [show Y (17314+98304*j) = 467498+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r810R12 (j : Nat) :
    Path (X (1216+6912*j)) 8 (1156+6561*j) 4 286 "EOEOEOOE" := by
  have book : Path 3650 8 1156 4 286 "EOEOEOOE" := by unfold Path; decide +kernel
  rw [show X (1216+6912*j) = 3650+20736*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r810L13 (j : Nat) :
    Path (Y (1216+6912*j)) 8 (385+2187*j) 1 4 "EEOEEEEE" := by
  have book : Path 32852 8 385 1 4 "EEOEEEEE" := by unfold Path; decide +kernel
  rw [show Y (1216+6912*j) = 32852+186624*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r810R13 (j : Nat) :
    Path (X (3243+18432*j)) 11 (385+2187*j) 4 269 "OOEEEOEOEEE" := by
  have book : Path 9731 11 385 4 269 "OOEEEOEOEEE" := by unfold Path; decide +kernel
  rw [show X (3243+18432*j) = 9731+55296*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r810L14 (j : Nat) :
    Path (Y (3243+18432*j)) 11 (3464+19683*j) 4 211 "OEEOOEOEEEE" := by
  have book : Path 87581 11 3464 4 211 "OEEOOEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (3243+18432*j) = 87581+497664*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r810R14 (j : Nat) :
    Path (Y (810+4608*j)) 9 (3464+19683*j) 4 478 "EOEOEOEEO" := by
  have book : Path 21890 9 3464 4 478 "EOEOEOEEO" := by unfold Path; decide +kernel
  rw [show Y (810+4608*j) = 21890+124416*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid810_0 (rem : Outside01) (j : Nat) : Transfer (546+3072*j) := by
  rw [show 546+3072*j=66+96*(5+32*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (5+32*j)

private theorem paid810_1 (rem : Outside01) (j : Nat) : Transfer (544+3072*j) := by
  refine exterior rem ⟨1, 273+1536*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=136+768*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid810_2 (rem : Outside01) (j : Nat) : Transfer (1632+9216*j) := by
  refine exterior rem ⟨1, 817+4608*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=408+2304*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid810_3 (rem : Outside01) (j : Nat) : Transfer (3672+20736*j) := by
  refine exterior rem ⟨1, 1837+10368*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=918+5184*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid810_4 (rem : Outside01) (j : Nat) : Transfer (5508+31104*j) := by
  refine exterior rem ⟨1, 2755+15552*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1377+7776*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid810_5 (rem : Outside01) (j : Nat) : Transfer (34786+196608*j) := by
  rw [show 34786+196608*j=34+96*(362+2048*j) by omega]
  exact Base0Rank2Extension.transfer34mod96 rem (362+2048*j)

private theorem paid810_6 (rem : Outside01) (j : Nat) : Transfer (13044+73728*j) := by
  refine exterior rem ⟨1, 6523+36864*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=3261+18432*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid810_7 (rem : Outside01) (j : Nat) : Transfer (52170+294912*j) := by
  rw [show 52170+294912*j=330+384*(135+768*j) by omega]
  exact Base0Rank2Extension.transfer330 rem (135+768*j)

private theorem paid810_8 (rem : Outside01) (j : Nat) : Transfer (6514+36864*j) := by
  rw [show 6514+36864*j=82+96*(67+384*j) by omega]
  exact Base0Rank2Partial.transfer82mod96 rem (67+384*j)

private theorem paid810_9 (rem : Outside01) (j : Nat) : Transfer (1624+9216*j) := by
  refine exterior rem ⟨1, 813+4608*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=406+2304*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid810_10 (rem : Outside01) (j : Nat) : Transfer (2436+13824*j) := by
  refine exterior rem ⟨1, 1219+6912*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=609+3456*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid810_11 (rem : Outside01) (j : Nat) : Transfer (17314+98304*j) := by
  rw [show 17314+98304*j=34+96*(180+1024*j) by omega]
  exact Base0Rank2Extension.transfer34mod96 rem (180+1024*j)

private theorem paid810_12 (rem : Outside01) (j : Nat) : Transfer (1216+6912*j) := by
  refine exterior rem ⟨1, 609+3456*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=304+1728*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid810_13 (rem : Outside01) (j : Nat) : Transfer (3243+18432*j) := by
  refine exterior rem ⟨0, 3245+18432*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    exfalso
    omega

theorem transfer810 (rem : Outside01) (j : Nat) : Transfer (810+4608*j) := by
  intro hx
  have h0 := paid810_0 rem j (transport (r810L0 j) (r810R0 j) hx)
  have h1 := paid810_1 rem j (transport (r810L1 j) (r810R1 j) h0)
  have h2 := paid810_2 rem j (transport (r810L2 j) (r810R2 j) h1)
  have h3 := paid810_3 rem j (transport (r810L3 j) (r810R3 j) h2)
  have h4 := paid810_4 rem j (transport (r810L4 j) (r810R4 j) h3)
  have h5 := paid810_5 rem j (transport (r810L5 j) (r810R5 j) h4)
  have h6 := paid810_6 rem j (transport (r810L6 j) (r810R6 j) h5)
  have h7 := paid810_7 rem j (transport (r810L7 j) (r810R7 j) h6)
  have h8 := paid810_8 rem j (transport (r810L8 j) (r810R8 j) h7)
  have h9 := paid810_9 rem j (transport (r810L9 j) (r810R9 j) h8)
  have h10 := paid810_10 rem j (transport (r810L10 j) (r810R10 j) h9)
  have h11 := paid810_11 rem j (transport (r810L11 j) (r810R11 j) h10)
  have h12 := paid810_12 rem j (transport (r810L12 j) (r810R12 j) h11)
  have h13 := paid810_13 rem j (transport (r810L13 j) (r810R13 j) h12)
  exact transport (r810L14 j) (r810R14 j) h13

-- Supplement 1, progression 1962+4608*j.

theorem r1962L0 (j : Nat) :
    Path (X (1962+4608*j)) 9 (35+81*j) 1 256 "EEEEEEEEO" := by
  have book : Path 5888 9 35 1 256 "EEEEEEEEO" := by unfold Path; decide +kernel
  rw [show X (1962+4608*j) = 5888+13824*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1962R0 (j : Nat) :
    Path (X (3978+9216*j)) 10 (35+81*j) 1 32 "EEEEEOEEEE" := by
  have book : Path 11936 10 35 1 32 "EEEEEOEEEE" := by unfold Path; decide +kernel
  rw [show X (3978+9216*j) = 11936+27648*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1962L1 (j : Nat) :
    Path (Y (3978+9216*j)) 10 (8498+19683*j) 4 446 "EOEOEEOOEE" := by
  have book : Path 107426 10 8498 4 446 "EOEOEEOOEE" := by unfold Path; decide +kernel
  rw [show Y (3978+9216*j) = 107426+248832*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1962R1 (j : Nat) :
    Path (X (1491+3456*j)) 7 (8498+19683*j) 5 319 "OOEOOEO" := by
  have book : Path 4475 7 8498 5 319 "OOEOOEO" := by unfold Path; decide +kernel
  rw [show X (1491+3456*j) = 4475+10368*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1962L2 (j : Nat) :
    Path (Y (1491+3456*j)) 7 (944+2187*j) 1 1 "OEEEEEE" := by
  have book : Path 40277 7 944 1 1 "OEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (1491+3456*j) = 40277+93312*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1962R2 (j : Nat) :
    Path (X (744+1728*j)) 6 (944+2187*j) 3 98 "EOEEOO" := by
  have book : Path 2234 6 944 3 98 "EOEEOO" := by unfold Path; decide +kernel
  rw [show X (744+1728*j) = 2234+5184*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1962L3 (j : Nat) :
    Path (Y (744+1728*j)) 6 (2828+6561*j) 2 20 "EEOOEE" := by
  have book : Path 20108 6 2828 2 20 "EEOOEE" := by unfold Path; decide +kernel
  rw [show Y (744+1728*j) = 20108+46656*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1962R3 (j : Nat) :
    Path (X (1984+4608*j)) 9 (2828+6561*j) 5 1114 "EOEOEOOEO" := by
  have book : Path 5954 9 2828 5 1114 "EOEOEOOEO" := by unfold Path; decide +kernel
  rw [show X (1984+4608*j) = 5954+13824*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1962L4 (j : Nat) :
    Path (Y (1984+4608*j)) 9 (314+729*j) 1 4 "EEOEEEEEE" := by
  have book : Path 53588 9 314 1 4 "EEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (1984+4608*j) = 53588+124416*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1962R4 (j : Nat) :
    Path (X (1314+3072*j)) 10 (314+729*j) 4 2072 "EEEOEEOEOO" := by
  have book : Path 3944 10 314 4 2072 "EEEOEEOEOO" := by unfold Path; decide +kernel
  rw [show X (1314+3072*j) = 3944+9216*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1962L5 (j : Nat) :
    Path (Y (1314+3072*j)) 10 (104+243*j) 1 2 "EOEEEEEEEE" := by
  have book : Path 35498 10 104 1 2 "EOEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (1314+3072*j) = 35498+82944*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1962R5 (j : Nat) :
    Path (X (10506+24576*j)) 13 (104+243*j) 3 928 "EEEEEOEOOEEEE" := by
  have book : Path 31520 13 104 3 928 "EEEEEOEOOEEEE" := by unfold Path; decide +kernel
  rw [show X (10506+24576*j) = 31520+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1962L6 (j : Nat) :
    Path (Y (10506+24576*j)) 13 (935+2187*j) 3 106 "EOEOEEOEEEEEE" := by
  have book : Path 283682 13 935 3 106 "EOEOEEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (10506+24576*j) = 283682+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1962R6 (j : Nat) :
    Path (X (163+384*j)) 7 (935+2187*j) 5 367 "OOEOEOO" := by
  have book : Path 491 7 935 5 367 "OOEOEOO" := by unfold Path; decide +kernel
  rw [show X (163+384*j) = 491+1152*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1962L7 (j : Nat) :
    Path (Y (163+384*j)) 7 (311+729*j) 2 19 "OEEEOEE" := by
  have book : Path 4421 7 311 2 19 "OEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (163+384*j) = 4421+10368*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1962R7 (j : Nat) :
    Path (X (736+1728*j)) 6 (311+729*j) 2 14 "EOEOEE" := by
  have book : Path 2210 6 311 2 14 "EOEOEE" := by unfold Path; decide +kernel
  rw [show X (736+1728*j) = 2210+5184*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1962L8 (j : Nat) :
    Path (Y (736+1728*j)) 6 (2798+6561*j) 2 44 "EEOEEO" := by
  have book : Path 19892 6 2798 2 44 "EEOEEO" := by unfold Path; decide +kernel
  rw [show Y (736+1728*j) = 19892+46656*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1962R8 (j : Nat) :
    Path (X (2617+6144*j)) 11 (2798+6561*j) 6 5467 "OEEOEOEOEOO" := by
  have book : Path 7853 11 2798 6 5467 "OEEOEOEOEOO" := by unfold Path; decide +kernel
  rw [show X (2617+6144*j) = 7853+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1962L9 (j : Nat) :
    Path (Y (2617+6144*j)) 11 (8387+19683*j) 5 1579 "OOOEEEEOEEO" := by
  have book : Path 70679 11 8387 5 1579 "OOOEEEEOEEO" := by unfold Path; decide +kernel
  rw [show Y (2617+6144*j) = 70679+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1962R9 (j : Nat) :
    Path (X (3925+9216*j)) 10 (8387+19683*j) 6 2855 "OEOEOEOEOO" := by
  have book : Path 11777 10 8387 6 2855 "OEOEOEOEOO" := by unfold Path; decide +kernel
  rw [show X (3925+9216*j) = 11777+27648*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1962L10 (j : Nat) :
    Path (Y (3925+9216*j)) 10 (25154+59049*j) 5 911 "OOEOEEOEEO" := by
  have book : Path 105995 10 25154 5 911 "OOEOEEOEEO" := by unfold Path; decide +kernel
  rw [show Y (3925+9216*j) = 105995+248832*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1962R10 (j : Nat) :
    Path (Y (1962+4608*j)) 9 (25154+59049*j) 5 1306 "EOEOEOEOO" := by
  have book : Path 52994 9 25154 5 1306 "EOEOEOEOO" := by unfold Path; decide +kernel
  rw [show Y (1962+4608*j) = 52994+124416*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid1962_0 (rem : Outside01) (j : Nat) : Transfer (3978+9216*j) := by
  rw [show 3978+9216*j=138+384*(10+24*j) by omega]
  exact Base0Rank2Extension.transfer138 rem (10+24*j)

private theorem paid1962_1 (rem : Outside01) (j : Nat) : Transfer (1491+3456*j) := by
  refine exterior rem ⟨0, 1493+3456*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    exfalso
    omega

private theorem paid1962_2 (rem : Outside01) (j : Nat) : Transfer (744+1728*j) := by
  refine exterior rem ⟨1, 373+864*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=186+432*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid1962_3 (rem : Outside01) (j : Nat) : Transfer (1984+4608*j) := by
  refine exterior rem ⟨1, 993+2304*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=496+1152*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid1962_4 (rem : Outside01) (j : Nat) : Transfer (1314+3072*j) := by
  rw [show 1314+3072*j=66+96*(13+32*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (13+32*j)

private theorem paid1962_5 (rem : Outside01) (j : Nat) : Transfer (10506+24576*j) := by
  rw [show 10506+24576*j=138+384*(27+64*j) by omega]
  exact Base0Rank2Extension.transfer138 rem (27+64*j)

private theorem paid1962_6 (rem : Outside01) (j : Nat) : Transfer (163+384*j) := by
  refine exterior rem ⟨0, 165+384*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    exfalso
    omega

private theorem paid1962_7 (rem : Outside01) (j : Nat) : Transfer (736+1728*j) := by
  refine exterior rem ⟨1, 369+864*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=184+432*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid1962_8 (rem : Outside01) (j : Nat) : Transfer (2617+6144*j) := by
  refine exterior rem ⟨0, 2619+6144*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=654+1536*j by omega]
    constructor <;> omega

private theorem paid1962_9 (rem : Outside01) (j : Nat) : Transfer (3925+9216*j) := by
  refine exterior rem ⟨0, 3927+9216*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=981+2304*j by omega]
    constructor <;> omega

theorem transfer1962 (rem : Outside01) (j : Nat) : Transfer (1962+4608*j) := by
  intro hx
  have h0 := paid1962_0 rem j (transport (r1962L0 j) (r1962R0 j) hx)
  have h1 := paid1962_1 rem j (transport (r1962L1 j) (r1962R1 j) h0)
  have h2 := paid1962_2 rem j (transport (r1962L2 j) (r1962R2 j) h1)
  have h3 := paid1962_3 rem j (transport (r1962L3 j) (r1962R3 j) h2)
  have h4 := paid1962_4 rem j (transport (r1962L4 j) (r1962R4 j) h3)
  have h5 := paid1962_5 rem j (transport (r1962L5 j) (r1962R5 j) h4)
  have h6 := paid1962_6 rem j (transport (r1962L6 j) (r1962R6 j) h5)
  have h7 := paid1962_7 rem j (transport (r1962L7 j) (r1962R7 j) h6)
  have h8 := paid1962_8 rem j (transport (r1962L8 j) (r1962R8 j) h7)
  have h9 := paid1962_9 rem j (transport (r1962L9 j) (r1962R9 j) h8)
  exact transport (r1962L10 j) (r1962R10 j) h9

-- Supplement 1, progression 2346+4608*j.

theorem r2346L0 (j : Nat) :
    Path (X (2346+4608*j)) 9 (125+243*j) 2 640 "EEEEEEEOO" := by
  have book : Path 7040 9 125 2 640 "EEEEEEEOO" := by unfold Path; decide +kernel
  rw [show X (2346+4608*j) = 7040+13824*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r2346R0 (j : Nat) :
    Path (X (1570+3072*j)) 10 (125+243*j) 3 776 "EEEOEEOEEO" := by
  have book : Path 4712 10 125 3 776 "EEEOEEOEEO" := by unfold Path; decide +kernel
  rw [show X (1570+3072*j) = 4712+9216*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r2346L1 (j : Nat) :
    Path (Y (1570+3072*j)) 10 (373+729*j) 2 262 "EOEEEEEEOE" := by
  have book : Path 42410 10 373 2 262 "EOEEEEEEOE" := by unfold Path; decide +kernel
  rw [show Y (1570+3072*j) = 42410+82944*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r2346R1 (j : Nat) :
    Path (X (75306+147456*j)) 14 (373+729*j) 3 11392 "EEEEEEEOEEEOOE" := by
  have book : Path 225920 14 373 3 11392 "EEEEEEEOEEEOOE" := by unfold Path; decide +kernel
  rw [show X (75306+147456*j) = 225920+442368*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r2346L2 (j : Nat) :
    Path (Y (75306+147456*j)) 14 (30158+59049*j) 5 21146 "EOEOEOEEEEEEOO" := by
  have book : Path 2033282 14 30158 5 21146 "EOEOEOEEEEEEOO" := by unfold Path; decide +kernel
  rw [show Y (75306+147456*j) = 2033282+3981312*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r2346R2 (j : Nat) :
    Path (X (9412+18432*j)) 11 (30158+59049*j) 7 7078 "EOOOEOOEEOO" := by
  have book : Path 28238 11 30158 7 7078 "EOOOEOOEEOO" := by unfold Path; decide +kernel
  rw [show X (9412+18432*j) = 28238+55296*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r2346L3 (j : Nat) :
    Path (Y (9412+18432*j)) 11 (1117+2187*j) 2 320 "EEEEEEOOEEE" := by
  have book : Path 254144 11 1117 2 320 "EEEEEEOOEEE" := by unfold Path; decide +kernel
  rw [show Y (9412+18432*j) = 254144+497664*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r2346R3 (j : Nat) :
    Path (X (4704+9216*j)) 10 (1117+2187*j) 4 574 "EOEOEEOEOE" := by
  have book : Path 14114 10 1117 4 574 "EOEOEEOEOE" := by unfold Path; decide +kernel
  rw [show X (4704+9216*j) = 14114+27648*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r2346L4 (j : Nat) :
    Path (Y (4704+9216*j)) 10 (3350+6561*j) 3 644 "EEOEEOEEEO" := by
  have book : Path 127028 10 3350 3 644 "EEOEEOEEEO" := by unfold Path; decide +kernel
  rw [show Y (4704+9216*j) = 127028+248832*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r2346R4 (j : Nat) :
    Path (X (602154+1179648*j)) 17 (3350+6561*j) 5 120448 "EEEEEEEOEOEOOEEEO" := by
  have book : Path 1806464 17 3350 5 120448 "EEEEEEEOEOEOOEEEO" := by unfold Path; decide +kernel
  rw [show X (602154+1179648*j) = 1806464+3538944*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r2346L5 (j : Nat) :
    Path (Y (602154+1179648*j)) 17 (30142+59049*j) 5 34970 "EOEOEOEEEOEEEEEOE" := by
  have book : Path 16258178 17 30142 5 34970 "EOEOEOEEEOEEEEEOE" := by unfold Path; decide +kernel
  rw [show Y (602154+1179648*j) = 16258178+31850496*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r2346R5 (j : Nat) :
    Path (X (15876+31104*j)) 7 (30142+59049*j) 4 146 "EOOOEOE" := by
  have book : Path 47630 7 30142 4 146 "EOOOEOE" := by unfold Path; decide +kernel
  rw [show X (15876+31104*j) = 47630+93312*j by unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r2346L6 (j : Nat) :
    Path (Y (15876+31104*j)) 7 (3349+6561*j) 0 0 "EEEEEEE" := by
  have book : Path 428672 7 3349 0 0 "EEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (15876+31104*j) = 428672+839808*j by unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r2346R6 (j : Nat) :
    Path (X (18810+36864*j)) 12 (3349+6561*j) 5 4528 "EEEEOOOEOEOE" := by
  have book : Path 56432 12 3349 5 4528 "EEEEOOOEOEOE" := by unfold Path; decide +kernel
  rw [show X (18810+36864*j) = 56432+110592*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r2346L7 (j : Nat) :
    Path (Y (18810+36864*j)) 12 (271183+531441*j) 7 10138 "EOEOOEOOEOOE" := by
  have book : Path 507890 12 271183 7 10138 "EOEOOEOOEOOE" := by unfold Path; decide +kernel
  rw [show Y (18810+36864*j) = 507890+995328*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r2346R7 (j : Nat) :
    Path (X (200647+393216*j)) 17 (271183+531441*j) 10 365969 "OOOEEEOEOOEOOEOOE" := by
  have book : Path 601943 17 271183 10 365969 "OOOEEEOEOOEOOEOOE" := by unfold Path; decide +kernel
  rw [show X (200647+393216*j) = 601943+1179648*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r2346L8 (j : Nat) :
    Path (Y (200647+393216*j)) 17 (271187+531441*j) 8 877135 "OEOEEOEEEEEEOOOOO" := by
  have book : Path 5417489 17 271187 8 877135 "OEOEEOEEEEEEOOOOO" := by unfold Path; decide +kernel
  rw [show Y (200647+393216*j) = 5417489+10616832*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r2346R8 (j : Nat) :
    Path (X (150474+294912*j)) 15 (271187+531441*j) 9 877024 "EEEEEOOEOOOOOOO" := by
  have book : Path 451424 15 271187 9 877024 "EEEEEOOEOOOOOOO" := by unfold Path; decide +kernel
  rw [show X (150474+294912*j) = 451424+884736*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r2346L9 (j : Nat) :
    Path (Y (150474+294912*j)) 15 (10043+19683*j) 4 766 "EOEOEEEOOEEEEEE" := by
  have book : Path 4062818 15 10043 4 766 "EOEOEEEOOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (150474+294912*j) = 4062818+7962624*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r2346R9 (j : Nat) :
    Path (X (18802+36864*j)) 12 (10043+19683*j) 6 14696 "EEEOOEOEEOOO" := by
  have book : Path 56408 12 10043 6 14696 "EEEOOEOEEOOO" := by unfold Path; decide +kernel
  rw [show X (18802+36864*j) = 56408+110592*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r2346L10 (j : Nat) :
    Path (Y (18802+36864*j)) 12 (3347+6561*j) 3 2114 "EOEEOEEEEEEO" := by
  have book : Path 507674 12 3347 3 2114 "EOEEOEEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (18802+36864*j) = 507674+995328*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r2346R10 (j : Nat) :
    Path (X (25050+49152*j)) 14 (3347+6561*j) 6 51440 "EEEEOEOOEEEOOO" := by
  have book : Path 75152 14 3347 6 51440 "EEEEOEOOEEEOOO" := by unfold Path; decide +kernel
  rw [show X (25050+49152*j) = 75152+147456*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r2346L11 (j : Nat) :
    Path (Y (25050+49152*j)) 14 (30095+59049*j) 6 2750 "EOEOOOEOEOEEEE" := by
  have book : Path 676370 14 30095 6 2750 "EOEOOOEOEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (25050+49152*j) = 676370+1327104*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r2346R11 (j : Nat) :
    Path (X (7044+13824*j)) 9 (30095+59049*j) 6 1954 "EOOOEOEOO" := by
  have book : Path 21134 9 30095 6 1954 "EOOOEOEOO" := by unfold Path; decide +kernel
  rw [show X (7044+13824*j) = 21134+41472*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r2346L12 (j : Nat) :
    Path (Y (7044+13824*j)) 9 (1115+2187*j) 1 256 "EEEEEEEEO" := by
  have book : Path 190208 9 1115 1 256 "EEEEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (7044+13824*j) = 190208+373248*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r2346R12 (j : Nat) :
    Path (X (12520+24576*j)) 13 (1115+2187*j) 5 6514 "EOEEOOEEEOEEO" := by
  have book : Path 37562 13 1115 5 6514 "EOEEOOEEEOEEO" := by unfold Path; decide +kernel
  rw [show X (12520+24576*j) = 37562+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r2346L13 (j : Nat) :
    Path (Y (12520+24576*j)) 13 (3343+6561*j) 4 2996 "EEOOEEEEOEEOE" := by
  have book : Path 338060 13 3343 4 2996 "EEOOEEEEOEEOE" := by unfold Path; decide +kernel
  rw [show Y (12520+24576*j) = 338060+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r2346R13 (j : Nat) :
    Path (X (3520+6912*j)) 8 (3343+6561*j) 4 286 "EOEOEOOE" := by
  have book : Path 10562 8 3343 4 286 "EOEOEOOE" := by unfold Path; decide +kernel
  rw [show X (3520+6912*j) = 10562+20736*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r2346L14 (j : Nat) :
    Path (Y (3520+6912*j)) 8 (1114+2187*j) 1 4 "EEOEEEEE" := by
  have book : Path 95060 8 1114 1 4 "EEOEEEEE" := by unfold Path; decide +kernel
  rw [show Y (3520+6912*j) = 95060+186624*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r2346R14 (j : Nat) :
    Path (X (9387+18432*j)) 11 (1114+2187*j) 4 269 "OOEEEOEOEEE" := by
  have book : Path 28163 11 1114 4 269 "OOEEEOEOEEE" := by unfold Path; decide +kernel
  rw [show X (9387+18432*j) = 28163+55296*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r2346L15 (j : Nat) :
    Path (Y (9387+18432*j)) 11 (10025+19683*j) 4 211 "OEEOOEOEEEE" := by
  have book : Path 253469 11 10025 4 211 "OEEOOEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (9387+18432*j) = 253469+497664*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r2346R15 (j : Nat) :
    Path (Y (2346+4608*j)) 9 (10025+19683*j) 4 478 "EOEOEOEEO" := by
  have book : Path 63362 9 10025 4 478 "EOEOEOEEO" := by unfold Path; decide +kernel
  rw [show Y (2346+4608*j) = 63362+124416*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid2346_0 (rem : Outside01) (j : Nat) : Transfer (1570+3072*j) := by
  rw [show 1570+3072*j=34+96*(16+32*j) by omega]
  exact Base0Rank2Extension.transfer34mod96 rem (16+32*j)

private theorem paid2346_1 (rem : Outside01) (j : Nat) : Transfer (75306+147456*j) := by
  rw [show 75306+147456*j=42+1536*(49+96*j) by omega]
  exact transfer42 rem (49+96*j)

private theorem paid2346_2 (rem : Outside01) (j : Nat) : Transfer (9412+18432*j) := by
  refine exterior rem ⟨1, 4707+9216*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=2353+4608*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid2346_3 (rem : Outside01) (j : Nat) : Transfer (4704+9216*j) := by
  refine exterior rem ⟨1, 2353+4608*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1176+2304*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid2346_4 (rem : Outside01) (j : Nat) : Transfer (602154+1179648*j) := by
  rw [show 602154+1179648*j=42+1536*(392+768*j) by omega]
  exact transfer42 rem (392+768*j)

private theorem paid2346_5 (rem : Outside01) (j : Nat) : Transfer (15876+31104*j) := by
  refine exterior rem ⟨1, 7939+15552*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=3969+7776*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid2346_6 (rem : Outside01) (j : Nat) : Transfer (18810+36864*j) := by
  rw [show 18810+36864*j=90+96*(195+384*j) by omega]
  exact Base0Rank2Extension.transfer90mod96 rem (195+384*j)

private theorem paid2346_7 (rem : Outside01) (j : Nat) : Transfer (200647+393216*j) := by
  refine exterior rem ⟨0, 200649+393216*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    exfalso
    omega

private theorem paid2346_8 (rem : Outside01) (j : Nat) : Transfer (150474+294912*j) := by
  rw [show 150474+294912*j=330+384*(391+768*j) by omega]
  exact Base0Rank2Extension.transfer330 rem (391+768*j)

private theorem paid2346_9 (rem : Outside01) (j : Nat) : Transfer (18802+36864*j) := by
  rw [show 18802+36864*j=82+96*(195+384*j) by omega]
  exact Base0Rank2Partial.transfer82mod96 rem (195+384*j)

private theorem paid2346_10 (rem : Outside01) (j : Nat) : Transfer (25050+49152*j) := by
  rw [show 25050+49152*j=90+96*(260+512*j) by omega]
  exact Base0Rank2Extension.transfer90mod96 rem (260+512*j)

private theorem paid2346_11 (rem : Outside01) (j : Nat) : Transfer (7044+13824*j) := by
  refine exterior rem ⟨1, 3523+6912*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1761+3456*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid2346_12 (rem : Outside01) (j : Nat) : Transfer (12520+24576*j) := by
  refine exterior rem ⟨1, 6261+12288*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=3130+6144*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid2346_13 (rem : Outside01) (j : Nat) : Transfer (3520+6912*j) := by
  refine exterior rem ⟨1, 1761+3456*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=880+1728*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid2346_14 (rem : Outside01) (j : Nat) : Transfer (9387+18432*j) := by
  refine exterior rem ⟨0, 9389+18432*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    exfalso
    omega

theorem transfer2346 (rem : Outside01) (j : Nat) : Transfer (2346+4608*j) := by
  intro hx
  have h0 := paid2346_0 rem j (transport (r2346L0 j) (r2346R0 j) hx)
  have h1 := paid2346_1 rem j (transport (r2346L1 j) (r2346R1 j) h0)
  have h2 := paid2346_2 rem j (transport (r2346L2 j) (r2346R2 j) h1)
  have h3 := paid2346_3 rem j (transport (r2346L3 j) (r2346R3 j) h2)
  have h4 := paid2346_4 rem j (transport (r2346L4 j) (r2346R4 j) h3)
  have h5 := paid2346_5 rem j (transport (r2346L5 j) (r2346R5 j) h4)
  have h6 := paid2346_6 rem j (transport (r2346L6 j) (r2346R6 j) h5)
  have h7 := paid2346_7 rem j (transport (r2346L7 j) (r2346R7 j) h6)
  have h8 := paid2346_8 rem j (transport (r2346L8 j) (r2346R8 j) h7)
  have h9 := paid2346_9 rem j (transport (r2346L9 j) (r2346R9 j) h8)
  have h10 := paid2346_10 rem j (transport (r2346L10 j) (r2346R10 j) h9)
  have h11 := paid2346_11 rem j (transport (r2346L11 j) (r2346R11 j) h10)
  have h12 := paid2346_12 rem j (transport (r2346L12 j) (r2346R12 j) h11)
  have h13 := paid2346_13 rem j (transport (r2346L13 j) (r2346R13 j) h12)
  have h14 := paid2346_14 rem j (transport (r2346L14 j) (r2346R14 j) h13)
  exact transport (r2346L15 j) (r2346R15 j) h14

-- Supplement 1, progression 3498+4608*j.

theorem r3498L0 (j : Nat) :
    Path (X (3498+4608*j)) 9 (62+81*j) 1 256 "EEEEEEEEO" := by
  have book : Path 10496 9 62 1 256 "EEEEEEEEO" := by unfold Path; decide +kernel
  rw [show X (3498+4608*j) = 10496+13824*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r3498R0 (j : Nat) :
    Path (X (7050+9216*j)) 10 (62+81*j) 1 32 "EEEEEOEEEE" := by
  have book : Path 21152 10 62 1 32 "EEEEEOEEEE" := by unfold Path; decide +kernel
  rw [show X (7050+9216*j) = 21152+27648*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r3498L1 (j : Nat) :
    Path (Y (7050+9216*j)) 10 (15059+19683*j) 4 446 "EOEOEEOOEE" := by
  have book : Path 190370 10 15059 4 446 "EOEOEEOOEE" := by unfold Path; decide +kernel
  rw [show Y (7050+9216*j) = 190370+248832*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r3498R1 (j : Nat) :
    Path (X (2643+3456*j)) 7 (15059+19683*j) 5 319 "OOEOOEO" := by
  have book : Path 7931 7 15059 5 319 "OOEOOEO" := by unfold Path; decide +kernel
  rw [show X (2643+3456*j) = 7931+10368*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3498L2 (j : Nat) :
    Path (Y (2643+3456*j)) 7 (1673+2187*j) 1 1 "OEEEEEE" := by
  have book : Path 71381 7 1673 1 1 "OEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (2643+3456*j) = 71381+93312*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r3498R2 (j : Nat) :
    Path (X (1320+1728*j)) 6 (1673+2187*j) 3 98 "EOEEOO" := by
  have book : Path 3962 6 1673 3 98 "EOEEOO" := by unfold Path; decide +kernel
  rw [show X (1320+1728*j) = 3962+5184*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3498L3 (j : Nat) :
    Path (Y (1320+1728*j)) 6 (5015+6561*j) 2 20 "EEOOEE" := by
  have book : Path 35660 6 5015 2 20 "EEOOEE" := by unfold Path; decide +kernel
  rw [show Y (1320+1728*j) = 35660+46656*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r3498R3 (j : Nat) :
    Path (X (3520+4608*j)) 9 (5015+6561*j) 5 1114 "EOEOEOOEO" := by
  have book : Path 10562 9 5015 5 1114 "EOEOEOOEO" := by unfold Path; decide +kernel
  rw [show X (3520+4608*j) = 10562+13824*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r3498L4 (j : Nat) :
    Path (Y (3520+4608*j)) 9 (557+729*j) 1 4 "EEOEEEEEE" := by
  have book : Path 95060 9 557 1 4 "EEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (3520+4608*j) = 95060+124416*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r3498R4 (j : Nat) :
    Path (X (2338+3072*j)) 10 (557+729*j) 4 2072 "EEEOEEOEOO" := by
  have book : Path 7016 10 557 4 2072 "EEEOEEOEOO" := by unfold Path; decide +kernel
  rw [show X (2338+3072*j) = 7016+9216*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r3498L5 (j : Nat) :
    Path (Y (2338+3072*j)) 10 (185+243*j) 1 2 "EOEEEEEEEE" := by
  have book : Path 63146 10 185 1 2 "EOEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (2338+3072*j) = 63146+82944*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3498R5 (j : Nat) :
    Path (X (1314+1728*j)) 6 (185+243*j) 1 8 "EEEOEE" := by
  have book : Path 3944 6 185 1 8 "EEEOEE" := by unfold Path; decide +kernel
  rw [show X (1314+1728*j) = 3944+5184*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3498L6 (j : Nat) :
    Path (Y (1314+1728*j)) 6 (1664+2187*j) 1 2 "EOEEEE" := by
  have book : Path 35498 6 1664 1 2 "EOEEEE" := by unfold Path; decide +kernel
  rw [show Y (1314+1728*j) = 35498+46656*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r3498R6 (j : Nat) :
    Path (X (291+384*j)) 7 (1664+2187*j) 5 367 "OOEOEOO" := by
  have book : Path 875 7 1664 5 367 "OOEOEOO" := by unfold Path; decide +kernel
  rw [show X (291+384*j) = 875+1152*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r3498L7 (j : Nat) :
    Path (Y (291+384*j)) 7 (554+729*j) 2 19 "OEEEOEE" := by
  have book : Path 7877 7 554 2 19 "OEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (291+384*j) = 7877+10368*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3498R7 (j : Nat) :
    Path (X (1312+1728*j)) 6 (554+729*j) 2 14 "EOEOEE" := by
  have book : Path 3938 6 554 2 14 "EOEOEE" := by unfold Path; decide +kernel
  rw [show X (1312+1728*j) = 3938+5184*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3498L8 (j : Nat) :
    Path (Y (1312+1728*j)) 6 (4985+6561*j) 2 44 "EEOEEO" := by
  have book : Path 35444 6 4985 2 44 "EEOEEO" := by unfold Path; decide +kernel
  rw [show Y (1312+1728*j) = 35444+46656*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r3498R8 (j : Nat) :
    Path (X (4665+6144*j)) 11 (4985+6561*j) 6 5467 "OEEOEOEOEOO" := by
  have book : Path 13997 11 4985 6 5467 "OEEOEOEOEOO" := by unfold Path; decide +kernel
  rw [show X (4665+6144*j) = 13997+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r3498L9 (j : Nat) :
    Path (Y (4665+6144*j)) 11 (14948+19683*j) 5 1579 "OOOEEEEOEEO" := by
  have book : Path 125975 11 14948 5 1579 "OOOEEEEOEEO" := by unfold Path; decide +kernel
  rw [show Y (4665+6144*j) = 125975+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3498R9 (j : Nat) :
    Path (X (298570+393216*j)) 17 (14948+19683*j) 7 342112 "EEEEEOOOEEEOEOEOO" := by
  have book : Path 895712 17 14948 7 342112 "EEEEEOOOEEEOEOEOO" := by unfold Path; decide +kernel
  rw [show X (298570+393216*j) = 895712+1179648*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r3498L10 (j : Nat) :
    Path (Y (298570+393216*j)) 17 (44837+59049*j) 6 107374 "EOEOEEEEOEOEEOEEO" := by
  have book : Path 8061410 17 44837 6 107374 "EOEOEEEEOEOEEOEEO" := by unfold Path; decide +kernel
  rw [show Y (298570+393216*j) = 8061410+10616832*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3498R10 (j : Nat) :
    Path (Y (3498+4608*j)) 9 (44837+59049*j) 5 1306 "EOEOEOEOO" := by
  have book : Path 94466 9 44837 5 1306 "EOEOEOEOO" := by unfold Path; decide +kernel
  rw [show Y (3498+4608*j) = 94466+124416*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid3498_0 (rem : Outside01) (j : Nat) : Transfer (7050+9216*j) := by
  rw [show 7050+9216*j=138+384*(18+24*j) by omega]
  exact Base0Rank2Extension.transfer138 rem (18+24*j)

private theorem paid3498_1 (rem : Outside01) (j : Nat) : Transfer (2643+3456*j) := by
  refine exterior rem ⟨0, 2645+3456*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    exfalso
    omega

private theorem paid3498_2 (rem : Outside01) (j : Nat) : Transfer (1320+1728*j) := by
  refine exterior rem ⟨1, 661+864*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=330+432*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid3498_3 (rem : Outside01) (j : Nat) : Transfer (3520+4608*j) := by
  refine exterior rem ⟨1, 1761+2304*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=880+1152*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid3498_4 (rem : Outside01) (j : Nat) : Transfer (2338+3072*j) := by
  rw [show 2338+3072*j=34+96*(24+32*j) by omega]
  exact Base0Rank2Extension.transfer34mod96 rem (24+32*j)

private theorem paid3498_5 (rem : Outside01) (j : Nat) : Transfer (1314+1728*j) := by
  rw [show 1314+1728*j=66+96*(13+18*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (13+18*j)

private theorem paid3498_6 (rem : Outside01) (j : Nat) : Transfer (291+384*j) := by
  refine exterior rem ⟨0, 293+384*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    exfalso
    omega

private theorem paid3498_7 (rem : Outside01) (j : Nat) : Transfer (1312+1728*j) := by
  refine exterior rem ⟨1, 657+864*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=328+432*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid3498_8 (rem : Outside01) (j : Nat) : Transfer (4665+6144*j) := by
  refine exterior rem ⟨0, 4667+6144*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=1166+1536*j by omega]
    constructor <;> omega

private theorem paid3498_9 (rem : Outside01) (j : Nat) : Transfer (298570+393216*j) := by
  rw [show 298570+393216*j=586+768*(388+512*j) by omega]
  exact Base0Rank2Extension.transfer586 rem (388+512*j)

theorem transfer3498 (rem : Outside01) (j : Nat) : Transfer (3498+4608*j) := by
  intro hx
  have h0 := paid3498_0 rem j (transport (r3498L0 j) (r3498R0 j) hx)
  have h1 := paid3498_1 rem j (transport (r3498L1 j) (r3498R1 j) h0)
  have h2 := paid3498_2 rem j (transport (r3498L2 j) (r3498R2 j) h1)
  have h3 := paid3498_3 rem j (transport (r3498L3 j) (r3498R3 j) h2)
  have h4 := paid3498_4 rem j (transport (r3498L4 j) (r3498R4 j) h3)
  have h5 := paid3498_5 rem j (transport (r3498L5 j) (r3498R5 j) h4)
  have h6 := paid3498_6 rem j (transport (r3498L6 j) (r3498R6 j) h5)
  have h7 := paid3498_7 rem j (transport (r3498L7 j) (r3498R7 j) h6)
  have h8 := paid3498_8 rem j (transport (r3498L8 j) (r3498R8 j) h7)
  have h9 := paid3498_9 rem j (transport (r3498L9 j) (r3498R9 j) h8)
  exact transport (r3498L10 j) (r3498R10 j) h9

-- Supplement 1, progression 3882+4608*j.

theorem r3882L0 (j : Nat) :
    Path (X (3882+4608*j)) 9 (206+243*j) 2 640 "EEEEEEEOO" := by
  have book : Path 11648 9 206 2 640 "EEEEEEEOO" := by unfold Path; decide +kernel
  rw [show X (3882+4608*j) = 11648+13824*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r3882R0 (j : Nat) :
    Path (X (41514+49152*j)) 14 (206+243*j) 3 12416 "EEEEEEEOEEOEEO" := by
  have book : Path 124544 14 206 3 12416 "EEEEEEEOEEOEEO" := by unfold Path; decide +kernel
  rw [show X (41514+49152*j) = 124544+147456*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r3882L1 (j : Nat) :
    Path (Y (41514+49152*j)) 14 (16625+19683*j) 5 5786 "EOEOEOEEEEOOEE" := by
  have book : Path 1120898 14 16625 5 5786 "EOEOEOEEEEOOEE" := by unfold Path; decide +kernel
  rw [show Y (41514+49152*j) = 1120898+1327104*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3882R1 (j : Nat) :
    Path (X (5188+6144*j)) 11 (16625+19683*j) 7 5158 "EOOOEOOOOEE" := by
  have book : Path 15566 11 16625 7 5158 "EOOOEOOOOEE" := by unfold Path; decide +kernel
  rw [show X (5188+6144*j) = 15566+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r3882L2 (j : Nat) :
    Path (Y (5188+6144*j)) 11 (616+729*j) 2 704 "EEEEEEOEEOE" := by
  have book : Path 140096 11 616 2 704 "EEEEEEOEEOE" := by unfold Path; decide +kernel
  rw [show Y (5188+6144*j) = 140096+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3882R2 (j : Nat) :
    Path (X (2592+3072*j)) 10 (616+729*j) 4 766 "EOEOEEEOOE" := by
  have book : Path 7778 10 616 4 766 "EOEOEEEOOE" := by unfold Path; decide +kernel
  rw [show X (2592+3072*j) = 7778+9216*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r3882L3 (j : Nat) :
    Path (Y (2592+3072*j)) 10 (1846+2187*j) 3 196 "EEOEEOOEEE" := by
  have book : Path 70004 10 1846 3 196 "EEOEEOOEEE" := by unfold Path; decide +kernel
  rw [show Y (2592+3072*j) = 70004+82944*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3882R3 (j : Nat) :
    Path (X (7776+9216*j)) 10 (1846+2187*j) 4 574 "EOEOEEOEOE" := by
  have book : Path 23330 10 1846 4 574 "EOEOEEOEOE" := by unfold Path; decide +kernel
  rw [show X (7776+9216*j) = 23330+27648*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r3882L4 (j : Nat) :
    Path (Y (7776+9216*j)) 10 (5537+6561*j) 3 644 "EEOEEOEEEO" := by
  have book : Path 209972 10 5537 3 644 "EEOEEOEEEO" := by unfold Path; decide +kernel
  rw [show Y (7776+9216*j) = 209972+248832*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r3882R4 (j : Nat) :
    Path (X (995370+1179648*j)) 17 (5537+6561*j) 5 120448 "EEEEEEEOEOEOOEEEO" := by
  have book : Path 2986112 17 5537 5 120448 "EEEEEEEOEOEOOEEEO" := by unfold Path; decide +kernel
  rw [show X (995370+1179648*j) = 2986112+3538944*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r3882L5 (j : Nat) :
    Path (Y (995370+1179648*j)) 17 (49825+59049*j) 5 34970 "EOEOEOEEEOEEEEEOE" := by
  have book : Path 26875010 17 49825 5 34970 "EOEOEOEEEOEEEEEOE" := by unfold Path; decide +kernel
  rw [show Y (995370+1179648*j) = 26875010+31850496*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r3882R5 (j : Nat) :
    Path (X (26244+31104*j)) 7 (49825+59049*j) 4 146 "EOOOEOE" := by
  have book : Path 78734 7 49825 4 146 "EOOOEOE" := by unfold Path; decide +kernel
  rw [show X (26244+31104*j) = 78734+93312*j by unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r3882L6 (j : Nat) :
    Path (Y (26244+31104*j)) 7 (5536+6561*j) 0 0 "EEEEEEE" := by
  have book : Path 708608 7 5536 0 0 "EEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (26244+31104*j) = 708608+839808*j by unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r3882R6 (j : Nat) :
    Path (X (31098+36864*j)) 12 (5536+6561*j) 5 4528 "EEEEOOOEOEOE" := by
  have book : Path 93296 12 5536 5 4528 "EEEEOOOEOEOE" := by unfold Path; decide +kernel
  rw [show X (31098+36864*j) = 93296+110592*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r3882L7 (j : Nat) :
    Path (Y (31098+36864*j)) 12 (448330+531441*j) 7 10138 "EOEOOEOOEOOE" := by
  have book : Path 839666 12 448330 7 10138 "EOEOOEOOEOOE" := by unfold Path; decide +kernel
  rw [show Y (31098+36864*j) = 839666+995328*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r3882R7 (j : Nat) :
    Path (X (331719+393216*j)) 17 (448330+531441*j) 10 365969 "OOOEEEOEOOEOOEOOE" := by
  have book : Path 995159 17 448330 10 365969 "OOOEEEOEOOEOOEOOE" := by unfold Path; decide +kernel
  rw [show X (331719+393216*j) = 995159+1179648*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r3882L8 (j : Nat) :
    Path (Y (331719+393216*j)) 17 (448334+531441*j) 8 877135 "OEOEEOEEEEEEOOOOO" := by
  have book : Path 8956433 17 448334 8 877135 "OEOEEOEEEEEEOOOOO" := by unfold Path; decide +kernel
  rw [show Y (331719+393216*j) = 8956433+10616832*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3882R8 (j : Nat) :
    Path (X (248778+294912*j)) 15 (448334+531441*j) 9 877024 "EEEEEOOEOOOOOOO" := by
  have book : Path 746336 15 448334 9 877024 "EEEEEOOEOOOOOOO" := by unfold Path; decide +kernel
  rw [show X (248778+294912*j) = 746336+884736*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r3882L9 (j : Nat) :
    Path (Y (248778+294912*j)) 15 (16604+19683*j) 4 766 "EOEOEEEOOEEEEEE" := by
  have book : Path 6717026 15 16604 4 766 "EOEOEEEOOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (248778+294912*j) = 6717026+7962624*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r3882R9 (j : Nat) :
    Path (X (31090+36864*j)) 12 (16604+19683*j) 6 14696 "EEEOOEOEEOOO" := by
  have book : Path 93272 12 16604 6 14696 "EEEOOEOEEOOO" := by unfold Path; decide +kernel
  rw [show X (31090+36864*j) = 93272+110592*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r3882L10 (j : Nat) :
    Path (Y (31090+36864*j)) 12 (5534+6561*j) 3 2114 "EOEEOEEEEEEO" := by
  have book : Path 839450 12 5534 3 2114 "EOEEOEEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (31090+36864*j) = 839450+995328*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r3882R10 (j : Nat) :
    Path (X (41434+49152*j)) 14 (5534+6561*j) 6 51440 "EEEEOEOOEEEOOO" := by
  have book : Path 124304 14 5534 6 51440 "EEEEOEOOEEEOOO" := by unfold Path; decide +kernel
  rw [show X (41434+49152*j) = 124304+147456*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r3882L11 (j : Nat) :
    Path (Y (41434+49152*j)) 14 (49778+59049*j) 6 2750 "EOEOOOEOEOEEEE" := by
  have book : Path 1118738 14 49778 6 2750 "EOEOOOEOEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (41434+49152*j) = 1118738+1327104*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3882R11 (j : Nat) :
    Path (X (11652+13824*j)) 9 (49778+59049*j) 6 1954 "EOOOEOEOO" := by
  have book : Path 34958 9 49778 6 1954 "EOOOEOEOO" := by unfold Path; decide +kernel
  rw [show X (11652+13824*j) = 34958+41472*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3882L12 (j : Nat) :
    Path (Y (11652+13824*j)) 9 (1844+2187*j) 1 256 "EEEEEEEEO" := by
  have book : Path 314624 9 1844 1 256 "EEEEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (11652+13824*j) = 314624+373248*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r3882R12 (j : Nat) :
    Path (X (10354+12288*j)) 12 (1844+2187*j) 5 4472 "EEEOOEOEOEEO" := by
  have book : Path 31064 12 1844 5 4472 "EEEOOEOEOEEO" := by unfold Path; decide +kernel
  rw [show X (10354+12288*j) = 31064+36864*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r3882L13 (j : Nat) :
    Path (Y (10354+12288*j)) 12 (1843+2187*j) 3 322 "EOEEOEEEOEEE" := by
  have book : Path 279578 12 1843 3 322 "EOEEOEEEOEEE" := by unfold Path; decide +kernel
  rw [show Y (10354+12288*j) = 279578+331776*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3882R13 (j : Nat) :
    Path (X (15531+18432*j)) 11 (1843+2187*j) 4 269 "OOEEEOEOEEE" := by
  have book : Path 46595 11 1843 4 269 "OOEEEOEOEEE" := by unfold Path; decide +kernel
  rw [show X (15531+18432*j) = 46595+55296*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r3882L14 (j : Nat) :
    Path (Y (15531+18432*j)) 11 (16586+19683*j) 4 211 "OEEOOEOEEEE" := by
  have book : Path 419357 11 16586 4 211 "OEEOOEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (15531+18432*j) = 419357+497664*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r3882R14 (j : Nat) :
    Path (Y (3882+4608*j)) 9 (16586+19683*j) 4 478 "EOEOEOEEO" := by
  have book : Path 104834 9 16586 4 478 "EOEOEOEEO" := by unfold Path; decide +kernel
  rw [show Y (3882+4608*j) = 104834+124416*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid3882_0 (rem : Outside01) (j : Nat) : Transfer (41514+49152*j) := by
  rw [show 41514+49152*j=42+1536*(27+32*j) by omega]
  exact transfer42 rem (27+32*j)

private theorem paid3882_1 (rem : Outside01) (j : Nat) : Transfer (5188+6144*j) := by
  refine exterior rem ⟨1, 2595+3072*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1297+1536*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid3882_2 (rem : Outside01) (j : Nat) : Transfer (2592+3072*j) := by
  refine exterior rem ⟨1, 1297+1536*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=648+768*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid3882_3 (rem : Outside01) (j : Nat) : Transfer (7776+9216*j) := by
  refine exterior rem ⟨1, 3889+4608*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1944+2304*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid3882_4 (rem : Outside01) (j : Nat) : Transfer (995370+1179648*j) := by
  rw [show 995370+1179648*j=42+1536*(648+768*j) by omega]
  exact transfer42 rem (648+768*j)

private theorem paid3882_5 (rem : Outside01) (j : Nat) : Transfer (26244+31104*j) := by
  refine exterior rem ⟨1, 13123+15552*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=6561+7776*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid3882_6 (rem : Outside01) (j : Nat) : Transfer (31098+36864*j) := by
  rw [show 31098+36864*j=90+96*(323+384*j) by omega]
  exact Base0Rank2Extension.transfer90mod96 rem (323+384*j)

private theorem paid3882_7 (rem : Outside01) (j : Nat) : Transfer (331719+393216*j) := by
  refine exterior rem ⟨0, 331721+393216*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    exfalso
    omega

private theorem paid3882_8 (rem : Outside01) (j : Nat) : Transfer (248778+294912*j) := by
  rw [show 248778+294912*j=330+384*(647+768*j) by omega]
  exact Base0Rank2Extension.transfer330 rem (647+768*j)

private theorem paid3882_9 (rem : Outside01) (j : Nat) : Transfer (31090+36864*j) := by
  rw [show 31090+36864*j=82+96*(323+384*j) by omega]
  exact Base0Rank2Partial.transfer82mod96 rem (323+384*j)

private theorem paid3882_10 (rem : Outside01) (j : Nat) : Transfer (41434+49152*j) := by
  rw [show 41434+49152*j=58+96*(431+512*j) by omega]
  exact Base0Rank2Partial.transfer58mod96 rem (431+512*j)

private theorem paid3882_11 (rem : Outside01) (j : Nat) : Transfer (11652+13824*j) := by
  refine exterior rem ⟨1, 5827+6912*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=2913+3456*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid3882_12 (rem : Outside01) (j : Nat) : Transfer (10354+12288*j) := by
  rw [show 10354+12288*j=82+96*(107+128*j) by omega]
  exact Base0Rank2Partial.transfer82mod96 rem (107+128*j)

private theorem paid3882_13 (rem : Outside01) (j : Nat) : Transfer (15531+18432*j) := by
  refine exterior rem ⟨0, 15533+18432*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    exfalso
    omega

theorem transfer3882 (rem : Outside01) (j : Nat) : Transfer (3882+4608*j) := by
  intro hx
  have h0 := paid3882_0 rem j (transport (r3882L0 j) (r3882R0 j) hx)
  have h1 := paid3882_1 rem j (transport (r3882L1 j) (r3882R1 j) h0)
  have h2 := paid3882_2 rem j (transport (r3882L2 j) (r3882R2 j) h1)
  have h3 := paid3882_3 rem j (transport (r3882L3 j) (r3882R3 j) h2)
  have h4 := paid3882_4 rem j (transport (r3882L4 j) (r3882R4 j) h3)
  have h5 := paid3882_5 rem j (transport (r3882L5 j) (r3882R5 j) h4)
  have h6 := paid3882_6 rem j (transport (r3882L6 j) (r3882R6 j) h5)
  have h7 := paid3882_7 rem j (transport (r3882L7 j) (r3882R7 j) h6)
  have h8 := paid3882_8 rem j (transport (r3882L8 j) (r3882R8 j) h7)
  have h9 := paid3882_9 rem j (transport (r3882L9 j) (r3882R9 j) h8)
  have h10 := paid3882_10 rem j (transport (r3882L10 j) (r3882R10 j) h9)
  have h11 := paid3882_11 rem j (transport (r3882L11 j) (r3882R11 j) h10)
  have h12 := paid3882_12 rem j (transport (r3882L12 j) (r3882R12 j) h11)
  have h13 := paid3882_13 rem j (transport (r3882L13 j) (r3882R13 j) h12)
  exact transport (r3882L14 j) (r3882R14 j) h13

-- Supplement 1, progression 682+24576*j.

theorem r682L0 (j : Nat) :
    Path (X (682+24576*j)) 13 (1+27*j) 1 2048 "EEEEEEEEEEEOE" := by
  have book : Path 2048 13 1 1 2048 "EEEEEEEEEEEOE" := by unfold Path; decide +kernel
  rw [show X (682+24576*j) = 2048+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r682R0 (j : Nat) :
    Path (X (42+1536*j)) 9 (1+27*j) 1 128 "EEEEEEEOE" := by
  have book : Path 128 9 1 1 128 "EEEEEEEOE" := by unfold Path; decide +kernel
  rw [show X (42+1536*j) = 128+4608*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r682L1 (j : Nat) :
    Path (Y (42+1536*j)) 9 (61+2187*j) 3 74 "EOEOEOEEE" := by
  have book : Path 1154 9 61 3 74 "EOEOEOEEE" := by unfold Path; decide +kernel
  rw [show Y (42+1536*j) = 1154+41472*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r682R1 (j : Nat) :
    Path (X (5472+196608*j)) 16 (61+2187*j) 5 8122 "EOEOEEOEEEOEOEEE" := by
  have book : Path 16418 16 61 5 8122 "EOEOEEOEEEOEOEEE" := by unfold Path; decide +kernel
  rw [show X (5472+196608*j) = 16418+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r682L2 (j : Nat) :
    Path (Y (5472+196608*j)) 16 (548+19683*j) 5 7076 "EEOEEOEEOOEOEEEE" := by
  have book : Path 147764 16 548 5 7076 "EEOEEOEEOOEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (5472+196608*j) = 147764+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r682R2 (j : Nat) :
    Path (X (2731+98304*j)) 15 (548+19683*j) 7 34399 "OOEEEOEOEOEOEEO" := by
  have book : Path 8195 15 548 7 34399 "OOEEEOEOEOEOEEO" := by unfold Path; decide +kernel
  rw [show X (2731+98304*j) = 8195+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r682L3 (j : Nat) :
    Path (Y (2731+98304*j)) 15 (547+19683*j) 5 1145 "OEEOOEOEEOEEEEE" := by
  have book : Path 73757 15 547 5 1145 "OEEOOEOEEOEEEEE" := by unfold Path; decide +kernel
  rw [show Y (2731+98304*j) = 73757+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r682R3 (j : Nat) :
    Path (Y (682+24576*j)) 13 (547+19683*j) 5 1562 "EOEOEOEOEOEEE" := by
  have book : Path 18434 13 547 5 1562 "EOEOEOEOEOEEE" := by unfold Path; decide +kernel
  rw [show Y (682+24576*j) = 18434+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid682_0 (rem : Outside01) (j : Nat) : Transfer (42+1536*j) := by
  rw [show 42+1536*j=42+1536*(0+1*j) by omega]
  exact transfer42 rem (0+1*j)

private theorem paid682_1 (rem : Outside01) (j : Nat) : Transfer (5472+196608*j) := by
  refine exterior rem ⟨1, 2737+98304*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1368+49152*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid682_2 (rem : Outside01) (j : Nat) : Transfer (2731+98304*j) := by
  refine exterior rem ⟨0, 2733+98304*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    exfalso
    omega

theorem transfer682 (rem : Outside01) (j : Nat) : Transfer (682+24576*j) := by
  intro hx
  have h0 := paid682_0 rem j (transport (r682L0 j) (r682R0 j) hx)
  have h1 := paid682_1 rem j (transport (r682L1 j) (r682R1 j) h0)
  have h2 := paid682_2 rem j (transport (r682L2 j) (r682R2 j) h1)
  exact transport (r682L3 j) (r682R3 j) h2

theorem transfer426mod1536 (rem : Outside01) (j : Nat) : Transfer (426+1536*j) := by
  have split : j%3=0 ∨ j%3=1 ∨ j%3=2 := by omega
  rcases split with h | h | h
  · rw [show 426+1536*j=426+4608*(j/3) by omega]
    exact transfer426 rem (j/3)
  · rw [show 426+1536*j=1962+4608*(j/3) by omega]
    exact transfer1962 rem (j/3)
  · rw [show 426+1536*j=3498+4608*(j/3) by omega]
    exact transfer3498 rem (j/3)

theorem transfer810mod1536 (rem : Outside01) (j : Nat) : Transfer (810+1536*j) := by
  have split : j%3=0 ∨ j%3=1 ∨ j%3=2 := by omega
  rcases split with h | h | h
  · rw [show 810+1536*j=810+4608*(j/3) by omega]
    exact transfer810 rem (j/3)
  · rw [show 810+1536*j=2346+4608*(j/3) by omega]
    exact transfer2346 rem (j/3)
  · rw [show 810+1536*j=3882+4608*(j/3) by omega]
    exact transfer3882 rem (j/3)

-- Supplement 2, progression 1194+3072*j.

theorem r1194L0 (j : Nat) :
    Path (X (1194+3072*j)) 10 (11+27*j) 1 512 "EEEEEEEEEO" := by
  have book : Path 3584 10 11 1 512 "EEEEEEEEEO" := by unfold Path; decide +kernel
  rw [show X (1194+3072*j) = 3584+9216*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1194R0 (j : Nat) :
    Path (X (298+768*j)) 8 (11+27*j) 1 128 "EEEEEEEO" := by
  have book : Path 896 8 11 1 128 "EEEEEEEO" := by unfold Path; decide +kernel
  rw [show X (298+768*j) = 896+2304*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1194L1 (j : Nat) :
    Path (Y (298+768*j)) 8 (851+2187*j) 3 74 "EOEOEOEE" := by
  have book : Path 8066 8 851 3 74 "EOEOEOEE" := by unfold Path; decide +kernel
  rw [show Y (298+768*j) = 8066+20736*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1194R1 (j : Nat) :
    Path (X (2389+6144*j)) 11 (851+2187*j) 5 781 "OEOEOEOEOEE" := by
  have book : Path 7169 11 851 5 781 "OEOEOEOEOEE" := by unfold Path; decide +kernel
  rw [show X (2389+6144*j) = 7169+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1194L2 (j : Nat) :
    Path (Y (2389+6144*j)) 11 (2552+6561*j) 4 133 "OOEOEEOEEEE" := by
  have book : Path 64523 11 2552 4 133 "OOEOEEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (2389+6144*j) = 64523+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1194R2 (j : Nat) :
    Path (Y (1194+3072*j)) 10 (2552+6561*j) 4 350 "EOEOEOEOEE" := by
  have book : Path 32258 10 2552 4 350 "EOEOEOEOEE" := by unfold Path; decide +kernel
  rw [show Y (1194+3072*j) = 32258+82944*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid1194_0 (rem : Outside01) (j : Nat) : Transfer (298+768*j) := by
  rw [show 298+768*j=298+768*(0+1*j) by omega]
  exact Base0Rank2Extension.transfer298mod768 rem (0+1*j)

private theorem paid1194_1 (rem : Outside01) (j : Nat) : Transfer (2389+6144*j) := by
  refine exterior rem ⟨0, 2391+6144*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=597+1536*j by omega]
    constructor <;> omega

theorem transfer1194 (rem : Outside01) (j : Nat) : Transfer (1194+3072*j) := by
  intro hx
  have h0 := paid1194_0 rem j (transport (r1194L0 j) (r1194R0 j) hx)
  have h1 := paid1194_1 rem j (transport (r1194L1 j) (r1194R1 j) h0)
  exact transport (r1194L2 j) (r1194R2 j) h1

-- Supplement 2, progression 5802+6144*j.

theorem r5802L0 (j : Nat) :
    Path (X (5802+6144*j)) 11 (26+27*j) 1 1024 "EEEEEEEEEEO" := by
  have book : Path 17408 11 26 1 1024 "EEEEEEEEEEO" := by unfold Path; decide +kernel
  rw [show X (5802+6144*j) = 17408+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r5802R0 (j : Nat) :
    Path (X (1450+1536*j)) 9 (26+27*j) 1 256 "EEEEEEEEO" := by
  have book : Path 4352 9 26 1 256 "EEEEEEEEO" := by unfold Path; decide +kernel
  rw [show X (1450+1536*j) = 4352+4608*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r5802L1 (j : Nat) :
    Path (Y (1450+1536*j)) 9 (18593+19683*j) 5 1306 "EOEOEOEOO" := by
  have book : Path 39170 9 18593 5 1306 "EOEOEOEOO" := by unfold Path; decide +kernel
  rw [show Y (1450+1536*j) = 39170+41472*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r5802R1 (j : Nat) :
    Path (X (23211+24576*j)) 13 (18593+19683*j) 7 22111 "OOEEEOEOEOEOO" := by
  have book : Path 69635 13 18593 7 22111 "OOEEEOEOEOEOO" := by unfold Path; decide +kernel
  rw [show X (23211+24576*j) = 69635+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r5802L2 (j : Nat) :
    Path (Y (23211+24576*j)) 13 (55772+59049*j) 6 7531 "OEEOOEOEEOEEO" := by
  have book : Path 626717 13 55772 6 7531 "OEEOOEOEEOEEO" := by unfold Path; decide +kernel
  rw [show Y (23211+24576*j) = 626717+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r5802R2 (j : Nat) :
    Path (Y (5802+6144*j)) 11 (55772+59049*j) 6 5710 "EOEOEOEOEOO" := by
  have book : Path 156674 11 55772 6 5710 "EOEOEOEOEOO" := by unfold Path; decide +kernel
  rw [show Y (5802+6144*j) = 156674+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid5802_0 (rem : Outside01) (j : Nat) : Transfer (1450+1536*j) := by
  rw [show 1450+1536*j=1450+1536*(0+1*j) by omega]
  exact Base0Rank2Extension.transfer1450 rem (0+1*j)

private theorem paid5802_1 (rem : Outside01) (j : Nat) : Transfer (23211+24576*j) := by
  refine exterior rem ⟨0, 23213+24576*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    exfalso
    omega

theorem transfer5802 (rem : Outside01) (j : Nat) : Transfer (5802+6144*j) := by
  intro hx
  have h0 := paid5802_0 rem j (transport (r5802L0 j) (r5802R0 j) hx)
  have h1 := paid5802_1 rem j (transport (r5802L1 j) (r5802R1 j) h0)
  exact transport (r5802L2 j) (r5802R2 j) h1

-- Supplement 2, progression 6826+24576*j.

theorem r6826L0 (j : Nat) :
    Path (X (6826+24576*j)) 13 (8+27*j) 1 4096 "EEEEEEEEEEEEO" := by
  have book : Path 20480 13 8 1 4096 "EEEEEEEEEEEEO" := by unfold Path; decide +kernel
  rw [show X (6826+24576*j) = 20480+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r6826R0 (j : Nat) :
    Path (X (426+1536*j)) 9 (8+27*j) 1 256 "EEEEEEEEO" := by
  have book : Path 1280 9 8 1 256 "EEEEEEEEO" := by unfold Path; decide +kernel
  rw [show X (426+1536*j) = 1280+4608*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r6826L1 (j : Nat) :
    Path (Y (426+1536*j)) 9 (5471+19683*j) 5 1306 "EOEOEOEOO" := by
  have book : Path 11522 9 5471 5 1306 "EOEOEOEOO" := by unfold Path; decide +kernel
  rw [show Y (426+1536*j) = 11522+41472*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r6826R1 (j : Nat) :
    Path (X (2880+10368*j)) 7 (5471+19683*j) 4 286 "EOEOEOO" := by
  have book : Path 8642 7 5471 4 286 "EOEOEOO" := by unfold Path; decide +kernel
  rw [show X (2880+10368*j) = 8642+31104*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r6826L2 (j : Nat) :
    Path (Y (2880+10368*j)) 7 (1823+6561*j) 1 4 "EEOEEEE" := by
  have book : Path 77780 7 1823 1 4 "EEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (2880+10368*j) = 77780+279936*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r6826R2 (j : Nat) :
    Path (X (54616+196608*j)) 16 (1823+6561*j) 6 25478 "EOEEEOEOEOEOEOEE" := by
  have book : Path 163850 16 1823 6 25478 "EOEEEOEOEOEOEOEE" := by unfold Path; decide +kernel
  rw [show X (54616+196608*j) = 163850+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r6826L3 (j : Nat) :
    Path (Y (54616+196608*j)) 16 (5468+19683*j) 5 10412 "EEOOOEEEEOEEEOEE" := by
  have book : Path 1474652 16 5468 5 10412 "EEOOOEEEEOEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (54616+196608*j) = 1474652+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r6826R3 (j : Nat) :
    Path (X (12960+46656*j)) 6 (5468+19683*j) 2 14 "EOEOEE" := by
  have book : Path 38882 6 5468 2 14 "EOEOEE" := by unfold Path; decide +kernel
  rw [show X (12960+46656*j) = 38882+139968*j by unfold X; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r6826L4 (j : Nat) :
    Path (Y (12960+46656*j)) 6 (49211+177147*j) 2 44 "EEOEEO" := by
  have book : Path 349940 6 49211 2 44 "EEOEEO" := by unfold Path; decide +kernel
  rw [show Y (12960+46656*j) = 349940+1259712*j by unfold Y; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem r6826R4 (j : Nat) :
    Path (Y (6826+24576*j)) 13 (49211+177147*j) 7 24298 "EOEOEOEOEOEOO" := by
  have book : Path 184322 13 49211 7 24298 "EOEOEOEOEOEOO" := by unfold Path; decide +kernel
  rw [show Y (6826+24576*j) = 184322+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid6826_0 (rem : Outside01) (j : Nat) : Transfer (426+1536*j) := by
  rw [show 426+1536*j=426+1536*(0+1*j) by omega]
  exact transfer426mod1536 rem (0+1*j)

private theorem paid6826_1 (rem : Outside01) (j : Nat) : Transfer (2880+10368*j) := by
  refine exterior rem ⟨1, 1441+5184*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=720+2592*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid6826_2 (rem : Outside01) (j : Nat) : Transfer (54616+196608*j) := by
  refine exterior rem ⟨1, 27309+98304*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=13654+49152*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid6826_3 (rem : Outside01) (j : Nat) : Transfer (12960+46656*j) := by
  refine exterior rem ⟨1, 6481+23328*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=3240+11664*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

theorem transfer6826 (rem : Outside01) (j : Nat) : Transfer (6826+24576*j) := by
  intro hx
  have h0 := paid6826_0 rem j (transport (r6826L0 j) (r6826R0 j) hx)
  have h1 := paid6826_1 rem j (transport (r6826L1 j) (r6826R1 j) h0)
  have h2 := paid6826_2 rem j (transport (r6826L2 j) (r6826R2 j) h1)
  have h3 := paid6826_3 rem j (transport (r6826L3 j) (r6826R3 j) h2)
  exact transport (r6826L4 j) (r6826R4 j) h3

-- Supplement 2, progression 12970+24576*j.

theorem r12970L0 (j : Nat) :
    Path (X (12970+24576*j)) 13 (44+81*j) 2 10240 "EEEEEEEEEEEOO" := by
  have book : Path 38912 13 44 2 10240 "EEEEEEEEEEEOO" := by unfold Path; decide +kernel
  rw [show X (12970+24576*j) = 38912+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r12970R0 (j : Nat) :
    Path (X (810+1536*j)) 9 (44+81*j) 2 640 "EEEEEEEOO" := by
  have book : Path 2432 9 44 2 640 "EEEEEEEOO" := by unfold Path; decide +kernel
  rw [show X (810+1536*j) = 2432+4608*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r12970L1 (j : Nat) :
    Path (Y (810+1536*j)) 9 (3464+6561*j) 4 478 "EOEOEOEEO" := by
  have book : Path 21890 9 3464 4 478 "EOEOEOEEO" := by unfold Path; decide +kernel
  rw [show Y (810+1536*j) = 21890+41472*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r12970R1 (j : Nat) :
    Path (X (5472+10368*j)) 7 (3464+6561*j) 3 106 "EOEOEEO" := by
  have book : Path 16418 7 3464 3 106 "EOEOEEO" := by unfold Path; decide +kernel
  rw [show X (5472+10368*j) = 16418+31104*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r12970L2 (j : Nat) :
    Path (Y (5472+10368*j)) 7 (10390+19683*j) 2 44 "EEOEEOE" := by
  have book : Path 147764 7 10390 2 44 "EEOEEOE" := by unfold Path; decide +kernel
  rw [show Y (5472+10368*j) = 147764+279936*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r12970R2 (j : Nat) :
    Path (X (77826+147456*j)) 14 (10390+19683*j) 6 22840 "EEEOEOEOEOEOOE" := by
  have book : Path 233480 14 10390 6 22840 "EEEOEOEOEOEOOE" := by unfold Path; decide +kernel
  rw [show X (77826+147456*j) = 233480+442368*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r12970L3 (j : Nat) :
    Path (Y (77826+147456*j)) 14 (31166+59049*j) 5 2498 "EOEEEOOOEOEEEE" := by
  have book : Path 2101322 14 31166 5 2498 "EOEEEOOOEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (77826+147456*j) = 2101322+3981312*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r12970R3 (j : Nat) :
    Path (Y (12970+24576*j)) 13 (31166+59049*j) 6 8782 "EOEOEOEOEOEEO" := by
  have book : Path 350210 13 31166 6 8782 "EOEOEOEOEOEEO" := by unfold Path; decide +kernel
  rw [show Y (12970+24576*j) = 350210+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid12970_0 (rem : Outside01) (j : Nat) : Transfer (810+1536*j) := by
  rw [show 810+1536*j=810+1536*(0+1*j) by omega]
  exact transfer810mod1536 rem (0+1*j)

private theorem paid12970_1 (rem : Outside01) (j : Nat) : Transfer (5472+10368*j) := by
  refine exterior rem ⟨1, 2737+5184*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1368+2592*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid12970_2 (rem : Outside01) (j : Nat) : Transfer (77826+147456*j) := by
  rw [show 77826+147456*j=66+96*(810+1536*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (810+1536*j)

theorem transfer12970 (rem : Outside01) (j : Nat) : Transfer (12970+24576*j) := by
  intro hx
  have h0 := paid12970_0 rem j (transport (r12970L0 j) (r12970R0 j) hx)
  have h1 := paid12970_1 rem j (transport (r12970L1 j) (r12970R1 j) h0)
  have h2 := paid12970_2 rem j (transport (r12970L2 j) (r12970R2 j) h1)
  exact transport (r12970L3 j) (r12970R3 j) h2

-- Supplement 3, progression 8874+24576*j.

theorem r8874L0 (j : Nat) :
    Path (X (8874+24576*j)) 13 (10+27*j) 1 2048 "EEEEEEEEEEEOE" := by
  have book : Path 26624 13 10 1 2048 "EEEEEEEEEEEOE" := by unfold Path; decide +kernel
  rw [show X (8874+24576*j) = 26624+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r8874R0 (j : Nat) :
    Path (X (2218+6144*j)) 11 (10+27*j) 1 512 "EEEEEEEEEOE" := by
  have book : Path 6656 11 10 1 512 "EEEEEEEEEOE" := by unfold Path; decide +kernel
  rw [show X (2218+6144*j) = 6656+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r8874L1 (j : Nat) :
    Path (Y (2218+6144*j)) 11 (7109+19683*j) 5 2074 "EOEOEOEOEEO" := by
  have book : Path 59906 11 7109 5 2074 "EOEOEOEOEEO" := by unfold Path; decide +kernel
  rw [show Y (2218+6144*j) = 59906+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r8874R1 (j : Nat) :
    Path (X (35499+98304*j)) 15 (7109+19683*j) 7 34399 "OOEEEOEOEOEOEEO" := by
  have book : Path 106499 15 7109 7 34399 "OOEEEOEOEOEOEEO" := by unfold Path; decide +kernel
  rw [show X (35499+98304*j) = 106499+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r8874L2 (j : Nat) :
    Path (Y (35499+98304*j)) 15 (7108+19683*j) 5 1145 "OEEOOEOEEOEEEEE" := by
  have book : Path 958493 15 7108 5 1145 "OEEOOEOEEOEEEEE" := by unfold Path; decide +kernel
  rw [show Y (35499+98304*j) = 958493+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r8874R2 (j : Nat) :
    Path (Y (8874+24576*j)) 13 (7108+19683*j) 5 1562 "EOEOEOEOEOEEE" := by
  have book : Path 239618 13 7108 5 1562 "EOEOEOEOEOEEE" := by unfold Path; decide +kernel
  rw [show Y (8874+24576*j) = 239618+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid8874_0 (rem : Outside01) (j : Nat) : Transfer (2218+6144*j) := by
  rw [show 2218+6144*j=2218+6144*(0+1*j) by omega]
  exact transfer2218 rem (0+1*j)

private theorem paid8874_1 (rem : Outside01) (j : Nat) : Transfer (35499+98304*j) := by
  refine exterior rem ⟨0, 35501+98304*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    exfalso
    omega

theorem transfer8874 (rem : Outside01) (j : Nat) : Transfer (8874+24576*j) := by
  intro hx
  have h0 := paid8874_0 rem j (transport (r8874L0 j) (r8874R0 j) hx)
  have h1 := paid8874_1 rem j (transport (r8874L1 j) (r8874R1 j) h0)
  exact transport (r8874L2 j) (r8874R2 j) h1

-- Supplement 3, progression 15018+24576*j.

theorem r15018L0 (j : Nat) :
    Path (X (15018+24576*j)) 13 (17+27*j) 1 4096 "EEEEEEEEEEEEO" := by
  have book : Path 45056 13 17 1 4096 "EEEEEEEEEEEEO" := by unfold Path; decide +kernel
  rw [show X (15018+24576*j) = 45056+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r15018R0 (j : Nat) :
    Path (X (3754+6144*j)) 11 (17+27*j) 1 1024 "EEEEEEEEEEO" := by
  have book : Path 11264 11 17 1 1024 "EEEEEEEEEEO" := by unfold Path; decide +kernel
  rw [show X (3754+6144*j) = 11264+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r15018L1 (j : Nat) :
    Path (Y (3754+6144*j)) 11 (36089+59049*j) 6 5710 "EOEOEOEOEOO" := by
  have book : Path 101378 11 36089 6 5710 "EOEOEOEOEOO" := by unfold Path; decide +kernel
  rw [show Y (3754+6144*j) = 101378+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r15018R1 (j : Nat) :
    Path (X (60075+98304*j)) 15 (36089+59049*j) 8 95005 "OOEEEOEOEOEOEOO" := by
  have book : Path 180227 15 36089 8 95005 "OOEEEOEOEOEOEOO" := by unfold Path; decide +kernel
  rw [show X (60075+98304*j) = 180227+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r15018L2 (j : Nat) :
    Path (Y (60075+98304*j)) 15 (108260+177147*j) 7 51265 "OEEOOEOEEOEEEOO" := by
  have book : Path 1622045 15 108260 7 51265 "OEEOOEOEEOEEEOO" := by unfold Path; decide +kernel
  rw [show Y (60075+98304*j) = 1622045+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r15018R2 (j : Nat) :
    Path (Y (15018+24576*j)) 13 (108260+177147*j) 7 24298 "EOEOEOEOEOEOO" := by
  have book : Path 405506 13 108260 7 24298 "EOEOEOEOEOEOO" := by unfold Path; decide +kernel
  rw [show Y (15018+24576*j) = 405506+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid15018_0 (rem : Outside01) (j : Nat) : Transfer (3754+6144*j) := by
  rw [show 3754+6144*j=3754+6144*(0+1*j) by omega]
  exact transfer3754 rem (0+1*j)

private theorem paid15018_1 (rem : Outside01) (j : Nat) : Transfer (60075+98304*j) := by
  refine exterior rem ⟨0, 60077+98304*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    exfalso
    omega

theorem transfer15018 (rem : Outside01) (j : Nat) : Transfer (15018+24576*j) := by
  intro hx
  have h0 := paid15018_0 rem j (transport (r15018L0 j) (r15018R0 j) hx)
  have h1 := paid15018_1 rem j (transport (r15018L1 j) (r15018R1 j) h0)
  exact transport (r15018L2 j) (r15018R2 j) h1

-- Supplement 3, progression 21162+24576*j.

theorem r21162L0 (j : Nat) :
    Path (X (21162+24576*j)) 13 (71+81*j) 2 10240 "EEEEEEEEEEEOO" := by
  have book : Path 63488 13 71 2 10240 "EEEEEEEEEEEOO" := by unfold Path; decide +kernel
  rw [show X (21162+24576*j) = 63488+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r21162R0 (j : Nat) :
    Path (X (5290+6144*j)) 11 (71+81*j) 2 2560 "EEEEEEEEEOO" := by
  have book : Path 15872 11 71 2 2560 "EEEEEEEEEOO" := by unfold Path; decide +kernel
  rw [show X (5290+6144*j) = 15872+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r21162L1 (j : Nat) :
    Path (Y (5290+6144*j)) 11 (5650+6561*j) 4 350 "EOEOEOEOEEE" := by
  have book : Path 142850 11 5650 4 350 "EOEOEOEOEEE" := by unfold Path; decide +kernel
  rw [show Y (5290+6144*j) = 142850+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r21162R1 (j : Nat) :
    Path (X (1523746+1769472*j)) 16 (5650+6561*j) 4 7960 "EEEOEEOEEEOEOEEE" := by
  have book : Path 4571240 16 5650 4 7960 "EEEOEEOEEEOEOEEE" := by unfold Path; decide +kernel
  rw [show X (1523746+1769472*j) = 4571240+5308416*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r21162L2 (j : Nat) :
    Path (Y (1523746+1769472*j)) 16 (50849+59049*j) 4 5942 "EOEEEEEEOOEOEEEE" := by
  have book : Path 41141162 16 50849 4 5942 "EOEEEEEEOOEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (1523746+1769472*j) = 41141162+47775744*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r21162R2 (j : Nat) :
    Path (Y (21162+24576*j)) 13 (50849+59049*j) 6 8782 "EOEOEOEOEOEEO" := by
  have book : Path 571394 13 50849 6 8782 "EOEOEOEOEOEEO" := by unfold Path; decide +kernel
  rw [show Y (21162+24576*j) = 571394+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid21162_0 (rem : Outside01) (j : Nat) : Transfer (5290+6144*j) := by
  rw [show 5290+6144*j=5290+6144*(0+1*j) by omega]
  exact transfer5290 rem (0+1*j)

private theorem paid21162_1 (rem : Outside01) (j : Nat) : Transfer (1523746+1769472*j) := by
  rw [show 1523746+1769472*j=34+96*(15872+18432*j) by omega]
  exact Base0Rank2Extension.transfer34mod96 rem (15872+18432*j)

theorem transfer21162 (rem : Outside01) (j : Nat) : Transfer (21162+24576*j) := by
  intro hx
  have h0 := paid21162_0 rem j (transport (r21162L0 j) (r21162R0 j) hx)
  have h1 := paid21162_1 rem j (transport (r21162L1 j) (r21162R1 j) h0)
  exact transport (r21162L2 j) (r21162R2 j) h1

-- Return 1: Y(42+384*j) to Y(2730+24576*j).

theorem ret42L0 (j : Nat) :
    Path (Y (42+384*j)) 7 (244+2187*j) 3 74 "EOEOEOE" := by
  have book : Path 1154 7 244 3 74 "EOEOEOE" := by unfold Path; decide +kernel
  rw [show Y (42+384*j) = 1154+10368*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem ret42R0 (j : Nat) :
    Path (X (288+2592*j)) 5 (244+2187*j) 2 14 "EOEOE" := by
  have book : Path 866 5 244 2 14 "EOEOE" := by unfold Path; decide +kernel
  rw [show X (288+2592*j) = 866+7776*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem ret42L1 (j : Nat) :
    Path (Y (288+2592*j)) 5 (731+6561*j) 1 4 "EEOEE" := by
  have book : Path 7796 5 731 1 4 "EEOEE" := by unfold Path; decide +kernel
  rw [show Y (288+2592*j) = 7796+69984*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem ret42R1 (j : Nat) :
    Path (X (5464+49152*j)) 14 (731+6561*j) 6 25478 "EOEEEOEOEOEOEO" := by
  have book : Path 16394 14 731 6 25478 "EOEEEOEOEOEOEO" := by unfold Path; decide +kernel
  rw [show X (5464+49152*j) = 16394+147456*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem ret42L2 (j : Nat) :
    Path (Y (5464+49152*j)) 14 (2189+19683*j) 5 10412 "EEOOOEEEEOEEEO" := by
  have book : Path 147548 14 2189 5 10412 "EEOOOEEEEOEEEO" := by unfold Path; decide +kernel
  rw [show Y (5464+49152*j) = 147548+1327104*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem ret42R2 (j : Nat) :
    Path (X (1728+15552*j)) 6 (2189+19683*j) 3 74 "EOEOEO" := by
  have book : Path 5186 6 2189 3 74 "EOEOEO" := by unfold Path; decide +kernel
  rw [show X (1728+15552*j) = 5186+46656*j by unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem ret42L3 (j : Nat) :
    Path (Y (1728+15552*j)) 6 (2188+19683*j) 1 4 "EEOEEE" := by
  have book : Path 46676 6 2188 1 4 "EEOEEE" := by unfold Path; decide +kernel
  rw [show Y (1728+15552*j) = 46676+419904*j by unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem ret42R3 (j : Nat) :
    Path (X (10923+98304*j)) 15 (2188+19683*j) 7 26207 "OOEEEOEOEOEOEOE" := by
  have book : Path 32771 15 2188 7 26207 "OOEEEOEOEOEOEOE" := by unfold Path; decide +kernel
  rw [show X (10923+98304*j) = 32771+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem ret42L4 (j : Nat) :
    Path (Y (10923+98304*j)) 15 (6562+59049*j) 6 11627 "OEEOOEOEEOEEEOE" := by
  have book : Path 294941 15 6562 6 11627 "OEEOOEOEEOEEEOE" := by unfold Path; decide +kernel
  rw [show Y (10923+98304*j) = 294941+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem ret42R4 (j : Nat) :
    Path (Y (2730+24576*j)) 13 (6562+59049*j) 6 6734 "EOEOEOEOEOEOE" := by
  have book : Path 73730 13 6562 6 6734 "EOEOEOEOEOEOE" := by unfold Path; decide +kernel
  rw [show Y (2730+24576*j) = 73730+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem retPaid42_0 (rem : Outside01) (j : Nat) : Transfer (288+2592*j) := by
  refine exterior rem ⟨1, 145+1296*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=72+648*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem retPaid42_1 (rem : Outside01) (j : Nat) : Transfer (5464+49152*j) := by
  refine exterior rem ⟨1, 2733+24576*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1366+12288*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem retPaid42_2 (rem : Outside01) (j : Nat) : Transfer (1728+15552*j) := by
  refine exterior rem ⟨1, 865+7776*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=432+3888*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem retPaid42_3 (rem : Outside01) (j : Nat) : Transfer (10923+98304*j) := by
  refine exterior rem ⟨0, 10925+98304*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    exfalso
    omega

theorem return42 (rem : Outside01) (j : Nat) :
    Converges (Y (42+384*j)) → Converges (Y (64*(42+384*j)+42)) := by
  rw [show 64*(42+384*j)+42=2730+24576*j by omega]
  intro hy
  have h0 := retPaid42_0 rem j (transport (ret42L0 j) (ret42R0 j) hy)
  have h1 := retPaid42_1 rem j (transport (ret42L1 j) (ret42R1 j) h0)
  have h2 := retPaid42_2 rem j (transport (ret42L2 j) (ret42R2 j) h1)
  have h3 := retPaid42_3 rem j (transport (ret42L3 j) (ret42R3 j) h2)
  exact transport (ret42L4 j) (ret42R4 j) h3

-- Return 7: Y(298+384*j) to Y(19114+24576*j).

theorem ret298L0 (j : Nat) :
    Path (Y (298+384*j)) 7 (1702+2187*j) 3 74 "EOEOEOE" := by
  have book : Path 8066 7 1702 3 74 "EOEOEOE" := by unfold Path; decide +kernel
  rw [show Y (298+384*j) = 8066+10368*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem ret298R0 (j : Nat) :
    Path (X (2016+2592*j)) 5 (1702+2187*j) 2 14 "EOEOE" := by
  have book : Path 6050 5 1702 2 14 "EOEOE" := by unfold Path; decide +kernel
  rw [show X (2016+2592*j) = 6050+7776*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem ret298L1 (j : Nat) :
    Path (Y (2016+2592*j)) 5 (5105+6561*j) 1 4 "EEOEE" := by
  have book : Path 54452 5 5105 1 4 "EEOEE" := by unfold Path; decide +kernel
  rw [show Y (2016+2592*j) = 54452+69984*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem ret298R1 (j : Nat) :
    Path (X (19116+24576*j)) 13 (5105+6561*j) 6 12010 "EOOEEEOEOEOEO" := by
  have book : Path 57350 13 5105 6 12010 "EOOEEEOEOEOEO" := by unfold Path; decide +kernel
  rw [show X (19116+24576*j) = 57350+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem ret298L2 (j : Nat) :
    Path (Y (19116+24576*j)) 13 (15311+19683*j) 5 2776 "EEEOOOEOEEOEE" := by
  have book : Path 516152 13 15311 5 2776 "EEEOOOEOEEOEE" := by unfold Path; decide +kernel
  rw [show Y (19116+24576*j) = 516152+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem ret298R2 (j : Nat) :
    Path (X (12096+15552*j)) 6 (15311+19683*j) 3 74 "EOEOEO" := by
  have book : Path 36290 6 15311 3 74 "EOEOEO" := by unfold Path; decide +kernel
  rw [show X (12096+15552*j) = 36290+46656*j by unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem ret298L3 (j : Nat) :
    Path (Y (12096+15552*j)) 6 (15310+19683*j) 1 4 "EEOEEE" := by
  have book : Path 326612 6 15310 1 4 "EEOEEE" := by unfold Path; decide +kernel
  rw [show Y (12096+15552*j) = 326612+419904*j by unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem ret298R3 (j : Nat) :
    Path (X (76459+98304*j)) 15 (15310+19683*j) 7 26207 "OOEEEOEOEOEOEOE" := by
  have book : Path 229379 15 15310 7 26207 "OOEEEOEOEOEOEOE" := by unfold Path; decide +kernel
  rw [show X (76459+98304*j) = 229379+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem ret298L4 (j : Nat) :
    Path (Y (76459+98304*j)) 15 (45928+59049*j) 6 11627 "OEEOOEOEEOEEEOE" := by
  have book : Path 2064413 15 45928 6 11627 "OEEOOEOEEOEEEOE" := by unfold Path; decide +kernel
  rw [show Y (76459+98304*j) = 2064413+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem ret298R4 (j : Nat) :
    Path (Y (19114+24576*j)) 13 (45928+59049*j) 6 6734 "EOEOEOEOEOEOE" := by
  have book : Path 516098 13 45928 6 6734 "EOEOEOEOEOEOE" := by unfold Path; decide +kernel
  rw [show Y (19114+24576*j) = 516098+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem retPaid298_0 (rem : Outside01) (j : Nat) : Transfer (2016+2592*j) := by
  refine exterior rem ⟨1, 1009+1296*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=504+648*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem retPaid298_1 (rem : Outside01) (j : Nat) : Transfer (19116+24576*j) := by
  refine exterior rem ⟨1, 9559+12288*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=4779+6144*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem retPaid298_2 (rem : Outside01) (j : Nat) : Transfer (12096+15552*j) := by
  refine exterior rem ⟨1, 6049+7776*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=3024+3888*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem retPaid298_3 (rem : Outside01) (j : Nat) : Transfer (76459+98304*j) := by
  refine exterior rem ⟨0, 76461+98304*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    exfalso
    omega

theorem return298 (rem : Outside01) (j : Nat) :
    Converges (Y (298+384*j)) → Converges (Y (64*(298+384*j)+42)) := by
  rw [show 64*(298+384*j)+42=19114+24576*j by omega]
  intro hy
  have h0 := retPaid298_0 rem j (transport (ret298L0 j) (ret298R0 j) hy)
  have h1 := retPaid298_1 rem j (transport (ret298L1 j) (ret298R1 j) h0)
  have h2 := retPaid298_2 rem j (transport (ret298L2 j) (ret298R2 j) h1)
  have h3 := retPaid298_3 rem j (transport (ret298L3 j) (ret298R3 j) h2)
  exact transport (ret298L4 j) (ret298R4 j) h3

end Base0Rank2Last
