import Base0Rank2Partial

/-! Generated from the three pinned rank-2 supplements by generar.py. -/
namespace Base0Rank2Extension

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

-- Supplement 1, progression 34+96*j.

theorem r34L0 (j : Nat) :
    Path (X (34+96*j)) 5 (10+27*j) 1 8 "EEEOE" := by
  have book : Path 104 5 10 1 8 "EEEOE" := by unfold Path; decide +kernel
  rw [show X (34+96*j) = 104+288*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r34R0 (j : Nat) :
    Path (X (568+1536*j)) 9 (10+27*j) 1 2 "EOEEEEEEE" := by
  have book : Path 1706 9 10 1 2 "EOEEEEEEE" := by unfold Path; decide +kernel
  rw [show X (568+1536*j) = 1706+4608*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r34L1 (j : Nat) :
    Path (Y (568+1536*j)) 9 (65609+177147*j) 7 8236 "EEOOOOOOO" := by
  have book : Path 15356 9 65609 7 8236 "EEOOOOOOO" := by unfold Path; decide +kernel
  rw [show Y (568+1536*j) = 15356+41472*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r34R1 (j : Nat) :
    Path (X (27298+73728*j)) 13 (65609+177147*j) 8 149272 "EEEOEEOOOOOOO" := by
  have book : Path 81896 13 65609 8 149272 "EEEOEEOOOOOOO" := by unfold Path; decide +kernel
  rw [show X (27298+73728*j) = 81896+221184*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r34L2 (j : Nat) :
    Path (Y (27298+73728*j)) 13 (21865+59049*j) 5 11042 "EOEEEEEOOEOOE" := by
  have book : Path 737066 13 21865 5 11042 "EOEEEEEOOEOOE" := by unfold Path; decide +kernel
  rw [show Y (27298+73728*j) = 737066+1990656*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r34R2 (j : Nat) :
    Path (X (436770+1179648*j)) 17 (21865+59049*j) 7 236936 "EEEOEEOEEOEOOEOOE" := by
  have book : Path 1310312 17 21865 7 236936 "EEEOEEOEEOEOOEOOE" := by unfold Path; decide +kernel
  rw [show X (436770+1179648*j) = 1310312+3538944*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r34L3 (j : Nat) :
    Path (Y (436770+1179648*j)) 17 (7289+19683*j) 4 166198 "EOEEEEEEOEEEEEEOO" := by
  have book : Path 11792810 17 7289 4 166198 "EOEEEEEEOEEEEEEOO" := by unfold Path; decide +kernel
  rw [show Y (436770+1179648*j) = 11792810+31850496*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r34R3 (j : Nat) :
    Path (X (9090+24576*j)) 13 (7289+19683*j) 7 67624 "EEEOEOEEOOOOO" := by
  have book : Path 27272 13 7289 7 67624 "EEEOEOEEOOOOO" := by unfold Path; decide +kernel
  rw [show X (9090+24576*j) = 27272+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r34L4 (j : Nat) :
    Path (Y (9090+24576*j)) 13 (809+2187*j) 3 178 "EOEEEOOEEEEEE" := by
  have book : Path 245450 13 809 3 178 "EOEEEOOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (9090+24576*j) = 245450+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r34R4 (j : Nat) :
    Path (X (4537+12288*j)) 12 (809+2187*j) 5 5705 "OEEOEOEEEEOO" := by
  have book : Path 13613 12 809 5 5705 "OEEOEOEEEEOO" := by unfold Path; decide +kernel
  rw [show X (4537+12288*j) = 13613+36864*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r34L5 (j : Nat) :
    Path (Y (4537+12288*j)) 12 (2423+6561*j) 4 569 "OOOEEEEEEOEE" := by
  have book : Path 122519 12 2423 4 569 "OOOEEEEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (4537+12288*j) = 122519+331776*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r34R5 (j : Nat) :
    Path (X (13602+36864*j)) 12 (2423+6561*j) 5 8264 "EEEOEEOEOOEO" := by
  have book : Path 40808 12 2423 5 8264 "EEEOEEOEOOEO" := by unfold Path; decide +kernel
  rw [show X (13602+36864*j) = 40808+110592*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r34L6 (j : Nat) :
    Path (Y (13602+36864*j)) 12 (269+729*j) 1 2 "EOEEEEEEEEEE" := by
  have book : Path 367274 12 269 1 2 "EOEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (13602+36864*j) = 367274+995328*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r34R6 (j : Nat) :
    Path (X (105+288*j)) 5 (269+729*j) 3 49 "OEEOO" := by
  have book : Path 317 5 269 3 49 "OEEOO" := by unfold Path; decide +kernel
  rw [show X (105+288*j) = 317+864*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r34L7 (j : Nat) :
    Path (Y (105+288*j)) 5 (7229+19683*j) 4 73 "OOOEO" := by
  have book : Path 2855 5 7229 4 73 "OOOEO" := by unfold Path; decide +kernel
  rw [show Y (105+288*j) = 2855+7776*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r34R7 (j : Nat) :
    Path (X (951+2592*j)) 5 (7229+19683*j) 4 73 "OOOEO" := by
  have book : Path 2855 5 7229 4 73 "OOOEO" := by unfold Path; decide +kernel
  rw [show X (951+2592*j) = 2855+7776*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r34L8 (j : Nat) :
    Path (Y (951+2592*j)) 5 (21683+59049*j) 3 37 "OEOEO" := by
  have book : Path 25697 5 21683 3 37 "OEOEO" := by unfold Path; decide +kernel
  rw [show Y (951+2592*j) = 25697+69984*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r34R8 (j : Nat) :
    Path (X (144376+393216*j)) 17 (21683+59049*j) 8 268246 "EOEEEEOOOOEEOEOEO" := by
  have book : Path 433130 17 21683 8 268246 "EOEEEEOOOOEEOEOEO" := by unfold Path; decide +kernel
  rw [show X (144376+393216*j) = 433130+1179648*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r34L9 (j : Nat) :
    Path (Y (144376+393216*j)) 17 (47416346+129140163*j) 13 10025356 "EEOOOOEEOOOOOOOOO" := by
  have book : Path 3898172 17 47416346 13 10025356 "EEOOOOEEOOOOOOOOO" := by unfold Path; decide +kernel
  rw [show Y (144376+393216*j) = 3898172+10616832*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r34R9 (j : Nat) :
    Path (X (216564+589824*j)) 16 (47416346+129140163*j) 14 11389970 "EOOOOEOOOOOOOOOO" := by
  have book : Path 649694 16 47416346 14 11389970 "EOOOOEOOOOOOOOOO" := by unfold Path; decide +kernel
  rw [show X (216564+589824*j) = 649694+1769472*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r34L10 (j : Nat) :
    Path (Y (216564+589824*j)) 16 (803+2187*j) 2 176 "EEEEOEEOEEEEEEEE" := by
  have book : Path 5847248 16 803 2 176 "EEEEOEEOEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (216564+589824*j) = 5847248+15925248*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r34R10 (j : Nat) :
    Path (X (6754+18432*j)) 11 (803+2187*j) 4 3160 "EEEOEEEOOEO" := by
  have book : Path 20264 11 803 4 3160 "EEEOEEEOOEO" := by unfold Path; decide +kernel
  rw [show X (6754+18432*j) = 20264+55296*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r34L11 (j : Nat) :
    Path (Y (6754+18432*j)) 11 (2405+6561*j) 3 1234 "EOEEEEOEEEO" := by
  have book : Path 182378 11 2405 3 1234 "EOEEEEOEEEO" := by unfold Path; decide +kernel
  rw [show Y (6754+18432*j) = 182378+497664*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r34R11 (j : Nat) :
    Path (X (13506+36864*j)) 12 (2405+6561*j) 5 4520 "EEEOEOOOEEEO" := by
  have book : Path 40520 12 2405 5 4520 "EEEOEOOOEEEO" := by unfold Path; decide +kernel
  rw [show X (13506+36864*j) = 40520+110592*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r34L12 (j : Nat) :
    Path (Y (13506+36864*j)) 12 (2404+6561*j) 3 370 "EOEEEOEEOEEE" := by
  have book : Path 364682 12 2404 3 370 "EOEEEOEEOEEE" := by unfold Path; decide +kernel
  rw [show Y (13506+36864*j) = 364682+995328*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r34R12 (j : Nat) :
    Path (X (2848+7776*j)) 5 (2404+6561*j) 2 14 "EOEOE" := by
  have book : Path 8546 5 2404 2 14 "EOEOE" := by unfold Path; decide +kernel
  rw [show X (2848+7776*j) = 8546+23328*j by unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r34L13 (j : Nat) :
    Path (Y (2848+7776*j)) 5 (7211+19683*j) 1 4 "EEOEE" := by
  have book : Path 76916 5 7211 1 4 "EEOEE" := by unfold Path; decide +kernel
  rw [show Y (2848+7776*j) = 76916+209952*j by unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r34R13 (j : Nat) :
    Path (X (18001+49152*j)) 14 (7211+19683*j) 7 36089 "OEEEEOOOEOEOEO" := by
  have book : Path 54005 14 7211 7 36089 "OEEEEOOOEOEOEO" := by unfold Path; decide +kernel
  rw [show X (18001+49152*j) = 54005+147456*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r34L14 (j : Nat) :
    Path (Y (18001+49152*j)) 14 (1751750+4782969*j) 10 82697 "OOOOOEOOOEEEOO" := by
  have book : Path 486047 14 1751750 10 82697 "OOOOOEOOOEEEOO" := by unfold Path; decide +kernel
  rw [show Y (18001+49152*j) = 486047+1327104*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r34R14 (j : Nat) :
    Path (X (162015+442368*j)) 14 (1751750+4782969*j) 10 82697 "OOOOOEOOOEEEOO" := by
  have book : Path 486047 14 1751750 10 82697 "OOOOOEOOOEEEOO" := by unfold Path; decide +kernel
  rw [show X (162015+442368*j) = 486047+1327104*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r34L15 (j : Nat) :
    Path (Y (162015+442368*j)) 14 (64880+177147*j) 5 8645 "OEOOEEOEEEEEEO" := by
  have book : Path 4374425 14 64880 5 8645 "OEOOEEOEEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (162015+442368*j) = 4374425+11943936*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r34R15 (j : Nat) :
    Path (X (91128+248832*j)) 10 (64880+177147*j) 5 4322 "EOEEEEOOOO" := by
  have book : Path 273386 10 64880 5 4322 "EOEEEEOOOO" := by unfold Path; decide +kernel
  rw [show X (91128+248832*j) = 273386+746496*j by unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r34L16 (j : Nat) :
    Path (Y (91128+248832*j)) 10 (1751651+4782969*j) 6 3620 "EEOOOOEEOO" := by
  have book : Path 2460476 10 1751651 6 3620 "EEOOOOEEOO" := by unfold Path; decide +kernel
  rw [show Y (91128+248832*j) = 2460476+6718464*j by unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r34R16 (j : Nat) :
    Path (X (144004+393216*j)) 17 (1751651+4782969*j) 12 2447698 "EOOOEOEOEOOOOEOOO" := by
  have book : Path 432014 17 1751651 12 2447698 "EOOOEOEOEOOOOEOOO" := by unfold Path; decide +kernel
  rw [show X (144004+393216*j) = 432014+1179648*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r34L17 (j : Nat) :
    Path (Y (144004+393216*j)) 17 (89+243*j) 1 1024 "EEEEEEEEEEOEEEEEE" := by
  have book : Path 3888128 17 89 1 1024 "EEEEEEEEEEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (144004+393216*j) = 3888128+10616832*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r34R17 (j : Nat) :
    Path (X (418+1152*j)) 7 (89+243*j) 2 88 "EEEOEEO" := by
  have book : Path 1256 7 89 2 88 "EEEOEEO" := by unfold Path; decide +kernel
  rw [show X (418+1152*j) = 1256+3456*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r34L18 (j : Nat) :
    Path (Y (418+1152*j)) 7 (265+729*j) 1 2 "EOEEEEE" := by
  have book : Path 11306 7 265 1 2 "EOEEEEE" := by unfold Path; decide +kernel
  rw [show Y (418+1152*j) = 11306+31104*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r34R18 (j : Nat) :
    Path (X (4450+12288*j)) 12 (265+729*j) 4 3928 "EEEOEEEOEOOE" := by
  have book : Path 13352 12 265 4 3928 "EEEOEEEOEOOE" := by unfold Path; decide +kernel
  rw [show X (4450+12288*j) = 13352+36864*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r34L19 (j : Nat) :
    Path (Y (4450+12288*j)) 12 (2377+6561*j) 4 2422 "EOEEEEOEOEOE" := by
  have book : Path 120170 12 2377 4 2422 "EOEEEEOEOEOE" := by unfold Path; decide +kernel
  rw [show Y (4450+12288*j) = 120170+331776*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r34R19 (j : Nat) :
    Path (X (1668+4608*j)) 9 (2377+6561*j) 5 566 "EOOOEOEOE" := by
  have book : Path 5006 9 2377 5 566 "EOOOEOEOE" := by unfold Path; decide +kernel
  rw [show X (1668+4608*j) = 5006+13824*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r34L20 (j : Nat) :
    Path (Y (1668+4608*j)) 9 (88+243*j) 0 0 "EEEEEEEEE" := by
  have book : Path 45056 9 88 0 0 "EEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (1668+4608*j) = 45056+124416*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r34R20 (j : Nat) :
    Path (Y (34+96*j)) 5 (88+243*j) 1 2 "EOEEE" := by
  have book : Path 938 5 88 1 2 "EOEEE" := by unfold Path; decide +kernel
  rw [show Y (34+96*j) = 938+2592*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid34_0 (rem : Outside01) (j : Nat) : Transfer (568+1536*j) := by
  refine exterior rem ⟨1, 285+768*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=142+384*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid34_1 (rem : Outside01) (j : Nat) : Transfer (27298+73728*j) := by
  rw [show 27298+73728*j=34+192*(142+384*j) by omega]
  exact Base0Rank2Partial.transfer34 rem (142+384*j)

private theorem paid34_2 (rem : Outside01) (j : Nat) : Transfer (436770+1179648*j) := by
  rw [show 436770+1179648*j=66+96*(4549+12288*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (4549+12288*j)

private theorem paid34_3 (rem : Outside01) (j : Nat) : Transfer (9090+24576*j) := by
  rw [show 9090+24576*j=66+96*(94+256*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (94+256*j)

private theorem paid34_4 (rem : Outside01) (j : Nat) : Transfer (4537+12288*j) := by
  refine exterior rem ⟨0, 4539+12288*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=1134+3072*j by omega]
    constructor <;> omega

private theorem paid34_5 (rem : Outside01) (j : Nat) : Transfer (13602+36864*j) := by
  rw [show 13602+36864*j=66+96*(141+384*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (141+384*j)

private theorem paid34_6 (rem : Outside01) (j : Nat) : Transfer (105+288*j) := by
  refine exterior rem ⟨0, 107+288*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=26+72*j by omega]
    constructor <;> omega

private theorem paid34_7 (rem : Outside01) (j : Nat) : Transfer (951+2592*j) := by
  refine exterior rem ⟨0, 953+2592*j,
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

private theorem paid34_8 (rem : Outside01) (j : Nat) : Transfer (144376+393216*j) := by
  refine exterior rem ⟨1, 72189+196608*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=36094+98304*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid34_9 (rem : Outside01) (j : Nat) : Transfer (216564+589824*j) := by
  refine exterior rem ⟨1, 108283+294912*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=54141+147456*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid34_10 (rem : Outside01) (j : Nat) : Transfer (6754+18432*j) := by
  rw [show 6754+18432*j=34+192*(35+96*j) by omega]
  exact Base0Rank2Partial.transfer34 rem (35+96*j)

private theorem paid34_11 (rem : Outside01) (j : Nat) : Transfer (13506+36864*j) := by
  rw [show 13506+36864*j=66+96*(140+384*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (140+384*j)

private theorem paid34_12 (rem : Outside01) (j : Nat) : Transfer (2848+7776*j) := by
  refine exterior rem ⟨1, 1425+3888*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=712+1944*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid34_13 (rem : Outside01) (j : Nat) : Transfer (18001+49152*j) := by
  refine exterior rem ⟨0, 18003+49152*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=4500+12288*j by omega]
    constructor <;> omega

private theorem paid34_14 (rem : Outside01) (j : Nat) : Transfer (162015+442368*j) := by
  refine exterior rem ⟨0, 162017+442368*j,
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

private theorem paid34_15 (rem : Outside01) (j : Nat) : Transfer (91128+248832*j) := by
  refine exterior rem ⟨1, 45565+124416*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=22782+62208*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid34_16 (rem : Outside01) (j : Nat) : Transfer (144004+393216*j) := by
  refine exterior rem ⟨1, 72003+196608*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=36001+98304*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid34_17 (rem : Outside01) (j : Nat) : Transfer (418+1152*j) := by
  rw [show 418+1152*j=34+192*(2+6*j) by omega]
  exact Base0Rank2Partial.transfer34 rem (2+6*j)

private theorem paid34_18 (rem : Outside01) (j : Nat) : Transfer (4450+12288*j) := by
  rw [show 4450+12288*j=34+192*(23+64*j) by omega]
  exact Base0Rank2Partial.transfer34 rem (23+64*j)

private theorem paid34_19 (rem : Outside01) (j : Nat) : Transfer (1668+4608*j) := by
  refine exterior rem ⟨1, 835+2304*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=417+1152*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

theorem transfer34mod96 (rem : Outside01) (j : Nat) : Transfer (34+96*j) := by
  intro hx
  have h0 := paid34_0 rem j (transport (r34L0 j) (r34R0 j) hx)
  have h1 := paid34_1 rem j (transport (r34L1 j) (r34R1 j) h0)
  have h2 := paid34_2 rem j (transport (r34L2 j) (r34R2 j) h1)
  have h3 := paid34_3 rem j (transport (r34L3 j) (r34R3 j) h2)
  have h4 := paid34_4 rem j (transport (r34L4 j) (r34R4 j) h3)
  have h5 := paid34_5 rem j (transport (r34L5 j) (r34R5 j) h4)
  have h6 := paid34_6 rem j (transport (r34L6 j) (r34R6 j) h5)
  have h7 := paid34_7 rem j (transport (r34L7 j) (r34R7 j) h6)
  have h8 := paid34_8 rem j (transport (r34L8 j) (r34R8 j) h7)
  have h9 := paid34_9 rem j (transport (r34L9 j) (r34R9 j) h8)
  have h10 := paid34_10 rem j (transport (r34L10 j) (r34R10 j) h9)
  have h11 := paid34_11 rem j (transport (r34L11 j) (r34R11 j) h10)
  have h12 := paid34_12 rem j (transport (r34L12 j) (r34R12 j) h11)
  have h13 := paid34_13 rem j (transport (r34L13 j) (r34R13 j) h12)
  have h14 := paid34_14 rem j (transport (r34L14 j) (r34R14 j) h13)
  have h15 := paid34_15 rem j (transport (r34L15 j) (r34R15 j) h14)
  have h16 := paid34_16 rem j (transport (r34L16 j) (r34R16 j) h15)
  have h17 := paid34_17 rem j (transport (r34L17 j) (r34R17 j) h16)
  have h18 := paid34_18 rem j (transport (r34L18 j) (r34R18 j) h17)
  have h19 := paid34_19 rem j (transport (r34L19 j) (r34R19 j) h18)
  exact transport (r34L20 j) (r34R20 j) h19

-- Supplement 1, progression 106+768*j.

theorem r106L0 (j : Nat) :
    Path (X (106+768*j)) 8 (4+27*j) 1 64 "EEEEEEOE" := by
  have book : Path 320 8 4 1 64 "EEEEEEOE" := by unfold Path; decide +kernel
  rw [show X (106+768*j) = 320+2304*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r106R0 (j : Nat) :
    Path (X (226+1536*j)) 9 (4+27*j) 1 8 "EEEOEEEEE" := by
  have book : Path 680 9 4 1 8 "EEEOEEEEE" := by unfold Path; decide +kernel
  rw [show X (226+1536*j) = 680+4608*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r106L1 (j : Nat) :
    Path (Y (226+1536*j)) 9 (971+6561*j) 4 1270 "EOEEEEOOO" := by
  have book : Path 6122 9 971 4 1270 "EOEEEEOOO" := by unfold Path; decide +kernel
  rw [show Y (226+1536*j) = 6122+41472*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r106R1 (j : Nat) :
    Path (X (450+3072*j)) 10 (971+6561*j) 6 8696 "EEEOEOOOOO" := by
  have book : Path 1352 10 971 6 8696 "EEEOEOOOOO" := by unfold Path; decide +kernel
  rw [show X (450+3072*j) = 1352+9216*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r106L2 (j : Nat) :
    Path (Y (450+3072*j)) 10 (107+729*j) 2 38 "EOEEEOEEEE" := by
  have book : Path 12170 10 107 2 38 "EOEEEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (450+3072*j) = 12170+82944*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r106R2 (j : Nat) :
    Path (X (13+96*j)) 5 (107+729*j) 4 103 "OEOOO" := by
  have book : Path 41 5 107 4 103 "OEOOO" := by unfold Path; decide +kernel
  rw [show X (13+96*j) = 41+288*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r106L3 (j : Nat) :
    Path (Y (13+96*j)) 5 (314+2187*j) 3 31 "OOEEO" := by
  have book : Path 371 5 314 3 31 "OOEEO" := by unfold Path; decide +kernel
  rw [show Y (13+96*j) = 371+2592*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r106R3 (j : Nat) :
    Path (X (1314+9216*j)) 10 (314+2187*j) 4 2072 "EEEOEEOEOO" := by
  have book : Path 3944 10 314 4 2072 "EEEOEEOEOO" := by unfold Path; decide +kernel
  rw [show X (1314+9216*j) = 3944+27648*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r106L4 (j : Nat) :
    Path (Y (1314+9216*j)) 10 (104+729*j) 1 2 "EOEEEEEEEE" := by
  have book : Path 35498 10 104 1 2 "EOEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (1314+9216*j) = 35498+248832*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r106R4 (j : Nat) :
    Path (X (738+5184*j)) 6 (104+729*j) 1 8 "EEEOEE" := by
  have book : Path 2216 6 104 1 8 "EEEOEE" := by unfold Path; decide +kernel
  rw [show X (738+5184*j) = 2216+15552*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r106L5 (j : Nat) :
    Path (Y (738+5184*j)) 6 (935+6561*j) 1 2 "EOEEEE" := by
  have book : Path 19946 6 935 1 2 "EOEEEE" := by unfold Path; decide +kernel
  rw [show Y (738+5184*j) = 19946+139968*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r106R5 (j : Nat) :
    Path (X (3490+24576*j)) 13 (935+6561*j) 6 25432 "EEEOEEOOEOEOO" := by
  have book : Path 10472 13 935 6 25432 "EEEOEEOOEOEOO" := by unfold Path; decide +kernel
  rw [show X (3490+24576*j) = 10472+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r106L6 (j : Nat) :
    Path (Y (3490+24576*j)) 13 (2798+19683*j) 5 18466 "EOEEEEEOEOEOO" := by
  have book : Path 94250 13 2798 5 18466 "EOEEEEEOEOEOO" := by unfold Path; decide +kernel
  rw [show Y (3490+24576*j) = 94250+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r106R6 (j : Nat) :
    Path (X (3489+24576*j)) 13 (2798+19683*j) 7 25513 "OEEEOOEOEOEOO" := by
  have book : Path 10469 13 2798 7 25513 "OEEEOOEOEOEOO" := by unfold Path; decide +kernel
  rw [show X (3489+24576*j) = 10469+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r106L7 (j : Nat) :
    Path (Y (3489+24576*j)) 13 (2795+19683*j) 5 451 "OOOOEEEEOEEEE" := by
  have book : Path 94223 13 2795 5 451 "OOOOEEEEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (3489+24576*j) = 94223+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r106R7 (j : Nat) :
    Path (X (6624+46656*j)) 6 (2795+19683*j) 2 14 "EOEOEE" := by
  have book : Path 19874 6 2795 2 14 "EOEOEE" := by unfold Path; decide +kernel
  rw [show X (6624+46656*j) = 19874+139968*j by unfold X; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r106L8 (j : Nat) :
    Path (Y (6624+46656*j)) 6 (25154+177147*j) 2 44 "EEOEEO" := by
  have book : Path 178868 6 25154 2 44 "EEOEEO" := by unfold Path; decide +kernel
  rw [show Y (6624+46656*j) = 178868+1259712*j by unfold Y; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem r106R8 (j : Nat) :
    Path (X (13956+98304*j)) 15 (25154+177147*j) 9 119062 "EOOOEOEOEOEOEOO" := by
  have book : Path 41870 15 25154 9 119062 "EOOOEOEOEOEOEOO" := by unfold Path; decide +kernel
  rw [show X (13956+98304*j) = 41870+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r106L9 (j : Nat) :
    Path (Y (13956+98304*j)) 15 (35+243*j) 1 16384 "EEEEEEEEEEEEEEO" := by
  have book : Path 376832 15 35 1 16384 "EEEEEEEEEEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (13956+98304*j) = 376832+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r106R9 (j : Nat) :
    Path (X (162+1152*j)) 7 (35+243*j) 2 88 "EEEOEEO" := by
  have book : Path 488 7 35 2 88 "EEEOEEO" := by unfold Path; decide +kernel
  rw [show X (162+1152*j) = 488+3456*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r106L10 (j : Nat) :
    Path (Y (162+1152*j)) 7 (103+729*j) 1 2 "EOEEEEE" := by
  have book : Path 4394 7 103 1 2 "EOEEEEE" := by unfold Path; decide +kernel
  rw [show Y (162+1152*j) = 4394+31104*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r106R10 (j : Nat) :
    Path (X (1720+12288*j)) 12 (103+729*j) 4 3766 "EOEEEEEOEOOE" := by
  have book : Path 5162 12 103 4 3766 "EOEEEEEOEOOE" := by unfold Path; decide +kernel
  rw [show X (1720+12288*j) = 5162+36864*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r106L11 (j : Nat) :
    Path (Y (1720+12288*j)) 12 (8270+59049*j) 6 4580 "EEOOOOOEEEEO" := by
  have book : Path 46460 12 8270 6 4580 "EEOOOOOEEEEO" := by unfold Path; decide +kernel
  rw [show Y (1720+12288*j) = 46460+331776*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r106R11 (j : Nat) :
    Path (X (2580+18432*j)) 11 (8270+59049*j) 7 5206 "EOOOOOEOEEO" := by
  have book : Path 7742 11 8270 7 5206 "EOOOOOEOEEO" := by unfold Path; decide +kernel
  rw [show X (2580+18432*j) = 7742+55296*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r106L12 (j : Nat) :
    Path (Y (2580+18432*j)) 11 (919+6561*j) 3 752 "EEEEOOEEEOE" := by
  have book : Path 69680 11 919 3 752 "EEEEOOEEEOE" := by unfold Path; decide +kernel
  rw [show Y (2580+18432*j) = 69680+497664*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r106R12 (j : Nat) :
    Path (X (859+6144*j)) 11 (919+6561*j) 6 2021 "OOEEOOEOEOE" := by
  have book : Path 2579 11 919 6 2021 "OOEEOOEOEOE" := by unfold Path; decide +kernel
  rw [show X (859+6144*j) = 2579+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r106L13 (j : Nat) :
    Path (Y (859+6144*j)) 11 (2755+19683*j) 5 1481 "OEEOEOEOEOE" := by
  have book : Path 23213 11 2755 5 1481 "OEEOEOEOEOE" := by unfold Path; decide +kernel
  rw [show Y (859+6144*j) = 23213+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r106R13 (j : Nat) :
    Path (X (7737+55296*j)) 11 (2755+19683*j) 5 1481 "OEEOEOEOEOE" := by
  have book : Path 23213 11 2755 5 1481 "OEEOEOEOEOE" := by unfold Path; decide +kernel
  rw [show X (7737+55296*j) = 23213+165888*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r106L14 (j : Nat) :
    Path (Y (7737+55296*j)) 11 (8263+59049*j) 4 185 "OOOEEEEOEEE" := by
  have book : Path 208919 11 8263 4 185 "OOOEEEEOEEE" := by unfold Path; decide +kernel
  rw [show Y (7737+55296*j) = 208919+1492992*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r106R14 (j : Nat) :
    Path (X (11605+82944*j)) 10 (8263+59049*j) 5 781 "OEOEOEOEOE" := by
  have book : Path 34817 10 8263 5 781 "OEOEOEOEOE" := by unfold Path; decide +kernel
  rw [show X (11605+82944*j) = 34817+248832*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r106L15 (j : Nat) :
    Path (Y (11605+82944*j)) 10 (24787+177147*j) 4 133 "OOEOEEOEEE" := by
  have book : Path 313355 10 24787 4 133 "OOEOEEOEEE" := by unfold Path; decide +kernel
  rw [show Y (11605+82944*j) = 313355+2239488*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r106R15 (j : Nat) :
    Path (X (27508+196608*j)) 16 (24787+177147*j) 9 81574 "EOOOOEOEOEOEOEOE" := by
  have book : Path 82526 16 24787 9 81574 "EOOOOEOEOEOEOEOE" := by unfold Path; decide +kernel
  rw [show X (27508+196608*j) = 82526+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r106L16 (j : Nat) :
    Path (Y (27508+196608*j)) 16 (34+243*j) 1 16 "EEEEOEEEEEEEEEEE" := by
  have book : Path 742736 16 34 1 16 "EEEEOEEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (27508+196608*j) = 742736+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r106R16 (j : Nat) :
    Path (X (856+6144*j)) 11 (34+243*j) 3 242 "EOEEEOEOEEE" := by
  have book : Path 2570 11 34 3 242 "EOEEEOEOEEE" := by unfold Path; decide +kernel
  rw [show X (856+6144*j) = 2570+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r106L17 (j : Nat) :
    Path (Y (856+6144*j)) 11 (305+2187*j) 3 76 "EEOOOEEEEEE" := by
  have book : Path 23132 11 305 3 76 "EEOOOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (856+6144*j) = 23132+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r106R17 (j : Nat) :
    Path (X (480+3456*j)) 7 (305+2187*j) 3 106 "EOEOEEO" := by
  have book : Path 1442 7 305 3 106 "EOEOEEO" := by unfold Path; decide +kernel
  rw [show X (480+3456*j) = 1442+10368*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r106L18 (j : Nat) :
    Path (Y (480+3456*j)) 7 (913+6561*j) 2 44 "EEOEEOE" := by
  have book : Path 12980 7 913 2 44 "EEOEEOE" := by unfold Path; decide +kernel
  rw [show Y (480+3456*j) = 12980+93312*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r106R18 (j : Nat) :
    Path (Y (106+768*j)) 8 (913+6561*j) 4 286 "EOEOEOOE" := by
  have book : Path 2882 8 913 4 286 "EOEOEOOE" := by unfold Path; decide +kernel
  rw [show Y (106+768*j) = 2882+20736*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid106_0 (rem : Outside01) (j : Nat) : Transfer (226+1536*j) := by
  rw [show 226+1536*j=34+192*(1+8*j) by omega]
  exact Base0Rank2Partial.transfer34 rem (1+8*j)

private theorem paid106_1 (rem : Outside01) (j : Nat) : Transfer (450+3072*j) := by
  rw [show 450+3072*j=66+96*(4+32*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (4+32*j)

private theorem paid106_2 (rem : Outside01) (j : Nat) : Transfer (13+96*j) := by
  refine exterior rem ⟨0, 15+96*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=3+24*j by omega]
    constructor <;> omega

private theorem paid106_3 (rem : Outside01) (j : Nat) : Transfer (1314+9216*j) := by
  rw [show 1314+9216*j=66+96*(13+96*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (13+96*j)

private theorem paid106_4 (rem : Outside01) (j : Nat) : Transfer (738+5184*j) := by
  rw [show 738+5184*j=66+96*(7+54*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (7+54*j)

private theorem paid106_5 (rem : Outside01) (j : Nat) : Transfer (3490+24576*j) := by
  rw [show 3490+24576*j=34+192*(18+128*j) by omega]
  exact Base0Rank2Partial.transfer34 rem (18+128*j)

private theorem paid106_6 (rem : Outside01) (j : Nat) : Transfer (3489+24576*j) := by
  refine exterior rem ⟨0, 3491+24576*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=872+6144*j by omega]
    constructor <;> omega

private theorem paid106_7 (rem : Outside01) (j : Nat) : Transfer (6624+46656*j) := by
  refine exterior rem ⟨1, 3313+23328*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1656+11664*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid106_8 (rem : Outside01) (j : Nat) : Transfer (13956+98304*j) := by
  refine exterior rem ⟨1, 6979+49152*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=3489+24576*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid106_9 (rem : Outside01) (j : Nat) : Transfer (162+1152*j) := by
  rw [show 162+1152*j=66+96*(1+12*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (1+12*j)

private theorem paid106_10 (rem : Outside01) (j : Nat) : Transfer (1720+12288*j) := by
  refine exterior rem ⟨1, 861+6144*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=430+3072*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid106_11 (rem : Outside01) (j : Nat) : Transfer (2580+18432*j) := by
  refine exterior rem ⟨1, 1291+9216*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=645+4608*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid106_12 (rem : Outside01) (j : Nat) : Transfer (859+6144*j) := by
  refine exterior rem ⟨0, 861+6144*j,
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

private theorem paid106_13 (rem : Outside01) (j : Nat) : Transfer (7737+55296*j) := by
  refine exterior rem ⟨0, 7739+55296*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=1934+13824*j by omega]
    constructor <;> omega

private theorem paid106_14 (rem : Outside01) (j : Nat) : Transfer (11605+82944*j) := by
  refine exterior rem ⟨0, 11607+82944*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=2901+20736*j by omega]
    constructor <;> omega

private theorem paid106_15 (rem : Outside01) (j : Nat) : Transfer (27508+196608*j) := by
  refine exterior rem ⟨1, 13755+98304*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=6877+49152*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid106_16 (rem : Outside01) (j : Nat) : Transfer (856+6144*j) := by
  refine exterior rem ⟨1, 429+3072*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=214+1536*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid106_17 (rem : Outside01) (j : Nat) : Transfer (480+3456*j) := by
  refine exterior rem ⟨1, 241+1728*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=120+864*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

theorem transfer106 (rem : Outside01) (j : Nat) : Transfer (106+768*j) := by
  intro hx
  have h0 := paid106_0 rem j (transport (r106L0 j) (r106R0 j) hx)
  have h1 := paid106_1 rem j (transport (r106L1 j) (r106R1 j) h0)
  have h2 := paid106_2 rem j (transport (r106L2 j) (r106R2 j) h1)
  have h3 := paid106_3 rem j (transport (r106L3 j) (r106R3 j) h2)
  have h4 := paid106_4 rem j (transport (r106L4 j) (r106R4 j) h3)
  have h5 := paid106_5 rem j (transport (r106L5 j) (r106R5 j) h4)
  have h6 := paid106_6 rem j (transport (r106L6 j) (r106R6 j) h5)
  have h7 := paid106_7 rem j (transport (r106L7 j) (r106R7 j) h6)
  have h8 := paid106_8 rem j (transport (r106L8 j) (r106R8 j) h7)
  have h9 := paid106_9 rem j (transport (r106L9 j) (r106R9 j) h8)
  have h10 := paid106_10 rem j (transport (r106L10 j) (r106R10 j) h9)
  have h11 := paid106_11 rem j (transport (r106L11 j) (r106R11 j) h10)
  have h12 := paid106_12 rem j (transport (r106L12 j) (r106R12 j) h11)
  have h13 := paid106_13 rem j (transport (r106L13 j) (r106R13 j) h12)
  have h14 := paid106_14 rem j (transport (r106L14 j) (r106R14 j) h13)
  have h15 := paid106_15 rem j (transport (r106L15 j) (r106R15 j) h14)
  have h16 := paid106_16 rem j (transport (r106L16 j) (r106R16 j) h15)
  have h17 := paid106_17 rem j (transport (r106L17 j) (r106R17 j) h16)
  exact transport (r106L18 j) (r106R18 j) h17

-- Supplement 1, progression 202+768*j.

theorem r202L0 (j : Nat) :
    Path (X (202+768*j)) 8 (22+81*j) 2 160 "EEEEEOOE" := by
  have book : Path 608 8 22 2 160 "EEEEEOOE" := by unfold Path; decide +kernel
  rw [show X (202+768*j) = 608+2304*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r202R0 (j : Nat) :
    Path (X (25+96*j)) 5 (22+81*j) 2 11 "OEEOE" := by
  have book : Path 77 5 22 2 11 "OEEOE" := by unfold Path; decide +kernel
  rw [show X (25+96*j) = 77+288*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r202L1 (j : Nat) :
    Path (Y (25+96*j)) 5 (587+2187*j) 3 19 "OOOEE" := by
  have book : Path 695 5 587 3 19 "OOOEE" := by unfold Path; decide +kernel
  rw [show Y (25+96*j) = 695+2592*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r202R1 (j : Nat) :
    Path (X (616+2304*j)) 8 (587+2187*j) 4 422 "EOEEOOEO" := by
  have book : Path 1850 8 587 4 422 "EOEEOOEO" := by unfold Path; decide +kernel
  rw [show X (616+2304*j) = 1850+6912*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r202L2 (j : Nat) :
    Path (Y (616+2304*j)) 8 (1757+6561*j) 3 188 "EEOOEEEO" := by
  have book : Path 16652 8 1757 3 188 "EEOOEEEO" := by unfold Path; decide +kernel
  rw [show Y (616+2304*j) = 16652+62208*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r202R2 (j : Nat) :
    Path (X (26296+98304*j)) 15 (1757+6561*j) 6 62566 "EOEEEEEOEOOEOEO" := by
  have book : Path 78890 15 1757 6 62566 "EOEEEEEOEOOEOEO" := by unfold Path; decide +kernel
  rw [show X (26296+98304*j) = 78890+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r202L3 (j : Nat) :
    Path (Y (26296+98304*j)) 15 (15796+59049*j) 6 4580 "EEOOOOOEEEEOEEE" := by
  have book : Path 710012 15 15796 6 4580 "EEOOOOOEEEEOEEE" := by unfold Path; decide +kernel
  rw [show Y (26296+98304*j) = 710012+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r202R3 (j : Nat) :
    Path (X (39444+147456*j)) 14 (15796+59049*j) 7 5206 "EOOOOOEOEEOEEE" := by
  have book : Path 118334 14 15796 7 5206 "EOOOOOEOEEOEEE" := by unfold Path; decide +kernel
  rw [show X (39444+147456*j) = 118334+442368*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r202L4 (j : Nat) :
    Path (Y (39444+147456*j)) 14 (15797+59049*j) 5 21104 "EEEEOOEEEOEOEO" := by
  have book : Path 1065008 14 15797 5 21104 "EEEEOOEEEOEOEO" := by unfold Path; decide +kernel
  rw [show Y (39444+147456*j) = 1065008+3981312*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r202R4 (j : Nat) :
    Path (X (6573+24576*j)) 13 (15797+59049*j) 8 19543 "OEOOOEOEOEOEO" := by
  have book : Path 19721 13 15797 8 19543 "OEOOOEOEOEOEO" := by unfold Path; decide +kernel
  rw [show X (6573+24576*j) = 19721+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r202L5 (j : Nat) :
    Path (Y (6573+24576*j)) 13 (3838184+14348907*j) 11 405151 "OOEEOOOOOOOOO" := by
  have book : Path 177491 13 3838184 11 405151 "OOEEOOOOOOOOO" := by unfold Path; decide +kernel
  rw [show Y (6573+24576*j) = 177491+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r202R5 (j : Nat) :
    Path (X (315537+1179648*j)) 17 (3838184+14348907*j) 12 9493915 "OEEEEOEOOOOOOOOOO" := by
  have book : Path 946613 17 3838184 12 9493915 "OEEEEOEOOOOOOOOOO" := by unfold Path; decide +kernel
  rw [show X (315537+1179648*j) = 946613+3538944*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r202L6 (j : Nat) :
    Path (Y (315537+1179648*j)) 17 (426458+1594323*j) 8 138817 "OOOOOEEEEEEOEEOEO" := by
  have book : Path 8519519 17 426458 8 138817 "OOOOOEEEEEEOEEOEO" := by unfold Path; decide +kernel
  rw [show Y (315537+1179648*j) = 8519519+31850496*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r202R6 (j : Nat) :
    Path (X (199675+746496*j)) 10 (426458+1594323*j) 6 2309 "OOEEOEOOEO" := by
  have book : Path 599027 10 426458 6 2309 "OOEEOEOOEO" := by unfold Path; decide +kernel
  rw [show X (199675+746496*j) = 599027+2239488*j by unfold X; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r202L7 (j : Nat) :
    Path (Y (199675+746496*j)) 10 (47384+177147*j) 2 11 "OEEOEEEEEE" := by
  have book : Path 5391245 10 47384 2 11 "OEEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (199675+746496*j) = 5391245+20155392*j by unfold Y; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem r202R7 (j : Nat) :
    Path (X (105160+393216*j)) 17 (47384+177147*j) 9 1083442 "EOEEOEOEEOEEOOOOO" := by
  have book : Path 315482 17 47384 9 1083442 "EOEEOEOEEOEEOOOOO" := by unfold Path; decide +kernel
  rw [show X (105160+393216*j) = 315482+1179648*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r202L8 (j : Nat) :
    Path (Y (105160+393216*j)) 17 (5264+19683*j) 5 3388 "EEOOEOEEEOOEEEEEE" := by
  have book : Path 2839340 17 5264 5 3388 "EEOOEOEEEOOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (105160+393216*j) = 2839340+10616832*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r202R8 (j : Nat) :
    Path (X (6562+24576*j)) 13 (5264+19683*j) 7 65032 "EEEOEEOOEOOOO" := by
  have book : Path 19688 13 5264 7 65032 "EEEOEEOOEOOOO" := by unfold Path; decide +kernel
  rw [show X (6562+24576*j) = 19688+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r202L9 (j : Nat) :
    Path (Y (6562+24576*j)) 13 (5258+19683*j) 5 15394 "EOEEEEEOEOOEO" := by
  have book : Path 177194 13 5258 5 15394 "EOEEEEEOEOOEO" := by unfold Path; decide +kernel
  rw [show Y (6562+24576*j) = 177194+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r202R9 (j : Nat) :
    Path (X (13122+49152*j)) 14 (5258+19683*j) 7 49256 "EEEOEOOEOEOOEO" := by
  have book : Path 39368 14 5258 7 49256 "EEEOEOOEOEOOEO" := by unfold Path; decide +kernel
  rw [show X (13122+49152*j) = 39368+147456*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r202L10 (j : Nat) :
    Path (Y (13122+49152*j)) 14 (15767+59049*j) 6 31622 "EOEEEOEOEOEEOO" := by
  have book : Path 354314 14 15767 6 31622 "EOEEEOEOEOEEOO" := by unfold Path; decide +kernel
  rw [show Y (13122+49152*j) = 354314+1327104*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r202R10 (j : Nat) :
    Path (X (12456+46656*j)) 6 (15767+59049*j) 3 98 "EOEEOO" := by
  have book : Path 37370 6 15767 3 98 "EOEEOO" := by unfold Path; decide +kernel
  rw [show X (12456+46656*j) = 37370+139968*j by unfold X; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r202L11 (j : Nat) :
    Path (Y (12456+46656*j)) 6 (47297+177147*j) 2 20 "EEOOEE" := by
  have book : Path 336332 6 47297 2 20 "EEOOEE" := by unfold Path; decide +kernel
  rw [show Y (12456+46656*j) = 336332+1259712*j by unfold Y; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem r202R11 (j : Nat) :
    Path (X (26244+98304*j)) 15 (47297+177147*j) 9 106774 "EOOOEOEOEOEOOEO" := by
  have book : Path 78734 15 47297 9 106774 "EOOOEOEOEOEOOEO" := by unfold Path; decide +kernel
  rw [show X (26244+98304*j) = 78734+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r202L12 (j : Nat) :
    Path (Y (26244+98304*j)) 15 (65+243*j) 1 4096 "EEEEEEEEEEEEOEE" := by
  have book : Path 708608 15 65 1 4096 "EEEEEEEEEEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (26244+98304*j) = 708608+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r202R12 (j : Nat) :
    Path (X (610+2304*j)) 8 (65+243*j) 2 152 "EEEOEEEO" := by
  have book : Path 1832 8 65 2 152 "EEEOEEEO" := by unfold Path; decide +kernel
  rw [show X (610+2304*j) = 1832+6912*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r202L13 (j : Nat) :
    Path (Y (610+2304*j)) 8 (580+2187*j) 2 70 "EOEEEEOE" := by
  have book : Path 16490 8 580 2 70 "EOEEEEOE" := by unfold Path; decide +kernel
  rw [show Y (610+2304*j) = 16490+62208*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r202R13 (j : Nat) :
    Path (X (1624+6144*j)) 11 (580+2187*j) 5 3458 "EOEEEOEOOOE" := by
  have book : Path 4874 11 580 5 3458 "EOEEEOEOOOE" := by unfold Path; decide +kernel
  rw [show X (1624+6144*j) = 4874+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r202L14 (j : Nat) :
    Path (Y (1624+6144*j)) 11 (5206+19683*j) 5 1964 "EEOOOEEEOOE" := by
  have book : Path 43868 11 5206 5 1964 "EEOOOEEEOOE" := by unfold Path; decide +kernel
  rw [show Y (1624+6144*j) = 43868+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r202R14 (j : Nat) :
    Path (X (2436+9216*j)) 10 (5206+19683*j) 6 1954 "EOOOEOEOOE" := by
  have book : Path 7310 10 5206 6 1954 "EOOOEOEOOE" := by unfold Path; decide +kernel
  rw [show X (2436+9216*j) = 7310+27648*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r202L15 (j : Nat) :
    Path (Y (2436+9216*j)) 10 (193+729*j) 1 256 "EEEEEEEEOE" := by
  have book : Path 65792 10 193 1 256 "EEEEEEEEOE" := by unfold Path; decide +kernel
  rw [show Y (2436+9216*j) = 65792+248832*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r202R15 (j : Nat) :
    Path (X (6496+24576*j)) 13 (193+729*j) 4 2366 "EOEOEEOEEEEOE" := by
  have book : Path 19490 13 193 4 2366 "EOEOEEOEEEEOE" := by unfold Path; decide +kernel
  rw [show X (6496+24576*j) = 19490+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r202L16 (j : Nat) :
    Path (Y (6496+24576*j)) 13 (5204+19683*j) 5 6052 "EEOEEOEEOOOEE" := by
  have book : Path 175412 13 5204 5 6052 "EEOEEOEEOOOEE" := by unfold Path; decide +kernel
  rw [show Y (6496+24576*j) = 175412+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r202R16 (j : Nat) :
    Path (X (1623+6144*j)) 11 (5204+19683*j) 7 4915 "OOOEOEEOOEO" := by
  have book : Path 4871 11 5204 7 4915 "OOOEOEEOOEO" := by unfold Path; decide +kernel
  rw [show X (1623+6144*j) = 4871+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r202L17 (j : Nat) :
    Path (Y (1623+6144*j)) 11 (578+2187*j) 3 37 "OEOEOEEEEEE" := by
  have book : Path 43841 11 578 3 37 "OEOEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (1623+6144*j) = 43841+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r202R17 (j : Nat) :
    Path (Y (202+768*j)) 8 (578+2187*j) 3 170 "EOEOEEEO" := by
  have book : Path 5474 8 578 3 170 "EOEOEEEO" := by unfold Path; decide +kernel
  rw [show Y (202+768*j) = 5474+20736*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid202_0 (rem : Outside01) (j : Nat) : Transfer (25+96*j) := by
  refine exterior rem ⟨0, 27+96*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=6+24*j by omega]
    constructor <;> omega

private theorem paid202_1 (rem : Outside01) (j : Nat) : Transfer (616+2304*j) := by
  refine exterior rem ⟨1, 309+1152*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=154+576*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid202_2 (rem : Outside01) (j : Nat) : Transfer (26296+98304*j) := by
  refine exterior rem ⟨1, 13149+49152*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=6574+24576*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid202_3 (rem : Outside01) (j : Nat) : Transfer (39444+147456*j) := by
  refine exterior rem ⟨1, 19723+73728*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=9861+36864*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid202_4 (rem : Outside01) (j : Nat) : Transfer (6573+24576*j) := by
  refine exterior rem ⟨0, 6575+24576*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=1643+6144*j by omega]
    constructor <;> omega

private theorem paid202_5 (rem : Outside01) (j : Nat) : Transfer (315537+1179648*j) := by
  refine exterior rem ⟨0, 315539+1179648*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=78884+294912*j by omega]
    constructor <;> omega

private theorem paid202_6 (rem : Outside01) (j : Nat) : Transfer (199675+746496*j) := by
  refine exterior rem ⟨0, 199677+746496*j,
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

private theorem paid202_7 (rem : Outside01) (j : Nat) : Transfer (105160+393216*j) := by
  refine exterior rem ⟨1, 52581+196608*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=26290+98304*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid202_8 (rem : Outside01) (j : Nat) : Transfer (6562+24576*j) := by
  rw [show 6562+24576*j=34+192*(34+128*j) by omega]
  exact Base0Rank2Partial.transfer34 rem (34+128*j)

private theorem paid202_9 (rem : Outside01) (j : Nat) : Transfer (13122+49152*j) := by
  rw [show 13122+49152*j=66+96*(136+512*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (136+512*j)

private theorem paid202_10 (rem : Outside01) (j : Nat) : Transfer (12456+46656*j) := by
  refine exterior rem ⟨1, 6229+23328*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=3114+11664*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid202_11 (rem : Outside01) (j : Nat) : Transfer (26244+98304*j) := by
  refine exterior rem ⟨1, 13123+49152*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=6561+24576*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid202_12 (rem : Outside01) (j : Nat) : Transfer (610+2304*j) := by
  rw [show 610+2304*j=34+192*(3+12*j) by omega]
  exact Base0Rank2Partial.transfer34 rem (3+12*j)

private theorem paid202_13 (rem : Outside01) (j : Nat) : Transfer (1624+6144*j) := by
  refine exterior rem ⟨1, 813+3072*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=406+1536*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid202_14 (rem : Outside01) (j : Nat) : Transfer (2436+9216*j) := by
  refine exterior rem ⟨1, 1219+4608*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=609+2304*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid202_15 (rem : Outside01) (j : Nat) : Transfer (6496+24576*j) := by
  refine exterior rem ⟨1, 3249+12288*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1624+6144*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid202_16 (rem : Outside01) (j : Nat) : Transfer (1623+6144*j) := by
  refine exterior rem ⟨0, 1625+6144*j,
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

theorem transfer202 (rem : Outside01) (j : Nat) : Transfer (202+768*j) := by
  intro hx
  have h0 := paid202_0 rem j (transport (r202L0 j) (r202R0 j) hx)
  have h1 := paid202_1 rem j (transport (r202L1 j) (r202R1 j) h0)
  have h2 := paid202_2 rem j (transport (r202L2 j) (r202R2 j) h1)
  have h3 := paid202_3 rem j (transport (r202L3 j) (r202R3 j) h2)
  have h4 := paid202_4 rem j (transport (r202L4 j) (r202R4 j) h3)
  have h5 := paid202_5 rem j (transport (r202L5 j) (r202R5 j) h4)
  have h6 := paid202_6 rem j (transport (r202L6 j) (r202R6 j) h5)
  have h7 := paid202_7 rem j (transport (r202L7 j) (r202R7 j) h6)
  have h8 := paid202_8 rem j (transport (r202L8 j) (r202R8 j) h7)
  have h9 := paid202_9 rem j (transport (r202L9 j) (r202R9 j) h8)
  have h10 := paid202_10 rem j (transport (r202L10 j) (r202R10 j) h9)
  have h11 := paid202_11 rem j (transport (r202L11 j) (r202R11 j) h10)
  have h12 := paid202_12 rem j (transport (r202L12 j) (r202R12 j) h11)
  have h13 := paid202_13 rem j (transport (r202L13 j) (r202R13 j) h12)
  have h14 := paid202_14 rem j (transport (r202L14 j) (r202R14 j) h13)
  have h15 := paid202_15 rem j (transport (r202L15 j) (r202R15 j) h14)
  have h16 := paid202_16 rem j (transport (r202L16 j) (r202R16 j) h15)
  exact transport (r202L17 j) (r202R17 j) h16

-- Supplement 1, progression 490+768*j.

theorem r490L0 (j : Nat) :
    Path (X (490+768*j)) 8 (53+81*j) 2 320 "EEEEEEOO" := by
  have book : Path 1472 8 53 2 320 "EEEEEEOO" := by unfold Path; decide +kernel
  rw [show X (490+768*j) = 1472+2304*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r490R0 (j : Nat) :
    Path (X (994+1536*j)) 9 (53+81*j) 2 280 "EEEOEEEEO" := by
  have book : Path 2984 9 53 2 280 "EEEOEEEEO" := by unfold Path; decide +kernel
  rw [show X (994+1536*j) = 2984+4608*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r490L1 (j : Nat) :
    Path (Y (994+1536*j)) 9 (1417+2187*j) 3 338 "EOEEEEOOE" := by
  have book : Path 26858 9 1417 3 338 "EOEEEEOOE" := by unfold Path; decide +kernel
  rw [show Y (994+1536*j) = 26858+41472*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r490R1 (j : Nat) :
    Path (X (372+576*j)) 6 (1417+2187*j) 4 130 "EOOOOE" := by
  have book : Path 1118 6 1417 4 130 "EOOOOE" := by unfold Path; decide +kernel
  rw [show X (372+576*j) = 1118+1728*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r490L2 (j : Nat) :
    Path (Y (372+576*j)) 6 (472+729*j) 1 16 "EEEEOE" := by
  have book : Path 10064 6 472 1 16 "EEEEOE" := by unfold Path; decide +kernel
  rw [show Y (372+576*j) = 10064+15552*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r490R2 (j : Nat) :
    Path (X (744+1152*j)) 7 (472+729*j) 3 98 "EOEEOOE" := by
  have book : Path 2234 7 472 3 98 "EOEEOOE" := by unfold Path; decide +kernel
  rw [show X (744+1152*j) = 2234+3456*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r490L3 (j : Nat) :
    Path (Y (744+1152*j)) 7 (1414+2187*j) 2 20 "EEOOEEE" := by
  have book : Path 20108 7 1414 2 20 "EEOOEEE" := by unfold Path; decide +kernel
  rw [show Y (744+1152*j) = 20108+31104*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r490R3 (j : Nat) :
    Path (X (1984+3072*j)) 10 (1414+2187*j) 5 1114 "EOEOEOOEOE" := by
  have book : Path 5954 10 1414 5 1114 "EOEOEOOEOE" := by unfold Path; decide +kernel
  rw [show X (1984+3072*j) = 5954+9216*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r490L4 (j : Nat) :
    Path (Y (1984+3072*j)) 10 (157+243*j) 1 4 "EEOEEEEEEE" := by
  have book : Path 53588 10 157 1 4 "EEOEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (1984+3072*j) = 53588+82944*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r490R4 (j : Nat) :
    Path (X (7906+12288*j)) 12 (157+243*j) 3 2632 "EEEOEEEEEOOE" := by
  have book : Path 23720 12 157 3 2632 "EEEOEEEEEOOE" := by unfold Path; decide +kernel
  rw [show X (7906+12288*j) = 23720+36864*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r490L5 (j : Nat) :
    Path (Y (7906+12288*j)) 12 (4222+6561*j) 4 1270 "EOEEEEOOOEEE" := by
  have book : Path 213482 12 4222 4 1270 "EOEEEEOOOEEE" := by unfold Path; decide +kernel
  rw [show Y (7906+12288*j) = 213482+331776*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r490R5 (j : Nat) :
    Path (X (15810+24576*j)) 13 (4222+6561*j) 6 8696 "EEEOEOOOOOEEE" := by
  have book : Path 47432 13 4222 6 8696 "EEEOEOOOOOEEE" := by unfold Path; decide +kernel
  rw [show X (15810+24576*j) = 47432+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r490L6 (j : Nat) :
    Path (Y (15810+24576*j)) 13 (469+729*j) 2 38 "EOEEEOEEEEEEE" := by
  have book : Path 426890 13 469 2 38 "EOEEEOEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (15810+24576*j) = 426890+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r490R6 (j : Nat) :
    Path (X (5922+9216*j)) 10 (469+729*j) 3 520 "EEEOEEOEOE" := by
  have book : Path 17768 10 469 3 520 "EEEOEEOEOE" := by unfold Path; decide +kernel
  rw [show X (5922+9216*j) = 17768+27648*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r490L7 (j : Nat) :
    Path (Y (5922+9216*j)) 10 (1406+2187*j) 2 518 "EOEEEEEEEO" := by
  have book : Path 159914 10 1406 2 518 "EOEEEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (5922+9216*j) = 159914+248832*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r490R7 (j : Nat) :
    Path (X (31576+49152*j)) 14 (1406+2187*j) 5 16514 "EOEEEOEOEEEOEO" := by
  have book : Path 94730 14 1406 5 16514 "EOEEEOEOEEEOEO" := by unfold Path; decide +kernel
  rw [show X (31576+49152*j) = 94730+147456*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r490L8 (j : Nat) :
    Path (Y (31576+49152*j)) 14 (1405+2187*j) 3 76 "EEOOOEEEEEEEEE" := by
  have book : Path 852572 14 1405 3 76 "EEOOOEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (31576+49152*j) = 852572+1327104*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r490R8 (j : Nat) :
    Path (X (15778+24576*j)) 13 (1405+2187*j) 5 7112 "EEEOEEOOEOEOE" := by
  have book : Path 47336 13 1405 5 7112 "EEEOEEOOEOEOE" := by unfold Path; decide +kernel
  rw [show X (15778+24576*j) = 47336+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r490L9 (j : Nat) :
    Path (Y (15778+24576*j)) 13 (4213+6561*j) 4 4790 "EOEEEEEOEOEOE" := by
  have book : Path 426026 13 4213 4 4790 "EOEEEEEOEOEOE" := by unfold Path; decide +kernel
  rw [show Y (15778+24576*j) = 426026+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r490R9 (j : Nat) :
    Path (X (11833+18432*j)) 11 (4213+6561*j) 5 1481 "OEEOEOEOEOE" := by
  have book : Path 35501 11 4213 5 1481 "OEEOEOEOEOE" := by unfold Path; decide +kernel
  rw [show X (11833+18432*j) = 35501+55296*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r490L10 (j : Nat) :
    Path (Y (11833+18432*j)) 11 (12637+19683*j) 4 185 "OOOEEEEOEEE" := by
  have book : Path 319511 11 12637 4 185 "OOOEEEEOEEE" := by unfold Path; decide +kernel
  rw [show Y (11833+18432*j) = 319511+497664*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r490R10 (j : Nat) :
    Path (X (17749+27648*j)) 10 (12637+19683*j) 5 781 "OEOEOEOEOE" := by
  have book : Path 53249 10 12637 5 781 "OEOEOEOEOE" := by unfold Path; decide +kernel
  rw [show X (17749+27648*j) = 53249+82944*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r490L11 (j : Nat) :
    Path (Y (17749+27648*j)) 10 (37909+59049*j) 4 133 "OOEOEEOEEE" := by
  have book : Path 479243 10 37909 4 133 "OOEOEEOEEE" := by unfold Path; decide +kernel
  rw [show Y (17749+27648*j) = 479243+746496*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r490R11 (j : Nat) :
    Path (X (63108+98304*j)) 15 (37909+59049*j) 8 34226 "EOOOEOEOEOEOEOE" := by
  have book : Path 189326 15 37909 8 34226 "EOOOEOEOEOEOEOE" := by unfold Path; decide +kernel
  rw [show X (63108+98304*j) = 189326+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r490L12 (j : Nat) :
    Path (Y (63108+98304*j)) 15 (52+81*j) 0 0 "EEEEEEEEEEEEEEE" := by
  have book : Path 1703936 15 52 0 0 "EEEEEEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (63108+98304*j) = 1703936+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r490R12 (j : Nat) :
    Path (X (738+1152*j)) 7 (52+81*j) 1 8 "EEEOEEE" := by
  have book : Path 2216 7 52 1 8 "EEEOEEE" := by unfold Path; decide +kernel
  rw [show X (738+1152*j) = 2216+3456*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r490L13 (j : Nat) :
    Path (Y (738+1152*j)) 7 (1403+2187*j) 2 70 "EOEEEEO" := by
  have book : Path 19946 7 1403 2 70 "EOEEEEO" := by unfold Path; decide +kernel
  rw [show Y (738+1152*j) = 19946+31104*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r490R13 (j : Nat) :
    Path (X (3936+6144*j)) 11 (1403+2187*j) 5 3514 "EOEOEEOEEOO" := by
  have book : Path 11810 11 1403 5 3514 "EOEOEEOEEOO" := by unfold Path; decide +kernel
  rw [show X (3936+6144*j) = 11810+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r490L14 (j : Nat) :
    Path (Y (3936+6144*j)) 11 (4205+6561*j) 4 2188 "EEOEEOEEOEO" := by
  have book : Path 106292 11 4205 4 2188 "EEOEEOEEOEO" := by unfold Path; decide +kernel
  rw [show Y (3936+6144*j) = 106292+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r490R14 (j : Nat) :
    Path (X (11808+18432*j)) 11 (4205+6561*j) 5 3322 "EOEOEEEOOEO" := by
  have book : Path 35426 11 4205 5 3322 "EOEOEEEOOEO" := by unfold Path; decide +kernel
  rw [show X (11808+18432*j) = 35426+55296*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r490L15 (j : Nat) :
    Path (Y (11808+18432*j)) 11 (12611+19683*j) 4 1612 "EEOEEOOEEEO" := by
  have book : Path 318836 11 12611 4 1612 "EEOEEOOEEEO" := by unfold Path; decide +kernel
  rw [show Y (11808+18432*j) = 318836+497664*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r490R15 (j : Nat) :
    Path (X (35424+55296*j)) 11 (12611+19683*j) 5 2746 "EOEOEEOEOEO" := by
  have book : Path 106274 11 12611 5 2746 "EOEOEEOEOEO" := by unfold Path; decide +kernel
  rw [show X (35424+55296*j) = 106274+165888*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r490L16 (j : Nat) :
    Path (Y (35424+55296*j)) 11 (12610+19683*j) 3 644 "EEOEEOEEEOE" := by
  have book : Path 956468 11 12610 3 644 "EEOEEOEEEOE" := by unfold Path; decide +kernel
  rw [show Y (35424+55296*j) = 956468+1492992*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r490R16 (j : Nat) :
    Path (X (14944+23328*j)) 5 (12610+19683*j) 2 14 "EOEOE" := by
  have book : Path 44834 5 12610 2 14 "EOEOE" := by unfold Path; decide +kernel
  rw [show X (14944+23328*j) = 44834+69984*j by unfold X; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r490L17 (j : Nat) :
    Path (Y (14944+23328*j)) 5 (37829+59049*j) 1 4 "EEOEE" := by
  have book : Path 403508 5 37829 1 4 "EEOEE" := by unfold Path; decide +kernel
  rw [show Y (14944+23328*j) = 403508+629856*j by unfold Y; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem r490R17 (j : Nat) :
    Path (X (1700322+2654208*j)) 15 (37829+59049*j) 5 45448 "EEEOEEEEOEOEOEO" := by
  have book : Path 5100968 15 37829 5 45448 "EEEOEEEEOEOEOEO" := by unfold Path; decide +kernel
  rw [show X (1700322+2654208*j) = 5100968+7962624*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r490L18 (j : Nat) :
    Path (Y (1700322+2654208*j)) 15 (113483+177147*j) 4 5110 "EOEEEEOOEEEEOEE" := by
  have book : Path 45908714 15 113483 4 5110 "EOEEEEOOEEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (1700322+2654208*j) = 45908714+71663616*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r490R18 (j : Nat) :
    Path (X (125947+196608*j)) 16 (113483+177147*j) 9 138119 "OOEEOEOOEOEOEOEO" := by
  have book : Path 377843 16 113483 9 138119 "OOEEOEOOEOEOEOEO" := by unfold Path; decide +kernel
  rw [show X (125947+196608*j) = 377843+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r490L19 (j : Nat) :
    Path (Y (125947+196608*j)) 16 (467+729*j) 2 11 "OEEOEEEEEEEEEEEE" := by
  have book : Path 3400589 16 467 2 11 "OEEOEEEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (125947+196608*j) = 3400589+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r490R19 (j : Nat) :
    Path (X (736+1152*j)) 7 (467+729*j) 3 106 "EOEOEEO" := by
  have book : Path 2210 7 467 3 106 "EOEOEEO" := by unfold Path; decide +kernel
  rw [show X (736+1152*j) = 2210+3456*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r490L20 (j : Nat) :
    Path (Y (736+1152*j)) 7 (1399+2187*j) 2 44 "EEOEEOE" := by
  have book : Path 19892 7 1399 2 44 "EEOEEOE" := by unfold Path; decide +kernel
  rw [show Y (736+1152*j) = 19892+31104*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r490R20 (j : Nat) :
    Path (X (31416+49152*j)) 14 (1399+2187*j) 5 18466 "EOEEEEEOEOEOOE" := by
  have book : Path 94250 14 1399 5 18466 "EOEEEEEOEOEOOE" := by unfold Path; decide +kernel
  rw [show X (31416+49152*j) = 94250+147456*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r490L21 (j : Nat) :
    Path (Y (31416+49152*j)) 14 (1019060+1594323*j) 9 134924 "EEOOOOOEEEOOOO" := by
  have book : Path 848252 14 1019060 9 134924 "EEOOOOOEEEOOOO" := by unfold Path; decide +kernel
  rw [show Y (31416+49152*j) = 848252+1327104*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r490R21 (j : Nat) :
    Path (X (2544772+3981312*j)) 14 (1019060+1594323*j) 7 25574 "EOOOEOEOEEEEOO" := by
  have book : Path 7634318 14 1019060 7 25574 "EOOOEOEOEEEEOO" := by unfold Path; decide +kernel
  rw [show X (2544772+3981312*j) = 7634318+11943936*j by unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r490L22 (j : Nat) :
    Path (Y (2544772+3981312*j)) 14 (12581+19683*j) 1 512 "EEEEEEEEEOEEEE" := by
  have book : Path 68708864 14 12581 1 512 "EEEEEEEEEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (2544772+3981312*j) = 68708864+107495424*j by unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r490R22 (j : Nat) :
    Path (Y (490+768*j)) 8 (12581+19683*j) 5 986 "EOEOEOOO" := by
  have book : Path 13250 8 12581 5 986 "EOEOEOOO" := by unfold Path; decide +kernel
  rw [show Y (490+768*j) = 13250+20736*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid490_0 (rem : Outside01) (j : Nat) : Transfer (994+1536*j) := by
  rw [show 994+1536*j=34+192*(5+8*j) by omega]
  exact Base0Rank2Partial.transfer34 rem (5+8*j)

private theorem paid490_1 (rem : Outside01) (j : Nat) : Transfer (372+576*j) := by
  refine exterior rem ⟨1, 187+288*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=93+144*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid490_2 (rem : Outside01) (j : Nat) : Transfer (744+1152*j) := by
  refine exterior rem ⟨1, 373+576*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=186+288*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid490_3 (rem : Outside01) (j : Nat) : Transfer (1984+3072*j) := by
  refine exterior rem ⟨1, 993+1536*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=496+768*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid490_4 (rem : Outside01) (j : Nat) : Transfer (7906+12288*j) := by
  rw [show 7906+12288*j=34+192*(41+64*j) by omega]
  exact Base0Rank2Partial.transfer34 rem (41+64*j)

private theorem paid490_5 (rem : Outside01) (j : Nat) : Transfer (15810+24576*j) := by
  rw [show 15810+24576*j=66+96*(164+256*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (164+256*j)

private theorem paid490_6 (rem : Outside01) (j : Nat) : Transfer (5922+9216*j) := by
  rw [show 5922+9216*j=66+96*(61+96*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (61+96*j)

private theorem paid490_7 (rem : Outside01) (j : Nat) : Transfer (31576+49152*j) := by
  refine exterior rem ⟨1, 15789+24576*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=7894+12288*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid490_8 (rem : Outside01) (j : Nat) : Transfer (15778+24576*j) := by
  rw [show 15778+24576*j=34+192*(82+128*j) by omega]
  exact Base0Rank2Partial.transfer34 rem (82+128*j)

private theorem paid490_9 (rem : Outside01) (j : Nat) : Transfer (11833+18432*j) := by
  refine exterior rem ⟨0, 11835+18432*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=2958+4608*j by omega]
    constructor <;> omega

private theorem paid490_10 (rem : Outside01) (j : Nat) : Transfer (17749+27648*j) := by
  refine exterior rem ⟨0, 17751+27648*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=4437+6912*j by omega]
    constructor <;> omega

private theorem paid490_11 (rem : Outside01) (j : Nat) : Transfer (63108+98304*j) := by
  refine exterior rem ⟨1, 31555+49152*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=15777+24576*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid490_12 (rem : Outside01) (j : Nat) : Transfer (738+1152*j) := by
  rw [show 738+1152*j=66+96*(7+12*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (7+12*j)

private theorem paid490_13 (rem : Outside01) (j : Nat) : Transfer (3936+6144*j) := by
  refine exterior rem ⟨1, 1969+3072*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=984+1536*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid490_14 (rem : Outside01) (j : Nat) : Transfer (11808+18432*j) := by
  refine exterior rem ⟨1, 5905+9216*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=2952+4608*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid490_15 (rem : Outside01) (j : Nat) : Transfer (35424+55296*j) := by
  refine exterior rem ⟨1, 17713+27648*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=8856+13824*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid490_16 (rem : Outside01) (j : Nat) : Transfer (14944+23328*j) := by
  refine exterior rem ⟨1, 7473+11664*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=3736+5832*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid490_17 (rem : Outside01) (j : Nat) : Transfer (1700322+2654208*j) := by
  rw [show 1700322+2654208*j=66+96*(17711+27648*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (17711+27648*j)

private theorem paid490_18 (rem : Outside01) (j : Nat) : Transfer (125947+196608*j) := by
  refine exterior rem ⟨0, 125949+196608*j,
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

private theorem paid490_19 (rem : Outside01) (j : Nat) : Transfer (736+1152*j) := by
  refine exterior rem ⟨1, 369+576*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=184+288*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid490_20 (rem : Outside01) (j : Nat) : Transfer (31416+49152*j) := by
  refine exterior rem ⟨1, 15709+24576*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=7854+12288*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid490_21 (rem : Outside01) (j : Nat) : Transfer (2544772+3981312*j) := by
  refine exterior rem ⟨1, 1272387+1990656*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=636193+995328*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

theorem transfer490 (rem : Outside01) (j : Nat) : Transfer (490+768*j) := by
  intro hx
  have h0 := paid490_0 rem j (transport (r490L0 j) (r490R0 j) hx)
  have h1 := paid490_1 rem j (transport (r490L1 j) (r490R1 j) h0)
  have h2 := paid490_2 rem j (transport (r490L2 j) (r490R2 j) h1)
  have h3 := paid490_3 rem j (transport (r490L3 j) (r490R3 j) h2)
  have h4 := paid490_4 rem j (transport (r490L4 j) (r490R4 j) h3)
  have h5 := paid490_5 rem j (transport (r490L5 j) (r490R5 j) h4)
  have h6 := paid490_6 rem j (transport (r490L6 j) (r490R6 j) h5)
  have h7 := paid490_7 rem j (transport (r490L7 j) (r490R7 j) h6)
  have h8 := paid490_8 rem j (transport (r490L8 j) (r490R8 j) h7)
  have h9 := paid490_9 rem j (transport (r490L9 j) (r490R9 j) h8)
  have h10 := paid490_10 rem j (transport (r490L10 j) (r490R10 j) h9)
  have h11 := paid490_11 rem j (transport (r490L11 j) (r490R11 j) h10)
  have h12 := paid490_12 rem j (transport (r490L12 j) (r490R12 j) h11)
  have h13 := paid490_13 rem j (transport (r490L13 j) (r490R13 j) h12)
  have h14 := paid490_14 rem j (transport (r490L14 j) (r490R14 j) h13)
  have h15 := paid490_15 rem j (transport (r490L15 j) (r490R15 j) h14)
  have h16 := paid490_16 rem j (transport (r490L16 j) (r490R16 j) h15)
  have h17 := paid490_17 rem j (transport (r490L17 j) (r490R17 j) h16)
  have h18 := paid490_18 rem j (transport (r490L18 j) (r490R18 j) h17)
  have h19 := paid490_19 rem j (transport (r490L19 j) (r490R19 j) h18)
  have h20 := paid490_20 rem j (transport (r490L20 j) (r490R20 j) h19)
  have h21 := paid490_21 rem j (transport (r490L21 j) (r490R21 j) h20)
  exact transport (r490L22 j) (r490R22 j) h21

-- Supplement 1, progression 90+1152*j.

theorem r90L0 (j : Nat) :
    Path (X (90+1152*j)) 7 (20+243*j) 2 112 "EEEEOEO" := by
  have book : Path 272 7 20 2 112 "EEEEOEO" := by unfold Path; decide +kernel
  rw [show X (90+1152*j) = 272+3456*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r90R0 (j : Nat) :
    Path (X (738+9216*j)) 10 (20+243*j) 2 536 "EEEOEEEEEO" := by
  have book : Path 2216 10 20 2 536 "EEEOEEEEEO" := by unfold Path; decide +kernel
  rw [show X (738+9216*j) = 2216+27648*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r90L1 (j : Nat) :
    Path (Y (738+9216*j)) 10 (1579+19683*j) 4 1270 "EOEEEEOOOE" := by
  have book : Path 19946 10 1579 4 1270 "EOEEEEOOOE" := by unfold Path; decide +kernel
  rw [show Y (738+9216*j) = 19946+248832*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r90R1 (j : Nat) :
    Path (X (276+3456*j)) 7 (1579+19683*j) 5 422 "EOOOOOE" := by
  have book : Path 830 7 1579 5 422 "EOOOOOE" := by unfold Path; decide +kernel
  rw [show X (276+3456*j) = 830+10368*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r90L2 (j : Nat) :
    Path (Y (276+3456*j)) 7 (526+6561*j) 2 80 "EEEEOOE" := by
  have book : Path 7472 7 526 2 80 "EEEEOOE" := by unfold Path; decide +kernel
  rw [show Y (276+3456*j) = 7472+93312*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r90R2 (j : Nat) :
    Path (X (103+1296*j)) 4 (526+6561*j) 3 19 "OOOE" := by
  have book : Path 311 4 526 3 19 "OOOE" := by unfold Path; decide +kernel
  rw [show X (103+1296*j) = 311+3888*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r90L3 (j : Nat) :
    Path (Y (103+1296*j)) 4 (1576+19683*j) 2 7 "OEOE" := by
  have book : Path 2801 4 1576 2 7 "OEOE" := by unfold Path; decide +kernel
  rw [show Y (103+1296*j) = 2801+34992*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r90R3 (j : Nat) :
    Path (X (17698+221184*j)) 13 (1576+19683*j) 5 8264 "EEEOEEOEOOEOE" := by
  have book : Path 53096 13 1576 5 8264 "EEEOEEOEOOEOE" := by unfold Path; decide +kernel
  rw [show X (17698+221184*j) = 53096+663552*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r90L4 (j : Nat) :
    Path (Y (17698+221184*j)) 13 (175+2187*j) 1 2 "EOEEEEEEEEEEE" := by
  have book : Path 477866 13 175 1 2 "EOEEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (17698+221184*j) = 477866+5971968*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r90R4 (j : Nat) :
    Path (X (1954+24576*j)) 13 (175+2187*j) 5 8648 "EEEOEEOOEEOOE" := by
  have book : Path 5864 13 175 5 8648 "EEEOEEOOEEOOE" := by unfold Path; decide +kernel
  rw [show X (1954+24576*j) = 5864+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r90L5 (j : Nat) :
    Path (Y (1954+24576*j)) 13 (58+729*j) 2 134 "EOEEEEEOEEEEE" := by
  have book : Path 52778 13 58 2 134 "EOEEEEEOEEEEE" := by unfold Path; decide +kernel
  rw [show Y (1954+24576*j) = 52778+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r90R5 (j : Nat) :
    Path (X (546+6912*j)) 8 (58+729*j) 2 88 "EEEOEEOE" := by
  have book : Path 1640 8 58 2 88 "EEEOEEOE" := by unfold Path; decide +kernel
  rw [show X (546+6912*j) = 1640+20736*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r90L6 (j : Nat) :
    Path (Y (546+6912*j)) 8 (173+2187*j) 1 2 "EOEEEEEE" := by
  have book : Path 14762 8 173 1 2 "EOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (546+6912*j) = 14762+186624*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r90R6 (j : Nat) :
    Path (X (544+6912*j)) 8 (173+2187*j) 3 170 "EOEOEEEO" := by
  have book : Path 1634 8 173 3 170 "EOEOEEEO" := by unfold Path; decide +kernel
  rw [show X (544+6912*j) = 1634+20736*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r90L7 (j : Nat) :
    Path (Y (544+6912*j)) 8 (1552+19683*j) 3 196 "EEOEEOOE" := by
  have book : Path 14708 8 1552 3 196 "EEOEEOOE" := by unfold Path; decide +kernel
  rw [show Y (544+6912*j) = 14708+186624*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r90R7 (j : Nat) :
    Path (Y (90+1152*j)) 7 (1552+19683*j) 4 206 "EOEOOOE" := by
  have book : Path 2450 7 1552 4 206 "EOEOOOE" := by unfold Path; decide +kernel
  rw [show Y (90+1152*j) = 2450+31104*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid90_0 (rem : Outside01) (j : Nat) : Transfer (738+9216*j) := by
  rw [show 738+9216*j=66+96*(7+96*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (7+96*j)

private theorem paid90_1 (rem : Outside01) (j : Nat) : Transfer (276+3456*j) := by
  refine exterior rem ⟨1, 139+1728*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=69+864*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid90_2 (rem : Outside01) (j : Nat) : Transfer (103+1296*j) := by
  refine exterior rem ⟨0, 105+1296*j,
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

private theorem paid90_3 (rem : Outside01) (j : Nat) : Transfer (17698+221184*j) := by
  rw [show 17698+221184*j=34+192*(92+1152*j) by omega]
  exact Base0Rank2Partial.transfer34 rem (92+1152*j)

private theorem paid90_4 (rem : Outside01) (j : Nat) : Transfer (1954+24576*j) := by
  rw [show 1954+24576*j=34+192*(10+128*j) by omega]
  exact Base0Rank2Partial.transfer34 rem (10+128*j)

private theorem paid90_5 (rem : Outside01) (j : Nat) : Transfer (546+6912*j) := by
  rw [show 546+6912*j=66+96*(5+72*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (5+72*j)

private theorem paid90_6 (rem : Outside01) (j : Nat) : Transfer (544+6912*j) := by
  refine exterior rem ⟨1, 273+3456*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=136+1728*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

theorem transfer90 (rem : Outside01) (j : Nat) : Transfer (90+1152*j) := by
  intro hx
  have h0 := paid90_0 rem j (transport (r90L0 j) (r90R0 j) hx)
  have h1 := paid90_1 rem j (transport (r90L1 j) (r90R1 j) h0)
  have h2 := paid90_2 rem j (transport (r90L2 j) (r90R2 j) h1)
  have h3 := paid90_3 rem j (transport (r90L3 j) (r90R3 j) h2)
  have h4 := paid90_4 rem j (transport (r90L4 j) (r90R4 j) h3)
  have h5 := paid90_5 rem j (transport (r90L5 j) (r90R5 j) h4)
  have h6 := paid90_6 rem j (transport (r90L6 j) (r90R6 j) h5)
  exact transport (r90L7 j) (r90R7 j) h6

-- Supplement 1, progression 186+1152*j.

theorem r186L0 (j : Nat) :
    Path (X (186+1152*j)) 7 (40+243*j) 2 80 "EEEEOOE" := by
  have book : Path 560 7 40 2 80 "EEEEOOE" := by unfold Path; decide +kernel
  rw [show X (186+1152*j) = 560+3456*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r186R0 (j : Nat) :
    Path (X (1506+9216*j)) 10 (40+243*j) 2 280 "EEEOEEEEOE" := by
  have book : Path 4520 10 40 2 280 "EEEOEEEEOE" := by unfold Path; decide +kernel
  rw [show X (1506+9216*j) = 4520+27648*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r186L1 (j : Nat) :
    Path (Y (1506+9216*j)) 10 (1073+6561*j) 3 338 "EOEEEEOOEE" := by
  have book : Path 40682 10 1073 3 338 "EOEEEEOOEE" := by unfold Path; decide +kernel
  rw [show Y (1506+9216*j) = 40682+248832*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r186R1 (j : Nat) :
    Path (X (16056+98304*j)) 15 (1073+6561*j) 6 44134 "EOEEEEEOEOOOOEE" := by
  have book : Path 48170 15 1073 6 44134 "EOEEEEEOEOOOOEE" := by unfold Path; decide +kernel
  rw [show X (16056+98304*j) = 48170+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r186L2 (j : Nat) :
    Path (Y (16056+98304*j)) 15 (3215+19683*j) 5 844 "EEOOOOOEEEEEEEE" := by
  have book : Path 433532 15 3215 5 844 "EEOOOOOEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (16056+98304*j) = 433532+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r186R2 (j : Nat) :
    Path (X (4011+24576*j)) 13 (3215+19683*j) 7 16735 "OOEEEOEOOEOEO" := by
  have book : Path 12035 13 3215 7 16735 "OOEEEOEOOEOEO" := by unfold Path; decide +kernel
  rw [show X (4011+24576*j) = 12035+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r186L3 (j : Nat) :
    Path (Y (4011+24576*j)) 13 (28919+177147*j) 7 15169 "OEEOOEOEOEOEO" := by
  have book : Path 108317 13 28919 7 15169 "OEEOOEOEOEOEO" := by unfold Path; decide +kernel
  rw [show Y (4011+24576*j) = 108317+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r186R3 (j : Nat) :
    Path (X (18052+110592*j)) 12 (28919+177147*j) 7 8678 "EOOOEOEOEOEO" := by
  have book : Path 54158 12 28919 7 8678 "EOOOEOEOEOEO" := by unfold Path; decide +kernel
  rw [show X (18052+110592*j) = 54158+331776*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r186L4 (j : Nat) :
    Path (Y (18052+110592*j)) 12 (119+729*j) 0 0 "EEEEEEEEEEEE" := by
  have book : Path 487424 12 119 0 0 "EEEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (18052+110592*j) = 487424+2985984*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r186R4 (j : Nat) :
    Path (X (1122+6912*j)) 8 (119+729*j) 2 152 "EEEOEEEO" := by
  have book : Path 3368 8 119 2 152 "EEEOEEEO" := by unfold Path; decide +kernel
  rw [show X (1122+6912*j) = 3368+20736*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r186L5 (j : Nat) :
    Path (Y (1122+6912*j)) 8 (1066+6561*j) 2 70 "EOEEEEOE" := by
  have book : Path 30314 8 1066 2 70 "EOEEEEOE" := by unfold Path; decide +kernel
  rw [show Y (1122+6912*j) = 30314+186624*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r186R5 (j : Nat) :
    Path (X (1992+12288*j)) 12 (1066+6561*j) 6 8374 "EOEEOEOEOOOE" := by
  have book : Path 5978 12 1066 6 8374 "EOEEOEOEOOOE" := by unfold Path; decide +kernel
  rw [show X (1992+12288*j) = 5978+36864*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r186L6 (j : Nat) :
    Path (Y (1992+12288*j)) 12 (9578+59049*j) 6 8372 "EEOOEOEEOOEO" := by
  have book : Path 53804 12 9578 6 8372 "EEOOEOEEOOEO" := by unfold Path; decide +kernel
  rw [show Y (1992+12288*j) = 53804+331776*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r186R6 (j : Nat) :
    Path (X (95650+589824*j)) 16 (9578+59049*j) 7 139784 "EEEOEEOOEOEEOOEO" := by
  have book : Path 286952 16 9578 7 139784 "EEEOEEOOEOEEOOEO" := by unfold Path; decide +kernel
  rw [show X (95650+589824*j) = 286952+1769472*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r186L7 (j : Nat) :
    Path (Y (95650+589824*j)) 16 (1064+6561*j) 3 914 "EOEEEEEOEOEEEEEE" := by
  have book : Path 2582570 16 1064 3 914 "EOEEEEEOEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (95650+589824*j) = 2582570+15925248*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r186R7 (j : Nat) :
    Path (Y (186+1152*j)) 7 (1064+6561*j) 3 58 "EOEOOEE" := by
  have book : Path 5042 7 1064 3 58 "EOEOOEE" := by unfold Path; decide +kernel
  rw [show Y (186+1152*j) = 5042+31104*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid186_0 (rem : Outside01) (j : Nat) : Transfer (1506+9216*j) := by
  rw [show 1506+9216*j=66+96*(15+96*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (15+96*j)

private theorem paid186_1 (rem : Outside01) (j : Nat) : Transfer (16056+98304*j) := by
  refine exterior rem ⟨1, 8029+49152*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=4014+24576*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid186_2 (rem : Outside01) (j : Nat) : Transfer (4011+24576*j) := by
  refine exterior rem ⟨0, 4013+24576*j,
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

private theorem paid186_3 (rem : Outside01) (j : Nat) : Transfer (18052+110592*j) := by
  refine exterior rem ⟨1, 9027+55296*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=4513+27648*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid186_4 (rem : Outside01) (j : Nat) : Transfer (1122+6912*j) := by
  rw [show 1122+6912*j=66+96*(11+72*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (11+72*j)

private theorem paid186_5 (rem : Outside01) (j : Nat) : Transfer (1992+12288*j) := by
  refine exterior rem ⟨1, 997+6144*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=498+3072*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid186_6 (rem : Outside01) (j : Nat) : Transfer (95650+589824*j) := by
  rw [show 95650+589824*j=34+192*(498+3072*j) by omega]
  exact Base0Rank2Partial.transfer34 rem (498+3072*j)

theorem transfer186 (rem : Outside01) (j : Nat) : Transfer (186+1152*j) := by
  intro hx
  have h0 := paid186_0 rem j (transport (r186L0 j) (r186R0 j) hx)
  have h1 := paid186_1 rem j (transport (r186L1 j) (r186R1 j) h0)
  have h2 := paid186_2 rem j (transport (r186L2 j) (r186R2 j) h1)
  have h3 := paid186_3 rem j (transport (r186L3 j) (r186R3 j) h2)
  have h4 := paid186_4 rem j (transport (r186L4 j) (r186R4 j) h3)
  have h5 := paid186_5 rem j (transport (r186L5 j) (r186R5 j) h4)
  have h6 := paid186_6 rem j (transport (r186L6 j) (r186R6 j) h5)
  exact transport (r186L7 j) (r186R7 j) h6

-- Supplement 1, progression 282+1152*j.

theorem r282L0 (j : Nat) :
    Path (X (282+1152*j)) 7 (20+81*j) 1 16 "EEEEOEE" := by
  have book : Path 848 7 20 1 16 "EEEEOEE" := by unfold Path; decide +kernel
  rw [show X (282+1152*j) = 848+3456*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r282R0 (j : Nat) :
    Path (X (1506+6144*j)) 11 (20+81*j) 2 280 "EEEOEEEEOEE" := by
  have book : Path 4520 11 20 2 280 "EEEOEEEEOEE" := by unfold Path; decide +kernel
  rw [show X (1506+6144*j) = 4520+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r282L1 (j : Nat) :
    Path (Y (1506+6144*j)) 11 (1610+6561*j) 4 2038 "EOEEEEOOEEO" := by
  have book : Path 40682 11 1610 4 2038 "EOEEEEOOEEO" := by unfold Path; decide +kernel
  rw [show Y (1506+6144*j) = 40682+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r282R1 (j : Nat) :
    Path (X (1128+4608*j)) 9 (1610+6561*j) 5 1522 "EOEEOOEOO" := by
  have book : Path 3386 9 1610 5 1522 "EOEEOOEOO" := by unfold Path; decide +kernel
  rw [show X (1128+4608*j) = 3386+13824*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r282L2 (j : Nat) :
    Path (Y (1128+4608*j)) 9 (4823+19683*j) 4 820 "EEOOEEEOO" := by
  have book : Path 30476 9 4823 4 820 "EEOOEEEOO" := by unfold Path; decide +kernel
  rw [show Y (1128+4608*j) = 30476+124416*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r282R2 (j : Nat) :
    Path (X (2256+9216*j)) 10 (4823+19683*j) 6 3422 "EOEOOEOEOO" := by
  have book : Path 6770 10 4823 6 3422 "EOEOOEOEOO" := by unfold Path; decide +kernel
  rw [show X (2256+9216*j) = 6770+27648*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r282L3 (j : Nat) :
    Path (Y (2256+9216*j)) 10 (14462+59049*j) 5 2612 "EEOEOEOEOO" := by
  have book : Path 60932 10 14462 5 2612 "EEOEOEOEOO" := by unfold Path; decide +kernel
  rw [show Y (2256+9216*j) = 60932+248832*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r282R3 (j : Nat) :
    Path (X (36108+147456*j)) 14 (14462+59049*j) 7 36446 "EOOEEOOEEEOEOO" := by
  have book : Path 108326 14 14462 7 36446 "EOOEEOOEEEOEOO" := by unfold Path; decide +kernel
  rw [show X (36108+147456*j) = 108326+442368*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r282L4 (j : Nat) :
    Path (Y (36108+147456*j)) 14 (4820+19683*j) 4 1064 "EEEOOEOEEOEEEE" := by
  have book : Path 974936 14 4820 4 1064 "EEEOOEOEEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (36108+147456*j) = 974936+3981312*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r282R4 (j : Nat) :
    Path (X (11424+46656*j)) 6 (4820+19683*j) 2 14 "EOEOEE" := by
  have book : Path 34274 6 4820 2 14 "EOEOEE" := by unfold Path; decide +kernel
  rw [show X (11424+46656*j) = 34274+139968*j by unfold X; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r282L5 (j : Nat) :
    Path (Y (11424+46656*j)) 6 (43379+177147*j) 2 44 "EEOEEO" := by
  have book : Path 308468 6 43379 2 44 "EEOEEO" := by unfold Path; decide +kernel
  rw [show Y (11424+46656*j) = 308468+1259712*j by unfold Y; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem r282R5 (j : Nat) :
    Path (X (18052+73728*j)) 13 (43379+177147*j) 8 30130 "EOOOEOEOEOEOO" := by
  have book : Path 54158 13 43379 8 30130 "EOOOEOEOEOEOO" := by unfold Path; decide +kernel
  rw [show X (18052+73728*j) = 54158+221184*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r282L6 (j : Nat) :
    Path (Y (18052+73728*j)) 13 (179+729*j) 1 4096 "EEEEEEEEEEEEO" := by
  have book : Path 487424 13 179 1 4096 "EEEEEEEEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (18052+73728*j) = 487424+1990656*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r282R6 (j : Nat) :
    Path (X (1696+6912*j)) 8 (179+729*j) 2 14 "EOEOEEEE" := by
  have book : Path 5090 8 179 2 14 "EOEOEEEE" := by unfold Path; decide +kernel
  rw [show X (1696+6912*j) = 5090+20736*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r282L7 (j : Nat) :
    Path (Y (1696+6912*j)) 8 (14498+59049*j) 4 716 "EEOEEOOO" := by
  have book : Path 45812 8 14498 4 716 "EEOEEOOO" := by unfold Path; decide +kernel
  rw [show Y (1696+6912*j) = 45812+186624*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r282R7 (j : Nat) :
    Path (Y (282+1152*j)) 7 (14498+59049*j) 5 682 "EOEOOOO" := by
  have book : Path 7634 7 14498 5 682 "EOEOOOO" := by unfold Path; decide +kernel
  rw [show Y (282+1152*j) = 7634+31104*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid282_0 (rem : Outside01) (j : Nat) : Transfer (1506+6144*j) := by
  rw [show 1506+6144*j=66+96*(15+64*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (15+64*j)

private theorem paid282_1 (rem : Outside01) (j : Nat) : Transfer (1128+4608*j) := by
  refine exterior rem ⟨1, 565+2304*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=282+1152*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid282_2 (rem : Outside01) (j : Nat) : Transfer (2256+9216*j) := by
  refine exterior rem ⟨1, 1129+4608*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=564+2304*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid282_3 (rem : Outside01) (j : Nat) : Transfer (36108+147456*j) := by
  refine exterior rem ⟨1, 18055+73728*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=9027+36864*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid282_4 (rem : Outside01) (j : Nat) : Transfer (11424+46656*j) := by
  refine exterior rem ⟨1, 5713+23328*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=2856+11664*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid282_5 (rem : Outside01) (j : Nat) : Transfer (18052+73728*j) := by
  refine exterior rem ⟨1, 9027+36864*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=4513+18432*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid282_6 (rem : Outside01) (j : Nat) : Transfer (1696+6912*j) := by
  refine exterior rem ⟨1, 849+3456*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=424+1728*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

theorem transfer282 (rem : Outside01) (j : Nat) : Transfer (282+1152*j) := by
  intro hx
  have h0 := paid282_0 rem j (transport (r282L0 j) (r282R0 j) hx)
  have h1 := paid282_1 rem j (transport (r282L1 j) (r282R1 j) h0)
  have h2 := paid282_2 rem j (transport (r282L2 j) (r282R2 j) h1)
  have h3 := paid282_3 rem j (transport (r282L3 j) (r282R3 j) h2)
  have h4 := paid282_4 rem j (transport (r282L4 j) (r282R4 j) h3)
  have h5 := paid282_5 rem j (transport (r282L5 j) (r282R5 j) h4)
  have h6 := paid282_6 rem j (transport (r282L6 j) (r282R6 j) h5)
  exact transport (r282L7 j) (r282R7 j) h6

-- Supplement 1, progression 474+1152*j.

theorem r474L0 (j : Nat) :
    Path (X (474+1152*j)) 7 (101+243*j) 2 112 "EEEEOEO" := by
  have book : Path 1424 7 101 2 112 "EEEEOEO" := by unfold Path; decide +kernel
  rw [show X (474+1152*j) = 1424+3456*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r474R0 (j : Nat) :
    Path (X (3810+9216*j)) 10 (101+243*j) 2 536 "EEEOEEEEEO" := by
  have book : Path 11432 10 101 2 536 "EEEOEEEEEO" := by unfold Path; decide +kernel
  rw [show X (3810+9216*j) = 11432+27648*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r474L1 (j : Nat) :
    Path (Y (3810+9216*j)) 10 (8140+19683*j) 4 1270 "EOEEEEOOOE" := by
  have book : Path 102890 10 8140 4 1270 "EOEEEEOOOE" := by unfold Path; decide +kernel
  rw [show Y (3810+9216*j) = 102890+248832*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r474R1 (j : Nat) :
    Path (X (2539+6144*j)) 11 (8140+19683*j) 7 7967 "OOEEEOOOOOE" := by
  have book : Path 7619 11 8140 7 7967 "OOEEEOOOOOE" := by unfold Path; decide +kernel
  rw [show X (2539+6144*j) = 7619+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r474L2 (j : Nat) :
    Path (Y (2539+6144*j)) 11 (8137+19683*j) 5 1337 "OEEOOEEOEOE" := by
  have book : Path 68573 11 8137 5 1337 "OEEOOEEOEOE" := by unfold Path; decide +kernel
  rw [show Y (2539+6144*j) = 68573+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r474R2 (j : Nat) :
    Path (X (91426+221184*j)) 13 (8137+19683*j) 5 8264 "EEEOEEOEOOEOE" := by
  have book : Path 274280 13 8137 5 8264 "EEEOEEOEOOEOE" := by unfold Path; decide +kernel
  rw [show X (91426+221184*j) = 274280+663552*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r474L3 (j : Nat) :
    Path (Y (91426+221184*j)) 13 (904+2187*j) 1 2 "EOEEEEEEEEEEE" := by
  have book : Path 2468522 13 904 1 2 "EOEEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (91426+221184*j) = 2468522+5971968*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r474R3 (j : Nat) :
    Path (X (2536+6144*j)) 11 (904+2187*j) 5 2162 "EOEEOOEEOOE" := by
  have book : Path 7610 11 904 5 2162 "EOEEOOEEOOE" := by unfold Path; decide +kernel
  rw [show X (2536+6144*j) = 7610+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r474L4 (j : Nat) :
    Path (Y (2536+6144*j)) 11 (301+729*j) 2 20 "EEOOEEEEEEE" := by
  have book : Path 68492 11 301 2 20 "EEOOEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (2536+6144*j) = 68492+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r474R4 (j : Nat) :
    Path (X (2850+6912*j)) 8 (301+729*j) 2 88 "EEEOEEOE" := by
  have book : Path 8552 8 301 2 88 "EEEOEEOE" := by unfold Path; decide +kernel
  rw [show X (2850+6912*j) = 8552+20736*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r474L5 (j : Nat) :
    Path (Y (2850+6912*j)) 8 (902+2187*j) 1 2 "EOEEEEEE" := by
  have book : Path 76970 8 902 1 2 "EOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (2850+6912*j) = 76970+186624*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r474R5 (j : Nat) :
    Path (X (2848+6912*j)) 8 (902+2187*j) 3 170 "EOEOEEEO" := by
  have book : Path 8546 8 902 3 170 "EOEOEEEO" := by unfold Path; decide +kernel
  rw [show X (2848+6912*j) = 8546+20736*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r474L6 (j : Nat) :
    Path (Y (2848+6912*j)) 8 (8113+19683*j) 3 196 "EEOEEOOE" := by
  have book : Path 76916 8 8113 3 196 "EEOEEOOE" := by unfold Path; decide +kernel
  rw [show Y (2848+6912*j) = 76916+186624*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r474R6 (j : Nat) :
    Path (Y (474+1152*j)) 7 (8113+19683*j) 4 206 "EOEOOOE" := by
  have book : Path 12818 7 8113 4 206 "EOEOOOE" := by unfold Path; decide +kernel
  rw [show Y (474+1152*j) = 12818+31104*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid474_0 (rem : Outside01) (j : Nat) : Transfer (3810+9216*j) := by
  rw [show 3810+9216*j=66+96*(39+96*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (39+96*j)

private theorem paid474_1 (rem : Outside01) (j : Nat) : Transfer (2539+6144*j) := by
  refine exterior rem ⟨0, 2541+6144*j,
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

private theorem paid474_2 (rem : Outside01) (j : Nat) : Transfer (91426+221184*j) := by
  rw [show 91426+221184*j=34+192*(476+1152*j) by omega]
  exact Base0Rank2Partial.transfer34 rem (476+1152*j)

private theorem paid474_3 (rem : Outside01) (j : Nat) : Transfer (2536+6144*j) := by
  refine exterior rem ⟨1, 1269+3072*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=634+1536*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid474_4 (rem : Outside01) (j : Nat) : Transfer (2850+6912*j) := by
  rw [show 2850+6912*j=66+96*(29+72*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (29+72*j)

private theorem paid474_5 (rem : Outside01) (j : Nat) : Transfer (2848+6912*j) := by
  refine exterior rem ⟨1, 1425+3456*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=712+1728*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

theorem transfer474 (rem : Outside01) (j : Nat) : Transfer (474+1152*j) := by
  intro hx
  have h0 := paid474_0 rem j (transport (r474L0 j) (r474R0 j) hx)
  have h1 := paid474_1 rem j (transport (r474L1 j) (r474R1 j) h0)
  have h2 := paid474_2 rem j (transport (r474L2 j) (r474R2 j) h1)
  have h3 := paid474_3 rem j (transport (r474L3 j) (r474R3 j) h2)
  have h4 := paid474_4 rem j (transport (r474L4 j) (r474R4 j) h3)
  have h5 := paid474_5 rem j (transport (r474L5 j) (r474R5 j) h4)
  exact transport (r474L6 j) (r474R6 j) h5

-- Supplement 1, progression 570+1152*j.

theorem r570L0 (j : Nat) :
    Path (X (570+1152*j)) 7 (121+243*j) 2 80 "EEEEOOE" := by
  have book : Path 1712 7 121 2 80 "EEEEOOE" := by unfold Path; decide +kernel
  rw [show X (570+1152*j) = 1712+3456*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r570R0 (j : Nat) :
    Path (X (4578+9216*j)) 10 (121+243*j) 2 280 "EEEOEEEEOE" := by
  have book : Path 13736 10 121 2 280 "EEEOEEEEOE" := by unfold Path; decide +kernel
  rw [show X (4578+9216*j) = 13736+27648*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r570L1 (j : Nat) :
    Path (Y (4578+9216*j)) 10 (3260+6561*j) 3 338 "EOEEEEOOEE" := by
  have book : Path 123626 10 3260 3 338 "EOEEEEOOEE" := by unfold Path; decide +kernel
  rw [show Y (4578+9216*j) = 123626+248832*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r570R1 (j : Nat) :
    Path (X (3432+6912*j)) 8 (3260+6561*j) 4 422 "EOEEOOEO" := by
  have book : Path 10298 8 3260 4 422 "EOEEOOEO" := by unfold Path; decide +kernel
  rw [show X (3432+6912*j) = 10298+20736*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r570L2 (j : Nat) :
    Path (Y (3432+6912*j)) 8 (9776+19683*j) 3 188 "EEOOEEEO" := by
  have book : Path 92684 8 9776 3 188 "EEOOEEEO" := by unfold Path; decide +kernel
  rw [show Y (3432+6912*j) = 92684+186624*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r570R2 (j : Nat) :
    Path (X (97632+196608*j)) 16 (9776+19683*j) 7 112010 "EOEOEEOEEEOOEOEO" := by
  have book : Path 292898 16 9776 7 112010 "EOEOEEOEEEOOEOEO" := by unfold Path; decide +kernel
  rw [show X (97632+196608*j) = 292898+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r570L3 (j : Nat) :
    Path (Y (97632+196608*j)) 16 (29324+59049*j) 6 72428 "EEOEEOEEOOEEEOEO" := by
  have book : Path 2636084 16 29324 6 72428 "EEOEEOEEOOEEEOEO" := by unfold Path; decide +kernel
  rw [show Y (97632+196608*j) = 2636084+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r570R3 (j : Nat) :
    Path (X (109836+221184*j)) 13 (29324+59049*j) 6 9418 "EOOEEOOEEEOEO" := by
  have book : Path 329510 13 29324 6 9418 "EOOEEOOEEEOEO" := by unfold Path; decide +kernel
  rw [show X (109836+221184*j) = 329510+663552*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r570L4 (j : Nat) :
    Path (Y (109836+221184*j)) 13 (29323+59049*j) 4 1064 "EEEOOEOEEOEEE" := by
  have book : Path 2965592 13 29323 4 1064 "EEEOOEOEEOEEE" := by unfold Path; decide +kernel
  rw [show Y (109836+221184*j) = 2965592+5971968*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r570R4 (j : Nat) :
    Path (X (34752+69984*j)) 5 (29323+59049*j) 2 14 "EOEOE" := by
  have book : Path 104258 5 29323 2 14 "EOEOE" := by unfold Path; decide +kernel
  rw [show X (34752+69984*j) = 104258+209952*j by unfold X; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r570L5 (j : Nat) :
    Path (Y (34752+69984*j)) 5 (87968+177147*j) 1 4 "EEOEE" := by
  have book : Path 938324 5 87968 1 4 "EEOEE" := by unfold Path; decide +kernel
  rw [show Y (34752+69984*j) = 938324+1889568*j by unfold Y; omega]
  exact liftAffine (z:=59049) book (by decide) (by decide) j

theorem r570R5 (j : Nat) :
    Path (X (54916+110592*j)) 12 (87968+177147*j) 7 8678 "EOOOEOEOEOEO" := by
  have book : Path 164750 12 87968 7 8678 "EOOOEOEOEOEO" := by unfold Path; decide +kernel
  rw [show X (54916+110592*j) = 164750+331776*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r570L6 (j : Nat) :
    Path (Y (54916+110592*j)) 12 (362+729*j) 0 0 "EEEEEEEEEEEE" := by
  have book : Path 1482752 12 362 0 0 "EEEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (54916+110592*j) = 1482752+2985984*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r570R6 (j : Nat) :
    Path (X (3426+6912*j)) 8 (362+729*j) 2 152 "EEEOEEEO" := by
  have book : Path 10280 8 362 2 152 "EEEOEEEO" := by unfold Path; decide +kernel
  rw [show X (3426+6912*j) = 10280+20736*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r570L7 (j : Nat) :
    Path (Y (3426+6912*j)) 8 (3253+6561*j) 2 70 "EOEEEEOE" := by
  have book : Path 92522 8 3253 2 70 "EOEEEEOE" := by unfold Path; decide +kernel
  rw [show Y (3426+6912*j) = 92522+186624*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r570R7 (j : Nat) :
    Path (X (24354+49152*j)) 14 (3253+6561*j) 6 33496 "EEEOEEOEOEOOOE" := by
  have book : Path 73064 14 3253 6 33496 "EEEOEEOEOEOOOE" := by unfold Path; decide +kernel
  rw [show X (24354+49152*j) = 73064+147456*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r570L8 (j : Nat) :
    Path (Y (24354+49152*j)) 14 (1084+2187*j) 3 5650 "EOEEEEEEEOEEOE" := by
  have book : Path 657578 14 1084 3 5650 "EOEEEEEEEOEEOE" := by unfold Path; decide +kernel
  rw [show Y (24354+49152*j) = 657578+1327104*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r570R8 (j : Nat) :
    Path (X (3424+6912*j)) 8 (1084+2187*j) 3 106 "EOEOEEOE" := by
  have book : Path 10274 8 1084 3 106 "EOEOEEOE" := by unfold Path; decide +kernel
  rw [show X (3424+6912*j) = 10274+20736*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r570L9 (j : Nat) :
    Path (Y (3424+6912*j)) 8 (3251+6561*j) 2 44 "EEOEEOEE" := by
  have book : Path 92468 8 3251 2 44 "EEOEEOEE" := by unfold Path; decide +kernel
  rw [show Y (3424+6912*j) = 92468+186624*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r570R9 (j : Nat) :
    Path (Y (570+1152*j)) 7 (3251+6561*j) 3 58 "EOEOOEE" := by
  have book : Path 15410 7 3251 3 58 "EOEOOEE" := by unfold Path; decide +kernel
  rw [show Y (570+1152*j) = 15410+31104*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid570_0 (rem : Outside01) (j : Nat) : Transfer (4578+9216*j) := by
  rw [show 4578+9216*j=66+96*(47+96*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (47+96*j)

private theorem paid570_1 (rem : Outside01) (j : Nat) : Transfer (3432+6912*j) := by
  refine exterior rem ⟨1, 1717+3456*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=858+1728*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid570_2 (rem : Outside01) (j : Nat) : Transfer (97632+196608*j) := by
  refine exterior rem ⟨1, 48817+98304*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=24408+49152*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid570_3 (rem : Outside01) (j : Nat) : Transfer (109836+221184*j) := by
  refine exterior rem ⟨1, 54919+110592*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=27459+55296*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid570_4 (rem : Outside01) (j : Nat) : Transfer (34752+69984*j) := by
  refine exterior rem ⟨1, 17377+34992*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=8688+17496*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid570_5 (rem : Outside01) (j : Nat) : Transfer (54916+110592*j) := by
  refine exterior rem ⟨1, 27459+55296*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=13729+27648*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid570_6 (rem : Outside01) (j : Nat) : Transfer (3426+6912*j) := by
  rw [show 3426+6912*j=66+96*(35+72*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (35+72*j)

private theorem paid570_7 (rem : Outside01) (j : Nat) : Transfer (24354+49152*j) := by
  rw [show 24354+49152*j=66+96*(253+512*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (253+512*j)

private theorem paid570_8 (rem : Outside01) (j : Nat) : Transfer (3424+6912*j) := by
  refine exterior rem ⟨1, 1713+3456*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=856+1728*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

theorem transfer570 (rem : Outside01) (j : Nat) : Transfer (570+1152*j) := by
  intro hx
  have h0 := paid570_0 rem j (transport (r570L0 j) (r570R0 j) hx)
  have h1 := paid570_1 rem j (transport (r570L1 j) (r570R1 j) h0)
  have h2 := paid570_2 rem j (transport (r570L2 j) (r570R2 j) h1)
  have h3 := paid570_3 rem j (transport (r570L3 j) (r570R3 j) h2)
  have h4 := paid570_4 rem j (transport (r570L4 j) (r570R4 j) h3)
  have h5 := paid570_5 rem j (transport (r570L5 j) (r570R5 j) h4)
  have h6 := paid570_6 rem j (transport (r570L6 j) (r570R6 j) h5)
  have h7 := paid570_7 rem j (transport (r570L7 j) (r570R7 j) h6)
  have h8 := paid570_8 rem j (transport (r570L8 j) (r570R8 j) h7)
  exact transport (r570L9 j) (r570R9 j) h8

-- Supplement 1, progression 666+1152*j.

theorem r666L0 (j : Nat) :
    Path (X (666+1152*j)) 7 (47+81*j) 1 16 "EEEEOEE" := by
  have book : Path 2000 7 47 1 16 "EEEEOEE" := by unfold Path; decide +kernel
  rw [show X (666+1152*j) = 2000+3456*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r666R0 (j : Nat) :
    Path (X (27+48*j)) 4 (47+81*j) 2 5 "OOEE" := by
  have book : Path 83 4 47 2 5 "OOEE" := by unfold Path; decide +kernel
  rw [show X (27+48*j) = 83+144*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r666L1 (j : Nat) :
    Path (Y (27+48*j)) 4 (422+729*j) 2 11 "OEEO" := by
  have book : Path 749 4 422 2 11 "OEEO" := by unfold Path; decide +kernel
  rw [show Y (27+48*j) = 749+1296*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r666R1 (j : Nat) :
    Path (X (4000+6912*j)) 8 (422+729*j) 2 14 "EOEOEEEE" := by
  have book : Path 12002 8 422 2 14 "EOEOEEEE" := by unfold Path; decide +kernel
  rw [show X (4000+6912*j) = 12002+20736*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r666L2 (j : Nat) :
    Path (Y (4000+6912*j)) 8 (34181+59049*j) 4 716 "EEOEEOOO" := by
  have book : Path 108020 8 34181 4 716 "EEOEEOOO" := by unfold Path; decide +kernel
  rw [show Y (4000+6912*j) = 108020+186624*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r666R2 (j : Nat) :
    Path (Y (666+1152*j)) 7 (34181+59049*j) 5 682 "EOEOOOO" := by
  have book : Path 18002 7 34181 5 682 "EOEOOOO" := by unfold Path; decide +kernel
  rw [show Y (666+1152*j) = 18002+31104*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid666_0 (rem : Outside01) (j : Nat) : Transfer (27+48*j) := by
  refine exterior rem ⟨0, 29+48*j,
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

private theorem paid666_1 (rem : Outside01) (j : Nat) : Transfer (4000+6912*j) := by
  refine exterior rem ⟨1, 2001+3456*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1000+1728*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

theorem transfer666 (rem : Outside01) (j : Nat) : Transfer (666+1152*j) := by
  intro hx
  have h0 := paid666_0 rem j (transport (r666L0 j) (r666R0 j) hx)
  have h1 := paid666_1 rem j (transport (r666L1 j) (r666R1 j) h0)
  exact transport (r666L2 j) (r666R2 j) h1

-- Supplement 1, progression 858+1152*j.

theorem r858L0 (j : Nat) :
    Path (X (858+1152*j)) 7 (182+243*j) 2 112 "EEEEOEO" := by
  have book : Path 2576 7 182 2 112 "EEEEOEO" := by unfold Path; decide +kernel
  rw [show X (858+1152*j) = 2576+3456*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r858R0 (j : Nat) :
    Path (X (6882+9216*j)) 10 (182+243*j) 2 536 "EEEOEEEEEO" := by
  have book : Path 20648 10 182 2 536 "EEEOEEEEEO" := by unfold Path; decide +kernel
  rw [show X (6882+9216*j) = 20648+27648*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r858L1 (j : Nat) :
    Path (Y (6882+9216*j)) 10 (14701+19683*j) 4 1270 "EOEEEEOOOE" := by
  have book : Path 185834 10 14701 4 1270 "EOEEEEOOOE" := by unfold Path; decide +kernel
  rw [show Y (6882+9216*j) = 185834+248832*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r858R1 (j : Nat) :
    Path (X (4587+6144*j)) 11 (14701+19683*j) 7 7967 "OOEEEOOOOOE" := by
  have book : Path 13763 11 14701 7 7967 "OOEEEOOOOOE" := by unfold Path; decide +kernel
  rw [show X (4587+6144*j) = 13763+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r858L2 (j : Nat) :
    Path (Y (4587+6144*j)) 11 (14698+19683*j) 5 1337 "OEEOOEEOEOE" := by
  have book : Path 123869 11 14698 5 1337 "OEEOOEEOEOE" := by unfold Path; decide +kernel
  rw [show Y (4587+6144*j) = 123869+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r858R2 (j : Nat) :
    Path (X (165154+221184*j)) 13 (14698+19683*j) 5 8264 "EEEOEEOEOOEOE" := by
  have book : Path 495464 13 14698 5 8264 "EEEOEEOEOOEOE" := by unfold Path; decide +kernel
  rw [show X (165154+221184*j) = 495464+663552*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r858L3 (j : Nat) :
    Path (Y (165154+221184*j)) 13 (1633+2187*j) 1 2 "EOEEEEEEEEEEE" := by
  have book : Path 4459178 13 1633 1 2 "EOEEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (165154+221184*j) = 4459178+5971968*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r858R3 (j : Nat) :
    Path (X (4584+6144*j)) 11 (1633+2187*j) 5 2162 "EOEEOOEEOOE" := by
  have book : Path 13754 11 1633 5 2162 "EOEEOOEEOOE" := by unfold Path; decide +kernel
  rw [show X (4584+6144*j) = 13754+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r858L4 (j : Nat) :
    Path (Y (4584+6144*j)) 11 (544+729*j) 2 20 "EEOOEEEEEEE" := by
  have book : Path 123788 11 544 2 20 "EEOOEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (4584+6144*j) = 123788+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r858R4 (j : Nat) :
    Path (X (5154+6912*j)) 8 (544+729*j) 2 88 "EEEOEEOE" := by
  have book : Path 15464 8 544 2 88 "EEEOEEOE" := by unfold Path; decide +kernel
  rw [show X (5154+6912*j) = 15464+20736*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r858L5 (j : Nat) :
    Path (Y (5154+6912*j)) 8 (1631+2187*j) 1 2 "EOEEEEEE" := by
  have book : Path 139178 8 1631 1 2 "EOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (5154+6912*j) = 139178+186624*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r858R5 (j : Nat) :
    Path (X (5152+6912*j)) 8 (1631+2187*j) 3 170 "EOEOEEEO" := by
  have book : Path 15458 8 1631 3 170 "EOEOEEEO" := by unfold Path; decide +kernel
  rw [show X (5152+6912*j) = 15458+20736*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r858L6 (j : Nat) :
    Path (Y (5152+6912*j)) 8 (14674+19683*j) 3 196 "EEOEEOOE" := by
  have book : Path 139124 8 14674 3 196 "EEOEEOOE" := by unfold Path; decide +kernel
  rw [show Y (5152+6912*j) = 139124+186624*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r858R6 (j : Nat) :
    Path (Y (858+1152*j)) 7 (14674+19683*j) 4 206 "EOEOOOE" := by
  have book : Path 23186 7 14674 4 206 "EOEOOOE" := by unfold Path; decide +kernel
  rw [show Y (858+1152*j) = 23186+31104*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid858_0 (rem : Outside01) (j : Nat) : Transfer (6882+9216*j) := by
  rw [show 6882+9216*j=66+96*(71+96*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (71+96*j)

private theorem paid858_1 (rem : Outside01) (j : Nat) : Transfer (4587+6144*j) := by
  refine exterior rem ⟨0, 4589+6144*j,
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

private theorem paid858_2 (rem : Outside01) (j : Nat) : Transfer (165154+221184*j) := by
  rw [show 165154+221184*j=34+192*(860+1152*j) by omega]
  exact Base0Rank2Partial.transfer34 rem (860+1152*j)

private theorem paid858_3 (rem : Outside01) (j : Nat) : Transfer (4584+6144*j) := by
  refine exterior rem ⟨1, 2293+3072*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1146+1536*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid858_4 (rem : Outside01) (j : Nat) : Transfer (5154+6912*j) := by
  rw [show 5154+6912*j=66+96*(53+72*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (53+72*j)

private theorem paid858_5 (rem : Outside01) (j : Nat) : Transfer (5152+6912*j) := by
  refine exterior rem ⟨1, 2577+3456*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1288+1728*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

theorem transfer858 (rem : Outside01) (j : Nat) : Transfer (858+1152*j) := by
  intro hx
  have h0 := paid858_0 rem j (transport (r858L0 j) (r858R0 j) hx)
  have h1 := paid858_1 rem j (transport (r858L1 j) (r858R1 j) h0)
  have h2 := paid858_2 rem j (transport (r858L2 j) (r858R2 j) h1)
  have h3 := paid858_3 rem j (transport (r858L3 j) (r858R3 j) h2)
  have h4 := paid858_4 rem j (transport (r858L4 j) (r858R4 j) h3)
  have h5 := paid858_5 rem j (transport (r858L5 j) (r858R5 j) h4)
  exact transport (r858L6 j) (r858R6 j) h5

-- Supplement 1, progression 954+1152*j.

theorem r954L0 (j : Nat) :
    Path (X (954+1152*j)) 7 (202+243*j) 2 80 "EEEEOOE" := by
  have book : Path 2864 7 202 2 80 "EEEEOOE" := by unfold Path; decide +kernel
  rw [show X (954+1152*j) = 2864+3456*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r954R0 (j : Nat) :
    Path (X (7650+9216*j)) 10 (202+243*j) 2 280 "EEEOEEEEOE" := by
  have book : Path 22952 10 202 2 280 "EEEOEEEEOE" := by unfold Path; decide +kernel
  rw [show X (7650+9216*j) = 22952+27648*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r954L1 (j : Nat) :
    Path (Y (7650+9216*j)) 10 (5447+6561*j) 3 338 "EOEEEEOOEE" := by
  have book : Path 206570 10 5447 3 338 "EOEEEEOOEE" := by unfold Path; decide +kernel
  rw [show Y (7650+9216*j) = 206570+248832*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r954R1 (j : Nat) :
    Path (X (81592+98304*j)) 15 (5447+6561*j) 6 44134 "EOEEEEEOEOOOOEE" := by
  have book : Path 244778 15 5447 6 44134 "EOEEEEEOEOOOOEE" := by unfold Path; decide +kernel
  rw [show X (81592+98304*j) = 244778+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r954L2 (j : Nat) :
    Path (Y (81592+98304*j)) 15 (16337+19683*j) 5 844 "EEOOOOOEEEEEEEE" := by
  have book : Path 2203004 15 16337 5 844 "EEOOOOOEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (81592+98304*j) = 2203004+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r954R2 (j : Nat) :
    Path (X (20395+24576*j)) 13 (16337+19683*j) 7 16735 "OOEEEOEOOEOEO" := by
  have book : Path 61187 13 16337 7 16735 "OOEEEOEOOEOEO" := by unfold Path; decide +kernel
  rw [show X (20395+24576*j) = 61187+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r954L3 (j : Nat) :
    Path (Y (20395+24576*j)) 13 (147017+177147*j) 7 15169 "OEEOOEOEOEOEO" := by
  have book : Path 550685 13 147017 7 15169 "OEEOOEOEOEOEO" := by unfold Path; decide +kernel
  rw [show Y (20395+24576*j) = 550685+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r954R3 (j : Nat) :
    Path (X (163165+196608*j)) 16 (147017+177147*j) 9 136661 "OEOOEEOOEOEOEOEO" := by
  have book : Path 489497 16 147017 9 136661 "OEOOEEOOEOEOEOEO" := by unfold Path; decide +kernel
  rw [show X (163165+196608*j) = 489497+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r954L4 (j : Nat) :
    Path (Y (163165+196608*j)) 16 (605+729*j) 2 5 "OOEEEEEEEEEEEEEE" := by
  have book : Path 4405475 16 605 2 5 "OOEEEEEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (163165+196608*j) = 4405475+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r954R4 (j : Nat) :
    Path (X (5730+6912*j)) 8 (605+729*j) 2 152 "EEEOEEEO" := by
  have book : Path 17192 8 605 2 152 "EEEOEEEO" := by unfold Path; decide +kernel
  rw [show X (5730+6912*j) = 17192+20736*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r954L5 (j : Nat) :
    Path (Y (5730+6912*j)) 8 (5440+6561*j) 2 70 "EOEEEEOE" := by
  have book : Path 154730 8 5440 2 70 "EOEEEEOE" := by unfold Path; decide +kernel
  rw [show Y (5730+6912*j) = 154730+186624*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r954R5 (j : Nat) :
    Path (X (40738+49152*j)) 14 (5440+6561*j) 6 33496 "EEEOEEOEOEOOOE" := by
  have book : Path 122216 14 5440 6 33496 "EEEOEEOEOEOOOE" := by unfold Path; decide +kernel
  rw [show X (40738+49152*j) = 122216+147456*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r954L6 (j : Nat) :
    Path (Y (40738+49152*j)) 14 (1813+2187*j) 3 5650 "EOEEEEEEEOEEOE" := by
  have book : Path 1099946 14 1813 3 5650 "EOEEEEEEEOEEOE" := by unfold Path; decide +kernel
  rw [show Y (40738+49152*j) = 1099946+1327104*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r954R6 (j : Nat) :
    Path (X (5728+6912*j)) 8 (1813+2187*j) 3 106 "EOEOEEOE" := by
  have book : Path 17186 8 1813 3 106 "EOEOEEOE" := by unfold Path; decide +kernel
  rw [show X (5728+6912*j) = 17186+20736*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r954L7 (j : Nat) :
    Path (Y (5728+6912*j)) 8 (5438+6561*j) 2 44 "EEOEEOEE" := by
  have book : Path 154676 8 5438 2 44 "EEOEEOEE" := by unfold Path; decide +kernel
  rw [show Y (5728+6912*j) = 154676+186624*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r954R7 (j : Nat) :
    Path (Y (954+1152*j)) 7 (5438+6561*j) 3 58 "EOEOOEE" := by
  have book : Path 25778 7 5438 3 58 "EOEOOEE" := by unfold Path; decide +kernel
  rw [show Y (954+1152*j) = 25778+31104*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid954_0 (rem : Outside01) (j : Nat) : Transfer (7650+9216*j) := by
  rw [show 7650+9216*j=66+96*(79+96*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (79+96*j)

private theorem paid954_1 (rem : Outside01) (j : Nat) : Transfer (81592+98304*j) := by
  refine exterior rem ⟨1, 40797+49152*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=20398+24576*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid954_2 (rem : Outside01) (j : Nat) : Transfer (20395+24576*j) := by
  refine exterior rem ⟨0, 20397+24576*j,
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

private theorem paid954_3 (rem : Outside01) (j : Nat) : Transfer (163165+196608*j) := by
  refine exterior rem ⟨0, 163167+196608*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=40791+49152*j by omega]
    constructor <;> omega

private theorem paid954_4 (rem : Outside01) (j : Nat) : Transfer (5730+6912*j) := by
  rw [show 5730+6912*j=66+96*(59+72*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (59+72*j)

private theorem paid954_5 (rem : Outside01) (j : Nat) : Transfer (40738+49152*j) := by
  rw [show 40738+49152*j=34+192*(212+256*j) by omega]
  exact Base0Rank2Partial.transfer34 rem (212+256*j)

private theorem paid954_6 (rem : Outside01) (j : Nat) : Transfer (5728+6912*j) := by
  refine exterior rem ⟨1, 2865+3456*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1432+1728*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

theorem transfer954 (rem : Outside01) (j : Nat) : Transfer (954+1152*j) := by
  intro hx
  have h0 := paid954_0 rem j (transport (r954L0 j) (r954R0 j) hx)
  have h1 := paid954_1 rem j (transport (r954L1 j) (r954R1 j) h0)
  have h2 := paid954_2 rem j (transport (r954L2 j) (r954R2 j) h1)
  have h3 := paid954_3 rem j (transport (r954L3 j) (r954R3 j) h2)
  have h4 := paid954_4 rem j (transport (r954L4 j) (r954R4 j) h3)
  have h5 := paid954_5 rem j (transport (r954L5 j) (r954R5 j) h4)
  have h6 := paid954_6 rem j (transport (r954L6 j) (r954R6 j) h5)
  exact transport (r954L7 j) (r954R7 j) h6

-- Supplement 1, progression 1050+1152*j.

theorem r1050L0 (j : Nat) :
    Path (X (1050+1152*j)) 7 (74+81*j) 1 16 "EEEEOEE" := by
  have book : Path 3152 7 74 1 16 "EEEEOEE" := by unfold Path; decide +kernel
  rw [show X (1050+1152*j) = 3152+3456*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1050R0 (j : Nat) :
    Path (X (43+48*j)) 4 (74+81*j) 2 5 "OOEE" := by
  have book : Path 131 4 74 2 5 "OOEE" := by unfold Path; decide +kernel
  rw [show X (43+48*j) = 131+144*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1050L1 (j : Nat) :
    Path (Y (43+48*j)) 4 (665+729*j) 2 11 "OEEO" := by
  have book : Path 1181 4 665 2 11 "OEEO" := by unfold Path; decide +kernel
  rw [show Y (43+48*j) = 1181+1296*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1050R1 (j : Nat) :
    Path (X (6304+6912*j)) 8 (665+729*j) 2 14 "EOEOEEEE" := by
  have book : Path 18914 8 665 2 14 "EOEOEEEE" := by unfold Path; decide +kernel
  rw [show X (6304+6912*j) = 18914+20736*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1050L2 (j : Nat) :
    Path (Y (6304+6912*j)) 8 (53864+59049*j) 4 716 "EEOEEOOO" := by
  have book : Path 170228 8 53864 4 716 "EEOEEOOO" := by unfold Path; decide +kernel
  rw [show Y (6304+6912*j) = 170228+186624*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1050R2 (j : Nat) :
    Path (Y (1050+1152*j)) 7 (53864+59049*j) 5 682 "EOEOOOO" := by
  have book : Path 28370 7 53864 5 682 "EOEOOOO" := by unfold Path; decide +kernel
  rw [show Y (1050+1152*j) = 28370+31104*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid1050_0 (rem : Outside01) (j : Nat) : Transfer (43+48*j) := by
  refine exterior rem ⟨0, 45+48*j,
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

private theorem paid1050_1 (rem : Outside01) (j : Nat) : Transfer (6304+6912*j) := by
  refine exterior rem ⟨1, 3153+3456*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1576+1728*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

theorem transfer1050 (rem : Outside01) (j : Nat) : Transfer (1050+1152*j) := by
  intro hx
  have h0 := paid1050_0 rem j (transport (r1050L0 j) (r1050R0 j) hx)
  have h1 := paid1050_1 rem j (transport (r1050L1 j) (r1050R1 j) h0)
  exact transport (r1050L2 j) (r1050R2 j) h1

-- Supplement 1, progression 378+1152*j.

theorem r378L0 (j : Nat) :
    Path (X (378+1152*j)) 7 (242+729*j) 3 304 "EEEEOOO" := by
  have book : Path 1136 7 242 3 304 "EEEEOOO" := by unfold Path; decide +kernel
  rw [show X (378+1152*j) = 1136+3456*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r378R0 (j : Nat) :
    Path (X (504+1536*j)) 9 (242+729*j) 4 1270 "EOEEEEOOO" := by
  have book : Path 1514 9 242 4 1270 "EOEEEEOOO" := by unfold Path; decide +kernel
  rw [show X (504+1536*j) = 1514+4608*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r378L1 (j : Nat) :
    Path (Y (504+1536*j)) 9 (6470+19683*j) 5 1036 "EEOOOOEEO" := by
  have book : Path 13628 9 6470 5 1036 "EEOOOOEEO" := by unfold Path; decide +kernel
  rw [show Y (504+1536*j) = 13628+41472*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r378R1 (j : Nat) :
    Path (X (756+2304*j)) 8 (6470+19683*j) 6 1490 "EOOOOEOO" := by
  have book : Path 2270 8 6470 6 1490 "EOOOOEOO" := by unfold Path; decide +kernel
  rw [show X (756+2304*j) = 2270+6912*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r378L2 (j : Nat) :
    Path (Y (756+2304*j)) 8 (719+2187*j) 2 176 "EEEEOEEO" := by
  have book : Path 20432 8 719 2 176 "EEEEOEEO" := by unfold Path; decide +kernel
  rw [show Y (756+2304*j) = 20432+62208*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r378R2 (j : Nat) :
    Path (X (754+2304*j)) 8 (719+2187*j) 4 680 "EEEOOEOO" := by
  have book : Path 2264 8 719 4 680 "EEEOOEOO" := by unfold Path; decide +kernel
  rw [show X (754+2304*j) = 2264+6912*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r378L3 (j : Nat) :
    Path (Y (754+2304*j)) 8 (2150+6561*j) 3 194 "EOEEOEEO" := by
  have book : Path 20378 8 2150 3 194 "EOEEOEEO" := by unfold Path; decide +kernel
  rw [show Y (754+2304*j) = 20378+62208*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r378R3 (j : Nat) :
    Path (X (8044+24576*j)) 13 (2150+6561*j) 6 19114 "EOOEEEEOEOEOO" := by
  have book : Path 24134 13 2150 6 19114 "EOOEEEEOEOEOO" := by unfold Path; decide +kernel
  rw [show X (8044+24576*j) = 24134+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r378L4 (j : Nat) :
    Path (Y (8044+24576*j)) 13 (19331+59049*j) 6 14920 "EEEOOOOEEEEOO" := by
  have book : Path 217208 13 19331 6 14920 "EEEOOOOEEEEOO" := by unfold Path; decide +kernel
  rw [show Y (8044+24576*j) = 217208+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r378R4 (j : Nat) :
    Path (X (144802+442368*j)) 14 (19331+59049*j) 6 35672 "EEEOEEOOEOEEOO" := by
  have book : Path 434408 14 19331 6 35672 "EEEOEEOOEOEEOO" := by unfold Path; decide +kernel
  rw [show X (144802+442368*j) = 434408+1327104*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r378L5 (j : Nat) :
    Path (Y (144802+442368*j)) 14 (6443+19683*j) 3 914 "EOEEEEEOEOEEEE" := by
  have book : Path 3909674 14 6443 3 914 "EOEEEEEOEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (144802+442368*j) = 3909674+11943936*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r378R5 (j : Nat) :
    Path (X (128650+393216*j)) 17 (6443+19683*j) 7 419872 "EEEEEOEEOOEOEOEOO" := by
  have book : Path 385952 17 6443 7 419872 "EEEEEOEEOOEOEOEOO" := by unfold Path; decide +kernel
  rw [show X (128650+393216*j) = 385952+1179648*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r378L6 (j : Nat) :
    Path (Y (128650+393216*j)) 17 (57959+177147*j) 7 104458 "EOEOEEOOOEEEEOEEO" := by
  have book : Path 3473570 17 57959 7 104458 "EOEOEEOOOEEEEOEEO" := by unfold Path; decide +kernel
  rw [show Y (128650+393216*j) = 3473570+10616832*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r378R6 (j : Nat) :
    Path (X (385941+1179648*j)) 17 (57959+177147*j) 8 312223 "OEOEOEEOEEEOEOEOO" := by
  have book : Path 1157825 17 57959 8 312223 "OEOEOEEOEEEOEOEOO" := by unfold Path; decide +kernel
  rw [show X (385941+1179648*j) = 1157825+3538944*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r378L7 (j : Nat) :
    Path (Y (385941+1179648*j)) 17 (173870+531441*j) 7 14791 "OOEOEEEOOEOEOEEEE" := by
  have book : Path 10420427 17 173870 7 14791 "OOEOEEEOOEOEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (385941+1179648*j) = 10420427+31850496*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r378R7 (j : Nat) :
    Path (X (128644+393216*j)) 17 (173870+531441*j) 10 471874 "EOOOEOEOEOEOEOEOO" := by
  have book : Path 385934 17 173870 10 471874 "EOOOEOEOEOEOEOEOO" := by unfold Path; decide +kernel
  rw [show X (128644+393216*j) = 385934+1179648*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r378L8 (j : Nat) :
    Path (Y (128644+393216*j)) 17 (80+243*j) 1 65536 "EEEEEEEEEEEEEEEEO" := by
  have book : Path 3473408 17 80 1 65536 "EEEEEEEEEEEEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (128644+393216*j) = 3473408+10616832*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r378R8 (j : Nat) :
    Path (X (2274+6912*j)) 8 (80+243*j) 1 8 "EEEOEEEE" := by
  have book : Path 6824 8 80 1 8 "EEEOEEEE" := by unfold Path; decide +kernel
  rw [show X (2274+6912*j) = 6824+20736*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r378L9 (j : Nat) :
    Path (Y (2274+6912*j)) 8 (6479+19683*j) 3 338 "EOEEEEOO" := by
  have book : Path 61418 8 6479 3 338 "EOEEEEOO" := by unfold Path; decide +kernel
  rw [show Y (2274+6912*j) = 61418+186624*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r378R9 (j : Nat) :
    Path (X (16162+49152*j)) 14 (6479+19683*j) 7 108680 "EEEOEEOEOEOOOO" := by
  have book : Path 48488 14 6479 7 108680 "EEEOEEOEOEOOOO" := by unfold Path; decide +kernel
  rw [show X (16162+49152*j) = 48488+147456*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r378L10 (j : Nat) :
    Path (Y (16162+49152*j)) 14 (2159+6561*j) 4 25142 "EOEEEEEEEOEEOO" := by
  have book : Path 436394 14 2159 4 25142 "EOEEEEEEEOEEOO" := by unfold Path; decide +kernel
  rw [show Y (16162+49152*j) = 436394+1327104*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r378R10 (j : Nat) :
    Path (X (1704+5184*j)) 6 (2159+6561*j) 3 98 "EOEEOO" := by
  have book : Path 5114 6 2159 3 98 "EOEEOO" := by unfold Path; decide +kernel
  rw [show X (1704+5184*j) = 5114+15552*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r378L11 (j : Nat) :
    Path (Y (1704+5184*j)) 6 (6473+19683*j) 2 20 "EEOOEE" := by
  have book : Path 46028 6 6473 2 20 "EEOOEE" := by unfold Path; decide +kernel
  rw [show Y (1704+5184*j) = 46028+139968*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r378R11 (j : Nat) :
    Path (Y (378+1152*j)) 7 (6473+19683*j) 4 238 "EOEOOEO" := by
  have book : Path 10226 7 6473 4 238 "EOEOOEO" := by unfold Path; decide +kernel
  rw [show Y (378+1152*j) = 10226+31104*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid378_0 (rem : Outside01) (j : Nat) : Transfer (504+1536*j) := by
  refine exterior rem ⟨1, 253+768*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=126+384*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid378_1 (rem : Outside01) (j : Nat) : Transfer (756+2304*j) := by
  refine exterior rem ⟨1, 379+1152*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=189+576*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid378_2 (rem : Outside01) (j : Nat) : Transfer (754+2304*j) := by
  rw [show 754+2304*j=754+1152*(0+2*j) by omega]
  exact Base0Rank2Partial.transfer754 rem (0+2*j)

private theorem paid378_3 (rem : Outside01) (j : Nat) : Transfer (8044+24576*j) := by
  refine exterior rem ⟨1, 4023+12288*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=2011+6144*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid378_4 (rem : Outside01) (j : Nat) : Transfer (144802+442368*j) := by
  rw [show 144802+442368*j=34+192*(754+2304*j) by omega]
  exact Base0Rank2Partial.transfer34 rem (754+2304*j)

private theorem paid378_5 (rem : Outside01) (j : Nat) : Transfer (128650+393216*j) := by
  rw [show 128650+393216*j=394+768*(167+512*j) by omega]
  exact Base0Rank2Partial.transfer394 rem (167+512*j)

private theorem paid378_6 (rem : Outside01) (j : Nat) : Transfer (385941+1179648*j) := by
  refine exterior rem ⟨0, 385943+1179648*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=96485+294912*j by omega]
    constructor <;> omega

private theorem paid378_7 (rem : Outside01) (j : Nat) : Transfer (128644+393216*j) := by
  refine exterior rem ⟨1, 64323+196608*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=32161+98304*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid378_8 (rem : Outside01) (j : Nat) : Transfer (2274+6912*j) := by
  rw [show 2274+6912*j=66+96*(23+72*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (23+72*j)

private theorem paid378_9 (rem : Outside01) (j : Nat) : Transfer (16162+49152*j) := by
  rw [show 16162+49152*j=34+192*(84+256*j) by omega]
  exact Base0Rank2Partial.transfer34 rem (84+256*j)

private theorem paid378_10 (rem : Outside01) (j : Nat) : Transfer (1704+5184*j) := by
  refine exterior rem ⟨1, 853+2592*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=426+1296*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

theorem transfer378 (rem : Outside01) (j : Nat) : Transfer (378+1152*j) := by
  intro hx
  have h0 := paid378_0 rem j (transport (r378L0 j) (r378R0 j) hx)
  have h1 := paid378_1 rem j (transport (r378L1 j) (r378R1 j) h0)
  have h2 := paid378_2 rem j (transport (r378L2 j) (r378R2 j) h1)
  have h3 := paid378_3 rem j (transport (r378L3 j) (r378R3 j) h2)
  have h4 := paid378_4 rem j (transport (r378L4 j) (r378R4 j) h3)
  have h5 := paid378_5 rem j (transport (r378L5 j) (r378R5 j) h4)
  have h6 := paid378_6 rem j (transport (r378L6 j) (r378R6 j) h5)
  have h7 := paid378_7 rem j (transport (r378L7 j) (r378R7 j) h6)
  have h8 := paid378_8 rem j (transport (r378L8 j) (r378R8 j) h7)
  have h9 := paid378_9 rem j (transport (r378L9 j) (r378R9 j) h8)
  have h10 := paid378_10 rem j (transport (r378L10 j) (r378R10 j) h9)
  exact transport (r378L11 j) (r378R11 j) h10

-- Supplement 1, progression 762+1152*j.

theorem r762L0 (j : Nat) :
    Path (X (762+1152*j)) 7 (485+729*j) 3 304 "EEEEOOO" := by
  have book : Path 2288 7 485 3 304 "EEEEOOO" := by unfold Path; decide +kernel
  rw [show X (762+1152*j) = 2288+3456*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r762R0 (j : Nat) :
    Path (X (4066+6144*j)) 11 (485+729*j) 4 5080 "EEEOEEEEOOO" := by
  have book : Path 12200 11 485 4 5080 "EEEOEEEEOOO" := by unfold Path; decide +kernel
  rw [show X (4066+6144*j) = 12200+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r762L1 (j : Nat) :
    Path (Y (4066+6144*j)) 11 (13031+19683*j) 5 5602 "EOEEEEOOEOO" := by
  have book : Path 109802 11 13031 5 5602 "EOEEEEOOEOO" := by unfold Path; decide +kernel
  rw [show Y (4066+6144*j) = 109802+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r762R1 (j : Nat) :
    Path (X (1524+2304*j)) 8 (13031+19683*j) 6 1490 "EOOOOEOO" := by
  have book : Path 4574 8 13031 6 1490 "EOOOOEOO" := by unfold Path; decide +kernel
  rw [show X (1524+2304*j) = 4574+6912*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r762L2 (j : Nat) :
    Path (Y (1524+2304*j)) 8 (1448+2187*j) 2 176 "EEEEOEEO" := by
  have book : Path 41168 8 1448 2 176 "EEEEOEEO" := by unfold Path; decide +kernel
  rw [show Y (1524+2304*j) = 41168+62208*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r762R2 (j : Nat) :
    Path (X (1522+2304*j)) 8 (1448+2187*j) 4 680 "EEEOOEOO" := by
  have book : Path 4568 8 1448 4 680 "EEEOOEOO" := by unfold Path; decide +kernel
  rw [show X (1522+2304*j) = 4568+6912*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r762L3 (j : Nat) :
    Path (Y (1522+2304*j)) 8 (4337+6561*j) 3 194 "EOEEOEEO" := by
  have book : Path 41114 8 4337 3 194 "EOEEOEEO" := by unfold Path; decide +kernel
  rw [show Y (1522+2304*j) = 41114+62208*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r762R3 (j : Nat) :
    Path (X (16236+24576*j)) 13 (4337+6561*j) 6 19114 "EOOEEEEOEOEOO" := by
  have book : Path 48710 13 4337 6 19114 "EOOEEEEOEOEOO" := by unfold Path; decide +kernel
  rw [show X (16236+24576*j) = 48710+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r762L4 (j : Nat) :
    Path (Y (16236+24576*j)) 13 (39014+59049*j) 6 14920 "EEEOOOOEEEEOO" := by
  have book : Path 438392 13 39014 6 14920 "EEEOOOOEEEEOO" := by unfold Path; decide +kernel
  rw [show Y (16236+24576*j) = 438392+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r762R4 (j : Nat) :
    Path (X (292258+442368*j)) 14 (39014+59049*j) 6 35672 "EEEOEEOOEOEEOO" := by
  have book : Path 876776 14 39014 6 35672 "EEEOEEOOEOEEOO" := by unfold Path; decide +kernel
  rw [show X (292258+442368*j) = 876776+1327104*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r762L5 (j : Nat) :
    Path (Y (292258+442368*j)) 14 (13004+19683*j) 3 914 "EOEEEEEOEOEEEE" := by
  have book : Path 7890986 14 13004 3 914 "EOEEEEEOEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (292258+442368*j) = 7890986+11943936*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r762R5 (j : Nat) :
    Path (X (389602+589824*j)) 16 (13004+19683*j) 6 169112 "EEEOEEEEOEOEOEOO" := by
  have book : Path 1168808 16 13004 6 169112 "EEEOEEEEOEOEOEOO" := by unfold Path; decide +kernel
  rw [show X (389602+589824*j) = 1168808+1769472*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r762L6 (j : Nat) :
    Path (Y (389602+589824*j)) 16 (39005+59049*j) 5 48098 "EOEEEEOOEEEEOEEO" := by
  have book : Path 10519274 16 39005 5 48098 "EOEEEEOOEEEEOEEO" := by unfold Path; decide +kernel
  rw [show Y (389602+589824*j) = 10519274+15925248*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r762R6 (j : Nat) :
    Path (X (64929+98304*j)) 15 (39005+59049*j) 8 105211 "OEEEOOEOEOEOEOO" := by
  have book : Path 194789 15 39005 8 105211 "OEEEOOEOEOEOEOO" := by unfold Path; decide +kernel
  rw [show X (64929+98304*j) = 194789+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r762L7 (j : Nat) :
    Path (Y (64929+98304*j)) 15 (39002+59049*j) 6 5449 "OOOOEEEEOEEEOEE" := by
  have book : Path 1753103 15 39002 6 5449 "OOOOEEEEOEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (64929+98304*j) = 1753103+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r762R7 (j : Nat) :
    Path (X (92448+139968*j)) 6 (39002+59049*j) 2 14 "EOEOEE" := by
  have book : Path 277346 6 39002 2 14 "EOEOEE" := by unfold Path; decide +kernel
  rw [show X (92448+139968*j) = 277346+419904*j by unfold X; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r762L8 (j : Nat) :
    Path (Y (92448+139968*j)) 6 (351017+531441*j) 2 44 "EEOEEO" := by
  have book : Path 2496116 6 351017 2 44 "EEOEEO" := by unfold Path; decide +kernel
  rw [show Y (92448+139968*j) = 2496116+3779136*j by unfold Y; omega]
  exact liftAffine (z:=59049) book (by decide) (by decide) j

theorem r762R8 (j : Nat) :
    Path (X (259716+393216*j)) 17 (351017+531441*j) 10 471874 "EOOOEOEOEOEOEOEOO" := by
  have book : Path 779150 17 351017 10 471874 "EOOOEOEOEOEOEOEOO" := by unfold Path; decide +kernel
  rw [show X (259716+393216*j) = 779150+1179648*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r762L9 (j : Nat) :
    Path (Y (259716+393216*j)) 17 (161+243*j) 1 65536 "EEEEEEEEEEEEEEEEO" := by
  have book : Path 7012352 17 161 1 65536 "EEEEEEEEEEEEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (259716+393216*j) = 7012352+10616832*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r762R9 (j : Nat) :
    Path (X (4069+6144*j)) 11 (161+243*j) 3 85 "OEOEEEOEEEE" := by
  have book : Path 12209 11 161 3 85 "OEOEEEOEEEE" := by unfold Path; decide +kernel
  rw [show X (4069+6144*j) = 12209+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r762L10 (j : Nat) :
    Path (Y (4069+6144*j)) 11 (4346+6561*j) 4 85 "OOEOOEEEEEE" := by
  have book : Path 109883 11 4346 4 85 "OOEOOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (4069+6144*j) = 109883+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r762R10 (j : Nat) :
    Path (X (3432+5184*j)) 6 (4346+6561*j) 3 98 "EOEEOO" := by
  have book : Path 10298 6 4346 3 98 "EOEEOO" := by unfold Path; decide +kernel
  rw [show X (3432+5184*j) = 10298+15552*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r762L11 (j : Nat) :
    Path (Y (3432+5184*j)) 6 (13034+19683*j) 2 20 "EEOOEE" := by
  have book : Path 92684 6 13034 2 20 "EEOOEE" := by unfold Path; decide +kernel
  rw [show Y (3432+5184*j) = 92684+139968*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r762R11 (j : Nat) :
    Path (Y (762+1152*j)) 7 (13034+19683*j) 4 238 "EOEOOEO" := by
  have book : Path 20594 7 13034 4 238 "EOEOOEO" := by unfold Path; decide +kernel
  rw [show Y (762+1152*j) = 20594+31104*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid762_0 (rem : Outside01) (j : Nat) : Transfer (4066+6144*j) := by
  rw [show 4066+6144*j=34+192*(21+32*j) by omega]
  exact Base0Rank2Partial.transfer34 rem (21+32*j)

private theorem paid762_1 (rem : Outside01) (j : Nat) : Transfer (1524+2304*j) := by
  refine exterior rem ⟨1, 763+1152*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=381+576*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid762_2 (rem : Outside01) (j : Nat) : Transfer (1522+2304*j) := by
  rw [show 1522+2304*j=82+288*(5+8*j) by omega]
  exact Base0Rank2Partial.transfer82 rem (5+8*j)

private theorem paid762_3 (rem : Outside01) (j : Nat) : Transfer (16236+24576*j) := by
  refine exterior rem ⟨1, 8119+12288*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=4059+6144*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid762_4 (rem : Outside01) (j : Nat) : Transfer (292258+442368*j) := by
  rw [show 292258+442368*j=34+192*(1522+2304*j) by omega]
  exact Base0Rank2Partial.transfer34 rem (1522+2304*j)

private theorem paid762_5 (rem : Outside01) (j : Nat) : Transfer (389602+589824*j) := by
  rw [show 389602+589824*j=34+192*(2029+3072*j) by omega]
  exact Base0Rank2Partial.transfer34 rem (2029+3072*j)

private theorem paid762_6 (rem : Outside01) (j : Nat) : Transfer (64929+98304*j) := by
  refine exterior rem ⟨0, 64931+98304*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=16232+24576*j by omega]
    constructor <;> omega

private theorem paid762_7 (rem : Outside01) (j : Nat) : Transfer (92448+139968*j) := by
  refine exterior rem ⟨1, 46225+69984*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=23112+34992*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid762_8 (rem : Outside01) (j : Nat) : Transfer (259716+393216*j) := by
  refine exterior rem ⟨1, 129859+196608*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=64929+98304*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid762_9 (rem : Outside01) (j : Nat) : Transfer (4069+6144*j) := by
  refine exterior rem ⟨0, 4071+6144*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=1017+1536*j by omega]
    constructor <;> omega

private theorem paid762_10 (rem : Outside01) (j : Nat) : Transfer (3432+5184*j) := by
  refine exterior rem ⟨1, 1717+2592*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=858+1296*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

theorem transfer762 (rem : Outside01) (j : Nat) : Transfer (762+1152*j) := by
  intro hx
  have h0 := paid762_0 rem j (transport (r762L0 j) (r762R0 j) hx)
  have h1 := paid762_1 rem j (transport (r762L1 j) (r762R1 j) h0)
  have h2 := paid762_2 rem j (transport (r762L2 j) (r762R2 j) h1)
  have h3 := paid762_3 rem j (transport (r762L3 j) (r762R3 j) h2)
  have h4 := paid762_4 rem j (transport (r762L4 j) (r762R4 j) h3)
  have h5 := paid762_5 rem j (transport (r762L5 j) (r762R5 j) h4)
  have h6 := paid762_6 rem j (transport (r762L6 j) (r762R6 j) h5)
  have h7 := paid762_7 rem j (transport (r762L7 j) (r762R7 j) h6)
  have h8 := paid762_8 rem j (transport (r762L8 j) (r762R8 j) h7)
  have h9 := paid762_9 rem j (transport (r762L9 j) (r762R9 j) h8)
  have h10 := paid762_10 rem j (transport (r762L10 j) (r762R10 j) h9)
  exact transport (r762L11 j) (r762R11 j) h10

-- Supplement 1, progression 1146+1152*j.

theorem r1146L0 (j : Nat) :
    Path (X (1146+1152*j)) 7 (728+729*j) 3 304 "EEEEOOO" := by
  have book : Path 3440 7 728 3 304 "EEEEOOO" := by unfold Path; decide +kernel
  rw [show X (1146+1152*j) = 3440+3456*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1146R0 (j : Nat) :
    Path (X (2296+2304*j)) 8 (728+729*j) 3 338 "EOEEEEOO" := by
  have book : Path 6890 8 728 3 338 "EOEEEEOO" := by unfold Path; decide +kernel
  rw [show X (2296+2304*j) = 6890+6912*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1146L1 (j : Nat) :
    Path (Y (2296+2304*j)) 8 (19622+19683*j) 4 260 "EEOOOOEE" := by
  have book : Path 62012 8 19622 4 260 "EEOOOOEE" := by unfold Path; decide +kernel
  rw [show Y (2296+2304*j) = 62012+62208*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1146R1 (j : Nat) :
    Path (X (3444+3456*j)) 7 (19622+19683*j) 5 454 "EOOOOEO" := by
  have book : Path 10334 7 19622 5 454 "EOOOOEO" := by unfold Path; decide +kernel
  rw [show X (3444+3456*j) = 10334+10368*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1146L2 (j : Nat) :
    Path (Y (3444+3456*j)) 7 (2180+2187*j) 1 16 "EEEEOEE" := by
  have book : Path 93008 7 2180 1 16 "EEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (3444+3456*j) = 93008+93312*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1146R2 (j : Nat) :
    Path (X (9178+9216*j)) 10 (2180+2187*j) 4 1904 "EEEEOEOOEO" := by
  have book : Path 27536 10 2180 4 1904 "EEEEOEOOEO" := by unfold Path; decide +kernel
  rw [show X (9178+9216*j) = 27536+27648*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1146L3 (j : Nat) :
    Path (Y (9178+9216*j)) 10 (58811+59049*j) 5 746 "EOEOOOEOEE" := by
  have book : Path 247826 10 58811 5 746 "EOEOOOEOEE" := by unfold Path; decide +kernel
  rw [show Y (9178+9216*j) = 247826+248832*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1146R3 (j : Nat) :
    Path (X (61956+62208*j)) 8 (58811+59049*j) 4 146 "EOOOEOEE" := by
  have book : Path 185870 8 58811 4 146 "EOOOEOEE" := by unfold Path; decide +kernel
  rw [show X (61956+62208*j) = 185870+186624*j by unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1146L4 (j : Nat) :
    Path (Y (61956+62208*j)) 8 (19604+19683*j) 1 128 "EEEEEEEO" := by
  have book : Path 1672832 8 19604 1 128 "EEEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (61956+62208*j) = 1672832+1679616*j by unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r1146R4 (j : Nat) :
    Path (X (73426+73728*j)) 13 (19604+19683*j) 6 11848 "EEEOOOOEEEOEO" := by
  have book : Path 220280 13 19604 6 11848 "EEEOOOOEEEOEO" := by unfold Path; decide +kernel
  rw [show X (73426+73728*j) = 220280+221184*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1146L5 (j : Nat) :
    Path (Y (73426+73728*j)) 13 (58808+59049*j) 5 2290 "EOEEOOEOEEOEE" := by
  have book : Path 1982522 13 58808 5 2290 "EOEEOOEOEEOEE" := by unfold Path; decide +kernel
  rw [show Y (73426+73728*j) = 1982522+1990656*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1146R5 (j : Nat) :
    Path (X (48949+49152*j)) 14 (58808+59049*j) 8 33983 "OEOEOOEOEOEOEO" := by
  have book : Path 146849 14 58808 8 33983 "OEOEOOEOEOEOEO" := by unfold Path; decide +kernel
  rw [show X (48949+49152*j) = 146849+147456*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1146L6 (j : Nat) :
    Path (Y (48949+49152*j)) 14 (529256+531441*j) 8 30581 "OOEOEOEOEOEOEO" := by
  have book : Path 1321643 14 529256 8 30581 "OOEOEOEOEOEOEO" := by unfold Path; decide +kernel
  rw [show Y (48949+49152*j) = 1321643+1327104*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1146R6 (j : Nat) :
    Path (X (391597+393216*j)) 17 (529256+531441*j) 10 290575 "OEOOOEOEOEOEOEOEO" := by
  have book : Path 1174793 17 529256 10 290575 "OEOOOEOEOEOEOEOEO" := by unfold Path; decide +kernel
  rw [show X (391597+393216*j) = 1174793+1179648*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1146L7 (j : Nat) :
    Path (Y (391597+393216*j)) 17 (1157478497+1162261467*j) 15 33349711 "OOEEOOOOOOOOOOOOO" := by
  have book : Path 10573139 17 1157478497 15 33349711 "OOEEOOOOOOOOOOOOO" := by unfold Path; decide +kernel
  rw [show Y (391597+393216*j) = 10573139+10616832*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1146R7 (j : Nat) :
    Path (X (3853909989+3869835264*j)) 16 (1157478497+1162261467*j) 8 452783 "OEOEEEOEEEEOOOOO" := by
  have book : Path 11561729969 16 1157478497 8 452783 "OEOEEEOEEEEOOOOO" := by unfold Path; decide +kernel
  rw [show X (3853909989+3869835264*j) = 11561729969+11609505792*j by unfold X; omega]
  exact liftAffine (z:=177147) book (by decide) (by decide) j

theorem r1146L8 (j : Nat) :
    Path (Y (3853909989+3869835264*j)) 16 (1157478491+1162261467*j) 6 58109 "OOEOOEEEEEEEEOEO" := by
  have book : Path 104055569723 16 1157478491 6 58109 "OOEOOEEEEEEEEOEO" := by unfold Path; decide +kernel
  rw [show Y (3853909989+3869835264*j) = 104055569723+104485552128*j by unfold Y; omega]
  exact liftAffine (z:=1594323) book (by decide) (by decide) j

theorem r1146R8 (j : Nat) :
    Path (X (541956091+544195584*j)) 10 (1157478491+1162261467*j) 6 2309 "OOEEOEOOEO" := by
  have book : Path 1625868275 10 1157478491 6 2309 "OOEEOEOOEO" := by unfold Path; decide +kernel
  rw [show X (541956091+544195584*j) = 1625868275+1632586752*j by unfold X; omega]
  exact liftAffine (z:=1594323) book (by decide) (by decide) j

theorem r1146L9 (j : Nat) :
    Path (Y (541956091+544195584*j)) 10 (128608721+129140163*j) 2 11 "OEEOEEEEEE" := by
  have book : Path 14632814477 10 128608721 2 11 "OEEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (541956091+544195584*j) = 14632814477+14693280768*j by unfold Y; omega]
  exact liftAffine (z:=14348907) book (by decide) (by decide) j

theorem r1146R9 (j : Nat) :
    Path (X (7929850+7962624*j)) 15 (128608721+129140163*j) 11 2801584 "EEEEOOOOOOOOOOO" := by
  have book : Path 23789552 15 128608721 11 2801584 "EEEEOOOOOOOOOOO" := by unfold Path; decide +kernel
  rw [show X (7929850+7962624*j) = 23789552+23887872*j by unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1146L10 (j : Nat) :
    Path (Y (7929850+7962624*j)) 15 (1587761+1594323*j) 5 1738 "EOEOOEOEEEOEEEE" := by
  have book : Path 214105970 15 1587761 5 1738 "EOEOOEOEEEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (7929850+7962624*j) = 214105970+214990848*j by unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r1146R10 (j : Nat) :
    Path (X (97897+98304*j)) 15 (1587761+1594323*j) 11 918577 "OEEOOOEEOOOOOOO" := by
  have book : Path 293693 15 1587761 11 918577 "OEEOOOEEOOOOOOO" := by unfold Path; decide +kernel
  rw [show X (97897+98304*j) = 293693+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1146L11 (j : Nat) :
    Path (Y (97897+98304*j)) 15 (58805+59049*j) 6 1009 "OOOEOOEEOEEEEEE" := by
  have book : Path 2643239 15 58805 6 1009 "OOOEOOEEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (97897+98304*j) = 2643239+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1146R11 (j : Nat) :
    Path (X (5286360+5308416*j)) 16 (58805+59049*j) 5 87554 "EOEEEOEEEOEEEEOO" := by
  have book : Path 15859082 16 58805 5 87554 "EOEEEOEEEOEEEEOO" := by unfold Path; decide +kernel
  rw [show X (5286360+5308416*j) = 15859082+15925248*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1146L12 (j : Nat) :
    Path (Y (5286360+5308416*j)) 16 (176411+177147*j) 4 356 "EEOOOEEOEEEEEEEE" := by
  have book : Path 142731740 16 176411 4 356 "EEOOOEEOEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (5286360+5308416*j) = 142731740+143327232*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r1146R12 (j : Nat) :
    Path (X (1174732+1179648*j)) 17 (176411+177147*j) 8 279514 "EOOEEOEEOEEOEOOEO" := by
  have book : Path 3524198 17 176411 8 279514 "EOOEEOEEOEEOEOOEO" := by unfold Path; decide +kernel
  rw [show X (1174732+1179648*j) = 3524198+3538944*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1146L13 (j : Nat) :
    Path (Y (1174732+1179648*j)) 17 (19601+19683*j) 4 1768 "EEEOOEEOEEOEEEEEE" := by
  have book : Path 31717784 17 19601 4 1768 "EEEOOEEOEEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (1174732+1179648*j) = 31717784+31850496*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1146R13 (j : Nat) :
    Path (X (12232+12288*j)) 12 (19601+19683*j) 7 27170 "EOEEOEOEOOOO" := by
  have book : Path 36698 12 19601 7 27170 "EOEEOEOEOOOO" := by unfold Path; decide +kernel
  rw [show X (12232+12288*j) = 36698+36864*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1146L14 (j : Nat) :
    Path (Y (12232+12288*j)) 12 (19595+19683*j) 5 2108 "EEOOEOEEOOEE" := by
  have book : Path 330284 12 19595 5 2108 "EEOOEOEEOOEE" := by unfold Path; decide +kernel
  rw [show Y (12232+12288*j) = 330284+331776*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1146R14 (j : Nat) :
    Path (Y (1146+1152*j)) 7 (19595+19683*j) 4 238 "EOEOOEO" := by
  have book : Path 30962 7 19595 4 238 "EOEOOEO" := by unfold Path; decide +kernel
  rw [show Y (1146+1152*j) = 30962+31104*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid1146_0 (rem : Outside01) (j : Nat) : Transfer (2296+2304*j) := by
  refine exterior rem ⟨1, 1149+1152*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=574+576*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid1146_1 (rem : Outside01) (j : Nat) : Transfer (3444+3456*j) := by
  refine exterior rem ⟨1, 1723+1728*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=861+864*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid1146_2 (rem : Outside01) (j : Nat) : Transfer (9178+9216*j) := by
  rw [show 9178+9216*j=250+288*(31+32*j) by omega]
  exact Base0Rank2Partial.transfer250 rem (31+32*j)

private theorem paid1146_3 (rem : Outside01) (j : Nat) : Transfer (61956+62208*j) := by
  refine exterior rem ⟨1, 30979+31104*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=15489+15552*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid1146_4 (rem : Outside01) (j : Nat) : Transfer (73426+73728*j) := by
  rw [show 73426+73728*j=274+288*(254+256*j) by omega]
  exact Base0Rank2Partial.transfer274 rem (254+256*j)

private theorem paid1146_5 (rem : Outside01) (j : Nat) : Transfer (48949+49152*j) := by
  refine exterior rem ⟨0, 48951+49152*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=12237+12288*j by omega]
    constructor <;> omega

private theorem paid1146_6 (rem : Outside01) (j : Nat) : Transfer (391597+393216*j) := by
  refine exterior rem ⟨0, 391599+393216*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=97899+98304*j by omega]
    constructor <;> omega

private theorem paid1146_7 (rem : Outside01) (j : Nat) : Transfer (3853909989+3869835264*j) := by
  refine exterior rem ⟨0, 3853909991+3869835264*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=963477497+967458816*j by omega]
    constructor <;> omega

private theorem paid1146_8 (rem : Outside01) (j : Nat) : Transfer (541956091+544195584*j) := by
  refine exterior rem ⟨0, 541956093+544195584*j,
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

private theorem paid1146_9 (rem : Outside01) (j : Nat) : Transfer (7929850+7962624*j) := by
  rw [show 7929850+7962624*j=58+288*(27534+27648*j) by omega]
  exact Base0Rank2Partial.transfer58 rem (27534+27648*j)

private theorem paid1146_10 (rem : Outside01) (j : Nat) : Transfer (97897+98304*j) := by
  refine exterior rem ⟨0, 97899+98304*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=24474+24576*j by omega]
    constructor <;> omega

private theorem paid1146_11 (rem : Outside01) (j : Nat) : Transfer (5286360+5308416*j) := by
  refine exterior rem ⟨1, 2643181+2654208*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1321590+1327104*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid1146_12 (rem : Outside01) (j : Nat) : Transfer (1174732+1179648*j) := by
  refine exterior rem ⟨1, 587367+589824*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=293683+294912*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid1146_13 (rem : Outside01) (j : Nat) : Transfer (12232+12288*j) := by
  refine exterior rem ⟨1, 6117+6144*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=3058+3072*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

theorem transfer1146 (rem : Outside01) (j : Nat) : Transfer (1146+1152*j) := by
  intro hx
  have h0 := paid1146_0 rem j (transport (r1146L0 j) (r1146R0 j) hx)
  have h1 := paid1146_1 rem j (transport (r1146L1 j) (r1146R1 j) h0)
  have h2 := paid1146_2 rem j (transport (r1146L2 j) (r1146R2 j) h1)
  have h3 := paid1146_3 rem j (transport (r1146L3 j) (r1146R3 j) h2)
  have h4 := paid1146_4 rem j (transport (r1146L4 j) (r1146R4 j) h3)
  have h5 := paid1146_5 rem j (transport (r1146L5 j) (r1146R5 j) h4)
  have h6 := paid1146_6 rem j (transport (r1146L6 j) (r1146R6 j) h5)
  have h7 := paid1146_7 rem j (transport (r1146L7 j) (r1146R7 j) h6)
  have h8 := paid1146_8 rem j (transport (r1146L8 j) (r1146R8 j) h7)
  have h9 := paid1146_9 rem j (transport (r1146L9 j) (r1146R9 j) h8)
  have h10 := paid1146_10 rem j (transport (r1146L10 j) (r1146R10 j) h9)
  have h11 := paid1146_11 rem j (transport (r1146L11 j) (r1146R11 j) h10)
  have h12 := paid1146_12 rem j (transport (r1146L12 j) (r1146R12 j) h11)
  have h13 := paid1146_13 rem j (transport (r1146L13 j) (r1146R13 j) h12)
  exact transport (r1146L14 j) (r1146R14 j) h13

theorem transfer90mod96 (rem : Outside01) (j : Nat) : Transfer (90+96*j) := by
  have split : j%12=0 ∨ j%12=1 ∨ j%12=2 ∨ j%12=3 ∨ j%12=4 ∨ j%12=5 ∨ j%12=6 ∨ j%12=7 ∨ j%12=8 ∨ j%12=9 ∨ j%12=10 ∨ j%12=11 := by omega
  rcases split with h | h | h | h | h | h | h | h | h | h | h | h
  · rw [show 90+96*j=90+1152*(j/12) by omega]
    exact transfer90 rem (j/12)
  · rw [show 90+96*j=186+1152*(j/12) by omega]
    exact transfer186 rem (j/12)
  · rw [show 90+96*j=282+1152*(j/12) by omega]
    exact transfer282 rem (j/12)
  · rw [show 90+96*j=378+1152*(j/12) by omega]
    exact transfer378 rem (j/12)
  · rw [show 90+96*j=474+1152*(j/12) by omega]
    exact transfer474 rem (j/12)
  · rw [show 90+96*j=570+1152*(j/12) by omega]
    exact transfer570 rem (j/12)
  · rw [show 90+96*j=666+1152*(j/12) by omega]
    exact transfer666 rem (j/12)
  · rw [show 90+96*j=762+1152*(j/12) by omega]
    exact transfer762 rem (j/12)
  · rw [show 90+96*j=858+1152*(j/12) by omega]
    exact transfer858 rem (j/12)
  · rw [show 90+96*j=954+1152*(j/12) by omega]
    exact transfer954 rem (j/12)
  · rw [show 90+96*j=1050+1152*(j/12) by omega]
    exact transfer1050 rem (j/12)
  · rw [show 90+96*j=1146+1152*(j/12) by omega]
    exact transfer1146 rem (j/12)

-- Supplement 2, progression 10+768*j.

theorem r10L0 (j : Nat) :
    Path (X (10+768*j)) 8 (2+81*j) 2 224 "EEEEEOEO" := by
  have book : Path 32 8 2 2 224 "EEEEEOEO" := by unfold Path; decide +kernel
  rw [show X (10+768*j) = 32+2304*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r10R0 (j : Nat) :
    Path (X (1+96*j)) 5 (2+81*j) 2 19 "OEEEO" := by
  have book : Path 5 5 2 2 19 "OEEEO" := by unfold Path; decide +kernel
  rw [show X (1+96*j) = 5+288*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r10L1 (j : Nat) :
    Path (Y (1+96*j)) 5 (121+6561*j) 4 65 "OOOOE" := by
  have book : Path 47 5 121 4 65 "OOOOE" := by unfold Path; decide +kernel
  rw [show Y (1+96*j) = 47+2592*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r10R1 (j : Nat) :
    Path (X (82+4608*j)) 9 (121+6561*j) 5 1688 "EEEOOOOOE" := by
  have book : Path 248 9 121 5 1688 "EEEOOOOOE" := by unfold Path; decide +kernel
  rw [show X (82+4608*j) = 248+13824*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r10L2 (j : Nat) :
    Path (Y (82+4608*j)) 9 (118+6561*j) 3 98 "EOEEOOEEE" := by
  have book : Path 2234 9 118 3 98 "EOEEOOEEE" := by unfold Path; decide +kernel
  rw [show Y (82+4608*j) = 2234+124416*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r10R2 (j : Nat) :
    Path (X (1314+73728*j)) 13 (118+6561*j) 5 8264 "EEEOEEOEOOEOE" := by
  have book : Path 3944 13 118 5 8264 "EEEOEEOEOOEOE" := by unfold Path; decide +kernel
  rw [show X (1314+73728*j) = 3944+221184*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r10L3 (j : Nat) :
    Path (Y (1314+73728*j)) 13 (13+729*j) 1 2 "EOEEEEEEEEEEE" := by
  have book : Path 35498 13 13 1 2 "EOEEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (1314+73728*j) = 35498+1990656*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r10R3 (j : Nat) :
    Path (X (24+1536*j)) 9 (13+729*j) 4 662 "EOEEEOOOE" := by
  have book : Path 74 9 13 4 662 "EOEEEOOOE" := by unfold Path; decide +kernel
  rw [show X (24+1536*j) = 74+4608*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r10L4 (j : Nat) :
    Path (Y (24+1536*j)) 9 (319+19683*j) 5 1004 "EEOOOEOOE" := by
  have book : Path 668 9 319 5 1004 "EEOOOEOOE" := by unfold Path; decide +kernel
  rw [show Y (24+1536*j) = 668+41472*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r10R4 (j : Nat) :
    Path (X (6346+393216*j)) 17 (319+19683*j) 7 171488 "EEEEEOOEEOOOOEEOE" := by
  have book : Path 19040 17 319 7 171488 "EEEEEOOEEOOOOEEOE" := by unfold Path; decide +kernel
  rw [show X (6346+393216*j) = 19040+1179648*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r10L5 (j : Nat) :
    Path (Y (6346+393216*j)) 17 (2861+177147*j) 7 228298 "EOEOEEEOEOEEOEEOO" := by
  have book : Path 171362 17 2861 7 228298 "EOEOEEEOEOEEOEEOO" := by unfold Path; decide +kernel
  rw [show Y (6346+393216*j) = 171362+10616832*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r10R5 (j : Nat) :
    Path (X (3168+196608*j)) 16 (2861+177147*j) 9 391898 "EOEOEEOEOOEOEOOO" := by
  have book : Path 9506 16 2861 9 391898 "EOEOEEOEOOEOEOOO" := by unfold Path; decide +kernel
  rw [show X (3168+196608*j) = 9506+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r10L6 (j : Nat) :
    Path (Y (3168+196608*j)) 16 (107+6561*j) 4 82316 "EEOEEOEEEEEEEEOO" := by
  have book : Path 85556 16 107 4 82316 "EEOEEOEEEEEEEEOO" := by unfold Path; decide +kernel
  rw [show Y (3168+196608*j) = 85556+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r10R6 (j : Nat) :
    Path (X (1570+98304*j)) 15 (107+6561*j) 6 71128 "EEEOEEOEEOOEEOO" := by
  have book : Path 4712 15 107 6 71128 "EEEOEEOEEOOEEOO" := by unfold Path; decide +kernel
  rw [show X (1570+98304*j) = 4712+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r10L7 (j : Nat) :
    Path (Y (1570+98304*j)) 15 (35+2187*j) 3 1810 "EOEEEEEEOEOEEEE" := by
  have book : Path 42410 15 35 3 1810 "EOEEEEEEOEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (1570+98304*j) = 42410+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r10R7 (j : Nat) :
    Path (X (162+10368*j)) 7 (35+2187*j) 2 88 "EEEOEEO" := by
  have book : Path 488 7 35 2 88 "EEEOEEO" := by unfold Path; decide +kernel
  rw [show X (162+10368*j) = 488+31104*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r10L8 (j : Nat) :
    Path (Y (162+10368*j)) 7 (103+6561*j) 1 2 "EOEEEEE" := by
  have book : Path 4394 7 103 1 2 "EOEEEEE" := by unfold Path; decide +kernel
  rw [show Y (162+10368*j) = 4394+279936*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r10R8 (j : Nat) :
    Path (X (378+24576*j)) 13 (103+6561*j) 6 15632 "EEEEOOOEOEOOE" := by
  have book : Path 1136 13 103 6 15632 "EEEEOOOEOEOOE" := by unfold Path; decide +kernel
  rw [show X (378+24576*j) = 1136+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r10L9 (j : Nat) :
    Path (Y (378+24576*j)) 13 (8194+531441*j) 8 32462 "EOEOOEOOEOOOE" := by
  have book : Path 10226 13 8194 8 32462 "EOEOOEOOEOOOE" := by unfold Path; decide +kernel
  rw [show Y (378+24576*j) = 10226+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r10R9 (j : Nat) :
    Path (X (3408+221184*j)) 13 (8194+531441*j) 8 32462 "EOEOOEOOEOOOE" := by
  have book : Path 10226 13 8194 8 32462 "EOEOOEOOEOOOE" := by unfold Path; decide +kernel
  rw [show X (3408+221184*j) = 10226+663552*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r10L10 (j : Nat) :
    Path (Y (3408+221184*j)) 13 (8191+531441*j) 6 6428 "EEOEOEOOOOEEE" := by
  have book : Path 92036 13 8191 6 6428 "EEOEOEOOOOEEE" := by unfold Path; decide +kernel
  rw [show Y (3408+221184*j) = 92036+5971968*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r10R10 (j : Nat) :
    Path (X (17256+1119744*j)) 9 (8191+531441*j) 4 422 "EOEEOOEOE" := by
  have book : Path 51770 9 8191 4 422 "EOEEOOEOE" := by unfold Path; decide +kernel
  rw [show X (17256+1119744*j) = 51770+3359232*j by unfold X; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r10L11 (j : Nat) :
    Path (Y (17256+1119744*j)) 9 (24571+1594323*j) 3 188 "EEOOEEEOE" := by
  have book : Path 465932 9 24571 3 188 "EEOOEEEOE" := by unfold Path; decide +kernel
  rw [show Y (17256+1119744*j) = 465932+30233088*j by unfold Y; omega]
  exact liftAffine (z:=59049) book (by decide) (by decide) j

theorem r10R11 (j : Nat) :
    Path (X (40903+2654208*j)) 15 (24571+1594323*j) 8 35657 "OOOEEEOEOOEOEOE" := by
  have book : Path 122711 15 24571 8 35657 "OOOEEEOEOOEOEOE" := by unfold Path; decide +kernel
  rw [show X (40903+2654208*j) = 122711+7962624*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r10L12 (j : Nat) :
    Path (Y (40903+2654208*j)) 15 (910+59049*j) 3 53 "OEOEEOEEEEEEEEE" := by
  have book : Path 1104401 15 910 3 53 "OEOEEOEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (40903+2654208*j) = 1104401+71663616*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r10R12 (j : Nat) :
    Path (X (163554+10616832*j)) 17 (910+59049*j) 5 44168 "EEEOEEEEEOOEOOEEE" := by
  have book : Path 490664 17 910 5 44168 "EEEOEEEEEOOEOOEEE" := by unfold Path; decide +kernel
  rw [show X (163554+10616832*j) = 490664+31850496*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r10L13 (j : Nat) :
    Path (Y (163554+10616832*j)) 17 (2729+177147*j) 4 1270 "EOEEEEOOOEEEEEEEE" := by
  have book : Path 4415978 17 2729 4 1270 "EOEEEEOOOEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (163554+10616832*j) = 4415978+286654464*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r10R13 (j : Nat) :
    Path (X (4539+294912*j)) 15 (2729+177147*j) 8 69613 "OOEEOEEOEOOEOEO" := by
  have book : Path 13619 15 2729 8 69613 "OOEEOEEOEOOEOEO" := by unfold Path; decide +kernel
  rw [show X (4539+294912*j) = 13619+884736*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r10L14 (j : Nat) :
    Path (Y (4539+294912*j)) 15 (101+6561*j) 3 97 "OEEOEEOEEEEEEEE" := by
  have book : Path 122573 15 101 3 97 "OEEOEEOEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (4539+294912*j) = 122573+7962624*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r10R14 (j : Nat) :
    Path (X (370+24576*j)) 13 (101+6561*j) 6 16744 "EEEOOEOEEOOEO" := by
  have book : Path 1112 13 101 6 16744 "EEEOOEOEEOOEO" := by unfold Path; decide +kernel
  rw [show X (370+24576*j) = 1112+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r10L15 (j : Nat) :
    Path (Y (370+24576*j)) 13 (11+729*j) 2 22 "EOEEOEEEEEEEE" := by
  have book : Path 10010 13 11 2 22 "EOEEOEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (370+24576*j) = 10010+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r10R15 (j : Nat) :
    Path (X (21+1536*j)) 9 (11+729*j) 4 367 "OEOEOEEEO" := by
  have book : Path 65 9 11 4 367 "OEOEOEEEO" := by unfold Path; decide +kernel
  rw [show X (21+1536*j) = 65+4608*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r10L16 (j : Nat) :
    Path (Y (21+1536*j)) 9 (31+2187*j) 3 23 "OOEOEEEEE" := by
  have book : Path 587 9 31 3 23 "OOEOEEEEE" := by unfold Path; decide +kernel
  rw [show Y (21+1536*j) = 587+41472*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r10R16 (j : Nat) :
    Path (Y (10+768*j)) 8 (31+2187*j) 3 106 "EOEOEEOE" := by
  have book : Path 290 8 31 3 106 "EOEOEEOE" := by unfold Path; decide +kernel
  rw [show Y (10+768*j) = 290+20736*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid10_0 (rem : Outside01) (j : Nat) : Transfer (1+96*j) := by
  refine exterior rem ⟨0, 3+96*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=0+24*j by omega]
    constructor <;> omega

private theorem paid10_1 (rem : Outside01) (j : Nat) : Transfer (82+4608*j) := by
  rw [show 82+4608*j=82+96*(0+48*j) by omega]
  exact Base0Rank2Partial.transfer82mod96 rem (0+48*j)

private theorem paid10_2 (rem : Outside01) (j : Nat) : Transfer (1314+73728*j) := by
  rw [show 1314+73728*j=66+96*(13+768*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (13+768*j)

private theorem paid10_3 (rem : Outside01) (j : Nat) : Transfer (24+1536*j) := by
  refine exterior rem ⟨1, 13+768*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=6+384*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid10_4 (rem : Outside01) (j : Nat) : Transfer (6346+393216*j) := by
  rw [show 6346+393216*j=202+768*(8+512*j) by omega]
  exact transfer202 rem (8+512*j)

private theorem paid10_5 (rem : Outside01) (j : Nat) : Transfer (3168+196608*j) := by
  refine exterior rem ⟨1, 1585+98304*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=792+49152*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid10_6 (rem : Outside01) (j : Nat) : Transfer (1570+98304*j) := by
  rw [show 1570+98304*j=34+96*(16+1024*j) by omega]
  exact transfer34mod96 rem (16+1024*j)

private theorem paid10_7 (rem : Outside01) (j : Nat) : Transfer (162+10368*j) := by
  rw [show 162+10368*j=66+96*(1+108*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (1+108*j)

private theorem paid10_8 (rem : Outside01) (j : Nat) : Transfer (378+24576*j) := by
  rw [show 378+24576*j=90+96*(3+256*j) by omega]
  exact transfer90mod96 rem (3+256*j)

private theorem paid10_9 (rem : Outside01) (j : Nat) : Transfer (3408+221184*j) := by
  refine exterior rem ⟨1, 1705+110592*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=852+55296*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid10_10 (rem : Outside01) (j : Nat) : Transfer (17256+1119744*j) := by
  refine exterior rem ⟨1, 8629+559872*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=4314+279936*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid10_11 (rem : Outside01) (j : Nat) : Transfer (40903+2654208*j) := by
  refine exterior rem ⟨0, 40905+2654208*j,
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

private theorem paid10_12 (rem : Outside01) (j : Nat) : Transfer (163554+10616832*j) := by
  rw [show 163554+10616832*j=66+96*(1703+110592*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (1703+110592*j)

private theorem paid10_13 (rem : Outside01) (j : Nat) : Transfer (4539+294912*j) := by
  refine exterior rem ⟨0, 4541+294912*j,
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

private theorem paid10_14 (rem : Outside01) (j : Nat) : Transfer (370+24576*j) := by
  rw [show 370+24576*j=82+96*(3+256*j) by omega]
  exact Base0Rank2Partial.transfer82mod96 rem (3+256*j)

private theorem paid10_15 (rem : Outside01) (j : Nat) : Transfer (21+1536*j) := by
  refine exterior rem ⟨0, 23+1536*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=5+384*j by omega]
    constructor <;> omega

theorem transfer10 (rem : Outside01) (j : Nat) : Transfer (10+768*j) := by
  intro hx
  have h0 := paid10_0 rem j (transport (r10L0 j) (r10R0 j) hx)
  have h1 := paid10_1 rem j (transport (r10L1 j) (r10R1 j) h0)
  have h2 := paid10_2 rem j (transport (r10L2 j) (r10R2 j) h1)
  have h3 := paid10_3 rem j (transport (r10L3 j) (r10R3 j) h2)
  have h4 := paid10_4 rem j (transport (r10L4 j) (r10R4 j) h3)
  have h5 := paid10_5 rem j (transport (r10L5 j) (r10R5 j) h4)
  have h6 := paid10_6 rem j (transport (r10L6 j) (r10R6 j) h5)
  have h7 := paid10_7 rem j (transport (r10L7 j) (r10R7 j) h6)
  have h8 := paid10_8 rem j (transport (r10L8 j) (r10R8 j) h7)
  have h9 := paid10_9 rem j (transport (r10L9 j) (r10R9 j) h8)
  have h10 := paid10_10 rem j (transport (r10L10 j) (r10R10 j) h9)
  have h11 := paid10_11 rem j (transport (r10L11 j) (r10R11 j) h10)
  have h12 := paid10_12 rem j (transport (r10L12 j) (r10R12 j) h11)
  have h13 := paid10_13 rem j (transport (r10L13 j) (r10R13 j) h12)
  have h14 := paid10_14 rem j (transport (r10L14 j) (r10R14 j) h13)
  have h15 := paid10_15 rem j (transport (r10L15 j) (r10R15 j) h14)
  exact transport (r10L16 j) (r10R16 j) h15

-- Supplement 2, progression 586+768*j.

theorem r586L0 (j : Nat) :
    Path (X (586+768*j)) 8 (188+243*j) 3 608 "EEEEEOOO" := by
  have book : Path 1760 8 188 3 608 "EEEEEOOO" := by unfold Path; decide +kernel
  rw [show X (586+768*j) = 1760+2304*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r586R0 (j : Nat) :
    Path (X (4714+6144*j)) 11 (188+243*j) 3 3136 "EEEEEEOEEOO" := by
  have book : Path 14144 11 188 3 3136 "EEEEEEOEEOO" := by unfold Path; decide +kernel
  rw [show X (4714+6144*j) = 14144+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r586L1 (j : Nat) :
    Path (Y (4714+6144*j)) 11 (135944+177147*j) 7 12586 "EOEOEOOEOOO" := by
  have book : Path 127298 11 135944 7 12586 "EOEOEOOEOOO" := by unfold Path; decide +kernel
  rw [show Y (4714+6144*j) = 127298+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r586R1 (j : Nat) :
    Path (X (42432+55296*j)) 11 (135944+177147*j) 7 12586 "EOEOEOOEOOO" := by
  have book : Path 127298 11 135944 7 12586 "EOEOEOOEOOO" := by unfold Path; decide +kernel
  rw [show X (42432+55296*j) = 127298+165888*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r586L2 (j : Nat) :
    Path (Y (42432+55296*j)) 11 (5035+6561*j) 2 524 "EEOEEEEEEOE" := by
  have book : Path 1145684 11 5035 2 524 "EEOEEEEEEOE" := by unfold Path; decide +kernel
  rw [show Y (42432+55296*j) = 1145684+1492992*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r586R2 (j : Nat) :
    Path (X (18850+24576*j)) 13 (5035+6561*j) 6 20312 "EEEOEEOOEOOOE" := by
  have book : Path 56552 13 5035 6 20312 "EEEOEEOOEOOOE" := by unfold Path; decide +kernel
  rw [show X (18850+24576*j) = 56552+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r586L3 (j : Nat) :
    Path (Y (18850+24576*j)) 13 (5033+6561*j) 4 3766 "EOEEEEEOEOOEE" := by
  have book : Path 508970 13 5033 4 3766 "EOEEEEEOEOOEE" := by unfold Path; decide +kernel
  rw [show Y (18850+24576*j) = 508970+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r586R3 (j : Nat) :
    Path (X (37698+49152*j)) 14 (5033+6561*j) 6 13688 "EEEOEOOEOEOOEE" := by
  have book : Path 113096 14 5033 6 13688 "EEEOEOOEOEOOEE" := by unfold Path; decide +kernel
  rw [show X (37698+49152*j) = 113096+147456*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r586L4 (j : Nat) :
    Path (Y (37698+49152*j)) 14 (15097+19683*j) 5 7810 "EOEEEOEOEOEEOE" := by
  have book : Path 1017866 14 15097 5 7810 "EOEEEOEOEOEEOE" := by unfold Path; decide +kernel
  rw [show Y (37698+49152*j) = 1017866+1327104*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r586R4 (j : Nat) :
    Path (X (47712+62208*j)) 8 (15097+19683*j) 3 106 "EOEOEEOE" := by
  have book : Path 143138 8 15097 3 106 "EOEOEEOE" := by unfold Path; decide +kernel
  rw [show X (47712+62208*j) = 143138+186624*j by unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r586L5 (j : Nat) :
    Path (Y (47712+62208*j)) 8 (45290+59049*j) 2 44 "EEOEEOEE" := by
  have book : Path 1288244 8 45290 2 44 "EEOEEOEE" := by unfold Path; decide +kernel
  rw [show Y (47712+62208*j) = 1288244+1679616*j by unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r586R5 (j : Nat) :
    Path (X (75396+98304*j)) 15 (45290+59049*j) 8 30130 "EOOOEOEOEOEOOEE" := by
  have book : Path 226190 15 45290 8 30130 "EOOOEOEOEOEOOEE" := by unfold Path; decide +kernel
  rw [show X (75396+98304*j) = 226190+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r586L6 (j : Nat) :
    Path (Y (75396+98304*j)) 15 (560+729*j) 2 28672 "EEEEEEEEEEEEOEO" := by
  have book : Path 2035712 15 560 2 28672 "EEEEEEEEEEEEOEO" := by unfold Path; decide +kernel
  rw [show Y (75396+98304*j) = 2035712+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r586R6 (j : Nat) :
    Path (X (588+768*j)) 8 (560+729*j) 4 314 "EOOEEOEO" := by
  have book : Path 1766 8 560 4 314 "EOOEEOEO" := by unfold Path; decide +kernel
  rw [show X (588+768*j) = 1766+2304*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r586L7 (j : Nat) :
    Path (Y (588+768*j)) 8 (559+729*j) 2 40 "EEEOOEEE" := by
  have book : Path 15896 8 559 2 40 "EEEOOEEE" := by unfold Path; decide +kernel
  rw [show Y (588+768*j) = 15896+20736*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r586R7 (j : Nat) :
    Path (X (56506+73728*j)) 13 (559+729*j) 3 2288 "EEEEOOEEEEEOE" := by
  have book : Path 169520 13 559 3 2288 "EEEEOOEEEEEOE" := by unfold Path; decide +kernel
  rw [show X (56506+73728*j) = 169520+221184*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r586L8 (j : Nat) :
    Path (Y (56506+73728*j)) 13 (15086+19683*j) 4 4270 "EOEOOEEEEEEEO" := by
  have book : Path 1525682 13 15086 4 4270 "EOEOOEEEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (56506+73728*j) = 1525682+1990656*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r586R8 (j : Nat) :
    Path (X (3972+5184*j)) 6 (15086+19683*j) 4 146 "EOOOEO" := by
  have book : Path 11918 6 15086 4 146 "EOOOEO" := by unfold Path; decide +kernel
  rw [show X (3972+5184*j) = 11918+15552*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r586L9 (j : Nat) :
    Path (Y (3972+5184*j)) 6 (1676+2187*j) 0 0 "EEEEEE" := by
  have book : Path 107264 6 1676 0 0 "EEEEEE" := by unfold Path; decide +kernel
  rw [show Y (3972+5184*j) = 107264+139968*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r586R9 (j : Nat) :
    Path (X (4704+6144*j)) 11 (1676+2187*j) 5 2746 "EOEOEEOEOEO" := by
  have book : Path 14114 11 1676 5 2746 "EOEOEEOEOEO" := by unfold Path; decide +kernel
  rw [show X (4704+6144*j) = 14114+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r586L10 (j : Nat) :
    Path (Y (4704+6144*j)) 11 (1675+2187*j) 3 644 "EEOEEOEEEOE" := by
  have book : Path 127028 11 1675 3 644 "EEOEEOEEEOE" := by unfold Path; decide +kernel
  rw [show Y (4704+6144*j) = 127028+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r586R10 (j : Nat) :
    Path (X (1984+2592*j)) 5 (1675+2187*j) 2 14 "EOEOE" := by
  have book : Path 5954 5 1675 2 14 "EOEOE" := by unfold Path; decide +kernel
  rw [show X (1984+2592*j) = 5954+7776*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r586L11 (j : Nat) :
    Path (Y (1984+2592*j)) 5 (5024+6561*j) 1 4 "EEOEE" := by
  have book : Path 53588 5 5024 1 4 "EEOEE" := by unfold Path; decide +kernel
  rw [show Y (1984+2592*j) = 53588+69984*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r586R11 (j : Nat) :
    Path (X (18810+24576*j)) 13 (5024+6561*j) 6 17680 "EEEEOOOEOEOEO" := by
  have book : Path 56432 13 5024 6 17680 "EEEEOOOEOEOEO" := by unfold Path; decide +kernel
  rw [show X (18810+24576*j) = 56432+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r586L12 (j : Nat) :
    Path (Y (18810+24576*j)) 13 (406775+531441*j) 8 34510 "EOEOOEOOEOOEO" := by
  have book : Path 507890 13 406775 8 34510 "EOEOOEOOEOOEO" := by unfold Path; decide +kernel
  rw [show Y (18810+24576*j) = 507890+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r586R12 (j : Nat) :
    Path (X (190459+248832*j)) 10 (406775+531441*j) 6 2309 "OOEEOEOOEO" := by
  have book : Path 571379 10 406775 6 2309 "OOEEOEOOEO" := by unfold Path; decide +kernel
  rw [show X (190459+248832*j) = 571379+746496*j by unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r586L13 (j : Nat) :
    Path (Y (190459+248832*j)) 10 (45197+59049*j) 2 11 "OEEOEEEEEE" := by
  have book : Path 5142413 10 45197 2 11 "OEEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (190459+248832*j) = 5142413+6718464*j by unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r586R13 (j : Nat) :
    Path (X (4701+6144*j)) 11 (45197+59049*j) 8 20551 "OEOOEEOOOOO" := by
  have book : Path 14105 11 45197 8 20551 "OEOOEEOOOOO" := by unfold Path; decide +kernel
  rw [show X (4701+6144*j) = 14105+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r586L14 (j : Nat) :
    Path (Y (4701+6144*j)) 11 (15065+19683*j) 5 4999 "OOEEEEEEOOO" := by
  have book : Path 126947 11 15065 5 4999 "OOEEEEEEOOO" := by unfold Path; decide +kernel
  rw [show Y (4701+6144*j) = 126947+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r586R14 (j : Nat) :
    Path (X (18802+24576*j)) 13 (15065+19683*j) 7 48184 "EEEOOEOEEOOOO" := by
  have book : Path 56408 13 15065 7 48184 "EEEOOEOEEOOOO" := by unfold Path; decide +kernel
  rw [show X (18802+24576*j) = 56408+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r586L15 (j : Nat) :
    Path (Y (18802+24576*j)) 13 (5021+6561*j) 4 10438 "EOEEOEEEEEEOO" := by
  have book : Path 507674 13 5021 4 10438 "EOEEOEEEEEEOO" := by unfold Path; decide +kernel
  rw [show Y (18802+24576*j) = 507674+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r586R15 (j : Nat) :
    Path (X (150418+196608*j)) 16 (5021+6561*j) 6 90632 "EEEOOOEEEOEEEEOO" := by
  have book : Path 451256 16 5021 6 90632 "EEEOOOEEEOEEEEOO" := by unfold Path; decide +kernel
  rw [show X (150418+196608*j) = 451256+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r586L16 (j : Nat) :
    Path (Y (150418+196608*j)) 16 (15059+19683*j) 5 9266 "EOEEOOOEEEEEEOEE" := by
  have book : Path 4061306 16 15059 5 9266 "EOEEOOOEEEEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (150418+196608*j) = 4061306+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r586R16 (j : Nat) :
    Path (X (2643+3456*j)) 7 (15059+19683*j) 5 319 "OOEOOEO" := by
  have book : Path 7931 7 15059 5 319 "OOEOOEO" := by unfold Path; decide +kernel
  rw [show X (2643+3456*j) = 7931+10368*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r586L17 (j : Nat) :
    Path (Y (2643+3456*j)) 7 (1673+2187*j) 1 1 "OEEEEEE" := by
  have book : Path 71381 7 1673 1 1 "OEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (2643+3456*j) = 71381+93312*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r586R17 (j : Nat) :
    Path (X (1320+1728*j)) 6 (1673+2187*j) 3 98 "EOEEOO" := by
  have book : Path 3962 6 1673 3 98 "EOEEOO" := by unfold Path; decide +kernel
  rw [show X (1320+1728*j) = 3962+5184*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r586L18 (j : Nat) :
    Path (Y (1320+1728*j)) 6 (5015+6561*j) 2 20 "EEOOEE" := by
  have book : Path 35660 6 5015 2 20 "EEOOEE" := by unfold Path; decide +kernel
  rw [show Y (1320+1728*j) = 35660+46656*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r586R18 (j : Nat) :
    Path (X (3520+4608*j)) 9 (5015+6561*j) 5 1114 "EOEOEOOEO" := by
  have book : Path 10562 9 5015 5 1114 "EOEOEOOEO" := by unfold Path; decide +kernel
  rw [show X (3520+4608*j) = 10562+13824*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r586L19 (j : Nat) :
    Path (Y (3520+4608*j)) 9 (557+729*j) 1 4 "EEOEEEEEE" := by
  have book : Path 95060 9 557 1 4 "EEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (3520+4608*j) = 95060+124416*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r586R19 (j : Nat) :
    Path (Y (586+768*j)) 8 (557+729*j) 2 14 "EOEOEEEE" := by
  have book : Path 15842 8 557 2 14 "EOEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (586+768*j) = 15842+20736*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid586_0 (rem : Outside01) (j : Nat) : Transfer (4714+6144*j) := by
  rw [show 4714+6144*j=106+768*(6+8*j) by omega]
  exact transfer106 rem (6+8*j)

private theorem paid586_1 (rem : Outside01) (j : Nat) : Transfer (42432+55296*j) := by
  refine exterior rem ⟨1, 21217+27648*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=10608+13824*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid586_2 (rem : Outside01) (j : Nat) : Transfer (18850+24576*j) := by
  rw [show 18850+24576*j=34+96*(196+256*j) by omega]
  exact transfer34mod96 rem (196+256*j)

private theorem paid586_3 (rem : Outside01) (j : Nat) : Transfer (37698+49152*j) := by
  rw [show 37698+49152*j=66+96*(392+512*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (392+512*j)

private theorem paid586_4 (rem : Outside01) (j : Nat) : Transfer (47712+62208*j) := by
  refine exterior rem ⟨1, 23857+31104*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=11928+15552*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid586_5 (rem : Outside01) (j : Nat) : Transfer (75396+98304*j) := by
  refine exterior rem ⟨1, 37699+49152*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=18849+24576*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid586_6 (rem : Outside01) (j : Nat) : Transfer (588+768*j) := by
  refine exterior rem ⟨1, 295+384*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=147+192*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid586_7 (rem : Outside01) (j : Nat) : Transfer (56506+73728*j) := by
  rw [show 56506+73728*j=58+96*(588+768*j) by omega]
  exact Base0Rank2Partial.transfer58mod96 rem (588+768*j)

private theorem paid586_8 (rem : Outside01) (j : Nat) : Transfer (3972+5184*j) := by
  refine exterior rem ⟨1, 1987+2592*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=993+1296*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid586_9 (rem : Outside01) (j : Nat) : Transfer (4704+6144*j) := by
  refine exterior rem ⟨1, 2353+3072*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1176+1536*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid586_10 (rem : Outside01) (j : Nat) : Transfer (1984+2592*j) := by
  refine exterior rem ⟨1, 993+1296*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=496+648*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid586_11 (rem : Outside01) (j : Nat) : Transfer (18810+24576*j) := by
  rw [show 18810+24576*j=90+96*(195+256*j) by omega]
  exact transfer90mod96 rem (195+256*j)

private theorem paid586_12 (rem : Outside01) (j : Nat) : Transfer (190459+248832*j) := by
  refine exterior rem ⟨0, 190461+248832*j,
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

private theorem paid586_13 (rem : Outside01) (j : Nat) : Transfer (4701+6144*j) := by
  refine exterior rem ⟨0, 4703+6144*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=1175+1536*j by omega]
    constructor <;> omega

private theorem paid586_14 (rem : Outside01) (j : Nat) : Transfer (18802+24576*j) := by
  rw [show 18802+24576*j=82+96*(195+256*j) by omega]
  exact Base0Rank2Partial.transfer82mod96 rem (195+256*j)

private theorem paid586_15 (rem : Outside01) (j : Nat) : Transfer (150418+196608*j) := by
  rw [show 150418+196608*j=82+96*(1566+2048*j) by omega]
  exact Base0Rank2Partial.transfer82mod96 rem (1566+2048*j)

private theorem paid586_16 (rem : Outside01) (j : Nat) : Transfer (2643+3456*j) := by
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

private theorem paid586_17 (rem : Outside01) (j : Nat) : Transfer (1320+1728*j) := by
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

private theorem paid586_18 (rem : Outside01) (j : Nat) : Transfer (3520+4608*j) := by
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

theorem transfer586 (rem : Outside01) (j : Nat) : Transfer (586+768*j) := by
  intro hx
  have h0 := paid586_0 rem j (transport (r586L0 j) (r586R0 j) hx)
  have h1 := paid586_1 rem j (transport (r586L1 j) (r586R1 j) h0)
  have h2 := paid586_2 rem j (transport (r586L2 j) (r586R2 j) h1)
  have h3 := paid586_3 rem j (transport (r586L3 j) (r586R3 j) h2)
  have h4 := paid586_4 rem j (transport (r586L4 j) (r586R4 j) h3)
  have h5 := paid586_5 rem j (transport (r586L5 j) (r586R5 j) h4)
  have h6 := paid586_6 rem j (transport (r586L6 j) (r586R6 j) h5)
  have h7 := paid586_7 rem j (transport (r586L7 j) (r586R7 j) h6)
  have h8 := paid586_8 rem j (transport (r586L8 j) (r586R8 j) h7)
  have h9 := paid586_9 rem j (transport (r586L9 j) (r586R9 j) h8)
  have h10 := paid586_10 rem j (transport (r586L10 j) (r586R10 j) h9)
  have h11 := paid586_11 rem j (transport (r586L11 j) (r586R11 j) h10)
  have h12 := paid586_12 rem j (transport (r586L12 j) (r586R12 j) h11)
  have h13 := paid586_13 rem j (transport (r586L13 j) (r586R13 j) h12)
  have h14 := paid586_14 rem j (transport (r586L14 j) (r586R14 j) h13)
  have h15 := paid586_15 rem j (transport (r586L15 j) (r586R15 j) h14)
  have h16 := paid586_16 rem j (transport (r586L16 j) (r586R16 j) h15)
  have h17 := paid586_17 rem j (transport (r586L17 j) (r586R17 j) h16)
  have h18 := paid586_18 rem j (transport (r586L18 j) (r586R18 j) h17)
  exact transport (r586L19 j) (r586R19 j) h18

-- Supplement 2, progression 298+2304*j.

theorem r298L0 (j : Nat) :
    Path (X (298+2304*j)) 8 (11+81*j) 1 128 "EEEEEEEO" := by
  have book : Path 896 8 11 1 128 "EEEEEEEO" := by unfold Path; decide +kernel
  rw [show X (298+2304*j) = 896+6912*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r298R0 (j : Nat) :
    Path (X (202+1536*j)) 9 (11+81*j) 2 160 "EEEEEOOEE" := by
  have book : Path 608 9 11 2 160 "EEEEEOOEE" := by unfold Path; decide +kernel
  rw [show X (202+1536*j) = 608+4608*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r298L1 (j : Nat) :
    Path (Y (202+1536*j)) 9 (289+2187*j) 3 170 "EOEOEEEOE" := by
  have book : Path 5474 9 289 3 170 "EOEOEEEOE" := by unfold Path; decide +kernel
  rw [show Y (202+1536*j) = 5474+41472*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r298R1 (j : Nat) :
    Path (X (3243+24576*j)) 13 (289+2187*j) 5 2855 "OOEEEOEOEEEOE" := by
  have book : Path 9731 13 289 5 2855 "OOEEEOEOEEEOE" := by unfold Path; decide +kernel
  rw [show X (3243+24576*j) = 9731+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r298L2 (j : Nat) :
    Path (Y (3243+24576*j)) 13 (866+6561*j) 4 211 "OEEOOEOEEEEEE" := by
  have book : Path 87581 13 866 4 211 "OEEOOEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (3243+24576*j) = 87581+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r298R2 (j : Nat) :
    Path (X (1618+12288*j)) 12 (866+6561*j) 6 7112 "EEEOOOOOEEEO" := by
  have book : Path 4856 12 866 6 7112 "EEEOOOOOEEEO" := by unfold Path; decide +kernel
  rw [show X (1618+12288*j) = 4856+36864*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r298L3 (j : Nat) :
    Path (Y (1618+12288*j)) 12 (2594+19683*j) 5 4466 "EOEEOOEEEOEO" := by
  have book : Path 43706 12 2594 5 4466 "EOEEOOEEEOEO" := by unfold Path; decide +kernel
  rw [show Y (1618+12288*j) = 43706+331776*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r298R3 (j : Nat) :
    Path (X (25890+196608*j)) 16 (2594+19683*j) 7 131720 "EEEOEEOEOOEOEOEO" := by
  have book : Path 77672 16 2594 7 131720 "EEEOEEOEOOEOEOEO" := by unfold Path; decide +kernel
  rw [show X (25890+196608*j) = 77672+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r298L4 (j : Nat) :
    Path (Y (25890+196608*j)) 16 (32+243*j) 1 2 "EOEEEEEEEEEEEEEE" := by
  have book : Path 699050 16 32 1 2 "EOEEEEEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (25890+196608*j) = 699050+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r298R4 (j : Nat) :
    Path (X (226+1728*j)) 6 (32+243*j) 1 8 "EEEOEE" := by
  have book : Path 680 6 32 1 8 "EEEOEE" := by unfold Path; decide +kernel
  rw [show X (226+1728*j) = 680+5184*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r298L5 (j : Nat) :
    Path (Y (226+1728*j)) 6 (287+2187*j) 1 2 "EOEEEE" := by
  have book : Path 6122 6 287 1 2 "EOEEEE" := by unfold Path; decide +kernel
  rw [show Y (226+1728*j) = 6122+46656*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r298R5 (j : Nat) :
    Path (X (600+4608*j)) 9 (287+2187*j) 4 982 "EOEEEOEOO" := by
  have book : Path 1802 9 287 4 982 "EOEEEOEOO" := by unfold Path; decide +kernel
  rw [show X (600+4608*j) = 1802+13824*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r298L6 (j : Nat) :
    Path (Y (600+4608*j)) 9 (2567+19683*j) 4 484 "EEOOOEEEO" := by
  have book : Path 16220 9 2567 4 484 "EEOOOEEEO" := by unfold Path; decide +kernel
  rw [show Y (600+4608*j) = 16220+124416*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r298R6 (j : Nat) :
    Path (X (900+6912*j)) 8 (2567+19683*j) 5 566 "EOOOEOEO" := by
  have book : Path 2702 8 2567 5 566 "EOOOEOEO" := by unfold Path; decide +kernel
  rw [show X (900+6912*j) = 2702+20736*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r298L7 (j : Nat) :
    Path (Y (900+6912*j)) 8 (95+729*j) 0 0 "EEEEEEEE" := by
  have book : Path 24320 8 95 0 0 "EEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (900+6912*j) = 24320+186624*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r298R7 (j : Nat) :
    Path (X (199+1536*j)) 9 (95+729*j) 4 121 "OOOEEEOEE" := by
  have book : Path 599 9 95 4 121 "OOOEEEOEE" := by unfold Path; decide +kernel
  rw [show X (199+1536*j) = 599+4608*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r298L8 (j : Nat) :
    Path (Y (199+1536*j)) 9 (854+6561*j) 4 415 "OEOEEOEEO" := by
  have book : Path 5393 9 854 4 415 "OEOEEOEEO" := by unfold Path; decide +kernel
  rw [show Y (199+1536*j) = 5393+41472*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r298R8 (j : Nat) :
    Path (X (448+3456*j)) 7 (854+6561*j) 4 286 "EOEOEOO" := by
  have book : Path 1346 7 854 4 286 "EOEOEOO" := by unfold Path; decide +kernel
  rw [show X (448+3456*j) = 1346+10368*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r298L9 (j : Nat) :
    Path (Y (448+3456*j)) 7 (284+2187*j) 1 4 "EEOEEEE" := by
  have book : Path 12116 7 284 1 4 "EEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (448+3456*j) = 12116+93312*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r298R9 (j : Nat) :
    Path (X (1593+12288*j)) 12 (284+2187*j) 5 1481 "OEEOEOEOEOEE" := by
  have book : Path 4781 12 284 5 1481 "OEEOEOEOEOEE" := by unfold Path; decide +kernel
  rw [show X (1593+12288*j) = 4781+36864*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r298L10 (j : Nat) :
    Path (Y (1593+12288*j)) 12 (851+6561*j) 4 185 "OOOEEEEOEEEE" := by
  have book : Path 43031 12 851 4 185 "OOOEEEEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (1593+12288*j) = 43031+331776*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r298R10 (j : Nat) :
    Path (Y (298+2304*j)) 8 (851+6561*j) 3 74 "EOEOEOEE" := by
  have book : Path 8066 8 851 3 74 "EOEOEOEE" := by unfold Path; decide +kernel
  rw [show Y (298+2304*j) = 8066+62208*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid298_0 (rem : Outside01) (j : Nat) : Transfer (202+1536*j) := by
  rw [show 202+1536*j=202+768*(0+2*j) by omega]
  exact transfer202 rem (0+2*j)

private theorem paid298_1 (rem : Outside01) (j : Nat) : Transfer (3243+24576*j) := by
  refine exterior rem ⟨0, 3245+24576*j,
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

private theorem paid298_2 (rem : Outside01) (j : Nat) : Transfer (1618+12288*j) := by
  rw [show 1618+12288*j=82+96*(16+128*j) by omega]
  exact Base0Rank2Partial.transfer82mod96 rem (16+128*j)

private theorem paid298_3 (rem : Outside01) (j : Nat) : Transfer (25890+196608*j) := by
  rw [show 25890+196608*j=66+96*(269+2048*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (269+2048*j)

private theorem paid298_4 (rem : Outside01) (j : Nat) : Transfer (226+1728*j) := by
  rw [show 226+1728*j=34+96*(2+18*j) by omega]
  exact transfer34mod96 rem (2+18*j)

private theorem paid298_5 (rem : Outside01) (j : Nat) : Transfer (600+4608*j) := by
  refine exterior rem ⟨1, 301+2304*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=150+1152*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid298_6 (rem : Outside01) (j : Nat) : Transfer (900+6912*j) := by
  refine exterior rem ⟨1, 451+3456*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=225+1728*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid298_7 (rem : Outside01) (j : Nat) : Transfer (199+1536*j) := by
  refine exterior rem ⟨0, 201+1536*j,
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

private theorem paid298_8 (rem : Outside01) (j : Nat) : Transfer (448+3456*j) := by
  refine exterior rem ⟨1, 225+1728*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=112+864*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid298_9 (rem : Outside01) (j : Nat) : Transfer (1593+12288*j) := by
  refine exterior rem ⟨0, 1595+12288*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=398+3072*j by omega]
    constructor <;> omega

theorem transfer298 (rem : Outside01) (j : Nat) : Transfer (298+2304*j) := by
  intro hx
  have h0 := paid298_0 rem j (transport (r298L0 j) (r298R0 j) hx)
  have h1 := paid298_1 rem j (transport (r298L1 j) (r298R1 j) h0)
  have h2 := paid298_2 rem j (transport (r298L2 j) (r298R2 j) h1)
  have h3 := paid298_3 rem j (transport (r298L3 j) (r298R3 j) h2)
  have h4 := paid298_4 rem j (transport (r298L4 j) (r298R4 j) h3)
  have h5 := paid298_5 rem j (transport (r298L5 j) (r298R5 j) h4)
  have h6 := paid298_6 rem j (transport (r298L6 j) (r298R6 j) h5)
  have h7 := paid298_7 rem j (transport (r298L7 j) (r298R7 j) h6)
  have h8 := paid298_8 rem j (transport (r298L8 j) (r298R8 j) h7)
  have h9 := paid298_9 rem j (transport (r298L9 j) (r298R9 j) h8)
  exact transport (r298L10 j) (r298R10 j) h9

-- Supplement 2, progression 1066+2304*j.

theorem r1066L0 (j : Nat) :
    Path (X (1066+2304*j)) 8 (38+81*j) 1 128 "EEEEEEEO" := by
  have book : Path 3200 8 38 1 128 "EEEEEEEO" := by unfold Path; decide +kernel
  rw [show X (1066+2304*j) = 3200+6912*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1066R0 (j : Nat) :
    Path (X (178+384*j)) 7 (38+81*j) 2 40 "EEEOOEE" := by
  have book : Path 536 7 38 2 40 "EEEOOEE" := by unfold Path; decide +kernel
  rw [show X (178+384*j) = 536+1152*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1066L1 (j : Nat) :
    Path (Y (178+384*j)) 7 (1019+2187*j) 3 130 "EOEEOEO" := by
  have book : Path 4826 7 1019 3 130 "EOEEOEO" := by unfold Path; decide +kernel
  rw [show Y (178+384*j) = 4826+10368*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1066R1 (j : Nat) :
    Path (X (1608+3456*j)) 7 (1019+2187*j) 3 130 "EOEEOEO" := by
  have book : Path 4826 7 1019 3 130 "EOEEOEO" := by unfold Path; decide +kernel
  rw [show X (1608+3456*j) = 4826+10368*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1066L2 (j : Nat) :
    Path (Y (1608+3456*j)) 7 (9163+19683*j) 3 92 "EEOOEOE" := by
  have book : Path 43436 7 9163 3 92 "EEOOEOE" := by unfold Path; decide +kernel
  rw [show Y (1608+3456*j) = 43436+93312*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1066R2 (j : Nat) :
    Path (X (5719+12288*j)) 12 (9163+19683*j) 7 4915 "OOOEOEEOOEOE" := by
  have book : Path 17159 12 9163 7 4915 "OOOEOEEOOEOE" := by unfold Path; decide +kernel
  rw [show X (5719+12288*j) = 17159+36864*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1066L3 (j : Nat) :
    Path (Y (5719+12288*j)) 12 (1018+2187*j) 3 37 "OEOEOEEEEEEE" := by
  have book : Path 154433 12 1018 3 37 "OEOEOEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (5719+12288*j) = 154433+331776*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1066R3 (j : Nat) :
    Path (X (22872+49152*j)) 14 (1018+2187*j) 5 4738 "EOEEEOEOEOOEEE" := by
  have book : Path 68618 14 1018 5 4738 "EOEEEOEOEOOEEE" := by unfold Path; decide +kernel
  rw [show X (22872+49152*j) = 68618+147456*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1066L4 (j : Nat) :
    Path (Y (22872+49152*j)) 14 (27479+59049*j) 6 11780 "EEOOOEEEEOOOEE" := by
  have book : Path 617564 14 27479 6 11780 "EEOOOEEEEOOOEE" := by unfold Path; decide +kernel
  rw [show Y (22872+49152*j) = 617564+1327104*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1066R4 (j : Nat) :
    Path (X (7236+15552*j)) 6 (27479+59049*j) 4 146 "EOOOEO" := by
  have book : Path 21710 6 27479 4 146 "EOOOEO" := by unfold Path; decide +kernel
  rw [show X (7236+15552*j) = 21710+46656*j by unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1066L5 (j : Nat) :
    Path (Y (7236+15552*j)) 6 (3053+6561*j) 0 0 "EEEEEE" := by
  have book : Path 195392 6 3053 0 0 "EEEEEE" := by unfold Path; decide +kernel
  rw [show Y (7236+15552*j) = 195392+419904*j by unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r1066R5 (j : Nat) :
    Path (X (535+1152*j)) 7 (3053+6561*j) 5 283 "OOOEOEO" := by
  have book : Path 1607 7 3053 5 283 "OOOEOEO" := by unfold Path; decide +kernel
  rw [show X (535+1152*j) = 1607+3456*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1066L6 (j : Nat) :
    Path (Y (535+1152*j)) 7 (9155+19683*j) 4 175 "OEOEOEO" := by
  have book : Path 14465 7 9155 4 175 "OEOEOEO" := by unfold Path; decide +kernel
  rw [show Y (535+1152*j) = 14465+31104*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1066R6 (j : Nat) :
    Path (X (91426+196608*j)) 16 (9155+19683*j) 7 131720 "EEEOEEOEOOEOEOEO" := by
  have book : Path 274280 16 9155 7 131720 "EEEOEEOEOOEOEOEO" := by unfold Path; decide +kernel
  rw [show X (91426+196608*j) = 274280+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1066L7 (j : Nat) :
    Path (Y (91426+196608*j)) 16 (113+243*j) 1 2 "EOEEEEEEEEEEEEEE" := by
  have book : Path 2468522 16 113 1 2 "EOEEEEEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (91426+196608*j) = 2468522+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1066R7 (j : Nat) :
    Path (X (802+1728*j)) 6 (113+243*j) 1 8 "EEEOEE" := by
  have book : Path 2408 6 113 1 8 "EEEOEE" := by unfold Path; decide +kernel
  rw [show X (802+1728*j) = 2408+5184*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1066L8 (j : Nat) :
    Path (Y (802+1728*j)) 6 (1016+2187*j) 1 2 "EOEEEE" := by
  have book : Path 21674 6 1016 1 2 "EOEEEE" := by unfold Path; decide +kernel
  rw [show Y (802+1728*j) = 21674+46656*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1066R8 (j : Nat) :
    Path (X (2136+4608*j)) 9 (1016+2187*j) 4 982 "EOEEEOEOO" := by
  have book : Path 6410 9 1016 4 982 "EOEEEOEOO" := by unfold Path; decide +kernel
  rw [show X (2136+4608*j) = 6410+13824*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1066L9 (j : Nat) :
    Path (Y (2136+4608*j)) 9 (9128+19683*j) 4 484 "EEOOOEEEO" := by
  have book : Path 57692 9 9128 4 484 "EEOOOEEEO" := by unfold Path; decide +kernel
  rw [show Y (2136+4608*j) = 57692+124416*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1066R9 (j : Nat) :
    Path (X (3204+6912*j)) 8 (9128+19683*j) 5 566 "EOOOEOEO" := by
  have book : Path 9614 8 9128 5 566 "EOOOEOEO" := by unfold Path; decide +kernel
  rw [show X (3204+6912*j) = 9614+20736*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1066L10 (j : Nat) :
    Path (Y (3204+6912*j)) 8 (338+729*j) 0 0 "EEEEEEEE" := by
  have book : Path 86528 8 338 0 0 "EEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (3204+6912*j) = 86528+186624*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1066R10 (j : Nat) :
    Path (X (711+1536*j)) 9 (338+729*j) 4 121 "OOOEEEOEE" := by
  have book : Path 2135 9 338 4 121 "OOOEEEOEE" := by unfold Path; decide +kernel
  rw [show X (711+1536*j) = 2135+4608*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1066L11 (j : Nat) :
    Path (Y (711+1536*j)) 9 (3041+6561*j) 4 415 "OEOEEOEEO" := by
  have book : Path 19217 9 3041 4 415 "OEOEEOEEO" := by unfold Path; decide +kernel
  rw [show Y (711+1536*j) = 19217+41472*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1066R11 (j : Nat) :
    Path (X (1600+3456*j)) 7 (3041+6561*j) 4 286 "EOEOEOO" := by
  have book : Path 4802 7 3041 4 286 "EOEOEOO" := by unfold Path; decide +kernel
  rw [show X (1600+3456*j) = 4802+10368*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1066L12 (j : Nat) :
    Path (Y (1600+3456*j)) 7 (1013+2187*j) 1 4 "EEOEEEE" := by
  have book : Path 43220 7 1013 1 4 "EEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (1600+3456*j) = 43220+93312*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1066R12 (j : Nat) :
    Path (X (5689+12288*j)) 12 (1013+2187*j) 5 1481 "OEEOEOEOEOEE" := by
  have book : Path 17069 12 1013 5 1481 "OEEOEOEOEOEE" := by unfold Path; decide +kernel
  rw [show X (5689+12288*j) = 17069+36864*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1066L13 (j : Nat) :
    Path (Y (5689+12288*j)) 12 (3038+6561*j) 4 185 "OOOEEEEOEEEE" := by
  have book : Path 153623 12 3038 4 185 "OOOEEEEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (5689+12288*j) = 153623+331776*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1066R13 (j : Nat) :
    Path (Y (1066+2304*j)) 8 (3038+6561*j) 3 74 "EOEOEOEE" := by
  have book : Path 28802 8 3038 3 74 "EOEOEOEE" := by unfold Path; decide +kernel
  rw [show Y (1066+2304*j) = 28802+62208*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid1066_0 (rem : Outside01) (j : Nat) : Transfer (178+384*j) := by
  rw [show 178+384*j=82+96*(1+4*j) by omega]
  exact Base0Rank2Partial.transfer82mod96 rem (1+4*j)

private theorem paid1066_1 (rem : Outside01) (j : Nat) : Transfer (1608+3456*j) := by
  refine exterior rem ⟨1, 805+1728*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=402+864*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid1066_2 (rem : Outside01) (j : Nat) : Transfer (5719+12288*j) := by
  refine exterior rem ⟨0, 5721+12288*j,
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

private theorem paid1066_3 (rem : Outside01) (j : Nat) : Transfer (22872+49152*j) := by
  refine exterior rem ⟨1, 11437+24576*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=5718+12288*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid1066_4 (rem : Outside01) (j : Nat) : Transfer (7236+15552*j) := by
  refine exterior rem ⟨1, 3619+7776*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1809+3888*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid1066_5 (rem : Outside01) (j : Nat) : Transfer (535+1152*j) := by
  refine exterior rem ⟨0, 537+1152*j,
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

private theorem paid1066_6 (rem : Outside01) (j : Nat) : Transfer (91426+196608*j) := by
  rw [show 91426+196608*j=34+96*(952+2048*j) by omega]
  exact transfer34mod96 rem (952+2048*j)

private theorem paid1066_7 (rem : Outside01) (j : Nat) : Transfer (802+1728*j) := by
  rw [show 802+1728*j=34+96*(8+18*j) by omega]
  exact transfer34mod96 rem (8+18*j)

private theorem paid1066_8 (rem : Outside01) (j : Nat) : Transfer (2136+4608*j) := by
  refine exterior rem ⟨1, 1069+2304*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=534+1152*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid1066_9 (rem : Outside01) (j : Nat) : Transfer (3204+6912*j) := by
  refine exterior rem ⟨1, 1603+3456*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=801+1728*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid1066_10 (rem : Outside01) (j : Nat) : Transfer (711+1536*j) := by
  refine exterior rem ⟨0, 713+1536*j,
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

private theorem paid1066_11 (rem : Outside01) (j : Nat) : Transfer (1600+3456*j) := by
  refine exterior rem ⟨1, 801+1728*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=400+864*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid1066_12 (rem : Outside01) (j : Nat) : Transfer (5689+12288*j) := by
  refine exterior rem ⟨0, 5691+12288*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=1422+3072*j by omega]
    constructor <;> omega

theorem transfer1066 (rem : Outside01) (j : Nat) : Transfer (1066+2304*j) := by
  intro hx
  have h0 := paid1066_0 rem j (transport (r1066L0 j) (r1066R0 j) hx)
  have h1 := paid1066_1 rem j (transport (r1066L1 j) (r1066R1 j) h0)
  have h2 := paid1066_2 rem j (transport (r1066L2 j) (r1066R2 j) h1)
  have h3 := paid1066_3 rem j (transport (r1066L3 j) (r1066R3 j) h2)
  have h4 := paid1066_4 rem j (transport (r1066L4 j) (r1066R4 j) h3)
  have h5 := paid1066_5 rem j (transport (r1066L5 j) (r1066R5 j) h4)
  have h6 := paid1066_6 rem j (transport (r1066L6 j) (r1066R6 j) h5)
  have h7 := paid1066_7 rem j (transport (r1066L7 j) (r1066R7 j) h6)
  have h8 := paid1066_8 rem j (transport (r1066L8 j) (r1066R8 j) h7)
  have h9 := paid1066_9 rem j (transport (r1066L9 j) (r1066R9 j) h8)
  have h10 := paid1066_10 rem j (transport (r1066L10 j) (r1066R10 j) h9)
  have h11 := paid1066_11 rem j (transport (r1066L11 j) (r1066R11 j) h10)
  have h12 := paid1066_12 rem j (transport (r1066L12 j) (r1066R12 j) h11)
  exact transport (r1066L13 j) (r1066R13 j) h12

-- Supplement 2, progression 1834+2304*j.

theorem r1834L0 (j : Nat) :
    Path (X (1834+2304*j)) 8 (65+81*j) 1 128 "EEEEEEEO" := by
  have book : Path 5504 8 65 1 128 "EEEEEEEO" := by unfold Path; decide +kernel
  rw [show X (1834+2304*j) = 5504+6912*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1834R0 (j : Nat) :
    Path (X (76+96*j)) 5 (65+81*j) 2 10 "EOOEE" := by
  have book : Path 230 5 65 2 10 "EOOEE" := by unfold Path; decide +kernel
  rw [show X (76+96*j) = 230+288*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1834L1 (j : Nat) :
    Path (Y (76+96*j)) 5 (584+729*j) 2 40 "EEEOO" := by
  have book : Path 2072 5 584 2 40 "EEEOO" := by unfold Path; decide +kernel
  rw [show Y (76+96*j) = 2072+2592*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1834R1 (j : Nat) :
    Path (X (19642+24576*j)) 13 (584+729*j) 4 10960 "EEEEOOEEEEEOO" := by
  have book : Path 58928 13 584 4 10960 "EEEEOOEEEEEOO" := by unfold Path; decide +kernel
  rw [show X (19642+24576*j) = 58928+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1834L2 (j : Nat) :
    Path (Y (19642+24576*j)) 13 (1748+2187*j) 3 58 "EOEOOEEEEEEEE" := by
  have book : Path 530354 13 1748 3 58 "EOEOOEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (19642+24576*j) = 530354+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1834R2 (j : Nat) :
    Path (X (14722+18432*j)) 11 (1748+2187*j) 4 2296 "EEEOEOEEOEO" := by
  have book : Path 44168 11 1748 4 2296 "EEEOEOEEOEO" := by unfold Path; decide +kernel
  rw [show X (14722+18432*j) = 44168+55296*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1834L3 (j : Nat) :
    Path (Y (14722+18432*j)) 11 (47168+59049*j) 5 4162 "EOEEEOOEEOO" := by
  have book : Path 397514 11 47168 5 4162 "EOEEEOOEEOO" := by unfold Path; decide +kernel
  rw [show Y (14722+18432*j) = 397514+497664*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1834R3 (j : Nat) :
    Path (X (117781+147456*j)) 14 (47168+59049*j) 7 34997 "OEOEOEEEOOEEOO" := by
  have book : Path 353345 14 47168 7 34997 "OEOEOEEEOOEEOO" := by unfold Path; decide +kernel
  rw [show X (117781+147456*j) = 353345+442368*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1834L4 (j : Nat) :
    Path (Y (117781+147456*j)) 14 (15722+19683*j) 4 581 "OOEOEEEEEOEEEE" := by
  have book : Path 3180107 14 15722 4 581 "OOEOEEEEEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (117781+147456*j) = 3180107+3981312*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1834R4 (j : Nat) :
    Path (X (942210+1179648*j)) 17 (15722+19683*j) 6 99256 "EEEOEOEEEOOOEEEEO" := by
  have book : Path 2826632 17 15722 6 99256 "EEEOEOEEEOOOEEEEO" := by unfold Path; decide +kernel
  rw [show X (942210+1179648*j) = 2826632+3538944*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1834L5 (j : Nat) :
    Path (Y (942210+1179648*j)) 17 (47164+59049*j) 5 35138 "EOEEEOOEOEEEEEEOE" := by
  have book : Path 25439690 17 47164 5 35138 "EOEEEOOEOEEEEEEOE" := by unfold Path; decide +kernel
  rw [show Y (942210+1179648*j) = 25439690+31850496*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1834R5 (j : Nat) :
    Path (X (176661+221184*j)) 13 (47164+59049*j) 6 8423 "OEOEOEEEOEOOE" := by
  have book : Path 529985 13 47164 6 8423 "OEOEOEEEOEOOE" := by unfold Path; decide +kernel
  rw [show X (176661+221184*j) = 529985+663552*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1834L6 (j : Nat) :
    Path (Y (176661+221184*j)) 13 (15721+19683*j) 3 23 "OOEOEEEEEEEEE" := by
  have book : Path 4769867 13 15721 3 23 "OOEOEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (176661+221184*j) = 4769867+5971968*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1834R6 (j : Nat) :
    Path (X (44164+55296*j)) 11 (15721+19683*j) 5 566 "EOOOEOEOEEE" := by
  have book : Path 132494 11 15721 5 566 "EOOOEOEOEEE" := by unfold Path; decide +kernel
  rw [show X (44164+55296*j) = 132494+165888*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1834L7 (j : Nat) :
    Path (Y (44164+55296*j)) 11 (1747+2187*j) 1 512 "EEEEEEEEEOE" := by
  have book : Path 1192448 11 1747 1 512 "EEEEEEEEEOE" := by unfold Path; decide +kernel
  rw [show Y (44164+55296*j) = 1192448+1492992*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1834R7 (j : Nat) :
    Path (X (19627+24576*j)) 13 (1747+2187*j) 5 2855 "OOEEEOEOEEEOE" := by
  have book : Path 58883 13 1747 5 2855 "OOEEEOEOEEEOE" := by unfold Path; decide +kernel
  rw [show X (19627+24576*j) = 58883+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1834L8 (j : Nat) :
    Path (Y (19627+24576*j)) 13 (5240+6561*j) 4 211 "OEEOOEOEEEEEE" := by
  have book : Path 529949 13 5240 4 211 "OEEOOEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (19627+24576*j) = 529949+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1834R8 (j : Nat) :
    Path (X (156954+196608*j)) 16 (5240+6561*j) 6 148784 "EEEEOEEEEOOOEOEO" := by
  have book : Path 470864 16 5240 6 148784 "EEEEOEEEEOOOEOEO" := by unfold Path; decide +kernel
  rw [show X (156954+196608*j) = 470864+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1834L9 (j : Nat) :
    Path (Y (156954+196608*j)) 16 (141419+177147*j) 7 15098 "EOEOOOOEOEEEEOEE" := by
  have book : Path 4237778 16 141419 7 15098 "EOEOOOOEOEEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (156954+196608*j) = 4237778+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1834R9 (j : Nat) :
    Path (X (176571+221184*j)) 13 (141419+177147*j) 7 17743 "OOEEOEEOEOOEO" := by
  have book : Path 529715 13 141419 7 17743 "OOEEOEEOEOOEO" := by unfold Path; decide +kernel
  rw [show X (176571+221184*j) = 529715+663552*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1834L10 (j : Nat) :
    Path (Y (176571+221184*j)) 13 (15713+19683*j) 3 97 "OEEOEEOEEEEEE" := by
  have book : Path 4767437 13 15713 3 97 "OEEOEEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (176571+221184*j) = 4767437+5971968*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1834R10 (j : Nat) :
    Path (X (49656+62208*j)) 8 (15713+19683*j) 3 338 "EOEEEEOO" := by
  have book : Path 148970 8 15713 3 338 "EOEEEEOO" := by unfold Path; decide +kernel
  rw [show X (49656+62208*j) = 148970+186624*j by unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1834L11 (j : Nat) :
    Path (Y (49656+62208*j)) 8 (424217+531441*j) 4 260 "EEOOOOEE" := by
  have book : Path 1340732 8 424217 4 260 "EEOOOOEE" := by unfold Path; decide +kernel
  rw [show Y (49656+62208*j) = 1340732+1679616*j by unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r1834R11 (j : Nat) :
    Path (X (78468+98304*j)) 15 (424217+531441*j) 10 253762 "EOOOEOEOEOOOOEO" := by
  have book : Path 235406 15 424217 10 253762 "EOOOEOEOEOOOOEO" := by unfold Path; decide +kernel
  rw [show X (78468+98304*j) = 235406+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1834L12 (j : Nat) :
    Path (Y (78468+98304*j)) 15 (194+243*j) 1 1024 "EEEEEEEEEEOEEEE" := by
  have book : Path 2118656 15 194 1 1024 "EEEEEEEEEEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (78468+98304*j) = 2118656+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1834R12 (j : Nat) :
    Path (X (1378+1728*j)) 6 (194+243*j) 1 8 "EEEOEE" := by
  have book : Path 4136 6 194 1 8 "EEEOEE" := by unfold Path; decide +kernel
  rw [show X (1378+1728*j) = 4136+5184*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1834L13 (j : Nat) :
    Path (Y (1378+1728*j)) 6 (1745+2187*j) 1 2 "EOEEEE" := by
  have book : Path 37226 6 1745 1 2 "EOEEEE" := by unfold Path; decide +kernel
  rw [show Y (1378+1728*j) = 37226+46656*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1834R13 (j : Nat) :
    Path (X (3672+4608*j)) 9 (1745+2187*j) 4 982 "EOEEEOEOO" := by
  have book : Path 11018 9 1745 4 982 "EOEEEOEOO" := by unfold Path; decide +kernel
  rw [show X (3672+4608*j) = 11018+13824*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1834L14 (j : Nat) :
    Path (Y (3672+4608*j)) 9 (15689+19683*j) 4 484 "EEOOOEEEO" := by
  have book : Path 99164 9 15689 4 484 "EEOOOEEEO" := by unfold Path; decide +kernel
  rw [show Y (3672+4608*j) = 99164+124416*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1834R14 (j : Nat) :
    Path (X (5508+6912*j)) 8 (15689+19683*j) 5 566 "EOOOEOEO" := by
  have book : Path 16526 8 15689 5 566 "EOOOEOEO" := by unfold Path; decide +kernel
  rw [show X (5508+6912*j) = 16526+20736*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1834L15 (j : Nat) :
    Path (Y (5508+6912*j)) 8 (581+729*j) 0 0 "EEEEEEEE" := by
  have book : Path 148736 8 581 0 0 "EEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (5508+6912*j) = 148736+186624*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1834R15 (j : Nat) :
    Path (X (9786+12288*j)) 12 (581+729*j) 4 1616 "EEEEOOEOEOEE" := by
  have book : Path 29360 12 581 4 1616 "EEEEOOEOEOEE" := by unfold Path; decide +kernel
  rw [show X (9786+12288*j) = 29360+36864*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1834L16 (j : Nat) :
    Path (Y (9786+12288*j)) 12 (141092+177147*j) 7 15578 "EOEOOEEOOEOO" := by
  have book : Path 264242 12 141092 7 15578 "EOEOOEEOOEOO" := by unfold Path; decide +kernel
  rw [show Y (9786+12288*j) = 264242+331776*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1834R16 (j : Nat) :
    Path (X (24772+31104*j)) 7 (141092+177147*j) 5 502 "EOOOEOO" := by
  have book : Path 74318 7 141092 5 502 "EOOOEOO" := by unfold Path; decide +kernel
  rw [show X (24772+31104*j) = 74318+93312*j by unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1834L17 (j : Nat) :
    Path (Y (24772+31104*j)) 7 (15677+19683*j) 1 64 "EEEEEEO" := by
  have book : Path 668864 7 15677 1 64 "EEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (24772+31104*j) = 668864+839808*j by unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r1834R17 (j : Nat) :
    Path (X (8256+10368*j)) 7 (15677+19683*j) 4 286 "EOEOEOO" := by
  have book : Path 24770 7 15677 4 286 "EOEOEOO" := by unfold Path; decide +kernel
  rw [show X (8256+10368*j) = 24770+31104*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1834L18 (j : Nat) :
    Path (Y (8256+10368*j)) 7 (5225+6561*j) 1 4 "EEOEEEE" := by
  have book : Path 222932 7 5225 1 4 "EEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (8256+10368*j) = 222932+279936*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r1834R18 (j : Nat) :
    Path (Y (1834+2304*j)) 8 (5225+6561*j) 3 74 "EOEOEOEE" := by
  have book : Path 49538 8 5225 3 74 "EOEOEOEE" := by unfold Path; decide +kernel
  rw [show Y (1834+2304*j) = 49538+62208*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid1834_0 (rem : Outside01) (j : Nat) : Transfer (76+96*j) := by
  refine exterior rem ⟨1, 39+48*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=19+24*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid1834_1 (rem : Outside01) (j : Nat) : Transfer (19642+24576*j) := by
  rw [show 19642+24576*j=58+96*(204+256*j) by omega]
  exact Base0Rank2Partial.transfer58mod96 rem (204+256*j)

private theorem paid1834_2 (rem : Outside01) (j : Nat) : Transfer (14722+18432*j) := by
  rw [show 14722+18432*j=34+96*(153+192*j) by omega]
  exact transfer34mod96 rem (153+192*j)

private theorem paid1834_3 (rem : Outside01) (j : Nat) : Transfer (117781+147456*j) := by
  refine exterior rem ⟨0, 117783+147456*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=29445+36864*j by omega]
    constructor <;> omega

private theorem paid1834_4 (rem : Outside01) (j : Nat) : Transfer (942210+1179648*j) := by
  rw [show 942210+1179648*j=66+96*(9814+12288*j) by omega]
  exact Base0Rank2Partial.transfer66 rem (9814+12288*j)

private theorem paid1834_5 (rem : Outside01) (j : Nat) : Transfer (176661+221184*j) := by
  refine exterior rem ⟨0, 176663+221184*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=44165+55296*j by omega]
    constructor <;> omega

private theorem paid1834_6 (rem : Outside01) (j : Nat) : Transfer (44164+55296*j) := by
  refine exterior rem ⟨1, 22083+27648*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=11041+13824*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid1834_7 (rem : Outside01) (j : Nat) : Transfer (19627+24576*j) := by
  refine exterior rem ⟨0, 19629+24576*j,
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

private theorem paid1834_8 (rem : Outside01) (j : Nat) : Transfer (156954+196608*j) := by
  rw [show 156954+196608*j=90+96*(1634+2048*j) by omega]
  exact transfer90mod96 rem (1634+2048*j)

private theorem paid1834_9 (rem : Outside01) (j : Nat) : Transfer (176571+221184*j) := by
  refine exterior rem ⟨0, 176573+221184*j,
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

private theorem paid1834_10 (rem : Outside01) (j : Nat) : Transfer (49656+62208*j) := by
  refine exterior rem ⟨1, 24829+31104*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=12414+15552*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid1834_11 (rem : Outside01) (j : Nat) : Transfer (78468+98304*j) := by
  refine exterior rem ⟨1, 39235+49152*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=19617+24576*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid1834_12 (rem : Outside01) (j : Nat) : Transfer (1378+1728*j) := by
  rw [show 1378+1728*j=34+96*(14+18*j) by omega]
  exact transfer34mod96 rem (14+18*j)

private theorem paid1834_13 (rem : Outside01) (j : Nat) : Transfer (3672+4608*j) := by
  refine exterior rem ⟨1, 1837+2304*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=918+1152*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid1834_14 (rem : Outside01) (j : Nat) : Transfer (5508+6912*j) := by
  refine exterior rem ⟨1, 2755+3456*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1377+1728*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid1834_15 (rem : Outside01) (j : Nat) : Transfer (9786+12288*j) := by
  rw [show 9786+12288*j=90+96*(101+128*j) by omega]
  exact transfer90mod96 rem (101+128*j)

private theorem paid1834_16 (rem : Outside01) (j : Nat) : Transfer (24772+31104*j) := by
  refine exterior rem ⟨1, 12387+15552*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=6193+7776*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid1834_17 (rem : Outside01) (j : Nat) : Transfer (8256+10368*j) := by
  refine exterior rem ⟨1, 4129+5184*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=2064+2592*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

theorem transfer1834 (rem : Outside01) (j : Nat) : Transfer (1834+2304*j) := by
  intro hx
  have h0 := paid1834_0 rem j (transport (r1834L0 j) (r1834R0 j) hx)
  have h1 := paid1834_1 rem j (transport (r1834L1 j) (r1834R1 j) h0)
  have h2 := paid1834_2 rem j (transport (r1834L2 j) (r1834R2 j) h1)
  have h3 := paid1834_3 rem j (transport (r1834L3 j) (r1834R3 j) h2)
  have h4 := paid1834_4 rem j (transport (r1834L4 j) (r1834R4 j) h3)
  have h5 := paid1834_5 rem j (transport (r1834L5 j) (r1834R5 j) h4)
  have h6 := paid1834_6 rem j (transport (r1834L6 j) (r1834R6 j) h5)
  have h7 := paid1834_7 rem j (transport (r1834L7 j) (r1834R7 j) h6)
  have h8 := paid1834_8 rem j (transport (r1834L8 j) (r1834R8 j) h7)
  have h9 := paid1834_9 rem j (transport (r1834L9 j) (r1834R9 j) h8)
  have h10 := paid1834_10 rem j (transport (r1834L10 j) (r1834R10 j) h9)
  have h11 := paid1834_11 rem j (transport (r1834L11 j) (r1834R11 j) h10)
  have h12 := paid1834_12 rem j (transport (r1834L12 j) (r1834R12 j) h11)
  have h13 := paid1834_13 rem j (transport (r1834L13 j) (r1834R13 j) h12)
  have h14 := paid1834_14 rem j (transport (r1834L14 j) (r1834R14 j) h13)
  have h15 := paid1834_15 rem j (transport (r1834L15 j) (r1834R15 j) h14)
  have h16 := paid1834_16 rem j (transport (r1834L16 j) (r1834R16 j) h15)
  have h17 := paid1834_17 rem j (transport (r1834L17 j) (r1834R17 j) h16)
  exact transport (r1834L18 j) (r1834R18 j) h17

-- Supplement 2, progression 138+384*j.

theorem r138L0 (j : Nat) :
    Path (X (138+384*j)) 7 (10+27*j) 1 32 "EEEEEOE" := by
  have book : Path 416 7 10 1 32 "EEEEEOE" := by unfold Path; decide +kernel
  rw [show X (138+384*j) = 416+1152*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r138R0 (j : Nat) :
    Path (X (34+96*j)) 5 (10+27*j) 1 8 "EEEOE" := by
  have book : Path 104 5 10 1 8 "EEEOE" := by unfold Path; decide +kernel
  rw [show X (34+96*j) = 104+288*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r138L1 (j : Nat) :
    Path (Y (34+96*j)) 5 (88+243*j) 1 2 "EOEEE" := by
  have book : Path 938 5 88 1 2 "EOEEE" := by unfold Path; decide +kernel
  rw [show Y (34+96*j) = 938+2592*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r138R1 (j : Nat) :
    Path (X (277+768*j)) 8 (88+243*j) 3 37 "OEOEOEEE" := by
  have book : Path 833 8 88 3 37 "OEOEOEEE" := by unfold Path; decide +kernel
  rw [show X (277+768*j) = 833+2304*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r138L2 (j : Nat) :
    Path (Y (277+768*j)) 8 (791+2187*j) 3 23 "OOEOEEEE" := by
  have book : Path 7499 8 791 3 23 "OOEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (277+768*j) = 7499+20736*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r138R2 (j : Nat) :
    Path (Y (138+384*j)) 7 (791+2187*j) 3 106 "EOEOEEO" := by
  have book : Path 3746 7 791 3 106 "EOEOEEO" := by unfold Path; decide +kernel
  rw [show Y (138+384*j) = 3746+10368*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid138_0 (rem : Outside01) (j : Nat) : Transfer (34+96*j) := by
  rw [show 34+96*j=34+96*(0+1*j) by omega]
  exact transfer34mod96 rem (0+1*j)

private theorem paid138_1 (rem : Outside01) (j : Nat) : Transfer (277+768*j) := by
  refine exterior rem ⟨0, 279+768*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=69+192*j by omega]
    constructor <;> omega

theorem transfer138 (rem : Outside01) (j : Nat) : Transfer (138+384*j) := by
  intro hx
  have h0 := paid138_0 rem j (transport (r138L0 j) (r138R0 j) hx)
  have h1 := paid138_1 rem j (transport (r138L1 j) (r138R1 j) h0)
  exact transport (r138L2 j) (r138R2 j) h1

-- Supplement 2, progression 234+384*j.

theorem r234L0 (j : Nat) :
    Path (X (234+384*j)) 7 (17+27*j) 1 64 "EEEEEEO" := by
  have book : Path 704 7 17 1 64 "EEEEEEO" := by unfold Path; decide +kernel
  rw [show X (234+384*j) = 704+1152*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r234R0 (j : Nat) :
    Path (X (58+96*j)) 5 (17+27*j) 1 16 "EEEEO" := by
  have book : Path 176 5 17 1 16 "EEEEO" := by unfold Path; decide +kernel
  rw [show X (58+96*j) = 176+288*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r234L1 (j : Nat) :
    Path (Y (58+96*j)) 5 (1340+2187*j) 3 58 "EOEOO" := by
  have book : Path 1586 5 1340 3 58 "EOEOO" := by unfold Path; decide +kernel
  rw [show Y (58+96*j) = 1586+2592*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r234R1 (j : Nat) :
    Path (X (469+768*j)) 8 (1340+2187*j) 5 653 "OEOEOEOO" := by
  have book : Path 1409 8 1340 5 653 "OEOEOEOO" := by unfold Path; decide +kernel
  rw [show X (469+768*j) = 1409+2304*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r234L2 (j : Nat) :
    Path (Y (469+768*j)) 8 (12041+19683*j) 5 527 "OOEOEEOO" := by
  have book : Path 12683 8 12041 5 527 "OOEOEEOO" := by unfold Path; decide +kernel
  rw [show Y (469+768*j) = 12683+20736*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r234R2 (j : Nat) :
    Path (X (7515+12288*j)) 12 (12041+19683*j) 7 9647 "OOEEOOEOEEOO" := by
  have book : Path 22547 12 12041 7 9647 "OOEEOOEOEEOO" := by unfold Path; decide +kernel
  rw [show X (7515+12288*j) = 22547+36864*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r234L3 (j : Nat) :
    Path (Y (7515+12288*j)) 12 (4013+6561*j) 4 323 "OEEOEOEOEEEE" := by
  have book : Path 202925 12 4013 4 323 "OEEOEOEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (7515+12288*j) = 202925+331776*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r234R3 (j : Nat) :
    Path (Y (234+384*j)) 7 (4013+6561*j) 4 286 "EOEOEOO" := by
  have book : Path 6338 7 4013 4 286 "EOEOEOO" := by unfold Path; decide +kernel
  rw [show Y (234+384*j) = 6338+10368*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid234_0 (rem : Outside01) (j : Nat) : Transfer (58+96*j) := by
  rw [show 58+96*j=58+96*(0+1*j) by omega]
  exact Base0Rank2Partial.transfer58mod96 rem (0+1*j)

private theorem paid234_1 (rem : Outside01) (j : Nat) : Transfer (469+768*j) := by
  refine exterior rem ⟨0, 471+768*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=117+192*j by omega]
    constructor <;> omega

private theorem paid234_2 (rem : Outside01) (j : Nat) : Transfer (7515+12288*j) := by
  refine exterior rem ⟨0, 7517+12288*j,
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

theorem transfer234 (rem : Outside01) (j : Nat) : Transfer (234+384*j) := by
  intro hx
  have h0 := paid234_0 rem j (transport (r234L0 j) (r234R0 j) hx)
  have h1 := paid234_1 rem j (transport (r234L1 j) (r234R1 j) h0)
  have h2 := paid234_2 rem j (transport (r234L2 j) (r234R2 j) h1)
  exact transport (r234L3 j) (r234R3 j) h2

-- Supplement 2, progression 330+384*j.

theorem r330L0 (j : Nat) :
    Path (X (330+384*j)) 7 (71+81*j) 2 160 "EEEEEOO" := by
  have book : Path 992 7 71 2 160 "EEEEEOO" := by unfold Path; decide +kernel
  rw [show X (330+384*j) = 992+1152*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r330R0 (j : Nat) :
    Path (X (82+96*j)) 5 (71+81*j) 2 40 "EEEOO" := by
  have book : Path 248 5 71 2 40 "EEEOO" := by unfold Path; decide +kernel
  rw [show X (82+96*j) = 248+288*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r330L1 (j : Nat) :
    Path (Y (82+96*j)) 5 (629+729*j) 2 22 "EOEEO" := by
  have book : Path 2234 5 629 2 22 "EOEEO" := by unfold Path; decide +kernel
  rw [show Y (82+96*j) = 2234+2592*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r330R1 (j : Nat) :
    Path (X (744+864*j)) 5 (629+729*j) 2 22 "EOEEO" := by
  have book : Path 2234 5 629 2 22 "EOEEO" := by unfold Path; decide +kernel
  rw [show X (744+864*j) = 2234+2592*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r330L2 (j : Nat) :
    Path (Y (744+864*j)) 5 (5656+6561*j) 2 20 "EEOOE" := by
  have book : Path 20108 5 5656 2 20 "EEOOE" := by unfold Path; decide +kernel
  rw [show Y (744+864*j) = 20108+23328*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r330R2 (j : Nat) :
    Path (X (2647+3072*j)) 10 (5656+6561*j) 6 1297 "OOOEOEEOOE" := by
  have book : Path 7943 10 5656 6 1297 "OOOEOEEOOE" := by unfold Path; decide +kernel
  rw [show X (2647+3072*j) = 7943+9216*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r330L3 (j : Nat) :
    Path (Y (2647+3072*j)) 10 (1885+2187*j) 3 37 "OEOEOEEEEE" := by
  have book : Path 71489 10 1885 3 37 "OEOEOEEEEE" := by unfold Path; decide +kernel
  rw [show Y (2647+3072*j) = 71489+82944*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r330R3 (j : Nat) :
    Path (X (1984+2304*j)) 8 (1885+2187*j) 4 286 "EOEOEOOE" := by
  have book : Path 5954 8 1885 4 286 "EOEOEOOE" := by unfold Path; decide +kernel
  rw [show X (1984+2304*j) = 5954+6912*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r330L4 (j : Nat) :
    Path (Y (1984+2304*j)) 8 (628+729*j) 1 4 "EEOEEEEE" := by
  have book : Path 53588 8 628 1 4 "EEOEEEEE" := by unfold Path; decide +kernel
  rw [show Y (1984+2304*j) = 53588+62208*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r330R4 (j : Nat) :
    Path (Y (330+384*j)) 7 (628+729*j) 2 14 "EOEOEEE" := by
  have book : Path 8930 7 628 2 14 "EOEOEEE" := by unfold Path; decide +kernel
  rw [show Y (330+384*j) = 8930+10368*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid330_0 (rem : Outside01) (j : Nat) : Transfer (82+96*j) := by
  rw [show 82+96*j=82+96*(0+1*j) by omega]
  exact Base0Rank2Partial.transfer82mod96 rem (0+1*j)

private theorem paid330_1 (rem : Outside01) (j : Nat) : Transfer (744+864*j) := by
  refine exterior rem ⟨1, 373+432*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=186+216*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid330_2 (rem : Outside01) (j : Nat) : Transfer (2647+3072*j) := by
  refine exterior rem ⟨0, 2649+3072*j,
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

private theorem paid330_3 (rem : Outside01) (j : Nat) : Transfer (1984+2304*j) := by
  refine exterior rem ⟨1, 993+1152*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=496+576*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

theorem transfer330 (rem : Outside01) (j : Nat) : Transfer (330+384*j) := by
  intro hx
  have h0 := paid330_0 rem j (transport (r330L0 j) (r330R0 j) hx)
  have h1 := paid330_1 rem j (transport (r330L1 j) (r330R1 j) h0)
  have h2 := paid330_2 rem j (transport (r330L2 j) (r330R2 j) h1)
  have h3 := paid330_3 rem j (transport (r330L3 j) (r330R3 j) h2)
  exact transport (r330L4 j) (r330R4 j) h3

theorem transfer298mod768 (rem : Outside01) (j : Nat) : Transfer (298+768*j) := by
  have split : j%3=0 ∨ j%3=1 ∨ j%3=2 := by omega
  rcases split with h | h | h
  · rw [show 298+768*j=298+2304*(j/3) by omega]
    exact transfer298 rem (j/3)
  · rw [show 298+768*j=1066+2304*(j/3) by omega]
    exact transfer1066 rem (j/3)
  · rw [show 298+768*j=1834+2304*(j/3) by omega]
    exact transfer1834 rem (j/3)

-- Supplement 3, progression 1450+1536*j.

theorem r1450L0 (j : Nat) :
    Path (X (1450+1536*j)) 9 (26+27*j) 1 256 "EEEEEEEEO" := by
  have book : Path 4352 9 26 1 256 "EEEEEEEEO" := by unfold Path; decide +kernel
  rw [show X (1450+1536*j) = 4352+4608*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1450R0 (j : Nat) :
    Path (X (90+96*j)) 5 (26+27*j) 1 16 "EEEEO" := by
  have book : Path 272 5 26 1 16 "EEEEO" := by unfold Path; decide +kernel
  rw [show X (90+96*j) = 272+288*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1450L1 (j : Nat) :
    Path (Y (90+96*j)) 5 (2069+2187*j) 3 58 "EOEOO" := by
  have book : Path 2450 5 2069 3 58 "EOEOO" := by unfold Path; decide +kernel
  rw [show Y (90+96*j) = 2450+2592*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1450R1 (j : Nat) :
    Path (X (13066+13824*j)) 9 (2069+2187*j) 3 928 "EEEEEOEOO" := by
  have book : Path 39200 9 2069 3 928 "EEEEEOEOO" := by unfold Path; decide +kernel
  rw [show X (13066+13824*j) = 39200+41472*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1450L2 (j : Nat) :
    Path (Y (13066+13824*j)) 9 (18605+19683*j) 3 106 "EOEOEEOEE" := by
  have book : Path 352802 9 18605 3 106 "EOEOEEOEE" := by unfold Path; decide +kernel
  rw [show Y (13066+13824*j) = 352802+373248*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1450R2 (j : Nat) :
    Path (X (11613+12288*j)) 12 (18605+19683*j) 7 8813 "OEOOEEOOEOEO" := by
  have book : Path 34841 12 18605 7 8813 "OEOOEEOOEOEO" := by unfold Path; decide +kernel
  rw [show X (11613+12288*j) = 34841+36864*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1450L3 (j : Nat) :
    Path (Y (11613+12288*j)) 12 (689+729*j) 2 5 "OOEEEEEEEEEE" := by
  have book : Path 313571 12 689 2 5 "OOEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (11613+12288*j) = 313571+331776*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1450R3 (j : Nat) :
    Path (X (1632+1728*j)) 6 (689+729*j) 2 14 "EOEOEE" := by
  have book : Path 4898 6 689 2 14 "EOEOEE" := by unfold Path; decide +kernel
  rw [show X (1632+1728*j) = 4898+5184*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1450L4 (j : Nat) :
    Path (Y (1632+1728*j)) 6 (6200+6561*j) 2 44 "EEOEEO" := by
  have book : Path 44084 6 6200 2 44 "EEOEEO" := by unfold Path; decide +kernel
  rw [show Y (1632+1728*j) = 44084+46656*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1450R4 (j : Nat) :
    Path (X (2901+3072*j)) 10 (6200+6561*j) 6 2855 "OEOEOEOEOO" := by
  have book : Path 8705 10 6200 6 2855 "OEOEOEOEOO" := by unfold Path; decide +kernel
  rw [show X (2901+3072*j) = 8705+9216*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1450L5 (j : Nat) :
    Path (Y (2901+3072*j)) 10 (18593+19683*j) 5 911 "OOEOEEOEEO" := by
  have book : Path 78347 10 18593 5 911 "OOEOEEOEEO" := by unfold Path; decide +kernel
  rw [show Y (2901+3072*j) = 78347+82944*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1450R5 (j : Nat) :
    Path (Y (1450+1536*j)) 9 (18593+19683*j) 5 1306 "EOEOEOEOO" := by
  have book : Path 39170 9 18593 5 1306 "EOEOEOEOO" := by unfold Path; decide +kernel
  rw [show Y (1450+1536*j) = 39170+41472*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid1450_0 (rem : Outside01) (j : Nat) : Transfer (90+96*j) := by
  rw [show 90+96*j=90+96*(0+1*j) by omega]
  exact transfer90mod96 rem (0+1*j)

private theorem paid1450_1 (rem : Outside01) (j : Nat) : Transfer (13066+13824*j) := by
  rw [show 13066+13824*j=10+768*(17+18*j) by omega]
  exact transfer10 rem (17+18*j)

private theorem paid1450_2 (rem : Outside01) (j : Nat) : Transfer (11613+12288*j) := by
  refine exterior rem ⟨0, 11615+12288*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=2903+3072*j by omega]
    constructor <;> omega

private theorem paid1450_3 (rem : Outside01) (j : Nat) : Transfer (1632+1728*j) := by
  refine exterior rem ⟨1, 817+864*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=408+432*j by omega]
    constructor <;> omega
  · intro b eq
    exfalso
    omega

private theorem paid1450_4 (rem : Outside01) (j : Nat) : Transfer (2901+3072*j) := by
  refine exterior rem ⟨0, 2903+3072*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=725+768*j by omega]
    constructor <;> omega

theorem transfer1450 (rem : Outside01) (j : Nat) : Transfer (1450+1536*j) := by
  intro hx
  have h0 := paid1450_0 rem j (transport (r1450L0 j) (r1450R0 j) hx)
  have h1 := paid1450_1 rem j (transport (r1450L1 j) (r1450R1 j) h0)
  have h2 := paid1450_2 rem j (transport (r1450L2 j) (r1450R2 j) h1)
  have h3 := paid1450_3 rem j (transport (r1450L3 j) (r1450R3 j) h2)
  have h4 := paid1450_4 rem j (transport (r1450L4 j) (r1450R4 j) h3)
  exact transport (r1450L5 j) (r1450R5 j) h4

-- Only the portions of phases 10 and 42 covered by the pinned packages.
theorem transfer10OfPhase (rem : Outside01) (i : Nat) (phase : i%96=10)
    (outside682 : i%1536≠682) : Transfer i := by
  have split : i%768=10 ∨ i%768=106 ∨ i%768=202 ∨ i%768=298 ∨
      i%768=394 ∨ i%768=490 ∨ i%768=586 ∨ i%768=682 := by omega
  rcases split with h | h | h | h | h | h | h | h
  · rw [show i=10+768*(i/768) by omega]
    exact transfer10 rem (i/768)
  · rw [show i=106+768*(i/768) by omega]
    exact transfer106 rem (i/768)
  · rw [show i=202+768*(i/768) by omega]
    exact transfer202 rem (i/768)
  · rw [show i=298+768*(i/768) by omega]
    exact transfer298mod768 rem (i/768)
  · rw [show i=394+768*(i/768) by omega]
    exact Base0Rank2Partial.transfer394 rem (i/768)
  · rw [show i=490+768*(i/768) by omega]
    exact transfer490 rem (i/768)
  · rw [show i=586+768*(i/768) by omega]
    exact transfer586 rem (i/768)
  · rw [show i=1450+1536*(i/1536) by omega]
    exact transfer1450 rem (i/1536)

theorem transfer42OfPhase (rem : Outside01) (i : Nat) (phase : i%96=42)
    (outside42 : i%384≠42) : Transfer i := by
  have split : i%384=138 ∨ i%384=234 ∨ i%384=330 := by omega
  rcases split with h | h | h
  · rw [show i=138+384*(i/384) by omega]
    exact transfer138 rem (i/384)
  · rw [show i=234+384*(i/384) by omega]
    exact transfer234 rem (i/384)
  · rw [show i=330+384*(i/384) by omega]
    exact transfer330 rem (i/384)

end Base0Rank2Extension
