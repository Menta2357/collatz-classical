import Base0Rank2Partial

/-! Generated from the four rows of INPUTS_18.json by generate.py. -/
namespace Base0Rank2Phase18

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
    (oneGuard : ∀ b, i=4*b+1 → (81*b+25)%32≠0) : Eligible0 i := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    omega
  · rintro ⟨m, hm⟩
    omega
  · rintro (⟨b,k,d,entry,book,guard⟩ | ⟨b,k,d,entry,book,_⟩)
    · obtain ⟨noEight,noTwo⟩ := zeroGuard b entry
      cases k with
      | zero =>
        simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul] at book guard
        omega
      | succ k =>
        have multiple : 2*4^(k+1)*d=8*(4^k*d) := by
          rw [Nat.pow_succ, show (8 : Nat) = 2*4 by decide]
          ac_rfl
        rw [multiple] at book
        omega
    · have blocked := oneGuard b entry
      rw [Nat.mul_assoc] at book
      omega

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

/-- Independent of any residual of rank 2. Two prior transfers are explicit
    so that the integration can supply them after the separate import audit. -/
def Ready : Prop := Outside01 ∧ (∀ j, Transfer (34+96*j)) ∧ (∀ j, Transfer (298+768*j))

private theorem use34 (r : Ready) : ∀ j, Transfer (34+96*j) := r.2.1
private theorem use298 (r : Ready) : ∀ j, Transfer (298+768*j) := r.2.2
private theorem use66 (r : Ready) : ∀ j, Transfer (66+96*j) := Base0Rank2Partial.transfer66 r.1
private theorem use34narrow (r : Ready) : ∀ j, Transfer (34+192*j) := Base0Rank2Partial.transfer34 r.1

-- Supplement 18, progression 18+384*j.

theorem r18L0 (j : Nat) :
    Path (X (18+384*j)) 7 (13+243*j) 3 152 "EEEOOOE" := by
  have book : Path 56 7 13 3 152 "EEEOOOE" := by unfold Path; decide +kernel
  rw [show X (18+384*j) = 56+1152*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r18R0 (j : Nat) :
    Path (X (298+6144*j)) 11 (13+243*j) 3 2432 "EEEEEEEOOOE" := by
  have book : Path 896 11 13 3 2432 "EEEEEEEOOOE" := by unfold Path; decide +kernel
  rw [show X (298+6144*j) = 896+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r18L1 (j : Nat) :
    Path (Y (298+6144*j)) 11 (958+19683*j) 5 1946 "EOEOEOEEOOE" := by
  have book : Path 8066 11 958 5 1946 "EOEOEOEEOOE" := by unfold Path; decide +kernel
  rw [show Y (298+6144*j) = 8066+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r18R1 (j : Nat) :
    Path (X (2389+49152*j)) 14 (958+19683*j) 7 17269 "OEOEOEOEOEEOOE" := by
  have book : Path 7169 14 958 7 17269 "OEOEOEOEOEEOOE" := by unfold Path; decide +kernel
  rw [show X (2389+49152*j) = 7169+147456*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r18L2 (j : Nat) :
    Path (Y (2389+49152*j)) 14 (319+6561*j) 4 133 "OOEOEEOEEEEEEE" := by
  have book : Path 64523 14 319 4 133 "OOEOEEOEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (2389+49152*j) = 64523+1327104*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r18R2 (j : Nat) :
    Path (X (1186+24576*j)) 13 (319+6561*j) 6 18008 "EEEOEEOOOEOOE" := by
  have book : Path 3560 13 319 6 18008 "EEEOEEOOOEOOE" := by unfold Path; decide +kernel
  rw [show X (1186+24576*j) = 3560+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r18L3 (j : Nat) :
    Path (Y (1186+24576*j)) 13 (2855+59049*j) 6 29542 "EOEEEEEOOOOEO" := by
  have book : Path 32042 13 2855 6 29542 "EOEEEEEOOOOEO" := by unfold Path; decide +kernel
  rw [show Y (1186+24576*j) = 32042+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r18R3 (j : Nat) :
    Path (X (2370+49152*j)) 14 (2855+59049*j) 8 114488 "EEEOEOOEOOOOEO" := by
  have book : Path 7112 14 2855 8 114488 "EEEOEOOEOOOOEO" := by unfold Path; decide +kernel
  rw [show X (2370+49152*j) = 7112+147456*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r18L4 (j : Nat) :
    Path (Y (2370+49152*j)) 14 (317+6561*j) 4 8918 "EOEEEOEOEEEEEO" := by
  have book : Path 64010 14 317 4 8918 "EOEEEOEOEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (2370+49152*j) = 64010+1327104*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r18R4 (j : Nat) :
    Path (X (4000+82944*j)) 10 (317+6561*j) 3 554 "EOEOEEEEEO" := by
  have book : Path 12002 10 317 3 554 "EOEOEEEEEO" := by unfold Path; decide +kernel
  rw [show X (4000+82944*j) = 12002+248832*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r18L5 (j : Nat) :
    Path (Y (4000+82944*j)) 10 (25636+531441*j) 5 2404 "EEOEEOOOOE" := by
  have book : Path 108020 10 25636 5 2404 "EEOEEOOOOE" := by unfold Path; decide +kernel
  rw [show Y (4000+82944*j) = 108020+2239488*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r18R5 (j : Nat) :
    Path (X (4740+98304*j)) 15 (25636+531441*j) 10 245570 "EOOOEOEOEOOOOOE" := by
  have book : Path 14222 15 25636 10 245570 "EOOOEOEOEOOOOOE" := by unfold Path; decide +kernel
  rw [show X (4740+98304*j) = 14222+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r18L6 (j : Nat) :
    Path (Y (4740+98304*j)) 15 (107+2187*j) 3 50176 "EEEEEEEEEEOEEOO" := by
  have book : Path 128000 15 107 3 50176 "EEEEEEEEEEOEEOO" := by unfold Path; decide +kernel
  rw [show Y (4740+98304*j) = 128000+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r18R6 (j : Nat) :
    Path (X (3042+62208*j)) 8 (107+2187*j) 1 8 "EEEOEEEE" := by
  have book : Path 9128 8 107 1 8 "EEEOEEEE" := by unfold Path; decide +kernel
  rw [show X (3042+62208*j) = 9128+186624*j by unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r18L7 (j : Nat) :
    Path (Y (3042+62208*j)) 8 (8666+177147*j) 3 338 "EOEEEEOO" := by
  have book : Path 82154 8 8666 3 338 "EOEEEEOO" := by unfold Path; decide +kernel
  rw [show Y (3042+62208*j) = 82154+1679616*j by unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r18R7 (j : Nat) :
    Path (X (900+18432*j)) 11 (8666+177147*j) 8 20146 "EOOOEOEOOOO" := by
  have book : Path 2702 11 8666 8 20146 "EOOOEOEOOOO" := by unfold Path; decide +kernel
  rw [show X (900+18432*j) = 2702+55296*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r18L8 (j : Nat) :
    Path (Y (900+18432*j)) 11 (323+6561*j) 3 4864 "EEEEEEEEOOO" := by
  have book : Path 24320 11 323 3 4864 "EEEEEEEEOOO" := by unfold Path; decide +kernel
  rw [show Y (900+18432*j) = 24320+497664*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r18R8 (j : Nat) :
    Path (Y (18+384*j)) 7 (323+6561*j) 4 358 "EOEEOOO" := by
  have book : Path 506 7 323 4 358 "EOEEOOO" := by unfold Path; decide +kernel
  rw [show Y (18+384*j) = 506+10368*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid18_0 (rem : Ready) (j : Nat) : Transfer (298+6144*j) := by
  rw [show 298+6144*j=298+768*(0+8*j) by omega]
  exact use298 rem (0+8*j)

private theorem paid18_1 (rem : Ready) (j : Nat) : Transfer (2389+49152*j) := by
  refine exterior rem.1 ⟨0, 2391+49152*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=597+12288*j by omega]
    omega

private theorem paid18_2 (rem : Ready) (j : Nat) : Transfer (1186+24576*j) := by
  rw [show 1186+24576*j=34+192*(6+128*j) by omega]
  exact use34narrow rem (6+128*j)

private theorem paid18_3 (rem : Ready) (j : Nat) : Transfer (2370+49152*j) := by
  rw [show 2370+49152*j=66+96*(24+512*j) by omega]
  exact use66 rem (24+512*j)

private theorem paid18_4 (rem : Ready) (j : Nat) : Transfer (4000+82944*j) := by
  refine exterior rem.1 ⟨1, 2001+41472*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1000+20736*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid18_5 (rem : Ready) (j : Nat) : Transfer (4740+98304*j) := by
  refine exterior rem.1 ⟨1, 2371+49152*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1185+24576*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid18_6 (rem : Ready) (j : Nat) : Transfer (3042+62208*j) := by
  rw [show 3042+62208*j=66+96*(31+648*j) by omega]
  exact use66 rem (31+648*j)

private theorem paid18_7 (rem : Ready) (j : Nat) : Transfer (900+18432*j) := by
  refine exterior rem.1 ⟨1, 451+9216*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=225+4608*j by omega]
    constructor <;> omega
  · intro b eq
    omega

theorem transfer18 (rem : Ready) (j : Nat) : Transfer (18+384*j) := by
  intro hx
  have h0 := paid18_0 rem j (transport (r18L0 j) (r18R0 j) hx)
  have h1 := paid18_1 rem j (transport (r18L1 j) (r18R1 j) h0)
  have h2 := paid18_2 rem j (transport (r18L2 j) (r18R2 j) h1)
  have h3 := paid18_3 rem j (transport (r18L3 j) (r18R3 j) h2)
  have h4 := paid18_4 rem j (transport (r18L4 j) (r18R4 j) h3)
  have h5 := paid18_5 rem j (transport (r18L5 j) (r18R5 j) h4)
  have h6 := paid18_6 rem j (transport (r18L6 j) (r18R6 j) h5)
  have h7 := paid18_7 rem j (transport (r18L7 j) (r18R7 j) h6)
  exact transport (r18L8 j) (r18R8 j) h7

-- Supplement 18, progression 114+384*j.

theorem r114L0 (j : Nat) :
    Path (X (114+384*j)) 7 (74+243*j) 3 184 "EEEOOEO" := by
  have book : Path 344 7 74 3 184 "EEEOOEO" := by unfold Path; decide +kernel
  rw [show X (114+384*j) = 344+1152*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r114R0 (j : Nat) :
    Path (X (1834+6144*j)) 11 (74+243*j) 3 2944 "EEEEEEEOOEO" := by
  have book : Path 5504 11 74 3 2944 "EEEEEEEOOEO" := by unfold Path; decide +kernel
  rw [show X (1834+6144*j) = 5504+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r114L1 (j : Nat) :
    Path (Y (1834+6144*j)) 11 (5879+19683*j) 5 2458 "EOEOEOEEOEO" := by
  have book : Path 49538 11 5879 5 2458 "EOEOEOEEOEO" := by unfold Path; decide +kernel
  rw [show Y (1834+6144*j) = 49538+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r114R1 (j : Nat) :
    Path (X (12384+41472*j)) 9 (5879+19683*j) 4 574 "EOEOEEOEO" := by
  have book : Path 37154 9 5879 4 574 "EOEOEEOEO" := by unfold Path; decide +kernel
  rw [show X (12384+41472*j) = 37154+124416*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r114L2 (j : Nat) :
    Path (Y (12384+41472*j)) 9 (5878+19683*j) 2 44 "EEOEEOEEE" := by
  have book : Path 334388 9 5878 2 44 "EEOEEOEEE" := by unfold Path; decide +kernel
  rw [show Y (12384+41472*j) = 334388+1119744*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r114R2 (j : Nat) :
    Path (X (176130+589824*j)) 16 (5878+19683*j) 6 22840 "EEEOEOEOEOEOOEEE" := by
  have book : Path 528392 16 5878 6 22840 "EEEOEOEOEOEOOEEE" := by unfold Path; decide +kernel
  rw [show X (176130+589824*j) = 528392+1769472*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r114L3 (j : Nat) :
    Path (Y (176130+589824*j)) 16 (17633+59049*j) 5 2498 "EOEEEOOOEOEEEEEE" := by
  have book : Path 4755530 16 17633 5 2498 "EOEEEOOOEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (176130+589824*j) = 4755530+15925248*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r114R3 (j : Nat) :
    Path (X (29346+98304*j)) 15 (17633+59049*j) 8 167704 "EEEOEEOOOOOEOEO" := by
  have book : Path 88040 15 17633 8 167704 "EEEOEEOOOOOEOEO" := by unfold Path; decide +kernel
  rw [show X (29346+98304*j) = 88040+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r114L4 (j : Nat) :
    Path (Y (29346+98304*j)) 15 (17630+59049*j) 6 67942 "EOEEEEEOOEOEEOO" := by
  have book : Path 792362 15 17630 6 67942 "EOEEEEEOOEOEEOO" := by unfold Path; decide +kernel
  rw [show Y (29346+98304*j) = 792362+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r114R4 (j : Nat) :
    Path (X (58690+196608*j)) 16 (17630+59049*j) 8 191288 "EEEOEOOEOOEOEEOO" := by
  have book : Path 176072 16 17630 8 191288 "EEEOEOOEOOEOEEOO" := by unfold Path; decide +kernel
  rw [show X (58690+196608*j) = 176072+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r114L5 (j : Nat) :
    Path (Y (58690+196608*j)) 16 (52883+177147*j) 7 110738 "EOEEEOEOEEOOOEEO" := by
  have book : Path 1584650 16 52883 7 110738 "EOEEEOEOEEOOOEEO" := by unfold Path; decide +kernel
  rw [show Y (58690+196608*j) = 1584650+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r114R5 (j : Nat) :
    Path (X (3667+12288*j)) 12 (52883+177147*j) 9 36719 "OOEOOEOOOEOO" := by
  have book : Path 11003 12 52883 9 36719 "OOEOOEOOOEOO" := by unfold Path; decide +kernel
  rw [show X (3667+12288*j) = 11003+36864*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r114L6 (j : Nat) :
    Path (Y (3667+12288*j)) 12 (653+2187*j) 3 905 "OEEEEEEOEOEE" := by
  have book : Path 99029 12 653 3 905 "OEEEEEEOEOEE" := by unfold Path; decide +kernel
  rw [show Y (3667+12288*j) = 99029+331776*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r114R6 (j : Nat) :
    Path (X (7330+24576*j)) 13 (653+2187*j) 5 5320 "EEEOEEOOOEOEE" := by
  have book : Path 21992 13 653 5 5320 "EEEOEEOOOEOEE" := by unfold Path; decide +kernel
  rw [show X (7330+24576*j) = 21992+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r114L7 (j : Nat) :
    Path (Y (7330+24576*j)) 13 (17617+59049*j) 6 27494 "EOEEEEEOOOOOE" := by
  have book : Path 197930 13 17617 6 27494 "EOEEEEEOOOOOE" := by unfold Path; decide +kernel
  rw [show Y (7330+24576*j) = 197930+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r114R7 (j : Nat) :
    Path (X (14658+49152*j)) 14 (17617+59049*j) 8 110392 "EEEOEOOEOOOOOE" := by
  have book : Path 43976 14 17617 8 110392 "EEEOEOOEOOOOOE" := by unfold Path; decide +kernel
  rw [show X (14658+49152*j) = 43976+147456*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r114L8 (j : Nat) :
    Path (Y (14658+49152*j)) 14 (1957+6561*j) 4 4822 "EOEEEOEOEEEEOE" := by
  have book : Path 395786 14 1957 4 4822 "EOEEEOEOEEEEOE" := by unfold Path; decide +kernel
  rw [show Y (14658+49152*j) = 395786+1327104*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r114R8 (j : Nat) :
    Path (X (131928+442368*j)) 14 (1957+6561*j) 4 4822 "EOEEEOEOEEEEOE" := by
  have book : Path 395786 14 1957 4 4822 "EOEEEOEOEEEEOE" := by unfold Path; decide +kernel
  rw [show X (131928+442368*j) = 395786+1327104*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r114L9 (j : Nat) :
    Path (Y (131928+442368*j)) 14 (52832+177147*j) 5 15020 "EEOOOEEEEEEOEO" := by
  have book : Path 3562076 14 52832 5 15020 "EEOOOEEEEEEOEO" := by unfold Path; decide +kernel
  rw [show Y (131928+442368*j) = 3562076+11943936*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r114R9 (j : Nat) :
    Path (X (29316+98304*j)) 15 (52832+177147*j) 9 79126 "EOOOEOEOEOOOOEE" := by
  have book : Path 87950 15 52832 9 79126 "EOOOEOEOEOOOOEE" := by unfold Path; decide +kernel
  rw [show X (29316+98304*j) = 87950+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r114L10 (j : Nat) :
    Path (Y (29316+98304*j)) 15 (218+729*j) 2 19456 "EEEEEEEEEEOEEEO" := by
  have book : Path 791552 15 218 2 19456 "EEEEEEEEEEOEEEO" := by unfold Path; decide +kernel
  rw [show Y (29316+98304*j) = 791552+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r114R10 (j : Nat) :
    Path (Y (114+384*j)) 7 (218+729*j) 2 22 "EOEEOEE" := by
  have book : Path 3098 7 218 2 22 "EOEEOEE" := by unfold Path; decide +kernel
  rw [show Y (114+384*j) = 3098+10368*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid114_0 (rem : Ready) (j : Nat) : Transfer (1834+6144*j) := by
  rw [show 1834+6144*j=298+768*(2+8*j) by omega]
  exact use298 rem (2+8*j)

private theorem paid114_1 (rem : Ready) (j : Nat) : Transfer (12384+41472*j) := by
  refine exterior rem.1 ⟨1, 6193+20736*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=3096+10368*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid114_2 (rem : Ready) (j : Nat) : Transfer (176130+589824*j) := by
  rw [show 176130+589824*j=66+96*(1834+6144*j) by omega]
  exact use66 rem (1834+6144*j)

private theorem paid114_3 (rem : Ready) (j : Nat) : Transfer (29346+98304*j) := by
  rw [show 29346+98304*j=66+96*(305+1024*j) by omega]
  exact use66 rem (305+1024*j)

private theorem paid114_4 (rem : Ready) (j : Nat) : Transfer (58690+196608*j) := by
  rw [show 58690+196608*j=34+96*(611+2048*j) by omega]
  exact use34 rem (611+2048*j)

private theorem paid114_5 (rem : Ready) (j : Nat) : Transfer (3667+12288*j) := by
  refine exterior rem.1 ⟨0, 3669+12288*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid114_6 (rem : Ready) (j : Nat) : Transfer (7330+24576*j) := by
  rw [show 7330+24576*j=34+192*(38+128*j) by omega]
  exact use34narrow rem (38+128*j)

private theorem paid114_7 (rem : Ready) (j : Nat) : Transfer (14658+49152*j) := by
  rw [show 14658+49152*j=66+96*(152+512*j) by omega]
  exact use66 rem (152+512*j)

private theorem paid114_8 (rem : Ready) (j : Nat) : Transfer (131928+442368*j) := by
  refine exterior rem.1 ⟨1, 65965+221184*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=32982+110592*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid114_9 (rem : Ready) (j : Nat) : Transfer (29316+98304*j) := by
  refine exterior rem.1 ⟨1, 14659+49152*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=7329+24576*j by omega]
    constructor <;> omega
  · intro b eq
    omega

theorem transfer114 (rem : Ready) (j : Nat) : Transfer (114+384*j) := by
  intro hx
  have h0 := paid114_0 rem j (transport (r114L0 j) (r114R0 j) hx)
  have h1 := paid114_1 rem j (transport (r114L1 j) (r114R1 j) h0)
  have h2 := paid114_2 rem j (transport (r114L2 j) (r114R2 j) h1)
  have h3 := paid114_3 rem j (transport (r114L3 j) (r114R3 j) h2)
  have h4 := paid114_4 rem j (transport (r114L4 j) (r114R4 j) h3)
  have h5 := paid114_5 rem j (transport (r114L5 j) (r114R5 j) h4)
  have h6 := paid114_6 rem j (transport (r114L6 j) (r114R6 j) h5)
  have h7 := paid114_7 rem j (transport (r114L7 j) (r114R7 j) h6)
  have h8 := paid114_8 rem j (transport (r114L8 j) (r114R8 j) h7)
  have h9 := paid114_9 rem j (transport (r114L9 j) (r114R9 j) h8)
  exact transport (r114L10 j) (r114R10 j) h9

-- Supplement 18, progression 210+384*j.

theorem r210L0 (j : Nat) :
    Path (X (210+384*j)) 7 (404+729*j) 4 520 "EEEOOOO" := by
  have book : Path 632 7 404 4 520 "EEEOOOO" := by unfold Path; decide +kernel
  rw [show X (210+384*j) = 632+1152*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r210R0 (j : Nat) :
    Path (X (1272+2304*j)) 8 (404+729*j) 3 338 "EOEEEEOO" := by
  have book : Path 3818 8 404 3 338 "EOEEEEOO" := by unfold Path; decide +kernel
  rw [show X (1272+2304*j) = 3818+6912*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r210L1 (j : Nat) :
    Path (Y (1272+2304*j)) 8 (10874+19683*j) 4 260 "EEOOOOEE" := by
  have book : Path 34364 8 10874 4 260 "EEOOOOEE" := by unfold Path; decide +kernel
  rw [show Y (1272+2304*j) = 34364+62208*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r210R1 (j : Nat) :
    Path (X (1908+3456*j)) 7 (10874+19683*j) 5 454 "EOOOOEO" := by
  have book : Path 5726 7 10874 5 454 "EOOOOEO" := by unfold Path; decide +kernel
  rw [show X (1908+3456*j) = 5726+10368*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r210L2 (j : Nat) :
    Path (Y (1908+3456*j)) 7 (1208+2187*j) 1 16 "EEEEOEE" := by
  have book : Path 51536 7 1208 1 16 "EEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (1908+3456*j) = 51536+93312*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r210R2 (j : Nat) :
    Path (X (211+384*j)) 7 (1208+2187*j) 5 319 "OOEOOEO" := by
  have book : Path 635 7 1208 5 319 "OOEOOEO" := by unfold Path; decide +kernel
  rw [show X (211+384*j) = 635+1152*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r210L3 (j : Nat) :
    Path (Y (211+384*j)) 7 (134+243*j) 1 1 "OEEEEEE" := by
  have book : Path 5717 7 134 1 1 "OEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (211+384*j) = 5717+10368*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r210R3 (j : Nat) :
    Path (X (2530+4608*j)) 9 (134+243*j) 2 280 "EEEOEEEEO" := by
  have book : Path 7592 9 134 2 280 "EEEOEEEEO" := by unfold Path; decide +kernel
  rw [show X (2530+4608*j) = 7592+13824*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r210L4 (j : Nat) :
    Path (Y (2530+4608*j)) 9 (3604+6561*j) 3 338 "EOEEEEOOE" := by
  have book : Path 68330 9 3604 3 338 "EOEEEEOOE" := by unfold Path; decide +kernel
  rw [show Y (2530+4608*j) = 68330+124416*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r210R4 (j : Nat) :
    Path (X (948+1728*j)) 6 (3604+6561*j) 4 130 "EOOOOE" := by
  have book : Path 2846 6 3604 4 130 "EOOOOE" := by unfold Path; decide +kernel
  rw [show X (948+1728*j) = 2846+5184*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r210L5 (j : Nat) :
    Path (Y (948+1728*j)) 6 (1201+2187*j) 1 16 "EEEEOE" := by
  have book : Path 25616 6 1201 1 16 "EEEEOE" := by unfold Path; decide +kernel
  rw [show Y (948+1728*j) = 25616+46656*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r210R5 (j : Nat) :
    Path (Y (210+384*j)) 7 (1201+2187*j) 3 98 "EOEEOOE" := by
  have book : Path 5690 7 1201 3 98 "EOEEOOE" := by unfold Path; decide +kernel
  rw [show Y (210+384*j) = 5690+10368*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid210_0 (rem : Ready) (j : Nat) : Transfer (1272+2304*j) := by
  refine exterior rem.1 ⟨1, 637+1152*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=318+576*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid210_1 (rem : Ready) (j : Nat) : Transfer (1908+3456*j) := by
  refine exterior rem.1 ⟨1, 955+1728*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=477+864*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid210_2 (rem : Ready) (j : Nat) : Transfer (211+384*j) := by
  refine exterior rem.1 ⟨0, 213+384*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid210_3 (rem : Ready) (j : Nat) : Transfer (2530+4608*j) := by
  rw [show 2530+4608*j=34+192*(13+24*j) by omega]
  exact use34narrow rem (13+24*j)

private theorem paid210_4 (rem : Ready) (j : Nat) : Transfer (948+1728*j) := by
  refine exterior rem.1 ⟨1, 475+864*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=237+432*j by omega]
    constructor <;> omega
  · intro b eq
    omega

theorem transfer210 (rem : Ready) (j : Nat) : Transfer (210+384*j) := by
  intro hx
  have h0 := paid210_0 rem j (transport (r210L0 j) (r210R0 j) hx)
  have h1 := paid210_1 rem j (transport (r210L1 j) (r210R1 j) h0)
  have h2 := paid210_2 rem j (transport (r210L2 j) (r210R2 j) h1)
  have h3 := paid210_3 rem j (transport (r210L3 j) (r210R3 j) h2)
  have h4 := paid210_4 rem j (transport (r210L4 j) (r210R4 j) h3)
  exact transport (r210L5 j) (r210R5 j) h4

-- Supplement 18, progression 306+384*j.

theorem r306L0 (j : Nat) :
    Path (X (306+384*j)) 7 (65+81*j) 2 40 "EEEOOEE" := by
  have book : Path 920 7 65 2 40 "EEEOOEE" := by unfold Path; decide +kernel
  rw [show X (306+384*j) = 920+1152*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r306R0 (j : Nat) :
    Path (X (57+72*j)) 3 (65+81*j) 1 1 "OEE" := by
  have book : Path 173 3 65 1 1 "OEE" := by unfold Path; decide +kernel
  rw [show X (57+72*j) = 173+216*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r306L1 (j : Nat) :
    Path (Y (57+72*j)) 3 (5264+6561*j) 3 19 "OOO" := by
  have book : Path 1559 3 5264 3 19 "OOO" := by unfold Path; decide +kernel
  rw [show Y (57+72*j) = 1559+1944*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r306R1 (j : Nat) :
    Path (X (307+384*j)) 7 (5264+6561*j) 6 925 "OOEOOOO" := by
  have book : Path 923 7 5264 6 925 "OOEOOOO" := by unfold Path; decide +kernel
  rw [show X (307+384*j) = 923+1152*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r306L2 (j : Nat) :
    Path (Y (307+384*j)) 7 (1754+2187*j) 3 169 "OEEEEOO" := by
  have book : Path 8309 7 1754 3 169 "OEEEEOO" := by unfold Path; decide +kernel
  rw [show Y (307+384*j) = 8309+10368*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r306R2 (j : Nat) :
    Path (X (1384+1728*j)) 6 (1754+2187*j) 3 98 "EOEEOO" := by
  have book : Path 4154 6 1754 3 98 "EOEEOO" := by unfold Path; decide +kernel
  rw [show X (1384+1728*j) = 4154+5184*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r306L3 (j : Nat) :
    Path (Y (1384+1728*j)) 6 (5258+6561*j) 2 20 "EEOOEE" := by
  have book : Path 37388 6 5258 2 20 "EEOOEE" := by unfold Path; decide +kernel
  rw [show Y (1384+1728*j) = 37388+46656*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r306R3 (j : Nat) :
    Path (X (1845+2304*j)) 8 (5258+6561*j) 5 557 "OEOEOOEO" := by
  have book : Path 5537 8 5258 5 557 "OEOEOOEO" := by unfold Path; decide +kernel
  rw [show X (1845+2304*j) = 5537+6912*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r306L4 (j : Nat) :
    Path (Y (1845+2304*j)) 8 (47306+59049*j) 5 431 "OOEOEOEO" := by
  have book : Path 49835 8 47306 5 431 "OOEOEOEO" := by unfold Path; decide +kernel
  rw [show Y (1845+2304*j) = 49835+62208*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r306R4 (j : Nat) :
    Path (X (9843+12288*j)) 12 (47306+59049*j) 8 12485 "OOEOOOEOEOEO" := by
  have book : Path 29531 12 47306 8 12485 "OOEOOOEOEOEO" := by unfold Path; decide +kernel
  rw [show X (9843+12288*j) = 29531+36864*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r306L5 (j : Nat) :
    Path (Y (9843+12288*j)) 12 (584+729*j) 2 35 "OEEEEOEEEEEE" := by
  have book : Path 265781 12 584 2 35 "OEEEEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (9843+12288*j) = 265781+331776*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r306R5 (j : Nat) :
    Path (X (3682+4608*j)) 9 (584+729*j) 3 712 "EEEOEEEOO" := by
  have book : Path 11048 9 584 3 712 "EEEOEEEOO" := by unfold Path; decide +kernel
  rw [show X (3682+4608*j) = 11048+13824*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r306L6 (j : Nat) :
    Path (Y (3682+4608*j)) 9 (1748+2187*j) 2 70 "EOEEEEOEE" := by
  have book : Path 99434 9 1748 2 70 "EOEEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (3682+4608*j) = 99434+124416*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r306R6 (j : Nat) :
    Path (Y (306+384*j)) 7 (1748+2187*j) 3 130 "EOEEOEO" := by
  have book : Path 8282 7 1748 3 130 "EOEEOEO" := by unfold Path; decide +kernel
  rw [show Y (306+384*j) = 8282+10368*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid306_0 (rem : Ready) (j : Nat) : Transfer (57+72*j) := by
  refine exterior rem.1 ⟨0, 59+72*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=14+18*j by omega]
    omega

private theorem paid306_1 (rem : Ready) (j : Nat) : Transfer (307+384*j) := by
  refine exterior rem.1 ⟨0, 309+384*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid306_2 (rem : Ready) (j : Nat) : Transfer (1384+1728*j) := by
  refine exterior rem.1 ⟨1, 693+864*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=346+432*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid306_3 (rem : Ready) (j : Nat) : Transfer (1845+2304*j) := by
  refine exterior rem.1 ⟨0, 1847+2304*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=461+576*j by omega]
    omega

private theorem paid306_4 (rem : Ready) (j : Nat) : Transfer (9843+12288*j) := by
  refine exterior rem.1 ⟨0, 9845+12288*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid306_5 (rem : Ready) (j : Nat) : Transfer (3682+4608*j) := by
  rw [show 3682+4608*j=34+192*(19+24*j) by omega]
  exact use34narrow rem (19+24*j)

theorem transfer306 (rem : Ready) (j : Nat) : Transfer (306+384*j) := by
  intro hx
  have h0 := paid306_0 rem j (transport (r306L0 j) (r306R0 j) hx)
  have h1 := paid306_1 rem j (transport (r306L1 j) (r306R1 j) h0)
  have h2 := paid306_2 rem j (transport (r306L2 j) (r306R2 j) h1)
  have h3 := paid306_3 rem j (transport (r306L3 j) (r306R3 j) h2)
  have h4 := paid306_4 rem j (transport (r306L4 j) (r306R4 j) h3)
  have h5 := paid306_5 rem j (transport (r306L5 j) (r306R5 j) h4)
  exact transport (r306L6 j) (r306R6 j) h5

theorem transfer18mod96 (rem : Ready) (j : Nat) : Transfer (18+96*j) := by
  have split : j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 := by omega
  rcases split with h | h | h | h
  · rw [show 18+96*j=18+384*(j/4) by omega]
    exact transfer18 rem (j/4)
  · rw [show 18+96*j=114+384*(j/4) by omega]
    exact transfer114 rem (j/4)
  · rw [show 18+96*j=210+384*(j/4) by omega]
    exact transfer210 rem (j/4)
  · rw [show 18+96*j=306+384*(j/4) by omega]
    exact transfer306 rem (j/4)

theorem fromPrior (rem : Outside01)
    (wide : ∀ j, Transfer (34+96*j)) (step : ∀ j, Transfer (298+768*j))
    (j : Nat) : Transfer (18+96*j) :=
  transfer18mod96 ⟨rem, wide, step⟩ j

end Base0Rank2Phase18
