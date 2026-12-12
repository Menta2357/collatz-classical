import Base0Rank1_128

/-! Selected 22-row extension of the rank-one conditional transfer leaf. -/
namespace Base0Rank1Complete
open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768Complete (Removed support32 liftAffine)
open CollatzResidualBase0Inversion95 (Nexo Monks)
open Base0Variable620 (Path)
open Base0Rank1_128 (Outside0)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private theorem eligible {i : Nat} (ternary : (i+1)%3≠0)
    (reserve : (i+1)%8192≠0)
    (oneGuard : ∀ b, i=4*b+1 → (81*b+25)%32≠0)
    (odd : i%2=1) : Eligible0 i := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    omega
  · rintro ⟨m, hm⟩
    omega
  · rintro (⟨b,_,_,entry,_,_⟩ | ⟨b,k,d,entry,book,_⟩)
    · omega
    · have blocked := oneGuard b entry
      rw [Nat.mul_assoc] at book
      omega

private theorem exterior (rem : Outside0) {i : Nat}
    (low : LowRank i) (admissible : Eligible0 i)
    (no15 : i%32≠15) (odd : i%2=1) : Transfer i := by
  by_cases direct : Base0Direct27.Direct i
  · exact Base0Direct27.transfer i direct
  · have no28 : i%32≠28 := by omega
    have no84 : i%128≠84 := by omega
    have noSix : i%32≠6 := by omega
    have noEight : i%8≠6 := by omega
    refine rem i low admissible (fun hit => no28 (support32 hit)) no15 direct
      (fun hit => no84 (CollatzResidualBase0Six84.nexo_in_phase84 hit))
      (fun hit => no84 (CollatzResidualBase0Six84.monks_in_phase84 hit))
      ?_ no84 noSix noEight odd
    rintro ⟨j,rfl⟩
    exact noSix (by omega)

private theorem transport {x y m k l ox oy bx by' : Nat} {wx wy : String}
    (left : Path x k m ox bx wx) (right : Path y l m oy by' wy)
    (hx : Converges x) : Converges y := by
  have reached := (converges_shift x k).mpr hx
  rw [left.1] at reached
  exact (converges_shift y l).mp (by rwa [right.1])

-- 76 + 96*j, 6 physical meetings.
theorem r76_96L0 (j : Nat) :
    Path (X (76+96*j)) 5 (65+81*j) 2 10 "EOOEE" := by
  have book : Path 230 5 65 2 10 "EOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (76+96*j) = 230+288*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r76_96R0 (j : Nat) :
    Path (X (57+72*j)) 3 (65+81*j) 1 1 "OEE" := by
  have book : Path 173 3 65 1 1 "OEE" := by
    unfold Path
    decide +kernel
  rw [show X (57+72*j) = 173+216*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r76_96L1 (j : Nat) :
    Path (Y (57+72*j)) 3 (5264+6561*j) 3 19 "OOO" := by
  have book : Path 1559 3 5264 3 19 "OOO" := by
    unfold Path
    decide +kernel
  rw [show Y (57+72*j) = 1559+1944*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r76_96R1 (j : Nat) :
    Path (X (615+768*j)) 8 (5264+6561*j) 6 1121 "OOOEEOOO" := by
  have book : Path 1847 8 5264 6 1121 "OOOEEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (615+768*j) = 1847+2304*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r76_96L2 (j : Nat) :
    Path (Y (615+768*j)) 8 (1754+2187*j) 3 149 "OEOEEEEO" := by
  have book : Path 16625 8 1754 3 149 "OEOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (615+768*j) = 16625+20736*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r76_96R2 (j : Nat) :
    Path (X (2461+3072*j)) 10 (1754+2187*j) 5 1541 "OEOOEEEEOO" := by
  have book : Path 7385 10 1754 5 1541 "OEOOEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (2461+3072*j) = 7385+9216*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r76_96L3 (j : Nat) :
    Path (Y (2461+3072*j)) 10 (5258+6561*j) 4 365 "OOEEEEOOEE" := by
  have book : Path 66467 10 5258 4 365 "OOEEEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2461+3072*j) = 66467+82944*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r76_96R3 (j : Nat) :
    Path (X (1845+2304*j)) 8 (5258+6561*j) 5 557 "OEOEOOEO" := by
  have book : Path 5537 8 5258 5 557 "OEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1845+2304*j) = 5537+6912*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r76_96L4 (j : Nat) :
    Path (Y (1845+2304*j)) 8 (47306+59049*j) 5 431 "OOEOEOEO" := by
  have book : Path 49835 8 47306 5 431 "OOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1845+2304*j) = 49835+62208*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r76_96R4 (j : Nat) :
    Path (X (19687+24576*j)) 13 (47306+59049*j) 8 18409 "OOOEEOOEOEOEO" := by
  have book : Path 59063 13 47306 8 18409 "OOOEEOOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (19687+24576*j) = 59063+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r76_96L5 (j : Nat) :
    Path (Y (19687+24576*j)) 13 (584+729*j) 2 7 "OEOEEEEEEEEEE" := by
  have book : Path 531569 13 584 2 7 "OEOEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (19687+24576*j) = 531569+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r76_96R5 (j : Nat) :
    Path (Y (76+96*j)) 5 (584+729*j) 2 40 "EEEOO" := by
  have book : Path 2072 5 584 2 40 "EEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (76+96*j) = 2072+2592*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid_r76_96_0 (rem : Outside0) (j : Nat) :
    Transfer (57+72*j) := by
  have odd : (57+72*j)%2=1 := by omega
  refine exterior rem ⟨0,59+72*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=14+18*j by omega]
    omega
  · exact odd

private theorem paid_r76_96_1 (rem : Outside0) (j : Nat) :
    Transfer (615+768*j) := by
  have odd : (615+768*j)%2=1 := by omega
  refine exterior rem ⟨0,617+768*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r76_96_2 (rem : Outside0) (j : Nat) :
    Transfer (2461+3072*j) := by
  have odd : (2461+3072*j)%2=1 := by omega
  refine exterior rem ⟨0,2463+3072*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=615+768*j by omega]
    omega
  · exact odd

private theorem paid_r76_96_3 (rem : Outside0) (j : Nat) :
    Transfer (1845+2304*j) := by
  have odd : (1845+2304*j)%2=1 := by omega
  refine exterior rem ⟨0,1847+2304*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=461+576*j by omega]
    omega
  · exact odd

private theorem paid_r76_96_4 (rem : Outside0) (j : Nat) :
    Transfer (19687+24576*j) := by
  have odd : (19687+24576*j)%2=1 := by omega
  refine exterior rem ⟨0,19689+24576*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

theorem transfer76_96 (rem : Outside0) (j : Nat) :
    Transfer (76+96*j) := by
  have p0 : Transfer (57+72*j) := paid_r76_96_0 rem j
  have p1 : Transfer (615+768*j) := paid_r76_96_1 rem j
  have p2 : Transfer (2461+3072*j) := paid_r76_96_2 rem j
  have p3 : Transfer (1845+2304*j) := paid_r76_96_3 rem j
  have p4 : Transfer (19687+24576*j) := paid_r76_96_4 rem j
  intro hx
  have h0 := p0 (transport (r76_96L0 j) (r76_96R0 j) hx)
  have h1 := p1 (transport (r76_96L1 j) (r76_96R1 j) h0)
  have h2 := p2 (transport (r76_96L2 j) (r76_96R2 j) h1)
  have h3 := p3 (transport (r76_96L3 j) (r76_96R3 j) h2)
  have h4 := p4 (transport (r76_96L4 j) (r76_96R4 j) h3)
  exact transport (r76_96L5 j) (r76_96R5 j) h4

-- 16 + 96*j, 7 physical meetings.
theorem r16_96L0 (j : Nat) :
    Path (X (16+96*j)) 5 (44+243*j) 3 58 "EOEOO" := by
  have book : Path 50 5 44 3 58 "EOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (16+96*j) = 50+288*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r16_96R0 (j : Nat) :
    Path (X (33+192*j)) 6 (44+243*j) 3 89 "OEEEOO" := by
  have book : Path 101 6 44 3 89 "OEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (33+192*j) = 101+576*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r16_96L1 (j : Nat) :
    Path (Y (33+192*j)) 6 (1154+6561*j) 4 65 "OOOOEE" := by
  have book : Path 911 6 1154 4 65 "OOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (33+192*j) = 911+5184*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r16_96R1 (j : Nat) :
    Path (X (151+864*j)) 5 (1154+6561*j) 4 73 "OOOEO" := by
  have book : Path 455 5 1154 4 73 "OOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (151+864*j) = 455+2592*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r16_96L2 (j : Nat) :
    Path (Y (151+864*j)) 5 (3458+19683*j) 3 37 "OEOEO" := by
  have book : Path 4097 5 3458 3 37 "OEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (151+864*j) = 4097+23328*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r16_96R2 (j : Nat) :
    Path (X (17260+98304*j)) 15 (3458+19683*j) 7 64510 "EOOEEEEOEOOEOEO" := by
  have book : Path 51782 15 3458 7 64510 "EOOEEEEOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (17260+98304*j) = 51782+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r16_96L3 (j : Nat) :
    Path (Y (17260+98304*j)) 15 (31106+177147*j) 7 51928 "EEEOOOOEEEOEOEO" := by
  have book : Path 466040 15 31106 7 51928 "EEEOOOOEEEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (17260+98304*j) = 466040+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r16_96R3 (j : Nat) :
    Path (X (51781+294912*j)) 15 (31106+177147*j) 8 62863 "OEOEEOOEOEOEOEO" := by
  have book : Path 155345 15 31106 8 62863 "OEOEEOOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (51781+294912*j) = 155345+884736*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r16_96L4 (j : Nat) :
    Path (Y (51781+294912*j)) 15 (279938+1594323*j) 8 28357 "OOEOOOEOEEOEEEO" := by
  have book : Path 1398107 15 279938 8 28357 "OOEOOOEOEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (51781+294912*j) = 1398107+7962624*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r16_96R4 (j : Nat) :
    Path (X (699051+3981312*j)) 14 (279938+1594323*j) 7 26207 "OOEEEOEOEOEOEO" := by
  have book : Path 2097155 14 279938 7 26207 "OOEEEOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (699051+3981312*j) = 2097155+11943936*j by unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r16_96L5 (j : Nat) :
    Path (Y (699051+3981312*j)) 14 (839810+4782969*j) 6 11627 "OEEOOEOEEOEEEO" := by
  have book : Path 18874397 14 839810 6 11627 "OEEOOEOEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (699051+3981312*j) = 18874397+107495424*j by unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r16_96R5 (j : Nat) :
    Path (X (2209344+12582912*j)) 22 (839810+4782969*j) 12 9425246 "EOEOEOOOEOEOEOEOEOEOEO" := by
  have book : Path 6628034 22 839810 12 9425246 "EOEOEOOOEOEOEOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (2209344+12582912*j) = 6628034+37748736*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r16_96L6 (j : Nat) :
    Path (Y (2209344+12582912*j)) 22 (128+729*j) 2 140 "EEOEEEEOEEEEEEEEEEEEEE" := by
  have book : Path 59652308 22 128 2 140 "EEOEEEEOEEEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2209344+12582912*j) = 59652308+339738624*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r16_96R6 (j : Nat) :
    Path (Y (16+96*j)) 5 (128+729*j) 2 28 "EEOEO" := by
  have book : Path 452 5 128 2 28 "EEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (16+96*j) = 452+2592*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid_r16_96_0 (rem : Outside0) (j : Nat) :
    Transfer (33+192*j) := by
  have odd : (33+192*j)%2=1 := by omega
  refine exterior rem ⟨0,35+192*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=8+48*j by omega]
    omega
  · exact odd

private theorem paid_r16_96_1 (rem : Outside0) (j : Nat) :
    Transfer (151+864*j) := by
  have odd : (151+864*j)%2=1 := by omega
  refine exterior rem ⟨0,153+864*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r16_96_2 (rem : Outside0) (j : Nat) :
    Transfer (17260+98304*j) := by
  rw [show 17260+98304*j = 76+96*(179+1024*j) by omega]
  exact transfer76_96 rem (179+1024*j)

private theorem paid_r16_96_3 (rem : Outside0) (j : Nat) :
    Transfer (51781+294912*j) := by
  have odd : (51781+294912*j)%2=1 := by omega
  refine exterior rem ⟨0,51783+294912*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=12945+73728*j by omega]
    omega
  · exact odd

private theorem paid_r16_96_4 (rem : Outside0) (j : Nat) :
    Transfer (699051+3981312*j) := by
  have odd : (699051+3981312*j)%2=1 := by omega
  refine exterior rem ⟨0,699053+3981312*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r16_96_5 (rem : Outside0) (j : Nat) :
    Transfer (2209344+12582912*j) := by
  rw [show 2209344+12582912*j = 192+384*(5753+32768*j) by omega]
  exact Base0Rank1_128.transfer192mod384 rem (5753+32768*j)

theorem transfer16_96 (rem : Outside0) (j : Nat) :
    Transfer (16+96*j) := by
  have p0 : Transfer (33+192*j) := paid_r16_96_0 rem j
  have p1 : Transfer (151+864*j) := paid_r16_96_1 rem j
  have p2 : Transfer (17260+98304*j) := paid_r16_96_2 rem j
  have p3 : Transfer (51781+294912*j) := paid_r16_96_3 rem j
  have p4 : Transfer (699051+3981312*j) := paid_r16_96_4 rem j
  have p5 : Transfer (2209344+12582912*j) := paid_r16_96_5 rem j
  intro hx
  have h0 := p0 (transport (r16_96L0 j) (r16_96R0 j) hx)
  have h1 := p1 (transport (r16_96L1 j) (r16_96R1 j) h0)
  have h2 := p2 (transport (r16_96L2 j) (r16_96R2 j) h1)
  have h3 := p3 (transport (r16_96L3 j) (r16_96R3 j) h2)
  have h4 := p4 (transport (r16_96L4 j) (r16_96R4 j) h3)
  have h5 := p5 (transport (r16_96L5 j) (r16_96R5 j) h4)
  exact transport (r16_96L6 j) (r16_96R6 j) h5

-- 28 + 96*j, 8 physical meetings.
theorem r28_96L0 (j : Nat) :
    Path (X (28+96*j)) 5 (74+243*j) 3 46 "EOOEO" := by
  have book : Path 86 5 74 3 46 "EOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (28+96*j) = 86+288*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r28_96R0 (j : Nat) :
    Path (X (57+192*j)) 6 (74+243*j) 3 65 "OEEOEO" := by
  have book : Path 173 6 74 3 65 "OEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (57+192*j) = 173+576*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r28_96L1 (j : Nat) :
    Path (Y (57+192*j)) 6 (658+2187*j) 3 19 "OOOEEE" := by
  have book : Path 1559 6 658 3 19 "OOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (57+192*j) = 1559+5184*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r28_96R1 (j : Nat) :
    Path (X (1384+4608*j)) 9 (658+2187*j) 4 422 "EOEEOOEOE" := by
  have book : Path 4154 9 658 4 422 "EOEEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (1384+4608*j) = 4154+13824*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r28_96L2 (j : Nat) :
    Path (Y (1384+4608*j)) 9 (1972+6561*j) 3 188 "EEOOEEEOE" := by
  have book : Path 37388 9 1972 3 188 "EEOOEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (1384+4608*j) = 37388+124416*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r28_96R2 (j : Nat) :
    Path (X (1845+6144*j)) 11 (1972+6561*j) 6 2183 "OEOEOOEOEOE" := by
  have book : Path 5537 11 1972 6 2183 "OEOEOOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (1845+6144*j) = 5537+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r28_96L3 (j : Nat) :
    Path (Y (1845+6144*j)) 11 (17740+59049*j) 6 1805 "OOEOEOEOEOE" := by
  have book : Path 49835 11 17740 6 1805 "OOEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (1845+6144*j) = 49835+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r28_96R3 (j : Nat) :
    Path (X (177192+589824*j)) 16 (17740+59049*j) 7 47554 "EOEEOOOEEEOEOEOE" := by
  have book : Path 531578 16 17740 7 47554 "EOEEOOOEEEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (177192+589824*j) = 531578+1769472*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r28_96L4 (j : Nat) :
    Path (Y (177192+589824*j)) 16 (53218+177147*j) 6 10132 "EEOOEEOOEOEEOEEE" := by
  have book : Path 4784204 16 53218 6 10132 "EEOOEEOOEOEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (177192+589824*j) = 4784204+15925248*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r28_96R4 (j : Nat) :
    Path (X (199339+663552*j)) 13 (53218+177147*j) 6 6005 "OOEEEOEOEOEOE" := by
  have book : Path 598019 13 53218 6 6005 "OOEEEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (199339+663552*j) = 598019+1990656*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r28_96L5 (j : Nat) :
    Path (Y (199339+663552*j)) 13 (159652+531441*j) 5 1145 "OEEOOEOEEOEEE" := by
  have book : Path 5382173 13 159652 5 1145 "OEEOOEOEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (199339+663552*j) = 5382173+17915904*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r28_96R5 (j : Nat) :
    Path (X (797355+2654208*j)) 15 (159652+531441*j) 7 26207 "OOEEEOEOEOEOEOE" := by
  have book : Path 2392067 15 159652 7 26207 "OOEEEOEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (797355+2654208*j) = 2392067+7962624*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r28_96L6 (j : Nat) :
    Path (Y (797355+2654208*j)) 15 (478954+1594323*j) 6 11627 "OEEOOEOEEOEEEOE" := by
  have book : Path 21528605 15 478954 6 11627 "OEEOOEOEEOEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (797355+2654208*j) = 21528605+71663616*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r28_96R6 (j : Nat) :
    Path (X (945012+3145728*j)) 20 (478954+1594323*j) 11 1192918 "EOOOOEOEOEOEOEOEOEOE" := by
  have book : Path 2835038 20 478954 11 1192918 "EOOOOEOEOEOEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (945012+3145728*j) = 2835038+9437184*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r28_96L7 (j : Nat) :
    Path (Y (945012+3145728*j)) 20 (73+243*j) 1 16 "EEEEOEEEEEEEEEEEEEEE" := by
  have book : Path 25515344 20 73 1 16 "EEEEOEEEEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (945012+3145728*j) = 25515344+84934656*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r28_96R7 (j : Nat) :
    Path (Y (28+96*j)) 5 (73+243*j) 1 8 "EEEOE" := by
  have book : Path 776 5 73 1 8 "EEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (28+96*j) = 776+2592*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid_r28_96_0 (rem : Outside0) (j : Nat) :
    Transfer (57+192*j) := by
  have odd : (57+192*j)%2=1 := by omega
  refine exterior rem ⟨0,59+192*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=14+48*j by omega]
    omega
  · exact odd

private theorem paid_r28_96_1 (rem : Outside0) (j : Nat) :
    Transfer (1384+4608*j) := by
  rw [show 1384+4608*j = 40+96*(14+48*j) by omega]
  exact Base0Rank1_128.transfer40_96 rem (14+48*j)

private theorem paid_r28_96_2 (rem : Outside0) (j : Nat) :
    Transfer (1845+6144*j) := by
  have odd : (1845+6144*j)%2=1 := by omega
  refine exterior rem ⟨0,1847+6144*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=461+1536*j by omega]
    omega
  · exact odd

private theorem paid_r28_96_3 (rem : Outside0) (j : Nat) :
    Transfer (177192+589824*j) := by
  rw [show 177192+589824*j = 72+96*(1845+6144*j) by omega]
  exact Base0Rank1_128.transfer72_96 rem (1845+6144*j)

private theorem paid_r28_96_4 (rem : Outside0) (j : Nat) :
    Transfer (199339+663552*j) := by
  have odd : (199339+663552*j)%2=1 := by omega
  refine exterior rem ⟨0,199341+663552*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r28_96_5 (rem : Outside0) (j : Nat) :
    Transfer (797355+2654208*j) := by
  have odd : (797355+2654208*j)%2=1 := by omega
  refine exterior rem ⟨0,797357+2654208*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r28_96_6 (rem : Outside0) (j : Nat) :
    Transfer (945012+3145728*j) := by
  rw [show 945012+3145728*j = 84+96*(9843+32768*j) by omega]
  exact Base0Rank1_128.transfer84_96 rem (9843+32768*j)

theorem transfer28_96 (rem : Outside0) (j : Nat) :
    Transfer (28+96*j) := by
  have p0 : Transfer (57+192*j) := paid_r28_96_0 rem j
  have p1 : Transfer (1384+4608*j) := paid_r28_96_1 rem j
  have p2 : Transfer (1845+6144*j) := paid_r28_96_2 rem j
  have p3 : Transfer (177192+589824*j) := paid_r28_96_3 rem j
  have p4 : Transfer (199339+663552*j) := paid_r28_96_4 rem j
  have p5 : Transfer (797355+2654208*j) := paid_r28_96_5 rem j
  have p6 : Transfer (945012+3145728*j) := paid_r28_96_6 rem j
  intro hx
  have h0 := p0 (transport (r28_96L0 j) (r28_96R0 j) hx)
  have h1 := p1 (transport (r28_96L1 j) (r28_96R1 j) h0)
  have h2 := p2 (transport (r28_96L2 j) (r28_96R2 j) h1)
  have h3 := p3 (transport (r28_96L3 j) (r28_96R3 j) h2)
  have h4 := p4 (transport (r28_96L4 j) (r28_96R4 j) h3)
  have h5 := p5 (transport (r28_96L5 j) (r28_96R5 j) h4)
  have h6 := p6 (transport (r28_96L6 j) (r28_96R6 j) h5)
  exact transport (r28_96L7 j) (r28_96R7 j) h6

-- 48 + 96*j, 8 physical meetings.
theorem r48_96L0 (j : Nat) :
    Path (X (48+96*j)) 5 (125+243*j) 3 58 "EOEOO" := by
  have book : Path 146 5 125 3 58 "EOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (48+96*j) = 146+288*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r48_96R0 (j : Nat) :
    Path (X (97+192*j)) 6 (125+243*j) 3 89 "OEEEOO" := by
  have book : Path 293 6 125 3 89 "OEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (97+192*j) = 293+576*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r48_96L1 (j : Nat) :
    Path (Y (97+192*j)) 6 (3341+6561*j) 4 65 "OOOOEE" := by
  have book : Path 2639 6 3341 4 65 "OOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (97+192*j) = 2639+5184*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r48_96R1 (j : Nat) :
    Path (X (781+1536*j)) 9 (3341+6561*j) 6 1087 "OEOOOOOEE" := by
  have book : Path 2345 9 3341 6 1087 "OEOOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (781+1536*j) = 2345+4608*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r48_96L2 (j : Nat) :
    Path (Y (781+1536*j)) 9 (10019+19683*j) 5 727 "OOEEOEOEO" := by
  have book : Path 21107 9 10019 5 727 "OOEEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (781+1536*j) = 21107+41472*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r48_96R2 (j : Nat) :
    Path (X (100056+196608*j)) 16 (10019+19683*j) 7 133394 "EOEEEOEEOEOOEOEO" := by
  have book : Path 300170 16 10019 7 133394 "EOEEEOEEOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (100056+196608*j) = 300170+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r48_96L3 (j : Nat) :
    Path (Y (100056+196608*j)) 16 (21907178+43046721*j) 12 3949796 "EEOOOEEOOOOOOOOO" := by
  have book : Path 2701532 16 21907178 12 3949796 "EEOOOEEOOOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (100056+196608*j) = 2701532+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r48_96R3 (j : Nat) :
    Path (X (72941541+143327232*j)) 16 (21907178+43046721*j) 8 452783 "OEOEEEOEEEEOOOOO" := by
  have book : Path 218824625 16 21907178 8 452783 "OEOEEEOEEEEOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (72941541+143327232*j) = 218824625+429981696*j by unfold X; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r48_96L4 (j : Nat) :
    Path (Y (72941541+143327232*j)) 16 (21907172+43046721*j) 6 58109 "OOEOOEEEEEEEEOEO" := by
  have book : Path 1969421627 16 21907172 6 58109 "OOEOOEEEEEEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (72941541+143327232*j) = 1969421627+3869835264*j by unfold Y; omega]
  exact liftAffine (z:=59049) book (by decide) (by decide) j

theorem r48_96R4 (j : Nat) :
    Path (X (12982027+25509168*j)) 4 (21907172+43046721*j) 2 5 "OOEE" := by
  have book : Path 38946083 4 21907172 2 5 "OOEE" := by
    unfold Path
    decide +kernel
  rw [show X (12982027+25509168*j) = 38946083+76527504*j by unfold X; omega]
  exact liftAffine (z:=4782969) book (by decide) (by decide) j

theorem r48_96L5 (j : Nat) :
    Path (Y (12982027+25509168*j)) 4 (197164547+387420489*j) 2 11 "OEEO" := by
  have book : Path 350514749 4 197164547 2 11 "OEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (12982027+25509168*j) = 350514749+688747536*j by unfold Y; omega]
  exact liftAffine (z:=43046721) book (by decide) (by decide) j

theorem r48_96R5 (j : Nat) :
    Path (X (553899849+1088391168*j)) 11 (197164547+387420489*j) 5 1849 "OEEOOEEOEEO" := by
  have book : Path 1661699549 11 197164547 5 1849 "OEEOOEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (553899849+1088391168*j) = 1661699549+3265173504*j by unfold X; omega]
  exact liftAffine (z:=1594323) book (by decide) (by decide) j

theorem r48_96L6 (j : Nat) :
    Path (Y (553899849+1088391168*j)) 11 (5323442746+10460353203*j) 6 1361 "OOOEOEOEEOE" := by
  have book : Path 14955295943 11 5323442746 6 1361 "OOOEOEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (553899849+1088391168*j) = 14955295943+29386561536*j by unfold Y; omega]
  exact liftAffine (z:=14348907) book (by decide) (by decide) j

theorem r48_96R6 (j : Nat) :
    Path (X (839338847092+1649267441664*j)) 39 (5323442746+10460353203*j) 19 317365321622 "EOOOOEOEOEOEOEOEOEOEOEOEOEEEEOOEOEOEEOE" := by
  have book : Path 2518016541278 39 5323442746 19 317365321622 "EOOOOEOEOEOEOEOEOEOEOEOEOEEEEOOEOEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (839338847092+1649267441664*j) = 2518016541278+4947802324992*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r48_96L7 (j : Nat) :
    Path (Y (839338847092+1649267441664*j)) 39 (371+729*j) 2 67108912 "EEEEOEEEEEEEEEEEEEEEEEEEEEOEEEEEEEEEEEE" := by
  have book : Path 22662148871504 39 371 2 67108912 "EEEEOEEEEEEEEEEEEEEEEEEEEEOEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (839338847092+1649267441664*j) = 22662148871504+44530220924928*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r48_96R7 (j : Nat) :
    Path (Y (48+96*j)) 5 (371+729*j) 2 28 "EEOEO" := by
  have book : Path 1316 5 371 2 28 "EEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (48+96*j) = 1316+2592*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid_r48_96_0 (rem : Outside0) (j : Nat) :
    Transfer (97+192*j) := by
  have odd : (97+192*j)%2=1 := by omega
  refine exterior rem ⟨0,99+192*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=24+48*j by omega]
    omega
  · exact odd

private theorem paid_r48_96_1 (rem : Outside0) (j : Nat) :
    Transfer (781+1536*j) := by
  have odd : (781+1536*j)%2=1 := by omega
  refine exterior rem ⟨0,783+1536*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=195+384*j by omega]
    omega
  · exact odd

private theorem paid_r48_96_2 (rem : Outside0) (j : Nat) :
    Transfer (100056+196608*j) := by
  rw [show 100056+196608*j = 24+96*(1042+2048*j) by omega]
  exact Base0Rank1_128.transfer24_96 rem (1042+2048*j)

private theorem paid_r48_96_3 (rem : Outside0) (j : Nat) :
    Transfer (72941541+143327232*j) := by
  have odd : (72941541+143327232*j)%2=1 := by omega
  refine exterior rem ⟨0,72941543+143327232*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=18235385+35831808*j by omega]
    omega
  · exact odd

private theorem paid_r48_96_4 (rem : Outside0) (j : Nat) :
    Transfer (12982027+25509168*j) := by
  have odd : (12982027+25509168*j)%2=1 := by omega
  refine exterior rem ⟨0,12982029+25509168*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r48_96_5 (rem : Outside0) (j : Nat) :
    Transfer (553899849+1088391168*j) := by
  have odd : (553899849+1088391168*j)%2=1 := by omega
  refine exterior rem ⟨0,553899851+1088391168*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=138474962+272097792*j by omega]
    omega
  · exact odd

private theorem paid_r48_96_6 (rem : Outside0) (j : Nat) :
    Transfer (839338847092+1649267441664*j) := by
  rw [show 839338847092+1649267441664*j = 52+96*(8743112990+17179869184*j) by omega]
  exact Base0Rank1_128.transfer52_96 rem (8743112990+17179869184*j)

theorem transfer48_96 (rem : Outside0) (j : Nat) :
    Transfer (48+96*j) := by
  have p0 : Transfer (97+192*j) := paid_r48_96_0 rem j
  have p1 : Transfer (781+1536*j) := paid_r48_96_1 rem j
  have p2 : Transfer (100056+196608*j) := paid_r48_96_2 rem j
  have p3 : Transfer (72941541+143327232*j) := paid_r48_96_3 rem j
  have p4 : Transfer (12982027+25509168*j) := paid_r48_96_4 rem j
  have p5 : Transfer (553899849+1088391168*j) := paid_r48_96_5 rem j
  have p6 : Transfer (839338847092+1649267441664*j) := paid_r48_96_6 rem j
  intro hx
  have h0 := p0 (transport (r48_96L0 j) (r48_96R0 j) hx)
  have h1 := p1 (transport (r48_96L1 j) (r48_96R1 j) h0)
  have h2 := p2 (transport (r48_96L2 j) (r48_96R2 j) h1)
  have h3 := p3 (transport (r48_96L3 j) (r48_96R3 j) h2)
  have h4 := p4 (transport (r48_96L4 j) (r48_96R4 j) h3)
  have h5 := p5 (transport (r48_96L5 j) (r48_96R5 j) h4)
  have h6 := p6 (transport (r48_96L6 j) (r48_96R6 j) h5)
  exact transport (r48_96L7 j) (r48_96R7 j) h6

-- 60 + 96*j, 8 physical meetings.
theorem r60_96L0 (j : Nat) :
    Path (X (60+96*j)) 5 (155+243*j) 3 46 "EOOEO" := by
  have book : Path 182 5 155 3 46 "EOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (60+96*j) = 182+288*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r60_96R0 (j : Nat) :
    Path (X (121+192*j)) 6 (155+243*j) 3 65 "OEEOEO" := by
  have book : Path 365 6 155 3 65 "OEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (121+192*j) = 365+576*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r60_96L1 (j : Nat) :
    Path (Y (121+192*j)) 6 (1387+2187*j) 3 19 "OOOEEE" := by
  have book : Path 3287 6 1387 3 19 "OOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (121+192*j) = 3287+5184*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r60_96R1 (j : Nat) :
    Path (X (2920+4608*j)) 9 (1387+2187*j) 4 422 "EOEEOOEOE" := by
  have book : Path 8762 9 1387 4 422 "EOEEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (2920+4608*j) = 8762+13824*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r60_96L2 (j : Nat) :
    Path (Y (2920+4608*j)) 9 (4159+6561*j) 3 188 "EEOOEEEOE" := by
  have book : Path 78860 9 4159 3 188 "EEOOEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (2920+4608*j) = 78860+124416*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r60_96R2 (j : Nat) :
    Path (X (124600+196608*j)) 16 (4159+6561*j) 6 62566 "EOEEEEEOEOOEOEOE" := by
  have book : Path 373802 16 4159 6 62566 "EOEEEEEOEOOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (124600+196608*j) = 373802+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r60_96L3 (j : Nat) :
    Path (Y (124600+196608*j)) 16 (112268+177147*j) 7 46508 "EEOOOOOEEEEOEEEO" := by
  have book : Path 3364220 16 112268 7 46508 "EEOOOOOEEEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (124600+196608*j) = 3364220+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r60_96R3 (j : Nat) :
    Path (X (118272+186624*j)) 8 (112268+177147*j) 4 350 "EOEOEOEO" := by
  have book : Path 354818 8 112268 4 350 "EOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (118272+186624*j) = 354818+559872*j by unfold X; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r60_96L4 (j : Nat) :
    Path (Y (118272+186624*j)) 8 (112267+177147*j) 2 76 "EEOEEEOE" := by
  have book : Path 3193364 8 112267 2 76 "EEOEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (118272+186624*j) = 3193364+5038848*j by unfold Y; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem r60_96R4 (j : Nat) :
    Path (X (420523+663552*j)) 13 (112267+177147*j) 6 6005 "OOEEEOEOEOEOE" := by
  have book : Path 1261571 13 112267 6 6005 "OOEEEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (420523+663552*j) = 1261571+1990656*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r60_96L5 (j : Nat) :
    Path (Y (420523+663552*j)) 13 (336799+531441*j) 5 1145 "OEEOOEOEEOEEE" := by
  have book : Path 11354141 13 336799 5 1145 "OEEOOEOEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (420523+663552*j) = 11354141+17915904*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r60_96R5 (j : Nat) :
    Path (X (1682091+2654208*j)) 15 (336799+531441*j) 7 26207 "OOEEEOEOEOEOEOE" := by
  have book : Path 5046275 15 336799 7 26207 "OOEEEOEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (1682091+2654208*j) = 5046275+7962624*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r60_96L6 (j : Nat) :
    Path (Y (1682091+2654208*j)) 15 (1010395+1594323*j) 6 11627 "OEEOOEOEEOEEEOE" := by
  have book : Path 45416477 15 1010395 6 11627 "OEEOOEOEEOEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (1682091+2654208*j) = 45416477+71663616*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r60_96R6 (j : Nat) :
    Path (X (1993588+3145728*j)) 20 (1010395+1594323*j) 11 1192918 "EOOOOEOEOEOEOEOEOEOE" := by
  have book : Path 5980766 20 1010395 11 1192918 "EOOOOEOEOEOEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (1993588+3145728*j) = 5980766+9437184*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r60_96L7 (j : Nat) :
    Path (Y (1993588+3145728*j)) 20 (154+243*j) 1 16 "EEEEOEEEEEEEEEEEEEEE" := by
  have book : Path 53826896 20 154 1 16 "EEEEOEEEEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1993588+3145728*j) = 53826896+84934656*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r60_96R7 (j : Nat) :
    Path (Y (60+96*j)) 5 (154+243*j) 1 8 "EEEOE" := by
  have book : Path 1640 5 154 1 8 "EEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (60+96*j) = 1640+2592*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid_r60_96_0 (rem : Outside0) (j : Nat) :
    Transfer (121+192*j) := by
  have odd : (121+192*j)%2=1 := by omega
  refine exterior rem ⟨0,123+192*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=30+48*j by omega]
    omega
  · exact odd

private theorem paid_r60_96_1 (rem : Outside0) (j : Nat) :
    Transfer (2920+4608*j) := by
  rw [show 2920+4608*j = 40+96*(30+48*j) by omega]
  exact Base0Rank1_128.transfer40_96 rem (30+48*j)

private theorem paid_r60_96_2 (rem : Outside0) (j : Nat) :
    Transfer (124600+196608*j) := by
  rw [show 124600+196608*j = 88+96*(1297+2048*j) by omega]
  exact Base0Rank1_128.transfer88_96 rem (1297+2048*j)

private theorem paid_r60_96_3 (rem : Outside0) (j : Nat) :
    Transfer (118272+186624*j) := by
  rw [show 118272+186624*j = 128*(924+1458*j) by omega]
  exact Base0Rank1_128.transfer128 rem (924+1458*j)

private theorem paid_r60_96_4 (rem : Outside0) (j : Nat) :
    Transfer (420523+663552*j) := by
  have odd : (420523+663552*j)%2=1 := by omega
  refine exterior rem ⟨0,420525+663552*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r60_96_5 (rem : Outside0) (j : Nat) :
    Transfer (1682091+2654208*j) := by
  have odd : (1682091+2654208*j)%2=1 := by omega
  refine exterior rem ⟨0,1682093+2654208*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r60_96_6 (rem : Outside0) (j : Nat) :
    Transfer (1993588+3145728*j) := by
  rw [show 1993588+3145728*j = 52+96*(20766+32768*j) by omega]
  exact Base0Rank1_128.transfer52_96 rem (20766+32768*j)

theorem transfer60_96 (rem : Outside0) (j : Nat) :
    Transfer (60+96*j) := by
  have p0 : Transfer (121+192*j) := paid_r60_96_0 rem j
  have p1 : Transfer (2920+4608*j) := paid_r60_96_1 rem j
  have p2 : Transfer (124600+196608*j) := paid_r60_96_2 rem j
  have p3 : Transfer (118272+186624*j) := paid_r60_96_3 rem j
  have p4 : Transfer (420523+663552*j) := paid_r60_96_4 rem j
  have p5 : Transfer (1682091+2654208*j) := paid_r60_96_5 rem j
  have p6 : Transfer (1993588+3145728*j) := paid_r60_96_6 rem j
  intro hx
  have h0 := p0 (transport (r60_96L0 j) (r60_96R0 j) hx)
  have h1 := p1 (transport (r60_96L1 j) (r60_96R1 j) h0)
  have h2 := p2 (transport (r60_96L2 j) (r60_96R2 j) h1)
  have h3 := p3 (transport (r60_96L3 j) (r60_96R3 j) h2)
  have h4 := p4 (transport (r60_96L4 j) (r60_96R4 j) h3)
  have h5 := p5 (transport (r60_96L5 j) (r60_96R5 j) h4)
  have h6 := p6 (transport (r60_96L6 j) (r60_96R6 j) h5)
  exact transport (r60_96L7 j) (r60_96R7 j) h6

-- 160 + 384*j, 4 physical meetings.
theorem r160_384L0 (j : Nat) :
    Path (X (160+384*j)) 7 (34+81*j) 2 14 "EOEOEEE" := by
  have book : Path 482 7 34 2 14 "EOEOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (160+384*j) = 482+1152*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r160_384R0 (j : Nat) :
    Path (X (120+288*j)) 5 (34+81*j) 1 2 "EOEEE" := by
  have book : Path 362 5 34 1 2 "EOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (120+288*j) = 362+864*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r160_384L1 (j : Nat) :
    Path (Y (120+288*j)) 5 (2753+6561*j) 3 76 "EEOOO" := by
  have book : Path 3260 5 2753 3 76 "EEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (120+288*j) = 3260+7776*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r160_384R1 (j : Nat) :
    Path (X (82456+196608*j)) 16 (2753+6561*j) 6 87878 "EOEEEOOOEEEEEEOO" := by
  have book : Path 247370 16 2753 6 87878 "EOEEEOOOEEEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (82456+196608*j) = 247370+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r160_384L2 (j : Nat) :
    Path (Y (82456+196608*j)) 16 (8255+19683*j) 5 1004 "EEOOOEOOEEEEEEEE" := by
  have book : Path 2226332 16 8255 5 1004 "EEOOOEOOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (82456+196608*j) = 2226332+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r160_384R2 (j : Nat) :
    Path (X (15456+36864*j)) 12 (8255+19683*j) 6 8750 "EOEOEEOEOOEO" := by
  have book : Path 46370 12 8255 6 8750 "EOEOEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (15456+36864*j) = 46370+110592*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r160_384L3 (j : Nat) :
    Path (Y (15456+36864*j)) 12 (917+2187*j) 2 44 "EEOEEOEEEEEE" := by
  have book : Path 417332 12 917 2 44 "EEOEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (15456+36864*j) = 417332+995328*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r160_384R3 (j : Nat) :
    Path (Y (160+384*j)) 7 (917+2187*j) 3 196 "EEOEEOO" := by
  have book : Path 4340 7 917 3 196 "EEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (160+384*j) = 4340+10368*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid_r160_384_0 (rem : Outside0) (j : Nat) :
    Transfer (120+288*j) := by
  rw [show 120+288*j = 24+96*(1+3*j) by omega]
  exact Base0Rank1_128.transfer24_96 rem (1+3*j)

private theorem paid_r160_384_1 (rem : Outside0) (j : Nat) :
    Transfer (82456+196608*j) := by
  rw [show 82456+196608*j = 88+96*(858+2048*j) by omega]
  exact Base0Rank1_128.transfer88_96 rem (858+2048*j)

private theorem paid_r160_384_2 (rem : Outside0) (j : Nat) :
    Transfer (15456+36864*j) := by
  rw [show 15456+36864*j = 96+192*(80+192*j) by omega]
  exact Base0Rank1_128.transfer96_192 rem (80+192*j)

theorem transfer160_384 (rem : Outside0) (j : Nat) :
    Transfer (160+384*j) := by
  have p0 : Transfer (120+288*j) := paid_r160_384_0 rem j
  have p1 : Transfer (82456+196608*j) := paid_r160_384_1 rem j
  have p2 : Transfer (15456+36864*j) := paid_r160_384_2 rem j
  intro hx
  have h0 := p0 (transport (r160_384L0 j) (r160_384R0 j) hx)
  have h1 := p1 (transport (r160_384L1 j) (r160_384R1 j) h0)
  have h2 := p2 (transport (r160_384L2 j) (r160_384R2 j) h1)
  exact transport (r160_384L3 j) (r160_384R3 j) h2

-- 352 + 384*j, 9 physical meetings.
theorem r352_384L0 (j : Nat) :
    Path (X (352+384*j)) 7 (224+243*j) 3 106 "EOEOEEO" := by
  have book : Path 1058 7 224 3 106 "EOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (352+384*j) = 1058+1152*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r352_384R0 (j : Nat) :
    Path (X (264+288*j)) 5 (224+243*j) 2 22 "EOEEO" := by
  have book : Path 794 5 224 2 22 "EOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (264+288*j) = 794+864*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r352_384L1 (j : Nat) :
    Path (Y (264+288*j)) 5 (2011+2187*j) 2 20 "EEOOE" := by
  have book : Path 7148 5 2011 2 20 "EEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (264+288*j) = 7148+7776*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r352_384R1 (j : Nat) :
    Path (X (2823+3072*j)) 10 (2011+2187*j) 5 811 "OOOEEEEOOE" := by
  have book : Path 8471 10 2011 5 811 "OOOEEEEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (2823+3072*j) = 8471+9216*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r352_384L2 (j : Nat) :
    Path (Y (2823+3072*j)) 10 (6031+6561*j) 4 223 "OEOEEOOEEE" := by
  have book : Path 76241 10 6031 4 223 "OEOEEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2823+3072*j) = 76241+82944*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r352_384R2 (j : Nat) :
    Path (X (33880+36864*j)) 12 (6031+6561*j) 5 3970 "EOEEEOEOOEOE" := by
  have book : Path 101642 12 6031 5 3970 "EOEEEOEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (33880+36864*j) = 101642+110592*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r352_384L3 (j : Nat) :
    Path (Y (33880+36864*j)) 12 (54271+59049*j) 5 2476 "EEOOOEEEOEOE" := by
  have book : Path 914780 12 54271 5 2476 "EEOOOEEEOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (33880+36864*j) = 914780+995328*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r352_384R3 (j : Nat) :
    Path (X (542088+589824*j)) 16 (54271+59049*j) 7 60514 "EOEEOEEOOEOEOEOE" := by
  have book : Path 1626266 16 54271 7 60514 "EOEEOEEOOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (542088+589824*j) = 1626266+1769472*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r352_384L4 (j : Nat) :
    Path (Y (542088+589824*j)) 16 (488431+531441*j) 7 15964 "EEOOEOOOEOEEOEEE" := by
  have book : Path 14636396 16 488431 7 15964 "EEOOEOOOEOEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (542088+589824*j) = 14636396+15925248*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r352_384R4 (j : Nat) :
    Path (X (1829547+1990656*j)) 13 (488431+531441*j) 6 6005 "OOEEEOEOEOEOE" := by
  have book : Path 5488643 13 488431 6 6005 "OOEEEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (1829547+1990656*j) = 5488643+5971968*j by unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r352_384L5 (j : Nat) :
    Path (Y (1829547+1990656*j)) 13 (1465291+1594323*j) 5 1145 "OEEOOEOEEOEEE" := by
  have book : Path 49397789 13 1465291 5 1145 "OEEOOEOEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1829547+1990656*j) = 49397789+53747712*j by unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r352_384R5 (j : Nat) :
    Path (X (1736640+1889568*j)) 5 (1465291+1594323*j) 2 14 "EOEOE" := by
  have book : Path 5209922 5 1465291 2 14 "EOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (1736640+1889568*j) = 5209922+5668704*j by unfold X; omega]
  exact liftAffine (z:=177147) book (by decide) (by decide) j

theorem r352_384L6 (j : Nat) :
    Path (Y (1736640+1889568*j)) 5 (4395872+4782969*j) 1 4 "EEOEE" := by
  have book : Path 46889300 5 4395872 1 4 "EEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1736640+1889568*j) = 46889300+51018336*j by unfold Y; omega]
  exact liftAffine (z:=1594323) book (by decide) (by decide) j

theorem r352_384R6 (j : Nat) :
    Path (X (3473280+3779136*j)) 6 (4395872+4782969*j) 3 74 "EOEOEO" := by
  have book : Path 10419842 6 4395872 3 74 "EOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (3473280+3779136*j) = 10419842+11337408*j by unfold X; omega]
  exact liftAffine (z:=177147) book (by decide) (by decide) j

theorem r352_384L7 (j : Nat) :
    Path (Y (3473280+3779136*j)) 6 (4395871+4782969*j) 1 4 "EEOEEE" := by
  have book : Path 93778580 6 4395871 1 4 "EEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3473280+3779136*j) = 93778580+102036672*j by unfold Y; omega]
  exact liftAffine (z:=1594323) book (by decide) (by decide) j

theorem r352_384R7 (j : Nat) :
    Path (X (23129083+25165824*j)) 23 (4395871+4782969*j) 12 8578877 "OOEEOEOOEOEOEOEOEOEOEOE" := by
  have book : Path 69387251 23 4395871 12 8578877 "OOEEOEOOEOEOEOEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (23129083+25165824*j) = 69387251+75497472*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r352_384L8 (j : Nat) :
    Path (Y (23129083+25165824*j)) 23 (670+729*j) 2 11 "OEEOEEEEEEEEEEEEEEEEEEE" := by
  have book : Path 624485261 23 670 2 11 "OEEOEEEEEEEEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (23129083+25165824*j) = 624485261+679477248*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r352_384R8 (j : Nat) :
    Path (Y (352+384*j)) 7 (670+729*j) 2 44 "EEOEEOE" := by
  have book : Path 9524 7 670 2 44 "EEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (352+384*j) = 9524+10368*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid_r352_384_0 (rem : Outside0) (j : Nat) :
    Transfer (264+288*j) := by
  rw [show 264+288*j = 72+96*(2+3*j) by omega]
  exact Base0Rank1_128.transfer72_96 rem (2+3*j)

private theorem paid_r352_384_1 (rem : Outside0) (j : Nat) :
    Transfer (2823+3072*j) := by
  have odd : (2823+3072*j)%2=1 := by omega
  refine exterior rem ⟨0,2825+3072*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r352_384_2 (rem : Outside0) (j : Nat) :
    Transfer (33880+36864*j) := by
  rw [show 33880+36864*j = 88+96*(352+384*j) by omega]
  exact Base0Rank1_128.transfer88_96 rem (352+384*j)

private theorem paid_r352_384_3 (rem : Outside0) (j : Nat) :
    Transfer (542088+589824*j) := by
  rw [show 542088+589824*j = 72+96*(5646+6144*j) by omega]
  exact Base0Rank1_128.transfer72_96 rem (5646+6144*j)

private theorem paid_r352_384_4 (rem : Outside0) (j : Nat) :
    Transfer (1829547+1990656*j) := by
  have odd : (1829547+1990656*j)%2=1 := by omega
  refine exterior rem ⟨0,1829549+1990656*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r352_384_5 (rem : Outside0) (j : Nat) :
    Transfer (1736640+1889568*j) := by
  exact Base0Rank1_128.transferDiv96 rem (1736640+1889568*j)
    ⟨18090+19683*j, by omega⟩

private theorem paid_r352_384_6 (rem : Outside0) (j : Nat) :
    Transfer (3473280+3779136*j) := by
  exact Base0Rank1_128.transferDiv96 rem (3473280+3779136*j)
    ⟨36180+39366*j, by omega⟩

private theorem paid_r352_384_7 (rem : Outside0) (j : Nat) :
    Transfer (23129083+25165824*j) := by
  have odd : (23129083+25165824*j)%2=1 := by omega
  refine exterior rem ⟨0,23129085+25165824*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

theorem transfer352_384 (rem : Outside0) (j : Nat) :
    Transfer (352+384*j) := by
  have p0 : Transfer (264+288*j) := paid_r352_384_0 rem j
  have p1 : Transfer (2823+3072*j) := paid_r352_384_1 rem j
  have p2 : Transfer (33880+36864*j) := paid_r352_384_2 rem j
  have p3 : Transfer (542088+589824*j) := paid_r352_384_3 rem j
  have p4 : Transfer (1829547+1990656*j) := paid_r352_384_4 rem j
  have p5 : Transfer (1736640+1889568*j) := paid_r352_384_5 rem j
  have p6 : Transfer (3473280+3779136*j) := paid_r352_384_6 rem j
  have p7 : Transfer (23129083+25165824*j) := paid_r352_384_7 rem j
  intro hx
  have h0 := p0 (transport (r352_384L0 j) (r352_384R0 j) hx)
  have h1 := p1 (transport (r352_384L1 j) (r352_384R1 j) h0)
  have h2 := p2 (transport (r352_384L2 j) (r352_384R2 j) h1)
  have h3 := p3 (transport (r352_384L3 j) (r352_384R3 j) h2)
  have h4 := p4 (transport (r352_384L4 j) (r352_384R4 j) h3)
  have h5 := p5 (transport (r352_384L5 j) (r352_384R5 j) h4)
  have h6 := p6 (transport (r352_384L6 j) (r352_384R6 j) h5)
  have h7 := p7 (transport (r352_384L7 j) (r352_384R7 j) h6)
  exact transport (r352_384L8 j) (r352_384R8 j) h7

-- 4 + 288*j, 18 physical meetings.
theorem r4_288L0 (j : Nat) :
    Path (X (4+288*j)) 5 (13+729*j) 3 38 "EOOOE" := by
  have book : Path 14 5 13 3 38 "EOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (4+288*j) = 14+864*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r4_288R0 (j : Nat) :
    Path (X (12+768*j)) 8 (13+729*j) 4 250 "EOOEEOOE" := by
  have book : Path 38 8 13 4 250 "EOOEEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (12+768*j) = 38+2304*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r4_288L1 (j : Nat) :
    Path (Y (12+768*j)) 8 (37+2187*j) 3 184 "EEEOOEOE" := by
  have book : Path 344 8 37 3 184 "EEEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (12+768*j) = 344+20736*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r4_288R1 (j : Nat) :
    Path (X (3256+196608*j)) 16 (37+2187*j) 5 50722 "EOEEEEEOEEEOOEOE" := by
  have book : Path 9770 16 37 5 50722 "EOEEEEEOEEEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (3256+196608*j) = 9770+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r4_288L2 (j : Nat) :
    Path (Y (3256+196608*j)) 16 (26411+1594323*j) 9 105740 "EEOOOOOEEOOOEOEE" := by
  have book : Path 87932 16 26411 9 105740 "EEOOOOOEEOOOEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3256+196608*j) = 87932+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r4_288R2 (j : Nat) :
    Path (X (4884+294912*j)) 15 (26411+1594323*j) 10 131602 "EOOOOOEOOOOEOEE" := by
  have book : Path 14654 15 26411 10 131602 "EOOOOOEOOOOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (4884+294912*j) = 14654+884736*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r4_288L3 (j : Nat) :
    Path (Y (4884+294912*j)) 15 (2936+177147*j) 6 60496 "EEEEOOEEOEEOOEO" := by
  have book : Path 131888 15 2936 6 60496 "EEEEOOEEOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (4884+294912*j) = 131888+7962624*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r4_288R3 (j : Nat) :
    Path (X (9768+589824*j)) 16 (2936+177147*j) 8 137030 "EOEEOOOEEOEEOOEO" := by
  have book : Path 29306 16 2936 8 137030 "EOEEOOOEEOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (9768+589824*j) = 29306+1769472*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r4_288L4 (j : Nat) :
    Path (Y (9768+589824*j)) 16 (326+19683*j) 4 500 "EEOOEEOOEEEEEEEE" := by
  have book : Path 263756 16 326 4 500 "EEOOEEOOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (9768+589824*j) = 263756+15925248*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r4_288R4 (j : Nat) :
    Path (X (912+55296*j)) 11 (326+19683*j) 5 2314 "EOEOOEEEOEO" := by
  have book : Path 2738 11 326 5 2314 "EOEOOEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (912+55296*j) = 2738+165888*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r4_288L5 (j : Nat) :
    Path (Y (912+55296*j)) 11 (325+19683*j) 3 212 "EEOEOEEOEEE" := by
  have book : Path 24644 11 325 3 212 "EEOEOEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (912+55296*j) = 24644+1492992*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r4_288R5 (j : Nat) :
    Path (X (151+9216*j)) 10 (325+19683*j) 6 1105 "OOOEOEOEOE" := by
  have book : Path 455 10 325 6 1105 "OOOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (151+9216*j) = 455+27648*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r4_288L6 (j : Nat) :
    Path (Y (151+9216*j)) 10 (973+59049*j) 5 781 "OEOEOEOEOE" := by
  have book : Path 4097 10 973 5 781 "OEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (151+9216*j) = 4097+248832*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r4_288R6 (j : Nat) :
    Path (X (6472+393216*j)) 17 (973+59049*j) 8 131558 "EOEEOEOOEOEOEOEOE" := by
  have book : Path 19418 17 973 8 131558 "EOEEOEOOEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (6472+393216*j) = 19418+1179648*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r4_288L7 (j : Nat) :
    Path (Y (6472+393216*j)) 17 (8749+531441*j) 8 122324 "EEOOEOEOEOEOEOEOE" := by
  have book : Path 174764 17 8749 8 122324 "EEOOEOEOEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (6472+393216*j) = 174764+10616832*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r4_288R7 (j : Nat) :
    Path (X (10368+629856*j)) 5 (8749+531441*j) 2 14 "EOEOE" := by
  have book : Path 31106 5 8749 2 14 "EOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (10368+629856*j) = 31106+1889568*j by unfold X; omega]
  exact liftAffine (z:=59049) book (by decide) (by decide) j

theorem r4_288L8 (j : Nat) :
    Path (Y (10368+629856*j)) 5 (26246+1594323*j) 1 4 "EEOEE" := by
  have book : Path 279956 5 26246 1 4 "EEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (10368+629856*j) = 279956+17006112*j by unfold Y; omega]
  exact liftAffine (z:=531441) book (by decide) (by decide) j

theorem r4_288R8 (j : Nat) :
    Path (X (20736+1259712*j)) 6 (26246+1594323*j) 3 74 "EOEOEO" := by
  have book : Path 62210 6 26246 3 74 "EOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (20736+1259712*j) = 62210+3779136*j by unfold X; omega]
  exact liftAffine (z:=59049) book (by decide) (by decide) j

theorem r4_288L9 (j : Nat) :
    Path (Y (20736+1259712*j)) 6 (26245+1594323*j) 1 4 "EEOEEE" := by
  have book : Path 559892 6 26245 1 4 "EEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (20736+1259712*j) = 559892+34012224*j by unfold Y; omega]
  exact liftAffine (z:=531441) book (by decide) (by decide) j

theorem r4_288R9 (j : Nat) :
    Path (X (174763+10616832*j)) 17 (26245+1594323*j) 8 111389 "OOEEEOEOEOEOEOEOE" := by
  have book : Path 524291 17 26245 8 111389 "OOEEEOEOEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (174763+10616832*j) = 524291+31850496*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r4_288L10 (j : Nat) :
    Path (Y (174763+10616832*j)) 17 (78733+4782969*j) 7 67649 "OEEOOEOEEOEEEOEOE" := by
  have book : Path 4718621 17 78733 7 67649 "OEEOOEOEEOEEEOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (174763+10616832*j) = 4718621+286654464*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r4_288R10 (j : Nat) :
    Path (X (93312+5668704*j)) 5 (78733+4782969*j) 2 14 "EOEOE" := by
  have book : Path 279938 5 78733 2 14 "EOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (93312+5668704*j) = 279938+17006112*j by unfold X; omega]
  exact liftAffine (z:=531441) book (by decide) (by decide) j

theorem r4_288L11 (j : Nat) :
    Path (Y (93312+5668704*j)) 5 (236198+14348907*j) 1 4 "EEOEE" := by
  have book : Path 2519444 5 236198 1 4 "EEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (93312+5668704*j) = 2519444+153055008*j by unfold Y; omega]
  exact liftAffine (z:=4782969) book (by decide) (by decide) j

theorem r4_288R11 (j : Nat) :
    Path (X (1572867+95551488*j)) 17 (236198+14348907*j) 8 189973 "OOEOEEOEEEOEOEOEO" := by
  have book : Path 4718603 17 236198 8 189973 "OOEOEEOEEEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1572867+95551488*j) = 4718603+286654464*j by unfold X; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r4_288L12 (j : Nat) :
    Path (Y (1572867+95551488*j)) 17 (708590+43046721*j) 7 41257 "OEEEOOEEOOEOEEOEE" := by
  have book : Path 42467429 17 708590 7 41257 "OEEEOOEEOOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1572867+95551488*j) = 42467429+2579890176*j by unfold Y; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem r4_288R12 (j : Nat) :
    Path (X (4718595+286654464*j)) 17 (708590+43046721*j) 8 189973 "OOEOEEOEEEOEOEOEO" := by
  have book : Path 14155787 17 708590 8 189973 "OOEOEEOEEEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (4718595+286654464*j) = 14155787+859963392*j by unfold X; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r4_288L13 (j : Nat) :
    Path (Y (4718595+286654464*j)) 17 (2125766+129140163*j) 7 41257 "OEEEOOEEOOEOEEOEE" := by
  have book : Path 127402085 17 2125766 7 41257 "OEEEOOEEOOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (4718595+286654464*j) = 127402085+7739670528*j by unfold Y; omega]
  exact liftAffine (z:=59049) book (by decide) (by decide) j

theorem r4_288R13 (j : Nat) :
    Path (X (14155779+859963392*j)) 17 (2125766+129140163*j) 8 189973 "OOEOEEOEEEOEOEOEO" := by
  have book : Path 42467339 17 2125766 8 189973 "OOEOEEOEEEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (14155779+859963392*j) = 42467339+2579890176*j by unfold X; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem r4_288L14 (j : Nat) :
    Path (Y (14155779+859963392*j)) 17 (6377294+387420489*j) 7 41257 "OEEEOOEEOOEOEEOEE" := by
  have book : Path 382206053 17 6377294 7 41257 "OEEEOOEEOOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (14155779+859963392*j) = 382206053+23219011584*j by unfold Y; omega]
  exact liftAffine (z:=177147) book (by decide) (by decide) j

theorem r4_288R14 (j : Nat) :
    Path (X (42467331+2579890176*j)) 17 (6377294+387420489*j) 8 189973 "OOEOEEOEEEOEOEOEO" := by
  have book : Path 127401995 17 6377294 8 189973 "OOEOEEOEEEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (42467331+2579890176*j) = 127401995+7739670528*j by unfold X; omega]
  exact liftAffine (z:=59049) book (by decide) (by decide) j

theorem r4_288L15 (j : Nat) :
    Path (Y (42467331+2579890176*j)) 17 (19131878+1162261467*j) 7 41257 "OEEEOOEEOOEOEEOEE" := by
  have book : Path 1146617957 17 19131878 7 41257 "OEEEOOEEOOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (42467331+2579890176*j) = 1146617957+69657034752*j by unfold Y; omega]
  exact liftAffine (z:=531441) book (by decide) (by decide) j

theorem r4_288R15 (j : Nat) :
    Path (X (15116544+918330048*j)) 6 (19131878+1162261467*j) 3 74 "EOEOEO" := by
  have book : Path 45349634 6 19131878 3 74 "EOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (15116544+918330048*j) = 45349634+2754990144*j by unfold X; omega]
  exact liftAffine (z:=43046721) book (by decide) (by decide) j

theorem r4_288L16 (j : Nat) :
    Path (Y (15116544+918330048*j)) 6 (19131877+1162261467*j) 1 4 "EEOEEE" := by
  have book : Path 408146708 6 19131877 1 4 "EEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (15116544+918330048*j) = 408146708+24794911296*j by unfold Y; omega]
  exact liftAffine (z:=387420489) book (by decide) (by decide) j

theorem r4_288R16 (j : Nat) :
    Path (X (424194300+25769803776*j)) 33 (19131877+1162261467*j) 17 8656896158 "EOOEOOEOEOEOEOEOEOEOEOEOEOEOEOEOE" := by
  have book : Path 1272582902 33 19131877 17 8656896158 "EOOEOOEOEOEOEOEOEOEOEOEOEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (424194300+25769803776*j) = 1272582902+77309411328*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r4_288L17 (j : Nat) :
    Path (Y (424194300+25769803776*j)) 33 (4+243*j) 1 8 "EEEOEEEEEEEEEEEEEEEEEEEEEEEEEEEEE" := by
  have book : Path 11453246120 33 4 1 8 "EEEOEEEEEEEEEEEEEEEEEEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (424194300+25769803776*j) = 11453246120+695784701952*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r4_288R17 (j : Nat) :
    Path (Y (4+288*j)) 5 (4+243*j) 0 0 "EEEEE" := by
  have book : Path 128 5 4 0 0 "EEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (4+288*j) = 128+7776*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid_r4_288_0 (rem : Outside0) (j : Nat) :
    Transfer (12+768*j) := by
  rw [show 12+768*j = 12+96*(0+8*j) by omega]
  exact Base0Rank1_128.transfer12_96 rem (0+8*j)

private theorem paid_r4_288_1 (rem : Outside0) (j : Nat) :
    Transfer (3256+196608*j) := by
  rw [show 3256+196608*j = 88+96*(33+2048*j) by omega]
  exact Base0Rank1_128.transfer88_96 rem (33+2048*j)

private theorem paid_r4_288_2 (rem : Outside0) (j : Nat) :
    Transfer (4884+294912*j) := by
  rw [show 4884+294912*j = 84+96*(50+3072*j) by omega]
  exact Base0Rank1_128.transfer84_96 rem (50+3072*j)

private theorem paid_r4_288_3 (rem : Outside0) (j : Nat) :
    Transfer (9768+589824*j) := by
  rw [show 9768+589824*j = 72+96*(101+6144*j) by omega]
  exact Base0Rank1_128.transfer72_96 rem (101+6144*j)

private theorem paid_r4_288_4 (rem : Outside0) (j : Nat) :
    Transfer (912+55296*j) := by
  rw [show 912+55296*j = 48+96*(9+576*j) by omega]
  exact transfer48_96 rem (9+576*j)

private theorem paid_r4_288_5 (rem : Outside0) (j : Nat) :
    Transfer (151+9216*j) := by
  have odd : (151+9216*j)%2=1 := by omega
  refine exterior rem ⟨0,153+9216*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r4_288_6 (rem : Outside0) (j : Nat) :
    Transfer (6472+393216*j) := by
  rw [show 6472+393216*j = 40+96*(67+4096*j) by omega]
  exact Base0Rank1_128.transfer40_96 rem (67+4096*j)

private theorem paid_r4_288_7 (rem : Outside0) (j : Nat) :
    Transfer (10368+629856*j) := by
  exact Base0Rank1_128.transferDiv96 rem (10368+629856*j)
    ⟨108+6561*j, by omega⟩

private theorem paid_r4_288_8 (rem : Outside0) (j : Nat) :
    Transfer (20736+1259712*j) := by
  exact Base0Rank1_128.transferDiv96 rem (20736+1259712*j)
    ⟨216+13122*j, by omega⟩

private theorem paid_r4_288_9 (rem : Outside0) (j : Nat) :
    Transfer (174763+10616832*j) := by
  have odd : (174763+10616832*j)%2=1 := by omega
  refine exterior rem ⟨0,174765+10616832*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r4_288_10 (rem : Outside0) (j : Nat) :
    Transfer (93312+5668704*j) := by
  exact Base0Rank1_128.transferDiv96 rem (93312+5668704*j)
    ⟨972+59049*j, by omega⟩

private theorem paid_r4_288_11 (rem : Outside0) (j : Nat) :
    Transfer (1572867+95551488*j) := by
  have odd : (1572867+95551488*j)%2=1 := by omega
  refine exterior rem ⟨0,1572869+95551488*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r4_288_12 (rem : Outside0) (j : Nat) :
    Transfer (4718595+286654464*j) := by
  have odd : (4718595+286654464*j)%2=1 := by omega
  refine exterior rem ⟨0,4718597+286654464*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r4_288_13 (rem : Outside0) (j : Nat) :
    Transfer (14155779+859963392*j) := by
  have odd : (14155779+859963392*j)%2=1 := by omega
  refine exterior rem ⟨0,14155781+859963392*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r4_288_14 (rem : Outside0) (j : Nat) :
    Transfer (42467331+2579890176*j) := by
  have odd : (42467331+2579890176*j)%2=1 := by omega
  refine exterior rem ⟨0,42467333+2579890176*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r4_288_15 (rem : Outside0) (j : Nat) :
    Transfer (15116544+918330048*j) := by
  exact Base0Rank1_128.transferDiv96 rem (15116544+918330048*j)
    ⟨157464+9565938*j, by omega⟩

private theorem paid_r4_288_16 (rem : Outside0) (j : Nat) :
    Transfer (424194300+25769803776*j) := by
  rw [show 424194300+25769803776*j = 60+96*(4418690+268435456*j) by omega]
  exact transfer60_96 rem (4418690+268435456*j)

theorem transfer4_288 (rem : Outside0) (j : Nat) :
    Transfer (4+288*j) := by
  have p0 : Transfer (12+768*j) := paid_r4_288_0 rem j
  have p1 : Transfer (3256+196608*j) := paid_r4_288_1 rem j
  have p2 : Transfer (4884+294912*j) := paid_r4_288_2 rem j
  have p3 : Transfer (9768+589824*j) := paid_r4_288_3 rem j
  have p4 : Transfer (912+55296*j) := paid_r4_288_4 rem j
  have p5 : Transfer (151+9216*j) := paid_r4_288_5 rem j
  have p6 : Transfer (6472+393216*j) := paid_r4_288_6 rem j
  have p7 : Transfer (10368+629856*j) := paid_r4_288_7 rem j
  have p8 : Transfer (20736+1259712*j) := paid_r4_288_8 rem j
  have p9 : Transfer (174763+10616832*j) := paid_r4_288_9 rem j
  have p10 : Transfer (93312+5668704*j) := paid_r4_288_10 rem j
  have p11 : Transfer (1572867+95551488*j) := paid_r4_288_11 rem j
  have p12 : Transfer (4718595+286654464*j) := paid_r4_288_12 rem j
  have p13 : Transfer (14155779+859963392*j) := paid_r4_288_13 rem j
  have p14 : Transfer (42467331+2579890176*j) := paid_r4_288_14 rem j
  have p15 : Transfer (15116544+918330048*j) := paid_r4_288_15 rem j
  have p16 : Transfer (424194300+25769803776*j) := paid_r4_288_16 rem j
  intro hx
  have h0 := p0 (transport (r4_288L0 j) (r4_288R0 j) hx)
  have h1 := p1 (transport (r4_288L1 j) (r4_288R1 j) h0)
  have h2 := p2 (transport (r4_288L2 j) (r4_288R2 j) h1)
  have h3 := p3 (transport (r4_288L3 j) (r4_288R3 j) h2)
  have h4 := p4 (transport (r4_288L4 j) (r4_288R4 j) h3)
  have h5 := p5 (transport (r4_288L5 j) (r4_288R5 j) h4)
  have h6 := p6 (transport (r4_288L6 j) (r4_288R6 j) h5)
  have h7 := p7 (transport (r4_288L7 j) (r4_288R7 j) h6)
  have h8 := p8 (transport (r4_288L8 j) (r4_288R8 j) h7)
  have h9 := p9 (transport (r4_288L9 j) (r4_288R9 j) h8)
  have h10 := p10 (transport (r4_288L10 j) (r4_288R10 j) h9)
  have h11 := p11 (transport (r4_288L11 j) (r4_288R11 j) h10)
  have h12 := p12 (transport (r4_288L12 j) (r4_288R12 j) h11)
  have h13 := p13 (transport (r4_288L13 j) (r4_288R13 j) h12)
  have h14 := p14 (transport (r4_288L14 j) (r4_288R14 j) h13)
  have h15 := p15 (transport (r4_288L15 j) (r4_288R15 j) h14)
  have h16 := p16 (transport (r4_288L16 j) (r4_288R16 j) h15)
  exact transport (r4_288L17 j) (r4_288R17 j) h16

-- 196 + 288*j, 20 physical meetings.
theorem r196_288L0 (j : Nat) :
    Path (X (196+288*j)) 5 (499+729*j) 3 38 "EOOOE" := by
  have book : Path 590 5 499 3 38 "EOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (196+288*j) = 590+864*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r196_288R0 (j : Nat) :
    Path (X (393+576*j)) 6 (499+729*j) 3 49 "OEEOOE" := by
  have book : Path 1181 6 499 3 49 "OEEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (393+576*j) = 1181+1728*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r196_288L1 (j : Nat) :
    Path (Y (393+576*j)) 6 (13456+19683*j) 4 73 "OOOEOE" := by
  have book : Path 10631 6 13456 4 73 "OOOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (393+576*j) = 10631+15552*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r196_288R1 (j : Nat) :
    Path (X (134392+196608*j)) 16 (13456+19683*j) 7 102130 "EOEEEEOOEEOOOEOE" := by
  have book : Path 403178 16 13456 7 102130 "EOEEEEOOEEOOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (134392+196608*j) = 403178+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r196_288L2 (j : Nat) :
    Path (Y (134392+196608*j)) 16 (1089814+1594323*j) 9 237772 "EEOOOOEEEOEOOOOE" := by
  have book : Path 3628604 16 1089814 9 237772 "EEOOOOEEEOEOOOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (134392+196608*j) = 3628604+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r196_288R2 (j : Nat) :
    Path (X (201588+294912*j)) 15 (1089814+1594323*j) 10 197618 "EOOOOEOEOEOOOOE" := by
  have book : Path 604766 15 1089814 10 197618 "EOOOOEOEOEOOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (201588+294912*j) = 604766+884736*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r196_288L3 (j : Nat) :
    Path (Y (201588+294912*j)) 15 (1495+2187*j) 2 2096 "EEEEOEEEEEEOEEE" := by
  have book : Path 5442896 15 1495 2 2096 "EEEEOEEEEEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (201588+294912*j) = 5442896+7962624*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r196_288R3 (j : Nat) :
    Path (X (4197+6144*j)) 11 (1495+2187*j) 5 1661 "OEOEEEOOEOE" := by
  have book : Path 12593 11 1495 5 1661 "OEOEEEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (4197+6144*j) = 12593+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r196_288L4 (j : Nat) :
    Path (Y (4197+6144*j)) 11 (121034+177147*j) 7 5239 "OOEOOEEOOEO" := by
  have book : Path 113339 11 121034 7 5239 "OOEOOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (4197+6144*j) = 113339+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r196_288R4 (j : Nat) :
    Path (X (402984+589824*j)) 16 (121034+177147*j) 8 137030 "EOEEOOOEEOEEOOEO" := by
  have book : Path 1208954 16 121034 8 137030 "EOEEOOOEEOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (402984+589824*j) = 1208954+1769472*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r196_288L5 (j : Nat) :
    Path (Y (402984+589824*j)) 16 (13448+19683*j) 4 500 "EEOOEEOOEEEEEEEE" := by
  have book : Path 10880588 16 13448 4 500 "EEOOEEOOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (402984+589824*j) = 10880588+15925248*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r196_288R5 (j : Nat) :
    Path (X (37776+55296*j)) 11 (13448+19683*j) 5 2314 "EOEOOEEEOEO" := by
  have book : Path 113330 11 13448 5 2314 "EOEOOEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (37776+55296*j) = 113330+165888*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r196_288L6 (j : Nat) :
    Path (Y (37776+55296*j)) 11 (13447+19683*j) 3 212 "EEOEOEEOEEE" := by
  have book : Path 1019972 11 13447 3 212 "EEOEOEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (37776+55296*j) = 1019972+1492992*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r196_288R6 (j : Nat) :
    Path (X (15936+23328*j)) 5 (13447+19683*j) 2 14 "EOEOE" := by
  have book : Path 47810 5 13447 2 14 "EOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (15936+23328*j) = 47810+69984*j by unfold X; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r196_288L7 (j : Nat) :
    Path (Y (15936+23328*j)) 5 (40340+59049*j) 1 4 "EEOEE" := by
  have book : Path 430292 5 40340 1 4 "EEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (15936+23328*j) = 430292+629856*j by unfold Y; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem r196_288R7 (j : Nat) :
    Path (X (226648+331776*j)) 12 (40340+59049*j) 5 5762 "EOEEEOEOEOEO" := by
  have book : Path 679946 12 40340 5 5762 "EOEEEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (226648+331776*j) = 679946+995328*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r196_288L8 (j : Nat) :
    Path (Y (226648+331776*j)) 12 (121016+177147*j) 4 740 "EEOOOEEEEOEE" := by
  have book : Path 6119516 12 121016 4 740 "EEOOOEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (226648+331776*j) = 6119516+8957952*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r196_288R8 (j : Nat) :
    Path (X (453292+663552*j)) 13 (121016+177147*j) 6 12010 "EOOEEEOEOEOEO" := by
  have book : Path 1359878 13 121016 6 12010 "EOOEEEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (453292+663552*j) = 1359878+1990656*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r196_288L9 (j : Nat) :
    Path (Y (453292+663552*j)) 13 (363044+531441*j) 5 2776 "EEEOOOEOEEOEE" := by
  have book : Path 12238904 13 363044 5 2776 "EEEOOOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (453292+663552*j) = 12238904+17915904*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r196_288R9 (j : Nat) :
    Path (X (1813164+2654208*j)) 15 (363044+531441*j) 7 52414 "EOOEEEOEOEOEOEO" := by
  have book : Path 5439494 15 363044 7 52414 "EOOEEEOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1813164+2654208*j) = 5439494+7962624*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r196_288L10 (j : Nat) :
    Path (Y (1813164+2654208*j)) 15 (1089128+1594323*j) 6 24712 "EEEOOOEOEEOEEEO" := by
  have book : Path 48955448 15 1089128 6 24712 "EEEOOOEOEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1813164+2654208*j) = 48955448+71663616*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r196_288R10 (j : Nat) :
    Path (X (860544+1259712*j)) 6 (1089128+1594323*j) 3 74 "EOEOEO" := by
  have book : Path 2581634 6 1089128 3 74 "EOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (860544+1259712*j) = 2581634+3779136*j by unfold X; omega]
  exact liftAffine (z:=59049) book (by decide) (by decide) j

theorem r196_288L11 (j : Nat) :
    Path (Y (860544+1259712*j)) 6 (1089127+1594323*j) 1 4 "EEOEEE" := by
  have book : Path 23234708 6 1089127 1 4 "EEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (860544+1259712*j) = 23234708+34012224*j by unfold Y; omega]
  exact liftAffine (z:=531441) book (by decide) (by decide) j

theorem r196_288R11 (j : Nat) :
    Path (X (7252651+10616832*j)) 17 (1089127+1594323*j) 8 111389 "OOEEEOEOEOEOEOEOE" := by
  have book : Path 21757955 17 1089127 8 111389 "OOEEEOEOEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (7252651+10616832*j) = 21757955+31850496*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r196_288L12 (j : Nat) :
    Path (Y (7252651+10616832*j)) 17 (3267379+4782969*j) 7 67649 "OEEOOEOEEOEEEOEOE" := by
  have book : Path 195821597 17 3267379 7 67649 "OEEOOEOEEOEEEOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (7252651+10616832*j) = 195821597+286654464*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r196_288R12 (j : Nat) :
    Path (X (3872448+5668704*j)) 5 (3267379+4782969*j) 2 14 "EOEOE" := by
  have book : Path 11617346 5 3267379 2 14 "EOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (3872448+5668704*j) = 11617346+17006112*j by unfold X; omega]
  exact liftAffine (z:=531441) book (by decide) (by decide) j

theorem r196_288L13 (j : Nat) :
    Path (Y (3872448+5668704*j)) 5 (9802136+14348907*j) 1 4 "EEOEE" := by
  have book : Path 104556116 5 9802136 1 4 "EEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3872448+5668704*j) = 104556116+153055008*j by unfold Y; omega]
  exact liftAffine (z:=4782969) book (by decide) (by decide) j

theorem r196_288R13 (j : Nat) :
    Path (X (65273859+95551488*j)) 17 (9802136+14348907*j) 8 189973 "OOEOEEOEEEOEOEOEO" := by
  have book : Path 195821579 17 9802136 8 189973 "OOEOEEOEEEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (65273859+95551488*j) = 195821579+286654464*j by unfold X; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r196_288L14 (j : Nat) :
    Path (Y (65273859+95551488*j)) 17 (29406404+43046721*j) 7 41257 "OEEEOOEEOOEOEEOEE" := by
  have book : Path 1762394213 17 29406404 7 41257 "OEEEOOEEOOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (65273859+95551488*j) = 1762394213+2579890176*j by unfold Y; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem r196_288R14 (j : Nat) :
    Path (X (195821571+286654464*j)) 17 (29406404+43046721*j) 8 189973 "OOEOEEOEEEOEOEOEO" := by
  have book : Path 587464715 17 29406404 8 189973 "OOEOEEOEEEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (195821571+286654464*j) = 587464715+859963392*j by unfold X; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r196_288L15 (j : Nat) :
    Path (Y (195821571+286654464*j)) 17 (88219208+129140163*j) 7 41257 "OEEEOOEEOOEOEEOEE" := by
  have book : Path 5287182437 17 88219208 7 41257 "OEEEOOEEOOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (195821571+286654464*j) = 5287182437+7739670528*j by unfold Y; omega]
  exact liftAffine (z:=59049) book (by decide) (by decide) j

theorem r196_288R15 (j : Nat) :
    Path (X (587464707+859963392*j)) 17 (88219208+129140163*j) 8 189973 "OOEOEEOEEEOEOEOEO" := by
  have book : Path 1762394123 17 88219208 8 189973 "OOEOEEOEEEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (587464707+859963392*j) = 1762394123+2579890176*j by unfold X; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem r196_288L16 (j : Nat) :
    Path (Y (587464707+859963392*j)) 17 (264657620+387420489*j) 7 41257 "OEEEOOEEOOEOEEOEE" := by
  have book : Path 15861547109 17 264657620 7 41257 "OEEEOOEEOOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (587464707+859963392*j) = 15861547109+23219011584*j by unfold Y; omega]
  exact liftAffine (z:=177147) book (by decide) (by decide) j

theorem r196_288R16 (j : Nat) :
    Path (X (1762394115+2579890176*j)) 17 (264657620+387420489*j) 8 189973 "OOEOEEOEEEOEOEOEO" := by
  have book : Path 5287182347 17 264657620 8 189973 "OOEOEEOEEEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1762394115+2579890176*j) = 5287182347+7739670528*j by unfold X; omega]
  exact liftAffine (z:=59049) book (by decide) (by decide) j

theorem r196_288L17 (j : Nat) :
    Path (Y (1762394115+2579890176*j)) 17 (793972856+1162261467*j) 7 41257 "OEEEOOEEOOEOEEOEE" := by
  have book : Path 47584641125 17 793972856 7 41257 "OEEEOOEEOOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1762394115+2579890176*j) = 47584641125+69657034752*j by unfold Y; omega]
  exact liftAffine (z:=531441) book (by decide) (by decide) j

theorem r196_288R17 (j : Nat) :
    Path (X (627336576+918330048*j)) 6 (793972856+1162261467*j) 3 74 "EOEOEO" := by
  have book : Path 1882009730 6 793972856 3 74 "EOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (627336576+918330048*j) = 1882009730+2754990144*j by unfold X; omega]
  exact liftAffine (z:=43046721) book (by decide) (by decide) j

theorem r196_288L18 (j : Nat) :
    Path (Y (627336576+918330048*j)) 6 (793972855+1162261467*j) 1 4 "EEOEEE" := by
  have book : Path 16938087572 6 793972855 1 4 "EEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (627336576+918330048*j) = 16938087572+24794911296*j by unfold Y; omega]
  exact liftAffine (z:=387420489) book (by decide) (by decide) j

theorem r196_288R18 (j : Nat) :
    Path (X (17604063484+25769803776*j)) 33 (793972855+1162261467*j) 17 8656896158 "EOOEOOEOEOEOEOEOEOEOEOEOEOEOEOEOE" := by
  have book : Path 52812190454 33 793972855 17 8656896158 "EOOEOOEOEOEOEOEOEOEOEOEOEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (17604063484+25769803776*j) = 52812190454+77309411328*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r196_288L19 (j : Nat) :
    Path (Y (17604063484+25769803776*j)) 33 (166+243*j) 1 8 "EEEOEEEEEEEEEEEEEEEEEEEEEEEEEEEEE" := by
  have book : Path 475309714088 33 166 1 8 "EEEOEEEEEEEEEEEEEEEEEEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (17604063484+25769803776*j) = 475309714088+695784701952*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r196_288R19 (j : Nat) :
    Path (Y (196+288*j)) 5 (166+243*j) 0 0 "EEEEE" := by
  have book : Path 5312 5 166 0 0 "EEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (196+288*j) = 5312+7776*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid_r196_288_0 (rem : Outside0) (j : Nat) :
    Transfer (393+576*j) := by
  have odd : (393+576*j)%2=1 := by omega
  refine exterior rem ⟨0,395+576*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=98+144*j by omega]
    omega
  · exact odd

private theorem paid_r196_288_1 (rem : Outside0) (j : Nat) :
    Transfer (134392+196608*j) := by
  rw [show 134392+196608*j = 88+96*(1399+2048*j) by omega]
  exact Base0Rank1_128.transfer88_96 rem (1399+2048*j)

private theorem paid_r196_288_2 (rem : Outside0) (j : Nat) :
    Transfer (201588+294912*j) := by
  rw [show 201588+294912*j = 84+96*(2099+3072*j) by omega]
  exact Base0Rank1_128.transfer84_96 rem (2099+3072*j)

private theorem paid_r196_288_3 (rem : Outside0) (j : Nat) :
    Transfer (4197+6144*j) := by
  have odd : (4197+6144*j)%2=1 := by omega
  refine exterior rem ⟨0,4199+6144*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1049+1536*j by omega]
    omega
  · exact odd

private theorem paid_r196_288_4 (rem : Outside0) (j : Nat) :
    Transfer (402984+589824*j) := by
  rw [show 402984+589824*j = 72+96*(4197+6144*j) by omega]
  exact Base0Rank1_128.transfer72_96 rem (4197+6144*j)

private theorem paid_r196_288_5 (rem : Outside0) (j : Nat) :
    Transfer (37776+55296*j) := by
  rw [show 37776+55296*j = 48+96*(393+576*j) by omega]
  exact transfer48_96 rem (393+576*j)

private theorem paid_r196_288_6 (rem : Outside0) (j : Nat) :
    Transfer (15936+23328*j) := by
  exact Base0Rank1_128.transferDiv96 rem (15936+23328*j)
    ⟨166+243*j, by omega⟩

private theorem paid_r196_288_7 (rem : Outside0) (j : Nat) :
    Transfer (226648+331776*j) := by
  rw [show 226648+331776*j = 88+96*(2360+3456*j) by omega]
  exact Base0Rank1_128.transfer88_96 rem (2360+3456*j)

private theorem paid_r196_288_8 (rem : Outside0) (j : Nat) :
    Transfer (453292+663552*j) := by
  rw [show 453292+663552*j = 76+96*(4721+6912*j) by omega]
  exact transfer76_96 rem (4721+6912*j)

private theorem paid_r196_288_9 (rem : Outside0) (j : Nat) :
    Transfer (1813164+2654208*j) := by
  rw [show 1813164+2654208*j = 12+96*(18887+27648*j) by omega]
  exact Base0Rank1_128.transfer12_96 rem (18887+27648*j)

private theorem paid_r196_288_10 (rem : Outside0) (j : Nat) :
    Transfer (860544+1259712*j) := by
  exact Base0Rank1_128.transferDiv96 rem (860544+1259712*j)
    ⟨8964+13122*j, by omega⟩

private theorem paid_r196_288_11 (rem : Outside0) (j : Nat) :
    Transfer (7252651+10616832*j) := by
  have odd : (7252651+10616832*j)%2=1 := by omega
  refine exterior rem ⟨0,7252653+10616832*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r196_288_12 (rem : Outside0) (j : Nat) :
    Transfer (3872448+5668704*j) := by
  exact Base0Rank1_128.transferDiv96 rem (3872448+5668704*j)
    ⟨40338+59049*j, by omega⟩

private theorem paid_r196_288_13 (rem : Outside0) (j : Nat) :
    Transfer (65273859+95551488*j) := by
  have odd : (65273859+95551488*j)%2=1 := by omega
  refine exterior rem ⟨0,65273861+95551488*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r196_288_14 (rem : Outside0) (j : Nat) :
    Transfer (195821571+286654464*j) := by
  have odd : (195821571+286654464*j)%2=1 := by omega
  refine exterior rem ⟨0,195821573+286654464*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r196_288_15 (rem : Outside0) (j : Nat) :
    Transfer (587464707+859963392*j) := by
  have odd : (587464707+859963392*j)%2=1 := by omega
  refine exterior rem ⟨0,587464709+859963392*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r196_288_16 (rem : Outside0) (j : Nat) :
    Transfer (1762394115+2579890176*j) := by
  have odd : (1762394115+2579890176*j)%2=1 := by omega
  refine exterior rem ⟨0,1762394117+2579890176*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r196_288_17 (rem : Outside0) (j : Nat) :
    Transfer (627336576+918330048*j) := by
  exact Base0Rank1_128.transferDiv96 rem (627336576+918330048*j)
    ⟨6534756+9565938*j, by omega⟩

private theorem paid_r196_288_18 (rem : Outside0) (j : Nat) :
    Transfer (17604063484+25769803776*j) := by
  rw [show 17604063484+25769803776*j = 28+96*(183375661+268435456*j) by omega]
  exact transfer28_96 rem (183375661+268435456*j)

theorem transfer196_288 (rem : Outside0) (j : Nat) :
    Transfer (196+288*j) := by
  have p0 : Transfer (393+576*j) := paid_r196_288_0 rem j
  have p1 : Transfer (134392+196608*j) := paid_r196_288_1 rem j
  have p2 : Transfer (201588+294912*j) := paid_r196_288_2 rem j
  have p3 : Transfer (4197+6144*j) := paid_r196_288_3 rem j
  have p4 : Transfer (402984+589824*j) := paid_r196_288_4 rem j
  have p5 : Transfer (37776+55296*j) := paid_r196_288_5 rem j
  have p6 : Transfer (15936+23328*j) := paid_r196_288_6 rem j
  have p7 : Transfer (226648+331776*j) := paid_r196_288_7 rem j
  have p8 : Transfer (453292+663552*j) := paid_r196_288_8 rem j
  have p9 : Transfer (1813164+2654208*j) := paid_r196_288_9 rem j
  have p10 : Transfer (860544+1259712*j) := paid_r196_288_10 rem j
  have p11 : Transfer (7252651+10616832*j) := paid_r196_288_11 rem j
  have p12 : Transfer (3872448+5668704*j) := paid_r196_288_12 rem j
  have p13 : Transfer (65273859+95551488*j) := paid_r196_288_13 rem j
  have p14 : Transfer (195821571+286654464*j) := paid_r196_288_14 rem j
  have p15 : Transfer (587464707+859963392*j) := paid_r196_288_15 rem j
  have p16 : Transfer (1762394115+2579890176*j) := paid_r196_288_16 rem j
  have p17 : Transfer (627336576+918330048*j) := paid_r196_288_17 rem j
  have p18 : Transfer (17604063484+25769803776*j) := paid_r196_288_18 rem j
  intro hx
  have h0 := p0 (transport (r196_288L0 j) (r196_288R0 j) hx)
  have h1 := p1 (transport (r196_288L1 j) (r196_288R1 j) h0)
  have h2 := p2 (transport (r196_288L2 j) (r196_288R2 j) h1)
  have h3 := p3 (transport (r196_288L3 j) (r196_288R3 j) h2)
  have h4 := p4 (transport (r196_288L4 j) (r196_288R4 j) h3)
  have h5 := p5 (transport (r196_288L5 j) (r196_288R5 j) h4)
  have h6 := p6 (transport (r196_288L6 j) (r196_288R6 j) h5)
  have h7 := p7 (transport (r196_288L7 j) (r196_288R7 j) h6)
  have h8 := p8 (transport (r196_288L8 j) (r196_288R8 j) h7)
  have h9 := p9 (transport (r196_288L9 j) (r196_288R9 j) h8)
  have h10 := p10 (transport (r196_288L10 j) (r196_288R10 j) h9)
  have h11 := p11 (transport (r196_288L11 j) (r196_288R11 j) h10)
  have h12 := p12 (transport (r196_288L12 j) (r196_288R12 j) h11)
  have h13 := p13 (transport (r196_288L13 j) (r196_288R13 j) h12)
  have h14 := p14 (transport (r196_288L14 j) (r196_288R14 j) h13)
  have h15 := p15 (transport (r196_288L15 j) (r196_288R15 j) h14)
  have h16 := p16 (transport (r196_288L16 j) (r196_288R16 j) h15)
  have h17 := p17 (transport (r196_288L17 j) (r196_288R17 j) h16)
  have h18 := p18 (transport (r196_288L18 j) (r196_288R18 j) h17)
  exact transport (r196_288L19 j) (r196_288R19 j) h18

-- 36 + 288*j, 14 physical meetings.
theorem r36_288L0 (j : Nat) :
    Path (X (36+288*j)) 5 (94+729*j) 3 38 "EOOOE" := by
  have book : Path 110 5 94 3 38 "EOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (36+288*j) = 110+864*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r36_288R0 (j : Nat) :
    Path (X (73+576*j)) 6 (94+729*j) 3 49 "OEEOOE" := by
  have book : Path 221 6 94 3 49 "OEEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (73+576*j) = 221+1728*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r36_288L1 (j : Nat) :
    Path (Y (73+576*j)) 6 (2521+19683*j) 4 73 "OOOEOE" := by
  have book : Path 1991 6 2521 4 73 "OOOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (73+576*j) = 1991+15552*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r36_288R1 (j : Nat) :
    Path (X (589+4608*j)) 9 (2521+19683*j) 6 1151 "OEOOOOEOE" := by
  have book : Path 1769 9 2521 6 1151 "OEOOOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (589+4608*j) = 1769+13824*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r36_288L2 (j : Nat) :
    Path (Y (589+4608*j)) 9 (7559+59049*j) 5 919 "OOEEOEEOO" := by
  have book : Path 15923 9 7559 5 919 "OOEEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (589+4608*j) = 15923+124416*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r36_288R2 (j : Nat) :
    Path (X (4717+36864*j)) 12 (7559+59049*j) 7 9053 "OEOOOEEOEEOO" := by
  have book : Path 14153 12 7559 7 9053 "OEOOOEEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (4717+36864*j) = 14153+110592*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r36_288L3 (j : Nat) :
    Path (Y (4717+36864*j)) 12 (2519+19683*j) 4 125 "OOEEOOEEEEEE" := by
  have book : Path 127379 12 2519 4 125 "OOEEOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (4717+36864*j) = 127379+995328*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r36_288R3 (j : Nat) :
    Path (X (50296+393216*j)) 17 (2519+19683*j) 7 173938 "EOEEEEOEOEOOEOEEO" := by
  have book : Path 150890 17 2519 7 173938 "EOEEEEOEOEOOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (50296+393216*j) = 150890+1179648*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r36_288L4 (j : Nat) :
    Path (Y (50296+393216*j)) 17 (611798+4782969*j) 10 336868 "EEOOOOEOEOOOOEOEE" := by
  have book : Path 1358012 17 611798 10 336868 "EEOOOOEOEOOOOEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (50296+393216*j) = 1358012+10616832*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r36_288R4 (j : Nat) :
    Path (X (429684+3359232*j)) 9 (611798+4782969*j) 5 454 "EOOOOEOEE" := by
  have book : Path 1289054 9 611798 5 454 "EOOOOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (429684+3359232*j) = 1289054+10077696*j by unfold X; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem r36_288L5 (j : Nat) :
    Path (Y (429684+3359232*j)) 9 (203933+1594323*j) 2 304 "EEEEOEEEO" := by
  have book : Path 11601488 9 203933 2 304 "EEEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (429684+3359232*j) = 11601488+90699264*j by unfold Y; omega]
  exact liftAffine (z:=177147) book (by decide) (by decide) j

theorem r36_288R5 (j : Nat) :
    Path (X (95484+746496*j)) 10 (203933+1594323*j) 6 2426 "EOOEOOEOEO" := by
  have book : Path 286454 10 203933 6 2426 "EOOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (95484+746496*j) = 286454+2239488*j by unfold X; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r36_288L6 (j : Nat) :
    Path (Y (95484+746496*j)) 10 (7553+59049*j) 1 8 "EEEOEEEEEE" := by
  have book : Path 2578088 10 7553 1 8 "EEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (95484+746496*j) = 2578088+20155392*j by unfold Y; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem r36_288R6 (j : Nat) :
    Path (X (1767+13824*j)) 9 (7553+59049*j) 6 1249 "OOOEEOOEO" := by
  have book : Path 5303 9 7553 6 1249 "OOOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1767+13824*j) = 5303+41472*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r36_288L7 (j : Nat) :
    Path (Y (1767+13824*j)) 9 (839+6561*j) 2 7 "OEOEEEEEE" := by
  have book : Path 47729 9 839 2 7 "OEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1767+13824*j) = 47729+373248*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r36_288R7 (j : Nat) :
    Path (X (12555+98304*j)) 15 (839+6561*j) 6 33109 "OOEEEEOEOEEEOEO" := by
  have book : Path 37667 15 839 6 33109 "OOEEEEOEOEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (12555+98304*j) = 37667+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r36_288L8 (j : Nat) :
    Path (Y (12555+98304*j)) 15 (838+6561*j) 4 179 "OEEOOOEEEEEEEEE" := by
  have book : Path 339005 15 838 4 179 "OEEOOOEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (12555+98304*j) = 339005+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r36_288R8 (j : Nat) :
    Path (X (4704+36864*j)) 12 (838+6561*j) 5 2746 "EOEOEEOEOEOE" := by
  have book : Path 14114 12 838 5 2746 "EOEOEEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (4704+36864*j) = 14114+110592*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r36_288L9 (j : Nat) :
    Path (Y (4704+36864*j)) 12 (2513+19683*j) 4 3980 "EEOEEOEEEOEO" := by
  have book : Path 127028 12 2513 4 3980 "EEOEEOEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (4704+36864*j) = 127028+995328*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r36_288R9 (j : Nat) :
    Path (X (7056+55296*j)) 11 (2513+19683*j) 5 2314 "EOEOOEEEOEO" := by
  have book : Path 21170 11 2513 5 2314 "EOEOOEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (7056+55296*j) = 21170+165888*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r36_288L10 (j : Nat) :
    Path (Y (7056+55296*j)) 11 (2512+19683*j) 3 212 "EEOEOEEOEEE" := by
  have book : Path 190532 11 2512 3 212 "EEOEOEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (7056+55296*j) = 190532+1492992*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r36_288R10 (j : Nat) :
    Path (X (2976+23328*j)) 5 (2512+19683*j) 2 14 "EOEOE" := by
  have book : Path 8930 5 2512 2 14 "EOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (2976+23328*j) = 8930+69984*j by unfold X; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r36_288L11 (j : Nat) :
    Path (Y (2976+23328*j)) 5 (7535+59049*j) 1 4 "EEOEE" := by
  have book : Path 80372 5 7535 1 4 "EEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2976+23328*j) = 80372+629856*j by unfold Y; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem r36_288R11 (j : Nat) :
    Path (X (5952+46656*j)) 6 (7535+59049*j) 3 74 "EOEOEO" := by
  have book : Path 17858 6 7535 3 74 "EOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (5952+46656*j) = 17858+139968*j by unfold X; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r36_288L12 (j : Nat) :
    Path (Y (5952+46656*j)) 6 (7534+59049*j) 1 4 "EEOEEE" := by
  have book : Path 160724 6 7534 1 4 "EEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (5952+46656*j) = 160724+1259712*j by unfold Y; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem r36_288R12 (j : Nat) :
    Path (X (12540+98304*j)) 15 (7534+59049*j) 8 36170 "EOOEOOEOEOEOEOE" := by
  have book : Path 37622 15 7534 8 36170 "EOOEOOEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (12540+98304*j) = 37622+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r36_288L13 (j : Nat) :
    Path (Y (12540+98304*j)) 15 (31+243*j) 1 8 "EEEOEEEEEEEEEEE" := by
  have book : Path 338600 15 31 1 8 "EEEOEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (12540+98304*j) = 338600+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r36_288R13 (j : Nat) :
    Path (Y (36+288*j)) 5 (31+243*j) 0 0 "EEEEE" := by
  have book : Path 992 5 31 0 0 "EEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (36+288*j) = 992+7776*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid_r36_288_0 (rem : Outside0) (j : Nat) :
    Transfer (73+576*j) := by
  have odd : (73+576*j)%2=1 := by omega
  refine exterior rem ⟨0,75+576*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=18+144*j by omega]
    omega
  · exact odd

private theorem paid_r36_288_1 (rem : Outside0) (j : Nat) :
    Transfer (589+4608*j) := by
  have odd : (589+4608*j)%2=1 := by omega
  refine exterior rem ⟨0,591+4608*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=147+1152*j by omega]
    omega
  · exact odd

private theorem paid_r36_288_2 (rem : Outside0) (j : Nat) :
    Transfer (4717+36864*j) := by
  have odd : (4717+36864*j)%2=1 := by omega
  refine exterior rem ⟨0,4719+36864*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1179+9216*j by omega]
    omega
  · exact odd

private theorem paid_r36_288_3 (rem : Outside0) (j : Nat) :
    Transfer (50296+393216*j) := by
  rw [show 50296+393216*j = 88+96*(523+4096*j) by omega]
  exact Base0Rank1_128.transfer88_96 rem (523+4096*j)

private theorem paid_r36_288_4 (rem : Outside0) (j : Nat) :
    Transfer (429684+3359232*j) := by
  rw [show 429684+3359232*j = 84+96*(4475+34992*j) by omega]
  exact Base0Rank1_128.transfer84_96 rem (4475+34992*j)

private theorem paid_r36_288_5 (rem : Outside0) (j : Nat) :
    Transfer (95484+746496*j) := by
  rw [show 95484+746496*j = 60+96*(994+7776*j) by omega]
  exact transfer60_96 rem (994+7776*j)

private theorem paid_r36_288_6 (rem : Outside0) (j : Nat) :
    Transfer (1767+13824*j) := by
  have odd : (1767+13824*j)%2=1 := by omega
  refine exterior rem ⟨0,1769+13824*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r36_288_7 (rem : Outside0) (j : Nat) :
    Transfer (12555+98304*j) := by
  have odd : (12555+98304*j)%2=1 := by omega
  refine exterior rem ⟨0,12557+98304*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r36_288_8 (rem : Outside0) (j : Nat) :
    Transfer (4704+36864*j) := by
  rw [show 4704+36864*j = 96+192*(24+192*j) by omega]
  exact Base0Rank1_128.transfer96_192 rem (24+192*j)

private theorem paid_r36_288_9 (rem : Outside0) (j : Nat) :
    Transfer (7056+55296*j) := by
  rw [show 7056+55296*j = 48+96*(73+576*j) by omega]
  exact transfer48_96 rem (73+576*j)

private theorem paid_r36_288_10 (rem : Outside0) (j : Nat) :
    Transfer (2976+23328*j) := by
  exact Base0Rank1_128.transferDiv96 rem (2976+23328*j)
    ⟨31+243*j, by omega⟩

private theorem paid_r36_288_11 (rem : Outside0) (j : Nat) :
    Transfer (5952+46656*j) := by
  exact Base0Rank1_128.transferDiv96 rem (5952+46656*j)
    ⟨62+486*j, by omega⟩

private theorem paid_r36_288_12 (rem : Outside0) (j : Nat) :
    Transfer (12540+98304*j) := by
  rw [show 12540+98304*j = 60+96*(130+1024*j) by omega]
  exact transfer60_96 rem (130+1024*j)

theorem transfer36_288 (rem : Outside0) (j : Nat) :
    Transfer (36+288*j) := by
  have p0 : Transfer (73+576*j) := paid_r36_288_0 rem j
  have p1 : Transfer (589+4608*j) := paid_r36_288_1 rem j
  have p2 : Transfer (4717+36864*j) := paid_r36_288_2 rem j
  have p3 : Transfer (50296+393216*j) := paid_r36_288_3 rem j
  have p4 : Transfer (429684+3359232*j) := paid_r36_288_4 rem j
  have p5 : Transfer (95484+746496*j) := paid_r36_288_5 rem j
  have p6 : Transfer (1767+13824*j) := paid_r36_288_6 rem j
  have p7 : Transfer (12555+98304*j) := paid_r36_288_7 rem j
  have p8 : Transfer (4704+36864*j) := paid_r36_288_8 rem j
  have p9 : Transfer (7056+55296*j) := paid_r36_288_9 rem j
  have p10 : Transfer (2976+23328*j) := paid_r36_288_10 rem j
  have p11 : Transfer (5952+46656*j) := paid_r36_288_11 rem j
  have p12 : Transfer (12540+98304*j) := paid_r36_288_12 rem j
  intro hx
  have h0 := p0 (transport (r36_288L0 j) (r36_288R0 j) hx)
  have h1 := p1 (transport (r36_288L1 j) (r36_288R1 j) h0)
  have h2 := p2 (transport (r36_288L2 j) (r36_288R2 j) h1)
  have h3 := p3 (transport (r36_288L3 j) (r36_288R3 j) h2)
  have h4 := p4 (transport (r36_288L4 j) (r36_288R4 j) h3)
  have h5 := p5 (transport (r36_288L5 j) (r36_288R5 j) h4)
  have h6 := p6 (transport (r36_288L6 j) (r36_288R6 j) h5)
  have h7 := p7 (transport (r36_288L7 j) (r36_288R7 j) h6)
  have h8 := p8 (transport (r36_288L8 j) (r36_288R8 j) h7)
  have h9 := p9 (transport (r36_288L9 j) (r36_288R9 j) h8)
  have h10 := p10 (transport (r36_288L10 j) (r36_288R10 j) h9)
  have h11 := p11 (transport (r36_288L11 j) (r36_288R11 j) h10)
  have h12 := p12 (transport (r36_288L12 j) (r36_288R12 j) h11)
  exact transport (r36_288L13 j) (r36_288R13 j) h12

-- 228 + 288*j, 9 physical meetings.
theorem r228_288L0 (j : Nat) :
    Path (X (228+288*j)) 5 (580+729*j) 3 38 "EOOOE" := by
  have book : Path 686 5 580 3 38 "EOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (228+288*j) = 686+864*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r228_288R0 (j : Nat) :
    Path (X (2440+3072*j)) 10 (580+729*j) 4 838 "EOEEOEEOOE" := by
  have book : Path 7322 10 580 4 838 "EOEEOEEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (2440+3072*j) = 7322+9216*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r228_288L1 (j : Nat) :
    Path (Y (2440+3072*j)) 10 (46919+59049*j) 6 3956 "EEOOEOOOEO" := by
  have book : Path 65900 10 46919 6 3956 "EEOOEOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (2440+3072*j) = 65900+82944*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r228_288R1 (j : Nat) :
    Path (X (10983+13824*j)) 9 (46919+59049*j) 6 1249 "OOOEEOOEO" := by
  have book : Path 32951 9 46919 6 1249 "OOOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (10983+13824*j) = 32951+41472*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r228_288L2 (j : Nat) :
    Path (Y (10983+13824*j)) 9 (5213+6561*j) 2 7 "OEOEEEEEE" := by
  have book : Path 296561 9 5213 2 7 "OEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (10983+13824*j) = 296561+373248*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r228_288R2 (j : Nat) :
    Path (X (78091+98304*j)) 15 (5213+6561*j) 6 33109 "OOEEEEOEOEEEOEO" := by
  have book : Path 234275 15 5213 6 33109 "OOEEEEOEOEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (78091+98304*j) = 234275+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r228_288L3 (j : Nat) :
    Path (Y (78091+98304*j)) 15 (5212+6561*j) 4 179 "OEEOOOEEEEEEEEE" := by
  have book : Path 2108477 15 5212 4 179 "OEEOOOEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (78091+98304*j) = 2108477+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r228_288R3 (j : Nat) :
    Path (X (312328+393216*j)) 17 (5212+6561*j) 6 84470 "EOEEOEEEOEEOEOEOE" := by
  have book : Path 936986 17 5212 6 84470 "EOEEOEEEOEEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (312328+393216*j) = 936986+1179648*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r228_288L4 (j : Nat) :
    Path (Y (312328+393216*j)) 17 (140707+177147*j) 7 48092 "EEOOEOOEEEEOOOEEE" := by
  have book : Path 8432876 17 140707 7 48092 "EEOOEOOEEEEOOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (312328+393216*j) = 8432876+10616832*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r228_288R4 (j : Nat) :
    Path (X (936981+1179648*j)) 17 (140707+177147*j) 8 137759 "OEOEOEEEOOEEOOEOE" := by
  have book : Path 2810945 17 140707 8 137759 "OEOEOEEEOOEEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (936981+1179648*j) = 2810945+3538944*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r228_288L5 (j : Nat) :
    Path (Y (936981+1179648*j)) 17 (15634+19683*j) 4 581 "OOEOEEEEEOEEEEEEE" := by
  have book : Path 25298507 17 15634 4 581 "OOEOEEEEEOEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (936981+1179648*j) = 25298507+31850496*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r228_288R5 (j : Nat) :
    Path (X (18528+23328*j)) 5 (15634+19683*j) 2 14 "EOEOE" := by
  have book : Path 55586 5 15634 2 14 "EOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (18528+23328*j) = 55586+69984*j by unfold X; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r228_288L6 (j : Nat) :
    Path (Y (18528+23328*j)) 5 (46901+59049*j) 1 4 "EEOEE" := by
  have book : Path 500276 5 46901 1 4 "EEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (18528+23328*j) = 500276+629856*j by unfold Y; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem r228_288R6 (j : Nat) :
    Path (X (37056+46656*j)) 6 (46901+59049*j) 3 74 "EOEOEO" := by
  have book : Path 111170 6 46901 3 74 "EOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (37056+46656*j) = 111170+139968*j by unfold X; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r228_288L7 (j : Nat) :
    Path (Y (37056+46656*j)) 6 (46900+59049*j) 1 4 "EEOEEE" := by
  have book : Path 1000532 6 46900 1 4 "EEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (37056+46656*j) = 1000532+1259712*j by unfold Y; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem r228_288R7 (j : Nat) :
    Path (X (78076+98304*j)) 15 (46900+59049*j) 8 36170 "EOOEOOEOEOEOEOE" := by
  have book : Path 234230 15 46900 8 36170 "EOOEOOEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (78076+98304*j) = 234230+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r228_288L8 (j : Nat) :
    Path (Y (78076+98304*j)) 15 (193+243*j) 1 8 "EEEOEEEEEEEEEEE" := by
  have book : Path 2108072 15 193 1 8 "EEEOEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (78076+98304*j) = 2108072+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r228_288R8 (j : Nat) :
    Path (Y (228+288*j)) 5 (193+243*j) 0 0 "EEEEE" := by
  have book : Path 6176 5 193 0 0 "EEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (228+288*j) = 6176+7776*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid_r228_288_0 (rem : Outside0) (j : Nat) :
    Transfer (2440+3072*j) := by
  rw [show 2440+3072*j = 40+96*(25+32*j) by omega]
  exact Base0Rank1_128.transfer40_96 rem (25+32*j)

private theorem paid_r228_288_1 (rem : Outside0) (j : Nat) :
    Transfer (10983+13824*j) := by
  have odd : (10983+13824*j)%2=1 := by omega
  refine exterior rem ⟨0,10985+13824*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r228_288_2 (rem : Outside0) (j : Nat) :
    Transfer (78091+98304*j) := by
  have odd : (78091+98304*j)%2=1 := by omega
  refine exterior rem ⟨0,78093+98304*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r228_288_3 (rem : Outside0) (j : Nat) :
    Transfer (312328+393216*j) := by
  rw [show 312328+393216*j = 40+96*(3253+4096*j) by omega]
  exact Base0Rank1_128.transfer40_96 rem (3253+4096*j)

private theorem paid_r228_288_4 (rem : Outside0) (j : Nat) :
    Transfer (936981+1179648*j) := by
  have odd : (936981+1179648*j)%2=1 := by omega
  refine exterior rem ⟨0,936983+1179648*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=234245+294912*j by omega]
    omega
  · exact odd

private theorem paid_r228_288_5 (rem : Outside0) (j : Nat) :
    Transfer (18528+23328*j) := by
  exact Base0Rank1_128.transferDiv96 rem (18528+23328*j)
    ⟨193+243*j, by omega⟩

private theorem paid_r228_288_6 (rem : Outside0) (j : Nat) :
    Transfer (37056+46656*j) := by
  exact Base0Rank1_128.transferDiv96 rem (37056+46656*j)
    ⟨386+486*j, by omega⟩

private theorem paid_r228_288_7 (rem : Outside0) (j : Nat) :
    Transfer (78076+98304*j) := by
  rw [show 78076+98304*j = 28+96*(813+1024*j) by omega]
  exact transfer28_96 rem (813+1024*j)

theorem transfer228_288 (rem : Outside0) (j : Nat) :
    Transfer (228+288*j) := by
  have p0 : Transfer (2440+3072*j) := paid_r228_288_0 rem j
  have p1 : Transfer (10983+13824*j) := paid_r228_288_1 rem j
  have p2 : Transfer (78091+98304*j) := paid_r228_288_2 rem j
  have p3 : Transfer (312328+393216*j) := paid_r228_288_3 rem j
  have p4 : Transfer (936981+1179648*j) := paid_r228_288_4 rem j
  have p5 : Transfer (18528+23328*j) := paid_r228_288_5 rem j
  have p6 : Transfer (37056+46656*j) := paid_r228_288_6 rem j
  have p7 : Transfer (78076+98304*j) := paid_r228_288_7 rem j
  intro hx
  have h0 := p0 (transport (r228_288L0 j) (r228_288R0 j) hx)
  have h1 := p1 (transport (r228_288L1 j) (r228_288R1 j) h0)
  have h2 := p2 (transport (r228_288L2 j) (r228_288R2 j) h1)
  have h3 := p3 (transport (r228_288L3 j) (r228_288R3 j) h2)
  have h4 := p4 (transport (r228_288L4 j) (r228_288R4 j) h3)
  have h5 := p5 (transport (r228_288L5 j) (r228_288R5 j) h4)
  have h6 := p6 (transport (r228_288L6 j) (r228_288R6 j) h5)
  have h7 := p7 (transport (r228_288L7 j) (r228_288R7 j) h6)
  exact transport (r228_288L8 j) (r228_288R8 j) h7

-- 100 + 192*j, 1 physical meetings.
theorem r100_192L0 (j : Nat) :
    Path (X (100+192*j)) 6 (128+243*j) 3 38 "EOOOEE" := by
  have book : Path 302 6 128 3 38 "EOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (100+192*j) = 302+576*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r100_192R0 (j : Nat) :
    Path (Y (100+192*j)) 6 (128+243*j) 1 32 "EEEEEO" := by
  have book : Path 2720 6 128 1 32 "EEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (100+192*j) = 2720+5184*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem transfer100_192 (rem : Outside0) (j : Nat) :
    Transfer (100+192*j) := by
  intro hx
  have _ : Outside0 := rem
  exact transport (r100_192L0 j) (r100_192R0 j) hx

-- 36 + 192*j, 1 physical meetings.
theorem r36_192L0 (j : Nat) :
    Path (X (36+192*j)) 6 (47+243*j) 3 38 "EOOOEE" := by
  have book : Path 110 6 47 3 38 "EOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (36+192*j) = 110+576*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r36_192R0 (j : Nat) :
    Path (Y (36+192*j)) 6 (47+243*j) 1 32 "EEEEEO" := by
  have book : Path 992 6 47 1 32 "EEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (36+192*j) = 992+5184*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem transfer36_192 (rem : Outside0) (j : Nat) :
    Transfer (36+192*j) := by
  intro hx
  have _ : Outside0 := rem
  exact transport (r36_192L0 j) (r36_192R0 j) hx

-- 388 + 1728*j, 6 physical meetings.
theorem r388_1728L0 (j : Nat) :
    Path (X (388+1728*j)) 6 (1478+6561*j) 4 146 "EOOOEO" := by
  have book : Path 1166 6 1478 4 146 "EOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (388+1728*j) = 1166+5184*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r388_1728R0 (j : Nat) :
    Path (X (2764+12288*j)) 12 (1478+6561*j) 6 7562 "EOOEEOEEOOEO" := by
  have book : Path 8294 12 1478 6 7562 "EOOEEOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (2764+12288*j) = 8294+36864*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r388_1728L1 (j : Nat) :
    Path (Y (2764+12288*j)) 12 (4430+19683*j) 5 5816 "EEEOOEEOEOEO" := by
  have book : Path 74648 12 4430 5 5816 "EEEOOEEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (2764+12288*j) = 74648+331776*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r388_1728R1 (j : Nat) :
    Path (X (44232+196608*j)) 16 (4430+19683*j) 7 113954 "EOEEOEOEEEOOEOEO" := by
  have book : Path 132698 16 4430 7 113954 "EOEEOEOEEEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (44232+196608*j) = 132698+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r388_1728L2 (j : Nat) :
    Path (Y (44232+196608*j)) 16 (13286+59049*j) 6 78260 "EEOOEOEEEEEOEOEO" := by
  have book : Path 1194284 16 13286 6 78260 "EEOOEOEEEEEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (44232+196608*j) = 1194284+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r388_1728R2 (j : Nat) :
    Path (X (37320+165888*j)) 11 (13286+59049*j) 5 2962 "EOEEOEOEOEO" := by
  have book : Path 111962 11 13286 5 2962 "EOEEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (37320+165888*j) = 111962+497664*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r388_1728L3 (j : Nat) :
    Path (Y (37320+165888*j)) 11 (39854+177147*j) 4 532 "EEOOEOEEOEE" := by
  have book : Path 1007660 11 39854 4 532 "EEOOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (37320+165888*j) = 1007660+4478976*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r388_1728R3 (j : Nat) :
    Path (X (12439+55296*j)) 11 (39854+177147*j) 7 4339 "OOOEOEOEOEO" := by
  have book : Path 37319 11 39854 7 4339 "OOOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (12439+55296*j) = 37319+165888*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r388_1728L4 (j : Nat) :
    Path (Y (12439+55296*j)) 11 (119558+531441*j) 6 3367 "OEOEOEOEOEO" := by
  have book : Path 335873 11 119558 6 3367 "OEOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (12439+55296*j) = 335873+1492992*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r388_1728R4 (j : Nat) :
    Path (X (707680+3145728*j)) 20 (119558+531441*j) 10 2142350 "EOEOEEOEOOEOEOEOEOEO" := by
  have book : Path 2123042 20 119558 10 2142350 "EOEOEEOEOOEOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (707680+3145728*j) = 2123042+9437184*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r388_1728L5 (j : Nat) :
    Path (Y (707680+3145728*j)) 20 (164+729*j) 2 44 "EEOEEOEEEEEEEEEEEEEE" := by
  have book : Path 19107380 20 164 2 44 "EEOEEOEEEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (707680+3145728*j) = 19107380+84934656*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r388_1728R5 (j : Nat) :
    Path (Y (388+1728*j)) 6 (164+729*j) 0 0 "EEEEEE" := by
  have book : Path 10496 6 164 0 0 "EEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (388+1728*j) = 10496+46656*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

private theorem paid_r388_1728_0 (rem : Outside0) (j : Nat) :
    Transfer (2764+12288*j) := by
  rw [show 2764+12288*j = 76+96*(28+128*j) by omega]
  exact transfer76_96 rem (28+128*j)

private theorem paid_r388_1728_1 (rem : Outside0) (j : Nat) :
    Transfer (44232+196608*j) := by
  rw [show 44232+196608*j = 72+96*(460+2048*j) by omega]
  exact Base0Rank1_128.transfer72_96 rem (460+2048*j)

private theorem paid_r388_1728_2 (rem : Outside0) (j : Nat) :
    Transfer (37320+165888*j) := by
  rw [show 37320+165888*j = 72+96*(388+1728*j) by omega]
  exact Base0Rank1_128.transfer72_96 rem (388+1728*j)

private theorem paid_r388_1728_3 (rem : Outside0) (j : Nat) :
    Transfer (12439+55296*j) := by
  have odd : (12439+55296*j)%2=1 := by omega
  refine exterior rem ⟨0,12441+55296*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r388_1728_4 (rem : Outside0) (j : Nat) :
    Transfer (707680+3145728*j) := by
  rw [show 707680+3145728*j = 352+384*(1842+8192*j) by omega]
  exact transfer352_384 rem (1842+8192*j)

theorem transfer388_1728 (rem : Outside0) (j : Nat) :
    Transfer (388+1728*j) := by
  have p0 : Transfer (2764+12288*j) := paid_r388_1728_0 rem j
  have p1 : Transfer (44232+196608*j) := paid_r388_1728_1 rem j
  have p2 : Transfer (37320+165888*j) := paid_r388_1728_2 rem j
  have p3 : Transfer (12439+55296*j) := paid_r388_1728_3 rem j
  have p4 : Transfer (707680+3145728*j) := paid_r388_1728_4 rem j
  intro hx
  have h0 := p0 (transport (r388_1728L0 j) (r388_1728R0 j) hx)
  have h1 := p1 (transport (r388_1728L1 j) (r388_1728R1 j) h0)
  have h2 := p2 (transport (r388_1728L2 j) (r388_1728R2 j) h1)
  have h3 := p3 (transport (r388_1728L3 j) (r388_1728R3 j) h2)
  have h4 := p4 (transport (r388_1728L4 j) (r388_1728R4 j) h3)
  exact transport (r388_1728L5 j) (r388_1728R5 j) h4

-- 964 + 1728*j, 7 physical meetings.
theorem r964_1728L0 (j : Nat) :
    Path (X (964+1728*j)) 6 (3665+6561*j) 4 146 "EOOOEO" := by
  have book : Path 2894 6 3665 4 146 "EOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (964+1728*j) = 2894+5184*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r964_1728R0 (j : Nat) :
    Path (X (13720+24576*j)) 13 (3665+6561*j) 6 16582 "EOEEEOOEEOOEO" := by
  have book : Path 41162 13 3665 6 16582 "EOEEEOOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (13720+24576*j) = 41162+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r964_1728L1 (j : Nat) :
    Path (Y (13720+24576*j)) 13 (98903+177147*j) 7 17356 "EEOOOEOEOEOEO" := by
  have book : Path 370460 13 98903 7 17356 "EEOOOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (13720+24576*j) = 370460+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r964_1728R1 (j : Nat) :
    Path (X (219531+393216*j)) 17 (98903+177147*j) 9 288631 "OOEEEEOOOEOEOEOEO" := by
  have book : Path 658595 17 98903 9 288631 "OOEEEEOOOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (219531+393216*j) = 658595+1179648*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r964_1728L2 (j : Nat) :
    Path (Y (219531+393216*j)) 17 (8010974+14348907*j) 11 873649 "OEEOOOEOOEOOEOOEO" := by
  have book : Path 5927357 17 8010974 11 873649 "OEEOOOEOOEOOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (219531+393216*j) = 5927357+10616832*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r964_1728R2 (j : Nat) :
    Path (X (1875453+3359232*j)) 9 (8010974+14348907*j) 6 1519 "OEOOEOOEO" := by
  have book : Path 5626361 9 8010974 6 1519 "OEOOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1875453+3359232*j) = 5626361+10077696*j by unfold X; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem r964_1728L3 (j : Nat) :
    Path (Y (1875453+3359232*j)) 9 (72098747+129140163*j) 6 2485 "OOEEEOOOO" := by
  have book : Path 50637251 9 72098747 6 2485 "OOEEEOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (1875453+3359232*j) = 50637251+90699264*j by unfold Y; omega]
  exact liftAffine (z:=177147) book (by decide) (by decide) j

theorem r964_1728R3 (j : Nat) :
    Path (X (2963679+5308416*j)) 16 (72098747+129140163*j) 12 826193 "OOOOOEOOOEEEOOOO" := by
  have book : Path 8891039 16 72098747 12 826193 "OOOOOEOOOEEEOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (2963679+5308416*j) = 8891039+15925248*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r964_1728L4 (j : Nat) :
    Path (Y (2963679+5308416*j)) 16 (2670326+4782969*j) 7 159725 "OEOOEEOEEEEEEOOO" := by
  have book : Path 80019353 16 2670326 7 159725 "OEOOEEOEEEEEEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (2963679+5308416*j) = 80019353+143327232*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r964_1728R4 (j : Nat) :
    Path (X (1667064+2985984*j)) 12 (2670326+4782969*j) 7 44018 "EOEEEEOOOOOO" := by
  have book : Path 5001194 12 2670326 7 44018 "EOEEEEOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (1667064+2985984*j) = 5001194+8957952*j by unfold X; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r964_1728L5 (j : Nat) :
    Path (Y (1667064+2985984*j)) 12 (8010947+14348907*j) 6 3620 "EEOOOOEEOOEE" := by
  have book : Path 45010748 12 8010947 6 3620 "EEOOOOEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1667064+2985984*j) = 45010748+80621568*j by unfold Y; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem r964_1728R5 (j : Nat) :
    Path (X (2634372+4718592*j)) 19 (8010947+14348907*j) 12 2447698 "EOOOEOEOEOOOOEOOOEE" := by
  have book : Path 7903118 19 8010947 12 2447698 "EOOOEOEOEOOOOEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (2634372+4718592*j) = 7903118+14155776*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r964_1728L6 (j : Nat) :
    Path (Y (2634372+4718592*j)) 19 (407+729*j) 1 1024 "EEEEEEEEEEOEEEEEEEE" := by
  have book : Path 71128064 19 407 1 1024 "EEEEEEEEEEOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2634372+4718592*j) = 71128064+127401984*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r964_1728R6 (j : Nat) :
    Path (Y (964+1728*j)) 6 (407+729*j) 0 0 "EEEEEE" := by
  have book : Path 26048 6 407 0 0 "EEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (964+1728*j) = 26048+46656*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

private theorem paid_r964_1728_0 (rem : Outside0) (j : Nat) :
    Transfer (13720+24576*j) := by
  rw [show 13720+24576*j = 88+96*(142+256*j) by omega]
  exact Base0Rank1_128.transfer88_96 rem (142+256*j)

private theorem paid_r964_1728_1 (rem : Outside0) (j : Nat) :
    Transfer (219531+393216*j) := by
  have odd : (219531+393216*j)%2=1 := by omega
  refine exterior rem ⟨0,219533+393216*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r964_1728_2 (rem : Outside0) (j : Nat) :
    Transfer (1875453+3359232*j) := by
  have odd : (1875453+3359232*j)%2=1 := by omega
  refine exterior rem ⟨0,1875455+3359232*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=468863+839808*j by omega]
    omega
  · exact odd

private theorem paid_r964_1728_3 (rem : Outside0) (j : Nat) :
    Transfer (2963679+5308416*j) := by
  have odd : (2963679+5308416*j)%2=1 := by omega
  refine exterior rem ⟨0,2963681+5308416*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r964_1728_4 (rem : Outside0) (j : Nat) :
    Transfer (1667064+2985984*j) := by
  rw [show 1667064+2985984*j = 24+96*(17365+31104*j) by omega]
  exact Base0Rank1_128.transfer24_96 rem (17365+31104*j)

private theorem paid_r964_1728_5 (rem : Outside0) (j : Nat) :
    Transfer (2634372+4718592*j) := by
  rw [show 2634372+4718592*j = 36+288*(9147+16384*j) by omega]
  exact transfer36_288 rem (9147+16384*j)

theorem transfer964_1728 (rem : Outside0) (j : Nat) :
    Transfer (964+1728*j) := by
  have p0 : Transfer (13720+24576*j) := paid_r964_1728_0 rem j
  have p1 : Transfer (219531+393216*j) := paid_r964_1728_1 rem j
  have p2 : Transfer (1875453+3359232*j) := paid_r964_1728_2 rem j
  have p3 : Transfer (2963679+5308416*j) := paid_r964_1728_3 rem j
  have p4 : Transfer (1667064+2985984*j) := paid_r964_1728_4 rem j
  have p5 : Transfer (2634372+4718592*j) := paid_r964_1728_5 rem j
  intro hx
  have h0 := p0 (transport (r964_1728L0 j) (r964_1728R0 j) hx)
  have h1 := p1 (transport (r964_1728L1 j) (r964_1728R1 j) h0)
  have h2 := p2 (transport (r964_1728L2 j) (r964_1728R2 j) h1)
  have h3 := p3 (transport (r964_1728L3 j) (r964_1728R3 j) h2)
  have h4 := p4 (transport (r964_1728L4 j) (r964_1728R4 j) h3)
  have h5 := p5 (transport (r964_1728L5 j) (r964_1728R5 j) h4)
  exact transport (r964_1728L6 j) (r964_1728R6 j) h5

-- 1540 + 1728*j, 4 physical meetings.
theorem r1540_1728L0 (j : Nat) :
    Path (X (1540+1728*j)) 6 (5852+6561*j) 4 146 "EOOOEO" := by
  have book : Path 4622 6 5852 4 146 "EOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1540+1728*j) = 4622+5184*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1540_1728R0 (j : Nat) :
    Path (X (43825+49152*j)) 14 (5852+6561*j) 6 32435 "OEEEEEOOEEOOEO" := by
  have book : Path 131477 14 5852 6 32435 "OEEEEEOOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (43825+49152*j) = 131477+147456*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1540_1728L1 (j : Nat) :
    Path (Y (43825+49152*j)) 14 (157951+177147*j) 7 3019 "OOOOOOEEEEOEEE" := by
  have book : Path 1183295 14 157951 7 3019 "OOOOOOEEEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (43825+49152*j) = 1183295+1327104*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1540_1728R1 (j : Nat) :
    Path (X (187200+209952*j)) 5 (157951+177147*j) 2 14 "EOEOE" := by
  have book : Path 561602 5 157951 2 14 "EOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (187200+209952*j) = 561602+629856*j by unfold X; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem r1540_1728L2 (j : Nat) :
    Path (Y (187200+209952*j)) 5 (473852+531441*j) 1 4 "EEOEE" := by
  have book : Path 5054420 5 473852 1 4 "EEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (187200+209952*j) = 5054420+5668704*j by unfold Y; omega]
  exact liftAffine (z:=177147) book (by decide) (by decide) j

theorem r1540_1728R2 (j : Nat) :
    Path (X (2804832+3145728*j)) 20 (473852+531441*j) 10 2142350 "EOEOEEOEOOEOEOEOEOEO" := by
  have book : Path 8414498 20 473852 10 2142350 "EOEOEEOEOOEOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (2804832+3145728*j) = 8414498+9437184*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1540_1728L3 (j : Nat) :
    Path (Y (2804832+3145728*j)) 20 (650+729*j) 2 44 "EEOEEOEEEEEEEEEEEEEE" := by
  have book : Path 75730484 20 650 2 44 "EEOEEOEEEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2804832+3145728*j) = 75730484+84934656*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1540_1728R3 (j : Nat) :
    Path (Y (1540+1728*j)) 6 (650+729*j) 0 0 "EEEEEE" := by
  have book : Path 41600 6 650 0 0 "EEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1540+1728*j) = 41600+46656*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

private theorem paid_r1540_1728_0 (rem : Outside0) (j : Nat) :
    Transfer (43825+49152*j) := by
  have odd : (43825+49152*j)%2=1 := by omega
  refine exterior rem ⟨0,43827+49152*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=10956+12288*j by omega]
    omega
  · exact odd

private theorem paid_r1540_1728_1 (rem : Outside0) (j : Nat) :
    Transfer (187200+209952*j) := by
  exact Base0Rank1_128.transferDiv96 rem (187200+209952*j)
    ⟨1950+2187*j, by omega⟩

private theorem paid_r1540_1728_2 (rem : Outside0) (j : Nat) :
    Transfer (2804832+3145728*j) := by
  rw [show 2804832+3145728*j = 96+192*(14608+16384*j) by omega]
  exact Base0Rank1_128.transfer96_192 rem (14608+16384*j)

theorem transfer1540_1728 (rem : Outside0) (j : Nat) :
    Transfer (1540+1728*j) := by
  have p0 : Transfer (43825+49152*j) := paid_r1540_1728_0 rem j
  have p1 : Transfer (187200+209952*j) := paid_r1540_1728_1 rem j
  have p2 : Transfer (2804832+3145728*j) := paid_r1540_1728_2 rem j
  intro hx
  have h0 := p0 (transport (r1540_1728L0 j) (r1540_1728R0 j) hx)
  have h1 := p1 (transport (r1540_1728L1 j) (r1540_1728R1 j) h0)
  have h2 := p2 (transport (r1540_1728L2 j) (r1540_1728R2 j) h1)
  exact transport (r1540_1728L3 j) (r1540_1728R3 j) h2

-- 132 + 1728*j, 6 physical meetings.
theorem r132_1728L0 (j : Nat) :
    Path (X (132+1728*j)) 6 (506+6561*j) 4 146 "EOOOEO" := by
  have book : Path 398 6 506 4 146 "EOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (132+1728*j) = 398+5184*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r132_1728R0 (j : Nat) :
    Path (X (15112+196608*j)) 16 (506+6561*j) 6 109814 "EOEEOEEEEOEEOOEO" := by
  have book : Path 45338 16 506 6 109814 "EOEEOEEEEOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (15112+196608*j) = 45338+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r132_1728L1 (j : Nat) :
    Path (Y (15112+196608*j)) 16 (1513+19683*j) 5 1276 "EEOOEOOEOEEEEEEE" := by
  have book : Path 408044 16 1513 5 1276 "EEOOEOOEOEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (15112+196608*j) = 408044+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r132_1728R1 (j : Nat) :
    Path (X (11331+147456*j)) 14 (1513+19683*j) 6 6637 "OOEOEEEOOEEEOE" := by
  have book : Path 33995 14 1513 6 6637 "OOEOEEEOOEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (11331+147456*j) = 33995+442368*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r132_1728L2 (j : Nat) :
    Path (Y (11331+147456*j)) 14 (4538+59049*j) 5 3041 "OEEEOOOEEEEOEE" := by
  have book : Path 305957 14 4538 5 3041 "OEEEOOOEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (11331+147456*j) = 305957+3981312*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r132_1728R2 (j : Nat) :
    Path (X (12744+165888*j)) 11 (4538+59049*j) 5 2962 "EOEEOEOEOEO" := by
  have book : Path 38234 11 4538 5 2962 "EOEEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (12744+165888*j) = 38234+497664*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r132_1728L3 (j : Nat) :
    Path (Y (12744+165888*j)) 11 (13610+177147*j) 4 532 "EEOOEOEEOEE" := by
  have book : Path 344108 11 13610 4 532 "EEOOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (12744+165888*j) = 344108+4478976*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r132_1728R3 (j : Nat) :
    Path (X (3775+49152*j)) 14 (13610+177147*j) 9 36899 "OOOOOOEEEOEOEO" := by
  have book : Path 11327 14 13610 9 36899 "OOOOOOEEEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (3775+49152*j) = 11327+147456*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r132_1728L4 (j : Nat) :
    Path (Y (3775+49152*j)) 14 (40826+531441*j) 8 32039 "OEOOEOEOEOEOEO" := by
  have book : Path 101945 14 40826 8 32039 "OEOOEOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (3775+49152*j) = 101945+1327104*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r132_1728R4 (j : Nat) :
    Path (X (60411+786432*j)) 18 (40826+531441*j) 10 545429 "OOEEOEOOEOEOEOEOEO" := by
  have book : Path 181235 18 40826 10 545429 "OOEEOEOOEOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (60411+786432*j) = 181235+2359296*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r132_1728L5 (j : Nat) :
    Path (Y (60411+786432*j)) 18 (56+729*j) 2 11 "OEEOEEEEEEEEEEEEEE" := by
  have book : Path 1631117 18 56 2 11 "OEEOEEEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (60411+786432*j) = 1631117+21233664*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r132_1728R5 (j : Nat) :
    Path (Y (132+1728*j)) 6 (56+729*j) 0 0 "EEEEEE" := by
  have book : Path 3584 6 56 0 0 "EEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (132+1728*j) = 3584+46656*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

private theorem paid_r132_1728_0 (rem : Outside0) (j : Nat) :
    Transfer (15112+196608*j) := by
  rw [show 15112+196608*j = 40+96*(157+2048*j) by omega]
  exact Base0Rank1_128.transfer40_96 rem (157+2048*j)

private theorem paid_r132_1728_1 (rem : Outside0) (j : Nat) :
    Transfer (11331+147456*j) := by
  have odd : (11331+147456*j)%2=1 := by omega
  refine exterior rem ⟨0,11333+147456*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r132_1728_2 (rem : Outside0) (j : Nat) :
    Transfer (12744+165888*j) := by
  rw [show 12744+165888*j = 72+96*(132+1728*j) by omega]
  exact Base0Rank1_128.transfer72_96 rem (132+1728*j)

private theorem paid_r132_1728_3 (rem : Outside0) (j : Nat) :
    Transfer (3775+49152*j) := by
  have odd : (3775+49152*j)%2=1 := by omega
  refine exterior rem ⟨0,3777+49152*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r132_1728_4 (rem : Outside0) (j : Nat) :
    Transfer (60411+786432*j) := by
  have odd : (60411+786432*j)%2=1 := by omega
  refine exterior rem ⟨0,60413+786432*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

theorem transfer132_1728 (rem : Outside0) (j : Nat) :
    Transfer (132+1728*j) := by
  have p0 : Transfer (15112+196608*j) := paid_r132_1728_0 rem j
  have p1 : Transfer (11331+147456*j) := paid_r132_1728_1 rem j
  have p2 : Transfer (12744+165888*j) := paid_r132_1728_2 rem j
  have p3 : Transfer (3775+49152*j) := paid_r132_1728_3 rem j
  have p4 : Transfer (60411+786432*j) := paid_r132_1728_4 rem j
  intro hx
  have h0 := p0 (transport (r132_1728L0 j) (r132_1728R0 j) hx)
  have h1 := p1 (transport (r132_1728L1 j) (r132_1728R1 j) h0)
  have h2 := p2 (transport (r132_1728L2 j) (r132_1728R2 j) h1)
  have h3 := p3 (transport (r132_1728L3 j) (r132_1728R3 j) h2)
  have h4 := p4 (transport (r132_1728L4 j) (r132_1728R4 j) h3)
  exact transport (r132_1728L5 j) (r132_1728R5 j) h4

-- 708 + 1728*j, 7 physical meetings.
theorem r708_1728L0 (j : Nat) :
    Path (X (708+1728*j)) 6 (2693+6561*j) 4 146 "EOOOEO" := by
  have book : Path 2126 6 2693 4 146 "EOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (708+1728*j) = 2126+5184*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r708_1728R0 (j : Nat) :
    Path (X (20152+49152*j)) 14 (2693+6561*j) 6 48230 "EOEEEEEOEOOOEO" := by
  have book : Path 60458 14 2693 6 48230 "EOEEEEEOEOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (20152+49152*j) = 60458+147456*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r708_1728L1 (j : Nat) :
    Path (Y (20152+49152*j)) 14 (24211+59049*j) 6 6628 "EEOOOOOEEEEEOE" := by
  have book : Path 544124 14 24211 6 6628 "EEOOOOOEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (20152+49152*j) = 544124+1327104*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r708_1728R1 (j : Nat) :
    Path (X (30228+73728*j)) 13 (24211+59049*j) 7 6230 "EOOOOOEOEEEOE" := by
  have book : Path 90686 13 24211 7 6230 "EOOOOOEOEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (30228+73728*j) = 90686+221184*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r708_1728L2 (j : Nat) :
    Path (Y (30228+73728*j)) 13 (24212+59049*j) 5 13936 "EEEEOOEEEOOEO" := by
  have book : Path 816176 13 24212 5 13936 "EEEEOOEEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (30228+73728*j) = 816176+1990656*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r708_1728R2 (j : Nat) :
    Path (X (10075+24576*j)) 13 (24212+59049*j) 8 25357 "OOEEOOEOEOOEO" := by
  have book : Path 30227 13 24212 8 25357 "OOEEOOEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (10075+24576*j) = 30227+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r708_1728L3 (j : Nat) :
    Path (Y (10075+24576*j)) 13 (217889+531441*j) 8 59443 "OEEOEOEOEOOOO" := by
  have book : Path 272045 13 217889 8 59443 "OEEOEOEOEOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (10075+24576*j) = 272045+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r708_1728R3 (j : Nat) :
    Path (X (241816+589824*j)) 16 (217889+531441*j) 9 541154 "EOEEEOOEOEOEOOOO" := by
  have book : Path 725450 16 217889 9 541154 "EOEEEOOEOEOEOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (241816+589824*j) = 725450+1769472*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r708_1728L4 (j : Nat) :
    Path (Y (241816+589824*j)) 16 (24209+59049*j) 5 1388 "EEOOOEOEEOEEEEEE" := by
  have book : Path 6529052 16 24209 5 1388 "EEOOOEOEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (241816+589824*j) = 6529052+15925248*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r708_1728R4 (j : Nat) :
    Path (X (229536+559872*j)) 8 (24209+59049*j) 2 14 "EOEOEEEE" := by
  have book : Path 688610 8 24209 2 14 "EOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (229536+559872*j) = 688610+1679616*j by unfold X; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r708_1728L5 (j : Nat) :
    Path (Y (229536+559872*j)) 8 (1960928+4782969*j) 4 716 "EEOEEOOO" := by
  have book : Path 6197492 8 1960928 4 716 "EEOEEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (229536+559872*j) = 6197492+15116544*j by unfold Y; omega]
  exact liftAffine (z:=59049) book (by decide) (by decide) j

theorem r708_1728R5 (j : Nat) :
    Path (X (322420+786432*j)) 18 (1960928+4782969*j) 12 2825090 "EOOOOEOEOEOEOEOOOO" := by
  have book : Path 967262 18 1960928 12 2825090 "EOOOOEOEOEOEOEOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (322420+786432*j) = 967262+2359296*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r708_1728L6 (j : Nat) :
    Path (Y (322420+786432*j)) 18 (299+729*j) 2 32816 "EEEEOEEEEEEEEEEOEE" := by
  have book : Path 8705360 18 299 2 32816 "EEEEOEEEEEEEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (322420+786432*j) = 8705360+21233664*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r708_1728R6 (j : Nat) :
    Path (Y (708+1728*j)) 6 (299+729*j) 0 0 "EEEEEE" := by
  have book : Path 19136 6 299 0 0 "EEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (708+1728*j) = 19136+46656*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

private theorem paid_r708_1728_0 (rem : Outside0) (j : Nat) :
    Transfer (20152+49152*j) := by
  rw [show 20152+49152*j = 88+96*(209+512*j) by omega]
  exact Base0Rank1_128.transfer88_96 rem (209+512*j)

private theorem paid_r708_1728_1 (rem : Outside0) (j : Nat) :
    Transfer (30228+73728*j) := by
  rw [show 30228+73728*j = 84+96*(314+768*j) by omega]
  exact Base0Rank1_128.transfer84_96 rem (314+768*j)

private theorem paid_r708_1728_2 (rem : Outside0) (j : Nat) :
    Transfer (10075+24576*j) := by
  have odd : (10075+24576*j)%2=1 := by omega
  refine exterior rem ⟨0,10077+24576*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r708_1728_3 (rem : Outside0) (j : Nat) :
    Transfer (241816+589824*j) := by
  rw [show 241816+589824*j = 88+96*(2518+6144*j) by omega]
  exact Base0Rank1_128.transfer88_96 rem (2518+6144*j)

private theorem paid_r708_1728_4 (rem : Outside0) (j : Nat) :
    Transfer (229536+559872*j) := by
  rw [show 229536+559872*j = 672+768*(298+729*j) by omega]
  exact Base0Rank1_128.transfer672_768 rem (298+729*j)

private theorem paid_r708_1728_5 (rem : Outside0) (j : Nat) :
    Transfer (322420+786432*j) := by
  rw [show 322420+786432*j = 52+96*(3358+8192*j) by omega]
  exact Base0Rank1_128.transfer52_96 rem (3358+8192*j)

theorem transfer708_1728 (rem : Outside0) (j : Nat) :
    Transfer (708+1728*j) := by
  have p0 : Transfer (20152+49152*j) := paid_r708_1728_0 rem j
  have p1 : Transfer (30228+73728*j) := paid_r708_1728_1 rem j
  have p2 : Transfer (10075+24576*j) := paid_r708_1728_2 rem j
  have p3 : Transfer (241816+589824*j) := paid_r708_1728_3 rem j
  have p4 : Transfer (229536+559872*j) := paid_r708_1728_4 rem j
  have p5 : Transfer (322420+786432*j) := paid_r708_1728_5 rem j
  intro hx
  have h0 := p0 (transport (r708_1728L0 j) (r708_1728R0 j) hx)
  have h1 := p1 (transport (r708_1728L1 j) (r708_1728R1 j) h0)
  have h2 := p2 (transport (r708_1728L2 j) (r708_1728R2 j) h1)
  have h3 := p3 (transport (r708_1728L3 j) (r708_1728R3 j) h2)
  have h4 := p4 (transport (r708_1728L4 j) (r708_1728R4 j) h3)
  have h5 := p5 (transport (r708_1728L5 j) (r708_1728R5 j) h4)
  exact transport (r708_1728L6 j) (r708_1728R6 j) h5

-- 1284 + 1728*j, 7 physical meetings.
theorem r1284_1728L0 (j : Nat) :
    Path (X (1284+1728*j)) 6 (4880+6561*j) 4 146 "EOOOEO" := by
  have book : Path 3854 6 4880 4 146 "EOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1284+1728*j) = 3854+5184*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1284_1728R0 (j : Nat) :
    Path (X (146184+196608*j)) 16 (4880+6561*j) 6 109814 "EOEEOEEEEOEEOOEO" := by
  have book : Path 438554 16 4880 6 109814 "EOEEOEEEEOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (146184+196608*j) = 438554+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1284_1728L1 (j : Nat) :
    Path (Y (146184+196608*j)) 16 (14635+19683*j) 5 1276 "EEOOEOOEOEEEEEEE" := by
  have book : Path 3946988 16 14635 5 1276 "EEOOEOOEOEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (146184+196608*j) = 3946988+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1284_1728R1 (j : Nat) :
    Path (X (109635+147456*j)) 14 (14635+19683*j) 6 6637 "OOEOEEEOOEEEOE" := by
  have book : Path 328907 14 14635 6 6637 "OOEOEEEOOEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (109635+147456*j) = 328907+442368*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1284_1728L2 (j : Nat) :
    Path (Y (109635+147456*j)) 14 (43904+59049*j) 5 3041 "OEEEOOOEEEEOEE" := by
  have book : Path 2960165 14 43904 5 3041 "OEEEOOOEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (109635+147456*j) = 2960165+3981312*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1284_1728R2 (j : Nat) :
    Path (X (123336+165888*j)) 11 (43904+59049*j) 5 2962 "EOEEOEOEOEO" := by
  have book : Path 370010 11 43904 5 2962 "EOEEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (123336+165888*j) = 370010+497664*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1284_1728L3 (j : Nat) :
    Path (Y (123336+165888*j)) 11 (131708+177147*j) 4 532 "EEOOEOEEOEE" := by
  have book : Path 3330092 11 131708 4 532 "EEOOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (123336+165888*j) = 3330092+4478976*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r1284_1728R3 (j : Nat) :
    Path (X (18271+24576*j)) 13 (131708+177147*j) 9 28291 "OOOOOEOEOEOEO" := by
  have book : Path 54815 13 131708 9 28291 "OOOOOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (18271+24576*j) = 54815+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1284_1728L4 (j : Nat) :
    Path (Y (18271+24576*j)) 13 (3556061+4782969*j) 10 195199 "OEOOEEOOOOOOO" := by
  have book : Path 493337 13 3556061 10 195199 "OEOOEEOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (18271+24576*j) = 493337+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1284_1728R4 (j : Nat) :
    Path (X (92500+124416*j)) 9 (3556061+4782969*j) 8 12610 "EOOOOOOOO" := by
  have book : Path 277502 9 3556061 8 12610 "EOOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (92500+124416*j) = 277502+373248*j by unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1284_1728L5 (j : Nat) :
    Path (Y (92500+124416*j)) 9 (1185353+1594323*j) 5 3376 "EEEEOOOOO" := by
  have book : Path 2497520 9 1185353 5 3376 "EEEEOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (92500+124416*j) = 2497520+3359232*j by unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r1284_1728R5 (j : Nat) :
    Path (X (146172+196608*j)) 16 (1185353+1594323*j) 11 1146062 "EOOEOOEOEEOOOOOO" := by
  have book : Path 438518 16 1185353 11 1146062 "EOOEOOEOEEOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (146172+196608*j) = 438518+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1284_1728L6 (j : Nat) :
    Path (Y (146172+196608*j)) 16 (542+729*j) 2 536 "EEEOEEEEEOEEEEEE" := by
  have book : Path 3946664 16 542 2 536 "EEEOEEEEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (146172+196608*j) = 3946664+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1284_1728R6 (j : Nat) :
    Path (Y (1284+1728*j)) 6 (542+729*j) 0 0 "EEEEEE" := by
  have book : Path 34688 6 542 0 0 "EEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1284+1728*j) = 34688+46656*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

private theorem paid_r1284_1728_0 (rem : Outside0) (j : Nat) :
    Transfer (146184+196608*j) := by
  rw [show 146184+196608*j = 72+96*(1522+2048*j) by omega]
  exact Base0Rank1_128.transfer72_96 rem (1522+2048*j)

private theorem paid_r1284_1728_1 (rem : Outside0) (j : Nat) :
    Transfer (109635+147456*j) := by
  have odd : (109635+147456*j)%2=1 := by omega
  refine exterior rem ⟨0,109637+147456*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r1284_1728_2 (rem : Outside0) (j : Nat) :
    Transfer (123336+165888*j) := by
  rw [show 123336+165888*j = 72+96*(1284+1728*j) by omega]
  exact Base0Rank1_128.transfer72_96 rem (1284+1728*j)

private theorem paid_r1284_1728_3 (rem : Outside0) (j : Nat) :
    Transfer (18271+24576*j) := by
  have odd : (18271+24576*j)%2=1 := by omega
  refine exterior rem ⟨0,18273+24576*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r1284_1728_4 (rem : Outside0) (j : Nat) :
    Transfer (92500+124416*j) := by
  rw [show 92500+124416*j = 52+96*(963+1296*j) by omega]
  exact Base0Rank1_128.transfer52_96 rem (963+1296*j)

private theorem paid_r1284_1728_5 (rem : Outside0) (j : Nat) :
    Transfer (146172+196608*j) := by
  rw [show 146172+196608*j = 60+96*(1522+2048*j) by omega]
  exact transfer60_96 rem (1522+2048*j)

theorem transfer1284_1728 (rem : Outside0) (j : Nat) :
    Transfer (1284+1728*j) := by
  have p0 : Transfer (146184+196608*j) := paid_r1284_1728_0 rem j
  have p1 : Transfer (109635+147456*j) := paid_r1284_1728_1 rem j
  have p2 : Transfer (123336+165888*j) := paid_r1284_1728_2 rem j
  have p3 : Transfer (18271+24576*j) := paid_r1284_1728_3 rem j
  have p4 : Transfer (92500+124416*j) := paid_r1284_1728_4 rem j
  have p5 : Transfer (146172+196608*j) := paid_r1284_1728_5 rem j
  intro hx
  have h0 := p0 (transport (r1284_1728L0 j) (r1284_1728R0 j) hx)
  have h1 := p1 (transport (r1284_1728L1 j) (r1284_1728R1 j) h0)
  have h2 := p2 (transport (r1284_1728L2 j) (r1284_1728R2 j) h1)
  have h3 := p3 (transport (r1284_1728L3 j) (r1284_1728R3 j) h2)
  have h4 := p4 (transport (r1284_1728L4 j) (r1284_1728R4 j) h3)
  have h5 := p5 (transport (r1284_1728L5 j) (r1284_1728R5 j) h4)
  exact transport (r1284_1728L6 j) (r1284_1728R6 j) h5

-- 64 + 1152*j, 6 physical meetings.
theorem r64_1152L0 (j : Nat) :
    Path (X (64+1152*j)) 7 (125+2187*j) 4 286 "EOEOEOO" := by
  have book : Path 194 7 125 4 286 "EOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (64+1152*j) = 194+3456*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r64_1152R0 (j : Nat) :
    Path (X (172+3072*j)) 10 (125+2187*j) 5 2126 "EOOEEEOEOO" := by
  have book : Path 518 10 125 5 2126 "EOOEEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (172+3072*j) = 518+9216*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r64_1152L1 (j : Nat) :
    Path (Y (172+3072*j)) 10 (1109+19683*j) 5 2264 "EEEOOOEOEO" := by
  have book : Path 4664 10 1109 5 2264 "EEEOOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (172+3072*j) = 4664+82944*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r64_1152R1 (j : Nat) :
    Path (X (5529+98304*j)) 15 (1109+19683*j) 7 59569 "OEEOEEOEEOOEOEO" := by
  have book : Path 16589 15 1109 7 59569 "OEEOEEOEEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (5529+98304*j) = 16589+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r64_1152L2 (j : Nat) :
    Path (Y (5529+98304*j)) 15 (9965+177147*j) 7 7459 "OOOEEOOOEEEEOEE" := by
  have book : Path 149303 15 9965 7 7459 "OOOEEOOOEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (5529+98304*j) = 149303+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r64_1152R2 (j : Nat) :
    Path (X (66348+1179648*j)) 17 (9965+177147*j) 8 191674 "EOOEEEOOOEEEOEOEO" := by
  have book : Path 199046 17 9965 8 191674 "EOOEEEOOOEEEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (66348+1179648*j) = 199046+3538944*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r64_1152L3 (j : Nat) :
    Path (Y (66348+1179648*j)) 17 (29891+531441*j) 7 46360 "EEEOOOEEOOEOEEOEE" := by
  have book : Path 1791416 17 29891 7 46360 "EEEOOOEEOOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (66348+1179648*j) = 1791416+31850496*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r64_1152R3 (j : Nat) :
    Path (X (12439+221184*j)) 13 (29891+531441*j) 8 17113 "OOOEOEOEOEOEO" := by
  have book : Path 37319 13 29891 8 17113 "OOOEOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (12439+221184*j) = 37319+663552*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r64_1152L4 (j : Nat) :
    Path (Y (12439+221184*j)) 13 (89669+1594323*j) 7 14197 "OEOEOEOEOEOEO" := by
  have book : Path 335873 13 89669 7 14197 "OEOEOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (12439+221184*j) = 335873+5971968*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r64_1152R4 (j : Nat) :
    Path (X (707680+12582912*j)) 22 (89669+1594323*j) 11 8524202 "EOEOEEOEOOEOEOEOEOEOEO" := by
  have book : Path 2123042 22 89669 11 8524202 "EOEOEEOEOOEOEOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (707680+12582912*j) = 2123042+37748736*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r64_1152L5 (j : Nat) :
    Path (Y (707680+12582912*j)) 22 (41+729*j) 2 44 "EEOEEOEEEEEEEEEEEEEEEE" := by
  have book : Path 19107380 22 41 2 44 "EEOEEOEEEEEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (707680+12582912*j) = 19107380+339738624*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r64_1152R5 (j : Nat) :
    Path (Y (64+1152*j)) 7 (41+729*j) 1 4 "EEOEEEE" := by
  have book : Path 1748 7 41 1 4 "EEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (64+1152*j) = 1748+31104*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid_r64_1152_0 (rem : Outside0) (j : Nat) :
    Transfer (172+3072*j) := by
  rw [show 172+3072*j = 76+96*(1+32*j) by omega]
  exact transfer76_96 rem (1+32*j)

private theorem paid_r64_1152_1 (rem : Outside0) (j : Nat) :
    Transfer (5529+98304*j) := by
  have odd : (5529+98304*j)%2=1 := by omega
  refine exterior rem ⟨0,5531+98304*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1382+24576*j by omega]
    omega
  · exact odd

private theorem paid_r64_1152_2 (rem : Outside0) (j : Nat) :
    Transfer (66348+1179648*j) := by
  rw [show 66348+1179648*j = 12+96*(691+12288*j) by omega]
  exact Base0Rank1_128.transfer12_96 rem (691+12288*j)

private theorem paid_r64_1152_3 (rem : Outside0) (j : Nat) :
    Transfer (12439+221184*j) := by
  have odd : (12439+221184*j)%2=1 := by omega
  refine exterior rem ⟨0,12441+221184*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r64_1152_4 (rem : Outside0) (j : Nat) :
    Transfer (707680+12582912*j) := by
  rw [show 707680+12582912*j = 352+384*(1842+32768*j) by omega]
  exact transfer352_384 rem (1842+32768*j)

theorem transfer64_1152 (rem : Outside0) (j : Nat) :
    Transfer (64+1152*j) := by
  have p0 : Transfer (172+3072*j) := paid_r64_1152_0 rem j
  have p1 : Transfer (5529+98304*j) := paid_r64_1152_1 rem j
  have p2 : Transfer (66348+1179648*j) := paid_r64_1152_2 rem j
  have p3 : Transfer (12439+221184*j) := paid_r64_1152_3 rem j
  have p4 : Transfer (707680+12582912*j) := paid_r64_1152_4 rem j
  intro hx
  have h0 := p0 (transport (r64_1152L0 j) (r64_1152R0 j) hx)
  have h1 := p1 (transport (r64_1152L1 j) (r64_1152R1 j) h0)
  have h2 := p2 (transport (r64_1152L2 j) (r64_1152R2 j) h1)
  have h3 := p3 (transport (r64_1152L3 j) (r64_1152R3 j) h2)
  have h4 := p4 (transport (r64_1152L4 j) (r64_1152R4 j) h3)
  exact transport (r64_1152L5 j) (r64_1152R5 j) h4

-- 448 + 1152*j, 10 physical meetings.
theorem r448_1152L0 (j : Nat) :
    Path (X (448+1152*j)) 7 (854+2187*j) 4 286 "EOEOEOO" := by
  have book : Path 1346 7 854 4 286 "EOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (448+1152*j) = 1346+3456*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r448_1152R0 (j : Nat) :
    Path (X (2392+6144*j)) 11 (854+2187*j) 5 4738 "EOEEEOEOEOO" := by
  have book : Path 7178 11 854 5 4738 "EOEEEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (2392+6144*j) = 7178+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r448_1152L1 (j : Nat) :
    Path (Y (2392+6144*j)) 11 (7667+19683*j) 5 3244 "EEOOOEEEEOO" := by
  have book : Path 64604 11 7667 5 3244 "EEOOOEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (2392+6144*j) = 64604+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r448_1152R1 (j : Nat) :
    Path (X (172299+442368*j)) 14 (7667+19683*j) 5 9671 "OOEEEEOEOEEEEO" := by
  have book : Path 516899 14 7667 5 9671 "OOEEEEOEOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (172299+442368*j) = 516899+1327104*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r448_1152L2 (j : Nat) :
    Path (Y (172299+442368*j)) 14 (68998+177147*j) 5 4633 "OEEOOOEEEEEEOE" := by
  have book : Path 4652093 14 68998 5 4633 "OEEOOOEEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (172299+442368*j) = 4652093+11943936*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r448_1152R2 (j : Nat) :
    Path (X (86148+221184*j)) 13 (68998+177147*j) 7 10214 "EOOOEOEOEEOOE" := by
  have book : Path 258446 13 68998 7 10214 "EOOOEOEOEEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (86148+221184*j) = 258446+663552*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r448_1152L3 (j : Nat) :
    Path (Y (86148+221184*j)) 13 (23003+59049*j) 4 33280 "EEEEEEEEEOOOO" := by
  have book : Path 2326016 13 23003 4 33280 "EEEEEEEEEOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (86148+221184*j) = 2326016+5971968*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r448_1152R3 (j : Nat) :
    Path (X (516952+1327104*j)) 14 (23003+59049*j) 5 22658 "EOEEEOEOEEEEOO" := by
  have book : Path 1550858 14 23003 5 22658 "EOEEEOEOEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (516952+1327104*j) = 1550858+3981312*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r448_1152L4 (j : Nat) :
    Path (Y (516952+1327104*j)) 14 (69005+177147*j) 4 2276 "EEOOOEEEEEEOEE" := by
  have book : Path 13957724 14 69005 4 2276 "EEOOOEEEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (516952+1327104*j) = 13957724+35831808*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r448_1152R4 (j : Nat) :
    Path (X (4135596+10616832*j)) 17 (69005+177147*j) 6 73450 "EOOEEEOEOEOEEEEEO" := by
  have book : Path 12406790 17 69005 6 73450 "EOOEEEOEOEOEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (4135596+10616832*j) = 12406790+31850496*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r448_1152L5 (j : Nat) :
    Path (Y (4135596+10616832*j)) 17 (5589361+14348907*j) 8 169160 "EEEOOOEOEEOEOOEOE" := by
  have book : Path 111661112 17 5589361 8 169160 "EEEOOOEOEEOEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (4135596+10616832*j) = 111661112+286654464*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r448_1152R5 (j : Nat) :
    Path (X (6978819+17915904*j)) 13 (5589361+14348907*j) 7 9479 "OOEOEEOEOOEOE" := by
  have book : Path 20936459 13 5589361 7 9479 "OOEOEEOEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (6978819+17915904*j) = 20936459+53747712*j by unfold X; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r448_1152L6 (j : Nat) :
    Path (Y (6978819+17915904*j)) 13 (621040+1594323*j) 3 89 "OEEEOOEEEEEEE" := by
  have book : Path 188428133 13 621040 3 89 "OEEEOOEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (6978819+17915904*j) = 188428133+483729408*j by unfold Y; omega]
  exact liftAffine (z:=59049) book (by decide) (by decide) j

theorem r448_1152R6 (j : Nat) :
    Path (X (184011+472392*j)) 3 (621040+1594323*j) 2 5 "OOE" := by
  have book : Path 552035 3 621040 2 5 "OOE" := by
    unfold Path
    decide +kernel
  rw [show X (184011+472392*j) = 552035+1417176*j by unfold X; omega]
  exact liftAffine (z:=177147) book (by decide) (by decide) j

theorem r448_1152L7 (j : Nat) :
    Path (Y (184011+472392*j)) 3 (1863119+4782969*j) 1 1 "OEE" := by
  have book : Path 4968317 3 1863119 1 1 "OEE" := by
    unfold Path
    decide +kernel
  rw [show Y (184011+472392*j) = 4968317+12754584*j by unfold Y; omega]
  exact liftAffine (z:=1594323) book (by decide) (by decide) j

theorem r448_1152R7 (j : Nat) :
    Path (X (334983172+859963392*j)) 17 (1863119+4782969*j) 5 694 "EOOOEOEEOEEEEEEEE" := by
  have book : Path 1004949518 17 1863119 5 694 "EOOOEOEEOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (334983172+859963392*j) = 1004949518+2579890176*j by unfold X; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem r448_1152L8 (j : Nat) :
    Path (Y (334983172+859963392*j)) 17 (50304215+129140163*j) 6 279424 "EEEEEEEOEOEOOEOEO" := by
  have book : Path 9044545664 17 50304215 6 279424 "EEEEEEEOEOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (334983172+859963392*j) = 9044545664+23219011584*j by unfold Y; omega]
  exact liftAffine (z:=177147) book (by decide) (by decide) j

theorem r448_1152R8 (j : Nat) :
    Path (X (117634692+301989888*j)) 25 (50304215+129140163*j) 14 96483298 "EOOOEOEOEOEOEOEOEOEOOEOEO" := by
  have book : Path 352904078 25 50304215 14 96483298 "EOOOEOEOEOEOEOEOEOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (117634692+301989888*j) = 352904078+905969664*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r448_1152L9 (j : Nat) :
    Path (Y (117634692+301989888*j)) 25 (284+729*j) 1 1048576 "EEEEEEEEEEEEEEEEEEEEOEEEE" := by
  have book : Path 3176136704 25 284 1 1048576 "EEEEEEEEEEEEEEEEEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (117634692+301989888*j) = 3176136704+8153726976*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r448_1152R9 (j : Nat) :
    Path (Y (448+1152*j)) 7 (284+729*j) 1 4 "EEOEEEE" := by
  have book : Path 12116 7 284 1 4 "EEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (448+1152*j) = 12116+31104*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid_r448_1152_0 (rem : Outside0) (j : Nat) :
    Transfer (2392+6144*j) := by
  rw [show 2392+6144*j = 88+96*(24+64*j) by omega]
  exact Base0Rank1_128.transfer88_96 rem (24+64*j)

private theorem paid_r448_1152_1 (rem : Outside0) (j : Nat) :
    Transfer (172299+442368*j) := by
  have odd : (172299+442368*j)%2=1 := by omega
  refine exterior rem ⟨0,172301+442368*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r448_1152_2 (rem : Outside0) (j : Nat) :
    Transfer (86148+221184*j) := by
  rw [show 86148+221184*j = 36+288*(299+768*j) by omega]
  exact transfer36_288 rem (299+768*j)

private theorem paid_r448_1152_3 (rem : Outside0) (j : Nat) :
    Transfer (516952+1327104*j) := by
  rw [show 516952+1327104*j = 88+96*(5384+13824*j) by omega]
  exact Base0Rank1_128.transfer88_96 rem (5384+13824*j)

private theorem paid_r448_1152_4 (rem : Outside0) (j : Nat) :
    Transfer (4135596+10616832*j) := by
  rw [show 4135596+10616832*j = 12+96*(43079+110592*j) by omega]
  exact Base0Rank1_128.transfer12_96 rem (43079+110592*j)

private theorem paid_r448_1152_5 (rem : Outside0) (j : Nat) :
    Transfer (6978819+17915904*j) := by
  have odd : (6978819+17915904*j)%2=1 := by omega
  refine exterior rem ⟨0,6978821+17915904*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r448_1152_6 (rem : Outside0) (j : Nat) :
    Transfer (184011+472392*j) := by
  have odd : (184011+472392*j)%2=1 := by omega
  refine exterior rem ⟨0,184013+472392*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r448_1152_7 (rem : Outside0) (j : Nat) :
    Transfer (334983172+859963392*j) := by
  rw [show 334983172+859963392*j = 4+288*(1163136+2985984*j) by omega]
  exact transfer4_288 rem (1163136+2985984*j)

private theorem paid_r448_1152_8 (rem : Outside0) (j : Nat) :
    Transfer (117634692+301989888*j) := by
  rw [show 117634692+301989888*j = 228+288*(408453+1048576*j) by omega]
  exact transfer228_288 rem (408453+1048576*j)

theorem transfer448_1152 (rem : Outside0) (j : Nat) :
    Transfer (448+1152*j) := by
  have p0 : Transfer (2392+6144*j) := paid_r448_1152_0 rem j
  have p1 : Transfer (172299+442368*j) := paid_r448_1152_1 rem j
  have p2 : Transfer (86148+221184*j) := paid_r448_1152_2 rem j
  have p3 : Transfer (516952+1327104*j) := paid_r448_1152_3 rem j
  have p4 : Transfer (4135596+10616832*j) := paid_r448_1152_4 rem j
  have p5 : Transfer (6978819+17915904*j) := paid_r448_1152_5 rem j
  have p6 : Transfer (184011+472392*j) := paid_r448_1152_6 rem j
  have p7 : Transfer (334983172+859963392*j) := paid_r448_1152_7 rem j
  have p8 : Transfer (117634692+301989888*j) := paid_r448_1152_8 rem j
  intro hx
  have h0 := p0 (transport (r448_1152L0 j) (r448_1152R0 j) hx)
  have h1 := p1 (transport (r448_1152L1 j) (r448_1152R1 j) h0)
  have h2 := p2 (transport (r448_1152L2 j) (r448_1152R2 j) h1)
  have h3 := p3 (transport (r448_1152L3 j) (r448_1152R3 j) h2)
  have h4 := p4 (transport (r448_1152L4 j) (r448_1152R4 j) h3)
  have h5 := p5 (transport (r448_1152L5 j) (r448_1152R5 j) h4)
  have h6 := p6 (transport (r448_1152L6 j) (r448_1152R6 j) h5)
  have h7 := p7 (transport (r448_1152L7 j) (r448_1152R7 j) h6)
  have h8 := p8 (transport (r448_1152L8 j) (r448_1152R8 j) h7)
  exact transport (r448_1152L9 j) (r448_1152R9 j) h8

-- 832 + 1152*j, 3 physical meetings.
theorem r832_1152L0 (j : Nat) :
    Path (X (832+1152*j)) 7 (1583+2187*j) 4 286 "EOEOEOO" := by
  have book : Path 2498 7 1583 4 286 "EOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (832+1152*j) = 2498+3456*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r832_1152R0 (j : Nat) :
    Path (X (4440+6144*j)) 11 (1583+2187*j) 5 4738 "EOEEEOEOEOO" := by
  have book : Path 13322 11 1583 5 4738 "EOEEEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (4440+6144*j) = 13322+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r832_1152L1 (j : Nat) :
    Path (Y (4440+6144*j)) 11 (14228+19683*j) 5 3244 "EEOOOEEEEOO" := by
  have book : Path 119900 11 14228 5 3244 "EEOOOEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (4440+6144*j) = 119900+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r832_1152R1 (j : Nat) :
    Path (X (6660+9216*j)) 10 (14228+19683*j) 6 2594 "EOOOEOEEOO" := by
  have book : Path 19982 10 14228 6 2594 "EOOOEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (6660+9216*j) = 19982+27648*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r832_1152L2 (j : Nat) :
    Path (Y (6660+9216*j)) 10 (527+729*j) 1 128 "EEEEEEEOEE" := by
  have book : Path 179840 10 527 1 128 "EEEEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (6660+9216*j) = 179840+248832*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r832_1152R2 (j : Nat) :
    Path (Y (832+1152*j)) 7 (527+729*j) 1 4 "EEOEEEE" := by
  have book : Path 22484 7 527 1 4 "EEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (832+1152*j) = 22484+31104*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid_r832_1152_0 (rem : Outside0) (j : Nat) :
    Transfer (4440+6144*j) := by
  rw [show 4440+6144*j = 24+96*(46+64*j) by omega]
  exact Base0Rank1_128.transfer24_96 rem (46+64*j)

private theorem paid_r832_1152_1 (rem : Outside0) (j : Nat) :
    Transfer (6660+9216*j) := by
  rw [show 6660+9216*j = 36+288*(23+32*j) by omega]
  exact transfer36_288 rem (23+32*j)

theorem transfer832_1152 (rem : Outside0) (j : Nat) :
    Transfer (832+1152*j) := by
  have p0 : Transfer (4440+6144*j) := paid_r832_1152_0 rem j
  have p1 : Transfer (6660+9216*j) := paid_r832_1152_1 rem j
  intro hx
  have h0 := p0 (transport (r832_1152L0 j) (r832_1152R0 j) hx)
  have h1 := p1 (transport (r832_1152L1 j) (r832_1152R1 j) h0)
  exact transport (r832_1152L2 j) (r832_1152R2 j) h1

end Base0Rank1Complete
