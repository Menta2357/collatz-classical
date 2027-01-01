import CollatzResidualBase0Rank02

/-! The 14-row dependency closure of pinned rank-one input. -/
namespace Base0Rank1_128
open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768Complete (Removed support32 liftAffine)
open CollatzResidualBase0Inversion95 (Nexo Monks)
open Base0Variable620 (Path)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def Outside0 : Prop :=
  ∀ i, LowRank i → Eligible0 i → ¬Removed i → i%32≠15 →
    ¬Base0Direct27.Direct i → ¬Nexo i → ¬Monks i →
    ¬(∃ j, i=6+96*j) → i%128≠84 → i%32≠6 → i%8≠6 → i%2=1 → Transfer i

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

-- 12 + 96*j, 10 physical meetings.
theorem r12_96L0 (j : Nat) :
    Path (X (12+96*j)) 5 (11+81*j) 2 10 "EOOEE" := by
  have book : Path 38 5 11 2 10 "EOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (12+96*j) = 38+288*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r12_96R0 (j : Nat) :
    Path (X (9+72*j)) 3 (11+81*j) 1 1 "OEE" := by
  have book : Path 29 3 11 1 1 "OEE" := by
    unfold Path
    decide +kernel
  rw [show X (9+72*j) = 29+216*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r12_96L1 (j : Nat) :
    Path (Y (9+72*j)) 3 (890+6561*j) 3 19 "OOO" := by
  have book : Path 263 3 890 3 19 "OOO" := by
    unfold Path
    decide +kernel
  rw [show Y (9+72*j) = 263+1944*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r12_96R1 (j : Nat) :
    Path (X (103+768*j)) 8 (890+6561*j) 6 1121 "OOOEEOOO" := by
  have book : Path 311 8 890 6 1121 "OOOEEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (103+768*j) = 311+2304*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r12_96L2 (j : Nat) :
    Path (Y (103+768*j)) 8 (296+2187*j) 3 149 "OEOEEEEO" := by
  have book : Path 2801 8 296 3 149 "OEOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (103+768*j) = 2801+20736*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r12_96R2 (j : Nat) :
    Path (X (465+3456*j)) 7 (296+2187*j) 3 169 "OEEEEOO" := by
  have book : Path 1397 7 296 3 169 "OEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (465+3456*j) = 1397+10368*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r12_96L3 (j : Nat) :
    Path (Y (465+3456*j)) 7 (71624+531441*j) 6 697 "OOOOOEO" := by
  have book : Path 12575 7 71624 6 697 "OOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (465+3456*j) = 12575+93312*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r12_96R3 (j : Nat) :
    Path (X (8383+62208*j)) 8 (71624+531441*j) 6 665 "OOOOOOEE" := by
  have book : Path 25151 8 71624 6 665 "OOOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (8383+62208*j) = 25151+186624*j by unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r12_96L4 (j : Nat) :
    Path (Y (8383+62208*j)) 8 (214868+1594323*j) 5 485 "OEOOEOEO" := by
  have book : Path 226361 8 214868 5 485 "OEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (8383+62208*j) = 226361+1679616*j by unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r12_96R4 (j : Nat) :
    Path (X (134139+995328*j)) 12 (214868+1594323*j) 7 8975 "OOEEOEOOEOEO" := by
  have book : Path 402419 12 214868 7 8975 "OOEEOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (134139+995328*j) = 402419+2985984*j by unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r12_96L5 (j : Nat) :
    Path (Y (134139+995328*j)) 12 (7958+59049*j) 2 11 "OEEOEEEEEEEE" := by
  have book : Path 3621773 12 7958 2 11 "OEEOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (134139+995328*j) = 3621773+26873856*j by unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r12_96R5 (j : Nat) :
    Path (X (238425+1769472*j)) 16 (7958+59049*j) 6 98555 "OEEOEEEOEEEEOOEO" := by
  have book : Path 715277 16 7958 6 98555 "OEEOEEEOEEEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (238425+1769472*j) = 715277+5308416*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r12_96L6 (j : Nat) :
    Path (Y (238425+1769472*j)) 16 (23870+177147*j) 5 33035 "OOOEEOEEEEEEEEEO" := by
  have book : Path 6437495 16 23870 5 33035 "OOOEEOEEEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (238425+1769472*j) = 6437495+47775744*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r12_96R6 (j : Nat) :
    Path (X (5587+41472*j)) 9 (23870+177147*j) 6 1213 "OOEOOEOEO" := by
  have book : Path 16763 9 23870 6 1213 "OOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (5587+41472*j) = 16763+124416*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r12_96L7 (j : Nat) :
    Path (Y (5587+41472*j)) 9 (884+6561*j) 1 1 "OEEEEEEEE" := by
  have book : Path 150869 9 884 1 1 "OEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (5587+41472*j) = 150869+1119744*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r12_96R7 (j : Nat) :
    Path (X (309+2304*j)) 8 (884+6561*j) 5 557 "OEOEOOEO" := by
  have book : Path 929 8 884 5 557 "OEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (309+2304*j) = 929+6912*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r12_96L8 (j : Nat) :
    Path (Y (309+2304*j)) 8 (7940+59049*j) 5 431 "OOEOEOEO" := by
  have book : Path 8363 8 7940 5 431 "OOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (309+2304*j) = 8363+62208*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r12_96R8 (j : Nat) :
    Path (X (3303+24576*j)) 13 (7940+59049*j) 8 18409 "OOOEEOOEOEOEO" := by
  have book : Path 9911 13 7940 8 18409 "OOOEEOOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (3303+24576*j) = 9911+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r12_96L9 (j : Nat) :
    Path (Y (3303+24576*j)) 13 (98+729*j) 2 7 "OEOEEEEEEEEEE" := by
  have book : Path 89201 13 98 2 7 "OEOEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3303+24576*j) = 89201+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r12_96R9 (j : Nat) :
    Path (Y (12+96*j)) 5 (98+729*j) 2 40 "EEEOO" := by
  have book : Path 344 5 98 2 40 "EEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (12+96*j) = 344+2592*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid_r12_96_0 (rem : Outside0) (j : Nat) :
    Transfer (9+72*j) := by
  have odd : (9+72*j)%2=1 := by omega
  refine exterior rem ⟨0,11+72*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=2+18*j by omega]
    omega
  · exact odd

private theorem paid_r12_96_1 (rem : Outside0) (j : Nat) :
    Transfer (103+768*j) := by
  have odd : (103+768*j)%2=1 := by omega
  refine exterior rem ⟨0,105+768*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r12_96_2 (rem : Outside0) (j : Nat) :
    Transfer (465+3456*j) := by
  have odd : (465+3456*j)%2=1 := by omega
  refine exterior rem ⟨0,467+3456*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=116+864*j by omega]
    omega
  · exact odd

private theorem paid_r12_96_3 (rem : Outside0) (j : Nat) :
    Transfer (8383+62208*j) := by
  have odd : (8383+62208*j)%2=1 := by omega
  refine exterior rem ⟨0,8385+62208*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r12_96_4 (rem : Outside0) (j : Nat) :
    Transfer (134139+995328*j) := by
  have odd : (134139+995328*j)%2=1 := by omega
  refine exterior rem ⟨0,134141+995328*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r12_96_5 (rem : Outside0) (j : Nat) :
    Transfer (238425+1769472*j) := by
  have odd : (238425+1769472*j)%2=1 := by omega
  refine exterior rem ⟨0,238427+1769472*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=59606+442368*j by omega]
    omega
  · exact odd

private theorem paid_r12_96_6 (rem : Outside0) (j : Nat) :
    Transfer (5587+41472*j) := by
  have odd : (5587+41472*j)%2=1 := by omega
  refine exterior rem ⟨0,5589+41472*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r12_96_7 (rem : Outside0) (j : Nat) :
    Transfer (309+2304*j) := by
  have odd : (309+2304*j)%2=1 := by omega
  refine exterior rem ⟨0,311+2304*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=77+576*j by omega]
    omega
  · exact odd

private theorem paid_r12_96_8 (rem : Outside0) (j : Nat) :
    Transfer (3303+24576*j) := by
  have odd : (3303+24576*j)%2=1 := by omega
  refine exterior rem ⟨0,3305+24576*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

theorem transfer12_96 (rem : Outside0) (j : Nat) :
    Transfer (12+96*j) := by
  have p0 : Transfer (9+72*j) := paid_r12_96_0 rem j
  have p1 : Transfer (103+768*j) := paid_r12_96_1 rem j
  have p2 : Transfer (465+3456*j) := paid_r12_96_2 rem j
  have p3 : Transfer (8383+62208*j) := paid_r12_96_3 rem j
  have p4 : Transfer (134139+995328*j) := paid_r12_96_4 rem j
  have p5 : Transfer (238425+1769472*j) := paid_r12_96_5 rem j
  have p6 : Transfer (5587+41472*j) := paid_r12_96_6 rem j
  have p7 : Transfer (309+2304*j) := paid_r12_96_7 rem j
  have p8 : Transfer (3303+24576*j) := paid_r12_96_8 rem j
  intro hx
  have h0 := p0 (transport (r12_96L0 j) (r12_96R0 j) hx)
  have h1 := p1 (transport (r12_96L1 j) (r12_96R1 j) h0)
  have h2 := p2 (transport (r12_96L2 j) (r12_96R2 j) h1)
  have h3 := p3 (transport (r12_96L3 j) (r12_96R3 j) h2)
  have h4 := p4 (transport (r12_96L4 j) (r12_96R4 j) h3)
  have h5 := p5 (transport (r12_96L5 j) (r12_96R5 j) h4)
  have h6 := p6 (transport (r12_96L6 j) (r12_96R6 j) h5)
  have h7 := p7 (transport (r12_96L7 j) (r12_96R7 j) h6)
  have h8 := p8 (transport (r12_96L8 j) (r12_96R8 j) h7)
  exact transport (r12_96L9 j) (r12_96R9 j) h8

-- 24 + 96*j, 10 physical meetings.
theorem r24_96L0 (j : Nat) :
    Path (X (24+96*j)) 5 (7+27*j) 1 2 "EOEEE" := by
  have book : Path 74 5 7 1 2 "EOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (24+96*j) = 74+288*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r24_96R0 (j : Nat) :
    Path (X (49+192*j)) 6 (7+27*j) 1 1 "OEEEEE" := by
  have book : Path 149 6 7 1 1 "OEEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (49+192*j) = 149+576*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r24_96L1 (j : Nat) :
    Path (Y (49+192*j)) 6 (15308+59049*j) 6 665 "OOOOOO" := by
  have book : Path 1343 6 15308 6 665 "OOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (49+192*j) = 1343+5184*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r24_96R1 (j : Nat) :
    Path (X (172005+663552*j)) 13 (15308+59049*j) 5 11005 "OEOEEEOEEEEOO" := by
  have book : Path 516017 13 15308 5 11005 "OEOEEEOEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (172005+663552*j) = 516017+1990656*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r24_96L2 (j : Nat) :
    Path (Y (172005+663552*j)) 13 (45920+177147*j) 4 85 "OOEOOEEEEEEEE" := by
  have book : Path 4644155 13 45920 4 85 "OOEOOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (172005+663552*j) = 4644155+17915904*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r24_96R2 (j : Nat) :
    Path (X (21499+82944*j)) 10 (45920+177147*j) 6 2309 "OOEEOEOOEO" := by
  have book : Path 64499 10 45920 6 2309 "OOEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (21499+82944*j) = 64499+248832*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r24_96L3 (j : Nat) :
    Path (Y (21499+82944*j)) 10 (5102+19683*j) 2 11 "OEEOEEEEEE" := by
  have book : Path 580493 10 5102 2 11 "OEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (21499+82944*j) = 580493+2239488*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r24_96R3 (j : Nat) :
    Path (X (6361+24576*j)) 13 (5102+19683*j) 7 56689 "OEEOEEEEOOOOO" := by
  have book : Path 19085 13 5102 7 56689 "OEEOEEEEOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (6361+24576*j) = 19085+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r24_96L4 (j : Nat) :
    Path (Y (6361+24576*j)) 13 (45857+177147*j) 7 6115 "OOOEEOEOEOOEE" := by
  have book : Path 171767 13 45857 7 6115 "OOOEEOEOEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (6361+24576*j) = 171767+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r24_96R4 (j : Nat) :
    Path (X (50893+196608*j)) 16 (45857+177147*j) 9 64229 "OEOOOOEEOEOEOOEE" := by
  have book : Path 152681 16 45857 9 64229 "OEOOOOEEOEOEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (50893+196608*j) = 152681+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r24_96L5 (j : Nat) :
    Path (Y (50893+196608*j)) 16 (5096+19683*j) 5 57623 "OOEEOEEEEEEEEOEO" := by
  have book : Path 1374131 16 5096 5 57623 "OOEEOEEEEEEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (50893+196608*j) = 1374131+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r24_96R5 (j : Nat) :
    Path (X (1341+5184*j)) 6 (5096+19683*j) 4 119 "OEOOEO" := by
  have book : Path 4025 6 5096 4 119 "OEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1341+5184*j) = 4025+15552*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r24_96L6 (j : Nat) :
    Path (Y (1341+5184*j)) 6 (15284+59049*j) 3 47 "OOEEEO" := by
  have book : Path 36227 6 15284 3 47 "OOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1341+5184*j) = 36227+139968*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r24_96R6 (j : Nat) :
    Path (X (25441+98304*j)) 15 (15284+59049*j) 8 57787 "OEEEOOOEOOOEEEO" := by
  have book : Path 76325 15 15284 8 57787 "OEEEOOOEOOOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (25441+98304*j) = 76325+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r24_96L7 (j : Nat) :
    Path (Y (25441+98304*j)) 15 (45847+177147*j) 7 5147 "OOOOEEOEOEEOEEE" := by
  have book : Path 686927 15 45847 7 5147 "OOOOEEOEOEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (25441+98304*j) = 686927+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r24_96R7 (j : Nat) :
    Path (X (128797+497664*j)) 11 (45847+177147*j) 5 1157 "OEOOEEEOEOE" := by
  have book : Path 386393 11 45847 5 1157 "OEOOEEEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (128797+497664*j) = 386393+1492992*j by unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r24_96L8 (j : Nat) :
    Path (Y (128797+497664*j)) 11 (137540+531441*j) 4 1261 "OOEEEEOEEEO" := by
  have book : Path 3477539 11 137540 4 1261 "OOEEEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (128797+497664*j) = 3477539+13436928*j by unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r24_96R8 (j : Nat) :
    Path (X (76323+294912*j)) 15 (137540+531441*j) 9 74527 "OOEOEOOEOEOEOEO" := by
  have book : Path 228971 15 137540 9 74527 "OOEOEOOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (76323+294912*j) = 228971+884736*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r24_96L9 (j : Nat) :
    Path (Y (76323+294912*j)) 15 (566+2187*j) 2 19 "OEEEOEEEEEEEEEE" := by
  have book : Path 2060741 15 566 2 19 "OEEEOEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (76323+294912*j) = 2060741+7962624*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r24_96R9 (j : Nat) :
    Path (Y (24+96*j)) 5 (566+2187*j) 3 76 "EEOOO" := by
  have book : Path 668 5 566 3 76 "EEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (24+96*j) = 668+2592*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid_r24_96_0 (rem : Outside0) (j : Nat) :
    Transfer (49+192*j) := by
  have odd : (49+192*j)%2=1 := by omega
  refine exterior rem ⟨0,51+192*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=12+48*j by omega]
    omega
  · exact odd

private theorem paid_r24_96_1 (rem : Outside0) (j : Nat) :
    Transfer (172005+663552*j) := by
  have odd : (172005+663552*j)%2=1 := by omega
  refine exterior rem ⟨0,172007+663552*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=43001+165888*j by omega]
    omega
  · exact odd

private theorem paid_r24_96_2 (rem : Outside0) (j : Nat) :
    Transfer (21499+82944*j) := by
  have odd : (21499+82944*j)%2=1 := by omega
  refine exterior rem ⟨0,21501+82944*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r24_96_3 (rem : Outside0) (j : Nat) :
    Transfer (6361+24576*j) := by
  have odd : (6361+24576*j)%2=1 := by omega
  refine exterior rem ⟨0,6363+24576*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1590+6144*j by omega]
    omega
  · exact odd

private theorem paid_r24_96_4 (rem : Outside0) (j : Nat) :
    Transfer (50893+196608*j) := by
  have odd : (50893+196608*j)%2=1 := by omega
  refine exterior rem ⟨0,50895+196608*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=12723+49152*j by omega]
    omega
  · exact odd

private theorem paid_r24_96_5 (rem : Outside0) (j : Nat) :
    Transfer (1341+5184*j) := by
  have odd : (1341+5184*j)%2=1 := by omega
  refine exterior rem ⟨0,1343+5184*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=335+1296*j by omega]
    omega
  · exact odd

private theorem paid_r24_96_6 (rem : Outside0) (j : Nat) :
    Transfer (25441+98304*j) := by
  have odd : (25441+98304*j)%2=1 := by omega
  refine exterior rem ⟨0,25443+98304*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=6360+24576*j by omega]
    omega
  · exact odd

private theorem paid_r24_96_7 (rem : Outside0) (j : Nat) :
    Transfer (128797+497664*j) := by
  have odd : (128797+497664*j)%2=1 := by omega
  refine exterior rem ⟨0,128799+497664*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=32199+124416*j by omega]
    omega
  · exact odd

private theorem paid_r24_96_8 (rem : Outside0) (j : Nat) :
    Transfer (76323+294912*j) := by
  have odd : (76323+294912*j)%2=1 := by omega
  refine exterior rem ⟨0,76325+294912*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

theorem transfer24_96 (rem : Outside0) (j : Nat) :
    Transfer (24+96*j) := by
  have p0 : Transfer (49+192*j) := paid_r24_96_0 rem j
  have p1 : Transfer (172005+663552*j) := paid_r24_96_1 rem j
  have p2 : Transfer (21499+82944*j) := paid_r24_96_2 rem j
  have p3 : Transfer (6361+24576*j) := paid_r24_96_3 rem j
  have p4 : Transfer (50893+196608*j) := paid_r24_96_4 rem j
  have p5 : Transfer (1341+5184*j) := paid_r24_96_5 rem j
  have p6 : Transfer (25441+98304*j) := paid_r24_96_6 rem j
  have p7 : Transfer (128797+497664*j) := paid_r24_96_7 rem j
  have p8 : Transfer (76323+294912*j) := paid_r24_96_8 rem j
  intro hx
  have h0 := p0 (transport (r24_96L0 j) (r24_96R0 j) hx)
  have h1 := p1 (transport (r24_96L1 j) (r24_96R1 j) h0)
  have h2 := p2 (transport (r24_96L2 j) (r24_96R2 j) h1)
  have h3 := p3 (transport (r24_96L3 j) (r24_96R3 j) h2)
  have h4 := p4 (transport (r24_96L4 j) (r24_96R4 j) h3)
  have h5 := p5 (transport (r24_96L5 j) (r24_96R5 j) h4)
  have h6 := p6 (transport (r24_96L6 j) (r24_96R6 j) h5)
  have h7 := p7 (transport (r24_96L7 j) (r24_96R7 j) h6)
  have h8 := p8 (transport (r24_96L8 j) (r24_96R8 j) h7)
  exact transport (r24_96L9 j) (r24_96R9 j) h8

-- 40 + 96*j, 9 physical meetings.
theorem r40_96L0 (j : Nat) :
    Path (X (40+96*j)) 5 (35+81*j) 2 22 "EOEEO" := by
  have book : Path 122 5 35 2 22 "EOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (40+96*j) = 122+288*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r40_96R0 (j : Nat) :
    Path (X (81+192*j)) 6 (35+81*j) 2 35 "OEEEEO" := by
  have book : Path 245 6 35 2 35 "OEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (81+192*j) = 245+576*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r40_96L1 (j : Nat) :
    Path (Y (81+192*j)) 6 (8383+19683*j) 5 211 "OOOOOE" := by
  have book : Path 2207 6 8383 5 211 "OOOOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (81+192*j) = 2207+5184*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r40_96R1 (j : Nat) :
    Path (X (188389+442368*j)) 14 (8383+19683*j) 5 11005 "OEOEEEOEEEEOOE" := by
  have book : Path 565169 14 8383 5 11005 "OEOEEEOEEEEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (188389+442368*j) = 565169+1327104*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r40_96L2 (j : Nat) :
    Path (Y (188389+442368*j)) 14 (25147+59049*j) 4 85 "OOEOOEEEEEEEEE" := by
  have book : Path 5086523 14 25147 4 85 "OOEOOEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (188389+442368*j) = 5086523+11943936*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r40_96R2 (j : Nat) :
    Path (X (23547+55296*j)) 11 (25147+59049*j) 6 2309 "OOEEOEOOEOE" := by
  have book : Path 70643 11 25147 6 2309 "OOEEOEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (23547+55296*j) = 70643+165888*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r40_96L3 (j : Nat) :
    Path (Y (23547+55296*j)) 11 (2794+6561*j) 2 11 "OEEOEEEEEEE" := by
  have book : Path 635789 11 2794 2 11 "OEEOEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (23547+55296*j) = 635789+1492992*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r40_96R3 (j : Nat) :
    Path (X (31389+73728*j)) 13 (2794+6561*j) 5 5381 "OEOOEEEEEEOOE" := by
  have book : Path 94169 13 2794 5 5381 "OEOOEEEEEEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (31389+73728*j) = 94169+221184*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r40_96L4 (j : Nat) :
    Path (Y (31389+73728*j)) 13 (75421+177147*j) 6 4565 "OOEEEEOOOOEEE" := by
  have book : Path 847523 13 75421 6 4565 "OOEEEEOOOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (31389+73728*j) = 847523+1990656*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r40_96R4 (j : Nat) :
    Path (X (41851+98304*j)) 15 (75421+177147*j) 9 96263 "OOEEOEOEOOOOEOE" := by
  have book : Path 125555 15 75421 9 96263 "OOEEOEOEOOOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (41851+98304*j) = 125555+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r40_96L5 (j : Nat) :
    Path (Y (41851+98304*j)) 15 (8380+19683*j) 5 6569 "OEEOEEEOEEOOEEE" := by
  have book : Path 1129997 15 8380 5 6569 "OEEOEEEOEEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (41851+98304*j) = 1129997+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r40_96R5 (j : Nat) :
    Path (X (20923+49152*j)) 14 (8380+19683*j) 7 17743 "OOEEOEEOEOOEOE" := by
  have book : Path 62771 14 8380 7 17743 "OOEEOEEOEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (20923+49152*j) = 62771+147456*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r40_96L6 (j : Nat) :
    Path (Y (20923+49152*j)) 14 (931+2187*j) 3 97 "OEEOEEOEEEEEEE" := by
  have book : Path 564941 14 931 3 97 "OEEOEEOEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (20923+49152*j) = 564941+1327104*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r40_96R6 (j : Nat) :
    Path (X (41817+98304*j)) 15 (931+2187*j) 5 21929 "OEEOEEEOEEEEOOE" := by
  have book : Path 125453 15 931 5 21929 "OEEOEEEOEEEEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (41817+98304*j) = 125453+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r40_96L7 (j : Nat) :
    Path (Y (41817+98304*j)) 15 (2791+6561*j) 4 89 "OOOEEOEEEEEEEEE" := by
  have book : Path 1129079 15 2791 4 89 "OOOEEOEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (41817+98304*j) = 1129079+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r40_96R7 (j : Nat) :
    Path (X (979+2304*j)) 8 (2791+6561*j) 5 319 "OOEOOEOE" := by
  have book : Path 2939 8 2791 5 319 "OOEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (979+2304*j) = 2939+6912*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r40_96L8 (j : Nat) :
    Path (Y (979+2304*j)) 8 (310+729*j) 1 1 "OEEEEEEE" := by
  have book : Path 26453 8 310 1 1 "OEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (979+2304*j) = 26453+62208*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r40_96R8 (j : Nat) :
    Path (Y (40+96*j)) 5 (310+729*j) 2 20 "EEOOE" := by
  have book : Path 1100 5 310 2 20 "EEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (40+96*j) = 1100+2592*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid_r40_96_0 (rem : Outside0) (j : Nat) :
    Transfer (81+192*j) := by
  have odd : (81+192*j)%2=1 := by omega
  refine exterior rem ⟨0,83+192*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=20+48*j by omega]
    omega
  · exact odd

private theorem paid_r40_96_1 (rem : Outside0) (j : Nat) :
    Transfer (188389+442368*j) := by
  have odd : (188389+442368*j)%2=1 := by omega
  refine exterior rem ⟨0,188391+442368*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=47097+110592*j by omega]
    omega
  · exact odd

private theorem paid_r40_96_2 (rem : Outside0) (j : Nat) :
    Transfer (23547+55296*j) := by
  have odd : (23547+55296*j)%2=1 := by omega
  refine exterior rem ⟨0,23549+55296*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r40_96_3 (rem : Outside0) (j : Nat) :
    Transfer (31389+73728*j) := by
  have odd : (31389+73728*j)%2=1 := by omega
  refine exterior rem ⟨0,31391+73728*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=7847+18432*j by omega]
    omega
  · exact odd

private theorem paid_r40_96_4 (rem : Outside0) (j : Nat) :
    Transfer (41851+98304*j) := by
  have odd : (41851+98304*j)%2=1 := by omega
  refine exterior rem ⟨0,41853+98304*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r40_96_5 (rem : Outside0) (j : Nat) :
    Transfer (20923+49152*j) := by
  have odd : (20923+49152*j)%2=1 := by omega
  refine exterior rem ⟨0,20925+49152*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r40_96_6 (rem : Outside0) (j : Nat) :
    Transfer (41817+98304*j) := by
  have odd : (41817+98304*j)%2=1 := by omega
  refine exterior rem ⟨0,41819+98304*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=10454+24576*j by omega]
    omega
  · exact odd

private theorem paid_r40_96_7 (rem : Outside0) (j : Nat) :
    Transfer (979+2304*j) := by
  have odd : (979+2304*j)%2=1 := by omega
  refine exterior rem ⟨0,981+2304*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

theorem transfer40_96 (rem : Outside0) (j : Nat) :
    Transfer (40+96*j) := by
  have p0 : Transfer (81+192*j) := paid_r40_96_0 rem j
  have p1 : Transfer (188389+442368*j) := paid_r40_96_1 rem j
  have p2 : Transfer (23547+55296*j) := paid_r40_96_2 rem j
  have p3 : Transfer (31389+73728*j) := paid_r40_96_3 rem j
  have p4 : Transfer (41851+98304*j) := paid_r40_96_4 rem j
  have p5 : Transfer (20923+49152*j) := paid_r40_96_5 rem j
  have p6 : Transfer (41817+98304*j) := paid_r40_96_6 rem j
  have p7 : Transfer (979+2304*j) := paid_r40_96_7 rem j
  intro hx
  have h0 := p0 (transport (r40_96L0 j) (r40_96R0 j) hx)
  have h1 := p1 (transport (r40_96L1 j) (r40_96R1 j) h0)
  have h2 := p2 (transport (r40_96L2 j) (r40_96R2 j) h1)
  have h3 := p3 (transport (r40_96L3 j) (r40_96R3 j) h2)
  have h4 := p4 (transport (r40_96L4 j) (r40_96R4 j) h3)
  have h5 := p5 (transport (r40_96L5 j) (r40_96R5 j) h4)
  have h6 := p6 (transport (r40_96L6 j) (r40_96R6 j) h5)
  have h7 := p7 (transport (r40_96L7 j) (r40_96R7 j) h6)
  exact transport (r40_96L8 j) (r40_96R8 j) h7

-- 52 + 96*j, 7 physical meetings.
theorem r52_96L0 (j : Nat) :
    Path (X (52+96*j)) 5 (404+729*j) 4 130 "EOOOO" := by
  have book : Path 158 5 404 4 130 "EOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (52+96*j) = 158+288*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r52_96R0 (j : Nat) :
    Path (X (2545+4608*j)) 9 (404+729*j) 3 649 "OEEEEEEOO" := by
  have book : Path 7637 9 404 3 649 "OEEEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (2545+4608*j) = 7637+13824*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r52_96L1 (j : Nat) :
    Path (Y (2545+4608*j)) 9 (880814+1594323*j) 8 6433 "OOOOOOOEO" := by
  have book : Path 68735 9 880814 8 6433 "OOOOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (2545+4608*j) = 68735+124416*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r52_96R1 (j : Nat) :
    Path (X (20365+36864*j)) 12 (880814+1594323*j) 10 97391 "OEOOOOOOOOEO" := by
  have book : Path 61097 12 880814 10 97391 "OEOOOOOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (20365+36864*j) = 61097+110592*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r52_96L2 (j : Nat) :
    Path (Y (20365+36864*j)) 12 (293600+531441*j) 7 8975 "OOEEOEOOEOEO" := by
  have book : Path 549875 12 293600 7 8975 "OOEEOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (20365+36864*j) = 549875+995328*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r52_96R2 (j : Nat) :
    Path (X (183291+331776*j)) 12 (293600+531441*j) 7 8975 "OOEEOEOOEOEO" := by
  have book : Path 549875 12 293600 7 8975 "OOEEOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (183291+331776*j) = 549875+995328*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r52_96L3 (j : Nat) :
    Path (Y (183291+331776*j)) 12 (10874+19683*j) 2 11 "OEEOEEEEEEEE" := by
  have book : Path 4948877 12 10874 2 11 "OEEOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (183291+331776*j) = 4948877+8957952*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r52_96R3 (j : Nat) :
    Path (X (40725+73728*j)) 13 (10874+19683*j) 6 12775 "OEOEOEEEEOOEO" := by
  have book : Path 122177 13 10874 6 12775 "OEOEOEEEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (40725+73728*j) = 122177+221184*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r52_96L4 (j : Nat) :
    Path (Y (40725+73728*j)) 13 (32618+59049*j) 5 5071 "OOEOEEEEOEEEO" := by
  have book : Path 1099595 13 32618 5 5071 "OOEOEEEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (40725+73728*j) = 1099595+1990656*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r52_96R4 (j : Nat) :
    Path (X (7635+13824*j)) 9 (32618+59049*j) 6 1213 "OOEOOEOEO" := by
  have book : Path 22907 9 32618 6 1213 "OOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (7635+13824*j) = 22907+41472*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r52_96L5 (j : Nat) :
    Path (Y (7635+13824*j)) 9 (1208+2187*j) 1 1 "OEEEEEEEE" := by
  have book : Path 206165 9 1208 1 1 "OEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (7635+13824*j) = 206165+373248*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r52_96R5 (j : Nat) :
    Path (X (211+384*j)) 7 (1208+2187*j) 5 319 "OOEOOEO" := by
  have book : Path 635 7 1208 5 319 "OOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (211+384*j) = 635+1152*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r52_96L6 (j : Nat) :
    Path (Y (211+384*j)) 7 (134+243*j) 1 1 "OEEEEEE" := by
  have book : Path 5717 7 134 1 1 "OEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (211+384*j) = 5717+10368*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r52_96R6 (j : Nat) :
    Path (Y (52+96*j)) 5 (134+243*j) 1 16 "EEEEO" := by
  have book : Path 1424 5 134 1 16 "EEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (52+96*j) = 1424+2592*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid_r52_96_0 (rem : Outside0) (j : Nat) :
    Transfer (2545+4608*j) := by
  have odd : (2545+4608*j)%2=1 := by omega
  refine exterior rem ⟨0,2547+4608*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=636+1152*j by omega]
    omega
  · exact odd

private theorem paid_r52_96_1 (rem : Outside0) (j : Nat) :
    Transfer (20365+36864*j) := by
  have odd : (20365+36864*j)%2=1 := by omega
  refine exterior rem ⟨0,20367+36864*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=5091+9216*j by omega]
    omega
  · exact odd

private theorem paid_r52_96_2 (rem : Outside0) (j : Nat) :
    Transfer (183291+331776*j) := by
  have odd : (183291+331776*j)%2=1 := by omega
  refine exterior rem ⟨0,183293+331776*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r52_96_3 (rem : Outside0) (j : Nat) :
    Transfer (40725+73728*j) := by
  have odd : (40725+73728*j)%2=1 := by omega
  refine exterior rem ⟨0,40727+73728*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=10181+18432*j by omega]
    omega
  · exact odd

private theorem paid_r52_96_4 (rem : Outside0) (j : Nat) :
    Transfer (7635+13824*j) := by
  have odd : (7635+13824*j)%2=1 := by omega
  refine exterior rem ⟨0,7637+13824*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r52_96_5 (rem : Outside0) (j : Nat) :
    Transfer (211+384*j) := by
  have odd : (211+384*j)%2=1 := by omega
  refine exterior rem ⟨0,213+384*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

theorem transfer52_96 (rem : Outside0) (j : Nat) :
    Transfer (52+96*j) := by
  have p0 : Transfer (2545+4608*j) := paid_r52_96_0 rem j
  have p1 : Transfer (20365+36864*j) := paid_r52_96_1 rem j
  have p2 : Transfer (183291+331776*j) := paid_r52_96_2 rem j
  have p3 : Transfer (40725+73728*j) := paid_r52_96_3 rem j
  have p4 : Transfer (7635+13824*j) := paid_r52_96_4 rem j
  have p5 : Transfer (211+384*j) := paid_r52_96_5 rem j
  intro hx
  have h0 := p0 (transport (r52_96L0 j) (r52_96R0 j) hx)
  have h1 := p1 (transport (r52_96L1 j) (r52_96R1 j) h0)
  have h2 := p2 (transport (r52_96L2 j) (r52_96R2 j) h1)
  have h3 := p3 (transport (r52_96L3 j) (r52_96R3 j) h2)
  have h4 := p4 (transport (r52_96L4 j) (r52_96R4 j) h3)
  have h5 := p5 (transport (r52_96L5 j) (r52_96R5 j) h4)
  exact transport (r52_96L6 j) (r52_96R6 j) h5

-- 84 + 96*j, 7 physical meetings.
theorem r84_96L0 (j : Nat) :
    Path (X (84+96*j)) 5 (647+729*j) 4 130 "EOOOO" := by
  have book : Path 254 5 647 4 130 "EOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (84+96*j) = 254+288*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r84_96R0 (j : Nat) :
    Path (X (4081+4608*j)) 9 (647+729*j) 3 649 "OEEEEEEOO" := by
  have book : Path 12245 9 647 3 649 "OEEEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (4081+4608*j) = 12245+13824*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r84_96L1 (j : Nat) :
    Path (Y (4081+4608*j)) 9 (1412255+1594323*j) 8 6433 "OOOOOOOEO" := by
  have book : Path 110207 9 1412255 8 6433 "OOOOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (4081+4608*j) = 110207+124416*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r84_96R1 (j : Nat) :
    Path (X (32653+36864*j)) 12 (1412255+1594323*j) 10 97391 "OEOOOOOOOOEO" := by
  have book : Path 97961 12 1412255 10 97391 "OEOOOOOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (32653+36864*j) = 97961+110592*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r84_96L2 (j : Nat) :
    Path (Y (32653+36864*j)) 12 (470747+531441*j) 7 8975 "OOEEOEOOEOEO" := by
  have book : Path 881651 12 470747 7 8975 "OOEEOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (32653+36864*j) = 881651+995328*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r84_96R2 (j : Nat) :
    Path (X (293883+331776*j)) 12 (470747+531441*j) 7 8975 "OOEEOEOOEOEO" := by
  have book : Path 881651 12 470747 7 8975 "OOEEOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (293883+331776*j) = 881651+995328*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r84_96L3 (j : Nat) :
    Path (Y (293883+331776*j)) 12 (17435+19683*j) 2 11 "OEEOEEEEEEEE" := by
  have book : Path 7934861 12 17435 2 11 "OEEOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (293883+331776*j) = 7934861+8957952*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r84_96R3 (j : Nat) :
    Path (X (65301+73728*j)) 13 (17435+19683*j) 6 12775 "OEOEOEEEEOOEO" := by
  have book : Path 195905 13 17435 6 12775 "OEOEOEEEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (65301+73728*j) = 195905+221184*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r84_96L4 (j : Nat) :
    Path (Y (65301+73728*j)) 13 (52301+59049*j) 5 5071 "OOEOEEEEOEEEO" := by
  have book : Path 1763147 13 52301 5 5071 "OOEOEEEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (65301+73728*j) = 1763147+1990656*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r84_96R4 (j : Nat) :
    Path (X (12243+13824*j)) 9 (52301+59049*j) 6 1213 "OOEOOEOEO" := by
  have book : Path 36731 9 52301 6 1213 "OOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (12243+13824*j) = 36731+41472*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r84_96L5 (j : Nat) :
    Path (Y (12243+13824*j)) 9 (1937+2187*j) 1 1 "OEEEEEEEE" := by
  have book : Path 330581 9 1937 1 1 "OEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (12243+13824*j) = 330581+373248*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r84_96R5 (j : Nat) :
    Path (X (339+384*j)) 7 (1937+2187*j) 5 319 "OOEOOEO" := by
  have book : Path 1019 7 1937 5 319 "OOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (339+384*j) = 1019+1152*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r84_96L6 (j : Nat) :
    Path (Y (339+384*j)) 7 (215+243*j) 1 1 "OEEEEEE" := by
  have book : Path 9173 7 215 1 1 "OEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (339+384*j) = 9173+10368*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r84_96R6 (j : Nat) :
    Path (Y (84+96*j)) 5 (215+243*j) 1 16 "EEEEO" := by
  have book : Path 2288 5 215 1 16 "EEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (84+96*j) = 2288+2592*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid_r84_96_0 (rem : Outside0) (j : Nat) :
    Transfer (4081+4608*j) := by
  have odd : (4081+4608*j)%2=1 := by omega
  refine exterior rem ⟨0,4083+4608*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1020+1152*j by omega]
    omega
  · exact odd

private theorem paid_r84_96_1 (rem : Outside0) (j : Nat) :
    Transfer (32653+36864*j) := by
  have odd : (32653+36864*j)%2=1 := by omega
  refine exterior rem ⟨0,32655+36864*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=8163+9216*j by omega]
    omega
  · exact odd

private theorem paid_r84_96_2 (rem : Outside0) (j : Nat) :
    Transfer (293883+331776*j) := by
  have odd : (293883+331776*j)%2=1 := by omega
  refine exterior rem ⟨0,293885+331776*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r84_96_3 (rem : Outside0) (j : Nat) :
    Transfer (65301+73728*j) := by
  have odd : (65301+73728*j)%2=1 := by omega
  refine exterior rem ⟨0,65303+73728*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=16325+18432*j by omega]
    omega
  · exact odd

private theorem paid_r84_96_4 (rem : Outside0) (j : Nat) :
    Transfer (12243+13824*j) := by
  have odd : (12243+13824*j)%2=1 := by omega
  refine exterior rem ⟨0,12245+13824*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r84_96_5 (rem : Outside0) (j : Nat) :
    Transfer (339+384*j) := by
  have odd : (339+384*j)%2=1 := by omega
  refine exterior rem ⟨0,341+384*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

theorem transfer84_96 (rem : Outside0) (j : Nat) :
    Transfer (84+96*j) := by
  have p0 : Transfer (4081+4608*j) := paid_r84_96_0 rem j
  have p1 : Transfer (32653+36864*j) := paid_r84_96_1 rem j
  have p2 : Transfer (293883+331776*j) := paid_r84_96_2 rem j
  have p3 : Transfer (65301+73728*j) := paid_r84_96_3 rem j
  have p4 : Transfer (12243+13824*j) := paid_r84_96_4 rem j
  have p5 : Transfer (339+384*j) := paid_r84_96_5 rem j
  intro hx
  have h0 := p0 (transport (r84_96L0 j) (r84_96R0 j) hx)
  have h1 := p1 (transport (r84_96L1 j) (r84_96R1 j) h0)
  have h2 := p2 (transport (r84_96L2 j) (r84_96R2 j) h1)
  have h3 := p3 (transport (r84_96L3 j) (r84_96R3 j) h2)
  have h4 := p4 (transport (r84_96L4 j) (r84_96R4 j) h3)
  have h5 := p5 (transport (r84_96L5 j) (r84_96R5 j) h4)
  exact transport (r84_96L6 j) (r84_96R6 j) h5

-- 88 + 96*j, 9 physical meetings.
theorem r88_96L0 (j : Nat) :
    Path (X (88+96*j)) 5 (25+27*j) 1 2 "EOEEE" := by
  have book : Path 266 5 25 1 2 "EOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (88+96*j) = 266+288*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r88_96R0 (j : Nat) :
    Path (X (177+192*j)) 6 (25+27*j) 1 1 "OEEEEE" := by
  have book : Path 533 6 25 1 1 "OEEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (177+192*j) = 533+576*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r88_96L1 (j : Nat) :
    Path (Y (177+192*j)) 6 (54674+59049*j) 6 665 "OOOOOO" := by
  have book : Path 4799 6 54674 6 665 "OOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (177+192*j) = 4799+5184*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r88_96R1 (j : Nat) :
    Path (X (614373+663552*j)) 13 (54674+59049*j) 5 11005 "OEOEEEOEEEEOO" := by
  have book : Path 1843121 13 54674 5 11005 "OEOEEEOEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (614373+663552*j) = 1843121+1990656*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r88_96L2 (j : Nat) :
    Path (Y (614373+663552*j)) 13 (164018+177147*j) 4 85 "OOEOOEEEEEEEE" := by
  have book : Path 16588091 13 164018 4 85 "OOEOOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (614373+663552*j) = 16588091+17915904*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r88_96R2 (j : Nat) :
    Path (X (76795+82944*j)) 10 (164018+177147*j) 6 2309 "OOEEOEOOEO" := by
  have book : Path 230387 10 164018 6 2309 "OOEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (76795+82944*j) = 230387+248832*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r88_96L3 (j : Nat) :
    Path (Y (76795+82944*j)) 10 (18224+19683*j) 2 11 "OEEOEEEEEE" := by
  have book : Path 2073485 10 18224 2 11 "OEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (76795+82944*j) = 2073485+2239488*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r88_96R3 (j : Nat) :
    Path (X (68253+73728*j)) 13 (18224+19683*j) 6 20239 "OEOOEEEEEEOOO" := by
  have book : Path 204761 13 18224 6 20239 "OEOOEEEEEEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (68253+73728*j) = 204761+221184*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r88_96L4 (j : Nat) :
    Path (Y (68253+73728*j)) 13 (491984+531441*j) 7 17791 "OOEEEEOOOOEEO" := by
  have book : Path 1842851 13 491984 7 17791 "OOEEEEOOOOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (68253+73728*j) = 1842851+1990656*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r88_96R4 (j : Nat) :
    Path (X (91003+98304*j)) 15 (491984+531441*j) 10 305173 "OOEEOEOEOOOOEOO" := by
  have book : Path 273011 15 491984 10 305173 "OOEEOEOEOOOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (91003+98304*j) = 273011+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r88_96L5 (j : Nat) :
    Path (Y (91003+98304*j)) 15 (54665+59049*j) 6 36091 "OEEOEEEOEEOOEEO" := by
  have book : Path 2457101 15 54665 6 36091 "OEEOEEEOEEOOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (91003+98304*j) = 2457101+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r88_96R5 (j : Nat) :
    Path (X (45499+49152*j)) 14 (54665+59049*j) 8 61421 "OOEEOEEOEOOEOO" := by
  have book : Path 136499 14 54665 8 61421 "OOEEOEEOEOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (45499+49152*j) = 136499+147456*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r88_96L6 (j : Nat) :
    Path (Y (45499+49152*j)) 14 (6074+6561*j) 4 8483 "OEEOEEOEEEEEEO" := by
  have book : Path 1228493 14 6074 4 8483 "OEEOEEOEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (45499+49152*j) = 1228493+1327104*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r88_96R6 (j : Nat) :
    Path (X (90969+98304*j)) 15 (6074+6561*j) 6 82171 "OEEOEEEOEEEEOOO" := by
  have book : Path 272909 15 6074 6 82171 "OEEOEEEOEEEEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (90969+98304*j) = 272909+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r88_96L7 (j : Nat) :
    Path (Y (90969+98304*j)) 15 (18215+19683*j) 5 16651 "OOOEEOEEEEEEEEO" := by
  have book : Path 2456183 15 18215 5 16651 "OOOEEOEEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (90969+98304*j) = 2456183+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r88_96R7 (j : Nat) :
    Path (X (2131+2304*j)) 8 (18215+19683*j) 6 1085 "OOEOOEOO" := by
  have book : Path 6395 8 18215 6 1085 "OOEOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (2131+2304*j) = 6395+6912*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r88_96L8 (j : Nat) :
    Path (Y (2131+2304*j)) 8 (2024+2187*j) 2 131 "OEEEEEEO" := by
  have book : Path 57557 8 2024 2 131 "OEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (2131+2304*j) = 57557+62208*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r88_96R8 (j : Nat) :
    Path (Y (88+96*j)) 5 (2024+2187*j) 3 76 "EEOOO" := by
  have book : Path 2396 5 2024 3 76 "EEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (88+96*j) = 2396+2592*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid_r88_96_0 (rem : Outside0) (j : Nat) :
    Transfer (177+192*j) := by
  have odd : (177+192*j)%2=1 := by omega
  refine exterior rem ⟨0,179+192*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=44+48*j by omega]
    omega
  · exact odd

private theorem paid_r88_96_1 (rem : Outside0) (j : Nat) :
    Transfer (614373+663552*j) := by
  have odd : (614373+663552*j)%2=1 := by omega
  refine exterior rem ⟨0,614375+663552*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=153593+165888*j by omega]
    omega
  · exact odd

private theorem paid_r88_96_2 (rem : Outside0) (j : Nat) :
    Transfer (76795+82944*j) := by
  have odd : (76795+82944*j)%2=1 := by omega
  refine exterior rem ⟨0,76797+82944*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r88_96_3 (rem : Outside0) (j : Nat) :
    Transfer (68253+73728*j) := by
  have odd : (68253+73728*j)%2=1 := by omega
  refine exterior rem ⟨0,68255+73728*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=17063+18432*j by omega]
    omega
  · exact odd

private theorem paid_r88_96_4 (rem : Outside0) (j : Nat) :
    Transfer (91003+98304*j) := by
  have odd : (91003+98304*j)%2=1 := by omega
  refine exterior rem ⟨0,91005+98304*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r88_96_5 (rem : Outside0) (j : Nat) :
    Transfer (45499+49152*j) := by
  have odd : (45499+49152*j)%2=1 := by omega
  refine exterior rem ⟨0,45501+49152*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r88_96_6 (rem : Outside0) (j : Nat) :
    Transfer (90969+98304*j) := by
  have odd : (90969+98304*j)%2=1 := by omega
  refine exterior rem ⟨0,90971+98304*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=22742+24576*j by omega]
    omega
  · exact odd

private theorem paid_r88_96_7 (rem : Outside0) (j : Nat) :
    Transfer (2131+2304*j) := by
  have odd : (2131+2304*j)%2=1 := by omega
  refine exterior rem ⟨0,2133+2304*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

theorem transfer88_96 (rem : Outside0) (j : Nat) :
    Transfer (88+96*j) := by
  have p0 : Transfer (177+192*j) := paid_r88_96_0 rem j
  have p1 : Transfer (614373+663552*j) := paid_r88_96_1 rem j
  have p2 : Transfer (76795+82944*j) := paid_r88_96_2 rem j
  have p3 : Transfer (68253+73728*j) := paid_r88_96_3 rem j
  have p4 : Transfer (91003+98304*j) := paid_r88_96_4 rem j
  have p5 : Transfer (45499+49152*j) := paid_r88_96_5 rem j
  have p6 : Transfer (90969+98304*j) := paid_r88_96_6 rem j
  have p7 : Transfer (2131+2304*j) := paid_r88_96_7 rem j
  intro hx
  have h0 := p0 (transport (r88_96L0 j) (r88_96R0 j) hx)
  have h1 := p1 (transport (r88_96L1 j) (r88_96R1 j) h0)
  have h2 := p2 (transport (r88_96L2 j) (r88_96R2 j) h1)
  have h3 := p3 (transport (r88_96L3 j) (r88_96R3 j) h2)
  have h4 := p4 (transport (r88_96L4 j) (r88_96R4 j) h3)
  have h5 := p5 (transport (r88_96L5 j) (r88_96R5 j) h4)
  have h6 := p6 (transport (r88_96L6 j) (r88_96R6 j) h5)
  have h7 := p7 (transport (r88_96L7 j) (r88_96R7 j) h6)
  exact transport (r88_96L8 j) (r88_96R8 j) h7

-- 72 + 96*j, 12 physical meetings.
theorem r72_96L0 (j : Nat) :
    Path (X (72+96*j)) 5 (62+81*j) 2 22 "EOEEO" := by
  have book : Path 218 5 62 2 22 "EOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (72+96*j) = 218+288*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r72_96R0 (j : Nat) :
    Path (X (145+192*j)) 6 (62+81*j) 2 35 "OEEEEO" := by
  have book : Path 437 6 62 2 35 "OEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (145+192*j) = 437+576*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r72_96L1 (j : Nat) :
    Path (Y (145+192*j)) 6 (14944+19683*j) 5 211 "OOOOOE" := by
  have book : Path 3935 6 14944 5 211 "OOOOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (145+192*j) = 3935+5184*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r72_96R1 (j : Nat) :
    Path (X (335845+442368*j)) 14 (14944+19683*j) 5 11005 "OEOEEEOEEEEOOE" := by
  have book : Path 1007537 14 14944 5 11005 "OEOEEEOEEEEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (335845+442368*j) = 1007537+1327104*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r72_96L2 (j : Nat) :
    Path (Y (335845+442368*j)) 14 (44830+59049*j) 4 85 "OOEOOEEEEEEEEE" := by
  have book : Path 9067835 14 44830 4 85 "OOEOOEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (335845+442368*j) = 9067835+11943936*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r72_96R2 (j : Nat) :
    Path (X (41979+55296*j)) 11 (44830+59049*j) 6 2309 "OOEEOEOOEOE" := by
  have book : Path 125939 11 44830 6 2309 "OOEEOEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (41979+55296*j) = 125939+165888*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r72_96L3 (j : Nat) :
    Path (Y (41979+55296*j)) 11 (4981+6561*j) 2 11 "OEEOEEEEEEE" := by
  have book : Path 1133453 11 4981 2 11 "OEEOEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (41979+55296*j) = 1133453+1492992*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r72_96R3 (j : Nat) :
    Path (X (3496+4608*j)) 9 (4981+6561*j) 5 1202 "EOEEOOOOE" := by
  have book : Path 10490 9 4981 5 1202 "EOEEOOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (3496+4608*j) = 10490+13824*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r72_96L4 (j : Nat) :
    Path (Y (3496+4608*j)) 9 (4979+6561*j) 3 124 "EEOOEEOEE" := by
  have book : Path 94412 9 4979 3 124 "EEOOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3496+4608*j) = 94412+124416*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r72_96R4 (j : Nat) :
    Path (X (149176+196608*j)) 16 (4979+6561*j) 6 54374 "EOEEEEEOEOOEOOEE" := by
  have book : Path 447530 16 4979 6 54374 "EOEEEEEOEOOEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (149176+196608*j) = 447530+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r72_96L5 (j : Nat) :
    Path (Y (149176+196608*j)) 16 (134411+177147*j) 7 21932 "EEOOOOOEEEEOEOEE" := by
  have book : Path 4027772 16 134411 7 21932 "EEOOOOOEEEEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (149176+196608*j) = 4027772+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r72_96R5 (j : Nat) :
    Path (X (223764+294912*j)) 15 (134411+177147*j) 8 19714 "EOOOOOEOEEOEOEE" := by
  have book : Path 671294 15 134411 8 19714 "EOOOOOEOEEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (223764+294912*j) = 671294+884736*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r72_96L6 (j : Nat) :
    Path (Y (223764+294912*j)) 15 (44804+59049*j) 5 17008 "EEEEOOEEEOEOOEE" := by
  have book : Path 6041648 15 44804 5 17008 "EEEEOOEEEOEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (223764+294912*j) = 6041648+7962624*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r72_96R6 (j : Nat) :
    Path (X (37293+49152*j)) 14 (44804+59049*j) 8 17495 "OEOOOEOEOEOOEE" := by
  have book : Path 111881 14 44804 8 17495 "OEOOOEOEOEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (37293+49152*j) = 111881+147456*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r72_96L7 (j : Nat) :
    Path (Y (37293+49152*j)) 14 (3629053+4782969*j) 10 135733 "OOEEOOOOOOOEOE" := by
  have book : Path 1006931 14 3629053 10 135733 "OOEEOOOOOOOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (37293+49152*j) = 1006931+1327104*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r72_96R7 (j : Nat) :
    Path (X (167821+221184*j)) 13 (3629053+4782969*j) 10 97391 "OEOOOOOOOOEOE" := by
  have book : Path 503465 13 3629053 10 97391 "OEOOOOOOOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (167821+221184*j) = 503465+663552*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r72_96L8 (j : Nat) :
    Path (Y (167821+221184*j)) 13 (1209682+1594323*j) 7 8975 "OOEEOEOOEOEOE" := by
  have book : Path 4531187 13 1209682 7 8975 "OOEEOEOOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (167821+221184*j) = 4531187+5971968*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r72_96R8 (j : Nat) :
    Path (X (1510395+1990656*j)) 13 (1209682+1594323*j) 7 8975 "OOEEOEOOEOEOE" := by
  have book : Path 4531187 13 1209682 7 8975 "OOEEOEOOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (1510395+1990656*j) = 4531187+5971968*j by unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r72_96L9 (j : Nat) :
    Path (Y (1510395+1990656*j)) 13 (44803+59049*j) 2 11 "OEEOEEEEEEEEE" := by
  have book : Path 40780685 13 44803 2 11 "OEEOEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1510395+1990656*j) = 40780685+53747712*j by unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r72_96R9 (j : Nat) :
    Path (X (15732+20736*j)) 8 (44803+59049*j) 5 454 "EOOOOEOE" := by
  have book : Path 47198 8 44803 5 454 "EOOOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (15732+20736*j) = 47198+62208*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r72_96L10 (j : Nat) :
    Path (Y (15732+20736*j)) 8 (4978+6561*j) 1 16 "EEEEOEEE" := by
  have book : Path 424784 8 4978 1 16 "EEEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (15732+20736*j) = 424784+559872*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r72_96R10 (j : Nat) :
    Path (X (1747+2304*j)) 8 (4978+6561*j) 5 319 "OOEOOEOE" := by
  have book : Path 5243 8 4978 5 319 "OOEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (1747+2304*j) = 5243+6912*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r72_96L11 (j : Nat) :
    Path (Y (1747+2304*j)) 8 (553+729*j) 1 1 "OEEEEEEE" := by
  have book : Path 47189 8 553 1 1 "OEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1747+2304*j) = 47189+62208*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r72_96R11 (j : Nat) :
    Path (Y (72+96*j)) 5 (553+729*j) 2 20 "EEOOE" := by
  have book : Path 1964 5 553 2 20 "EEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (72+96*j) = 1964+2592*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid_r72_96_0 (rem : Outside0) (j : Nat) :
    Transfer (145+192*j) := by
  have odd : (145+192*j)%2=1 := by omega
  refine exterior rem ⟨0,147+192*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=36+48*j by omega]
    omega
  · exact odd

private theorem paid_r72_96_1 (rem : Outside0) (j : Nat) :
    Transfer (335845+442368*j) := by
  have odd : (335845+442368*j)%2=1 := by omega
  refine exterior rem ⟨0,335847+442368*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=83961+110592*j by omega]
    omega
  · exact odd

private theorem paid_r72_96_2 (rem : Outside0) (j : Nat) :
    Transfer (41979+55296*j) := by
  have odd : (41979+55296*j)%2=1 := by omega
  refine exterior rem ⟨0,41981+55296*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r72_96_3 (rem : Outside0) (j : Nat) :
    Transfer (3496+4608*j) := by
  rw [show 3496+4608*j = 40+96*(36+48*j) by omega]
  exact transfer40_96 rem (36+48*j)

private theorem paid_r72_96_4 (rem : Outside0) (j : Nat) :
    Transfer (149176+196608*j) := by
  rw [show 149176+196608*j = 88+96*(1553+2048*j) by omega]
  exact transfer88_96 rem (1553+2048*j)

private theorem paid_r72_96_5 (rem : Outside0) (j : Nat) :
    Transfer (223764+294912*j) := by
  rw [show 223764+294912*j = 84+96*(2330+3072*j) by omega]
  exact transfer84_96 rem (2330+3072*j)

private theorem paid_r72_96_6 (rem : Outside0) (j : Nat) :
    Transfer (37293+49152*j) := by
  have odd : (37293+49152*j)%2=1 := by omega
  refine exterior rem ⟨0,37295+49152*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=9323+12288*j by omega]
    omega
  · exact odd

private theorem paid_r72_96_7 (rem : Outside0) (j : Nat) :
    Transfer (167821+221184*j) := by
  have odd : (167821+221184*j)%2=1 := by omega
  refine exterior rem ⟨0,167823+221184*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=41955+55296*j by omega]
    omega
  · exact odd

private theorem paid_r72_96_8 (rem : Outside0) (j : Nat) :
    Transfer (1510395+1990656*j) := by
  have odd : (1510395+1990656*j)%2=1 := by omega
  refine exterior rem ⟨0,1510397+1990656*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r72_96_9 (rem : Outside0) (j : Nat) :
    Transfer (15732+20736*j) := by
  rw [show 15732+20736*j = 84+96*(163+216*j) by omega]
  exact transfer84_96 rem (163+216*j)

private theorem paid_r72_96_10 (rem : Outside0) (j : Nat) :
    Transfer (1747+2304*j) := by
  have odd : (1747+2304*j)%2=1 := by omega
  refine exterior rem ⟨0,1749+2304*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

theorem transfer72_96 (rem : Outside0) (j : Nat) :
    Transfer (72+96*j) := by
  have p0 : Transfer (145+192*j) := paid_r72_96_0 rem j
  have p1 : Transfer (335845+442368*j) := paid_r72_96_1 rem j
  have p2 : Transfer (41979+55296*j) := paid_r72_96_2 rem j
  have p3 : Transfer (3496+4608*j) := paid_r72_96_3 rem j
  have p4 : Transfer (149176+196608*j) := paid_r72_96_4 rem j
  have p5 : Transfer (223764+294912*j) := paid_r72_96_5 rem j
  have p6 : Transfer (37293+49152*j) := paid_r72_96_6 rem j
  have p7 : Transfer (167821+221184*j) := paid_r72_96_7 rem j
  have p8 : Transfer (1510395+1990656*j) := paid_r72_96_8 rem j
  have p9 : Transfer (15732+20736*j) := paid_r72_96_9 rem j
  have p10 : Transfer (1747+2304*j) := paid_r72_96_10 rem j
  intro hx
  have h0 := p0 (transport (r72_96L0 j) (r72_96R0 j) hx)
  have h1 := p1 (transport (r72_96L1 j) (r72_96R1 j) h0)
  have h2 := p2 (transport (r72_96L2 j) (r72_96R2 j) h1)
  have h3 := p3 (transport (r72_96L3 j) (r72_96R3 j) h2)
  have h4 := p4 (transport (r72_96L4 j) (r72_96R4 j) h3)
  have h5 := p5 (transport (r72_96L5 j) (r72_96R5 j) h4)
  have h6 := p6 (transport (r72_96L6 j) (r72_96R6 j) h5)
  have h7 := p7 (transport (r72_96L7 j) (r72_96R7 j) h6)
  have h8 := p8 (transport (r72_96L8 j) (r72_96R8 j) h7)
  have h9 := p9 (transport (r72_96L9 j) (r72_96R9 j) h8)
  have h10 := p10 (transport (r72_96L10 j) (r72_96R10 j) h9)
  exact transport (r72_96L11 j) (r72_96R11 j) h10

-- 60 + 288*j, 4 physical meetings.
theorem r60_288L0 (j : Nat) :
    Path (X (60+288*j)) 5 (155+729*j) 3 46 "EOOEO" := by
  have book : Path 182 5 155 3 46 "EOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (60+288*j) = 182+864*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r60_288R0 (j : Nat) :
    Path (X (121+576*j)) 6 (155+729*j) 3 65 "OEEOEO" := by
  have book : Path 365 6 155 3 65 "OEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (121+576*j) = 365+1728*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r60_288L1 (j : Nat) :
    Path (Y (121+576*j)) 6 (1387+6561*j) 3 19 "OOOEEE" := by
  have book : Path 3287 6 1387 3 19 "OOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (121+576*j) = 3287+15552*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r60_288R1 (j : Nat) :
    Path (X (2920+13824*j)) 9 (1387+6561*j) 4 422 "EOEEOOEOE" := by
  have book : Path 8762 9 1387 4 422 "EOEEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (2920+13824*j) = 8762+41472*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r60_288L2 (j : Nat) :
    Path (Y (2920+13824*j)) 9 (4159+19683*j) 3 188 "EEOOEEEOE" := by
  have book : Path 78860 9 4159 3 188 "EEOOEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (2920+13824*j) = 78860+373248*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r60_288R2 (j : Nat) :
    Path (X (2595+12288*j)) 12 (4159+19683*j) 7 5095 "OOEOEOOEOEOE" := by
  have book : Path 7787 12 4159 7 5095 "OOEOEOOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (2595+12288*j) = 7787+36864*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r60_288L3 (j : Nat) :
    Path (Y (2595+12288*j)) 12 (154+729*j) 2 19 "OEEEOEEEEEEE" := by
  have book : Path 70085 12 154 2 19 "OEEEOEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2595+12288*j) = 70085+331776*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r60_288R3 (j : Nat) :
    Path (Y (60+288*j)) 5 (154+729*j) 1 8 "EEEOE" := by
  have book : Path 1640 5 154 1 8 "EEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (60+288*j) = 1640+7776*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid_r60_288_0 (rem : Outside0) (j : Nat) :
    Transfer (121+576*j) := by
  have odd : (121+576*j)%2=1 := by omega
  refine exterior rem ⟨0,123+576*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=30+144*j by omega]
    omega
  · exact odd

private theorem paid_r60_288_1 (rem : Outside0) (j : Nat) :
    Transfer (2920+13824*j) := by
  rw [show 2920+13824*j = 40+96*(30+144*j) by omega]
  exact transfer40_96 rem (30+144*j)

private theorem paid_r60_288_2 (rem : Outside0) (j : Nat) :
    Transfer (2595+12288*j) := by
  have odd : (2595+12288*j)%2=1 := by omega
  refine exterior rem ⟨0,2597+12288*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

theorem transfer60_288 (rem : Outside0) (j : Nat) :
    Transfer (60+288*j) := by
  have p0 : Transfer (121+576*j) := paid_r60_288_0 rem j
  have p1 : Transfer (2920+13824*j) := paid_r60_288_1 rem j
  have p2 : Transfer (2595+12288*j) := paid_r60_288_2 rem j
  intro hx
  have h0 := p0 (transport (r60_288L0 j) (r60_288R0 j) hx)
  have h1 := p1 (transport (r60_288L1 j) (r60_288R1 j) h0)
  have h2 := p2 (transport (r60_288L2 j) (r60_288R2 j) h1)
  exact transport (r60_288L3 j) (r60_288R3 j) h2

-- 672 + 768*j, 4 physical meetings.
theorem r672_768L0 (j : Nat) :
    Path (X (672+768*j)) 8 (71+81*j) 2 14 "EOEOEEEE" := by
  have book : Path 2018 8 71 2 14 "EOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (672+768*j) = 2018+2304*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r672_768R0 (j : Nat) :
    Path (X (504+576*j)) 6 (71+81*j) 1 2 "EOEEEE" := by
  have book : Path 1514 6 71 1 2 "EOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (504+576*j) = 1514+1728*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r672_768L1 (j : Nat) :
    Path (Y (504+576*j)) 6 (17252+19683*j) 4 260 "EEOOOO" := by
  have book : Path 13628 6 17252 4 260 "EEOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (504+576*j) = 13628+15552*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r672_768R1 (j : Nat) :
    Path (X (1550808+1769472*j)) 16 (17252+19683*j) 5 87554 "EOEEEOEEEOEEEEOO" := by
  have book : Path 4652426 16 17252 5 87554 "EOEEEOEEEOEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (1550808+1769472*j) = 4652426+5308416*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r672_768L2 (j : Nat) :
    Path (Y (1550808+1769472*j)) 16 (51752+59049*j) 4 356 "EEOOOEEOEEEEEEEE" := by
  have book : Path 41871836 16 51752 4 356 "EEOOOEEOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1550808+1769472*j) = 41871836+47775744*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r672_768R2 (j : Nat) :
    Path (X (129228+147456*j)) 14 (51752+59049*j) 7 35486 "EOOEEOEEOEOOEO" := by
  have book : Path 387686 14 51752 7 35486 "EOOEEOEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (129228+147456*j) = 387686+442368*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r672_768L3 (j : Nat) :
    Path (Y (129228+147456*j)) 14 (5750+6561*j) 3 248 "EEEOOEEOEEEEEE" := by
  have book : Path 3489176 14 5750 3 248 "EEEOOEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (129228+147456*j) = 3489176+3981312*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r672_768R3 (j : Nat) :
    Path (Y (672+768*j)) 8 (5750+6561*j) 4 716 "EEOEEOOO" := by
  have book : Path 18164 8 5750 4 716 "EEOEEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (672+768*j) = 18164+20736*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid_r672_768_0 (rem : Outside0) (j : Nat) :
    Transfer (504+576*j) := by
  rw [show 504+576*j = 24+96*(5+6*j) by omega]
  exact transfer24_96 rem (5+6*j)

private theorem paid_r672_768_1 (rem : Outside0) (j : Nat) :
    Transfer (1550808+1769472*j) := by
  rw [show 1550808+1769472*j = 24+96*(16154+18432*j) by omega]
  exact transfer24_96 rem (16154+18432*j)

private theorem paid_r672_768_2 (rem : Outside0) (j : Nat) :
    Transfer (129228+147456*j) := by
  rw [show 129228+147456*j = 12+96*(1346+1536*j) by omega]
  exact transfer12_96 rem (1346+1536*j)

theorem transfer672_768 (rem : Outside0) (j : Nat) :
    Transfer (672+768*j) := by
  have p0 : Transfer (504+576*j) := paid_r672_768_0 rem j
  have p1 : Transfer (1550808+1769472*j) := paid_r672_768_1 rem j
  have p2 : Transfer (129228+147456*j) := paid_r672_768_2 rem j
  intro hx
  have h0 := p0 (transport (r672_768L0 j) (r672_768R0 j) hx)
  have h1 := p1 (transport (r672_768L1 j) (r672_768R1 j) h0)
  have h2 := p2 (transport (r672_768L2 j) (r672_768R2 j) h1)
  exact transport (r672_768L3 j) (r672_768R3 j) h2

-- 96 + 192*j, 9 physical meetings.
theorem r96_192L0 (j : Nat) :
    Path (X (96+192*j)) 6 (41+81*j) 2 14 "EOEOEE" := by
  have book : Path 290 6 41 2 14 "EOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (96+192*j) = 290+576*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r96_192R0 (j : Nat) :
    Path (X (72+144*j)) 4 (41+81*j) 1 2 "EOEE" := by
  have book : Path 218 4 41 1 2 "EOEE" := by
    unfold Path
    decide +kernel
  rw [show X (72+144*j) = 218+432*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r96_192L1 (j : Nat) :
    Path (Y (72+144*j)) 4 (1106+2187*j) 2 20 "EEOO" := by
  have book : Path 1964 4 1106 2 20 "EEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (72+144*j) = 1964+3888*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r96_192R1 (j : Nat) :
    Path (X (775+1536*j)) 9 (1106+2187*j) 5 811 "OOOEEEEOO" := by
  have book : Path 2327 9 1106 5 811 "OOOEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (775+1536*j) = 2327+4608*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r96_192L2 (j : Nat) :
    Path (Y (775+1536*j)) 9 (3314+6561*j) 4 223 "OEOEEOOEE" := by
  have book : Path 20945 9 3314 4 223 "OEOEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (775+1536*j) = 20945+41472*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r96_192R2 (j : Nat) :
    Path (X (9304+18432*j)) 11 (3314+6561*j) 5 3970 "EOEEEOEOOEO" := by
  have book : Path 27914 11 3314 5 3970 "EOEEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (9304+18432*j) = 27914+55296*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r96_192L3 (j : Nat) :
    Path (Y (9304+18432*j)) 11 (29810+59049*j) 5 2476 "EEOOOEEEOEO" := by
  have book : Path 251228 11 29810 5 2476 "EEOOOEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (9304+18432*j) = 251228+497664*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r96_192R3 (j : Nat) :
    Path (X (12405+24576*j)) 13 (29810+59049*j) 8 22783 "OEOEOOOEOEOEO" := by
  have book : Path 37217 13 29810 8 22783 "OEOEOOOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (12405+24576*j) = 37217+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r96_192L4 (j : Nat) :
    Path (Y (12405+24576*j)) 13 (804806+1594323*j) 9 51487 "OOEOEOOEOOEOO" := by
  have book : Path 334955 13 804806 9 51487 "OOEOEOOEOOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (12405+24576*j) = 334955+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r96_192R4 (j : Nat) :
    Path (X (111651+221184*j)) 13 (804806+1594323*j) 9 51487 "OOEOEOOEOOEOO" := by
  have book : Path 334955 13 804806 9 51487 "OOEOEOOEOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (111651+221184*j) = 334955+663552*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r96_192L5 (j : Nat) :
    Path (Y (111651+221184*j)) 13 (268271+531441*j) 6 34819 "OEEEOEEEEOOOO" := by
  have book : Path 3014597 13 268271 6 34819 "OEEEOEEEEOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (111651+221184*j) = 3014597+5971968*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r96_192R5 (j : Nat) :
    Path (X (2679640+5308416*j)) 16 (268271+531441*j) 7 285842 "EOEEEOEOEEEEOOOO" := by
  have book : Path 8038922 16 268271 7 285842 "EOEEEOEOEEEEOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (2679640+5308416*j) = 8038922+15925248*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r96_192L6 (j : Nat) :
    Path (Y (2679640+5308416*j)) 16 (268267+531441*j) 5 23212 "EEOOOEEEEEEOEEOE" := by
  have book : Path 72350300 16 268267 5 23212 "EEOOOEEEEEEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (2679640+5308416*j) = 72350300+143327232*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r96_192R6 (j : Nat) :
    Path (X (4521888+8957952*j)) 12 (268267+531441*j) 4 2686 "EOEOEEEEEOOE" := by
  have book : Path 13565666 12 268267 4 2686 "EOEOEEEEEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (4521888+8957952*j) = 13565666+26873856*j by unfold X; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r96_192L7 (j : Nat) :
    Path (Y (4521888+8957952*j)) 12 (7243192+14348907*j) 5 2404 "EEOEEOOOOEEE" := by
  have book : Path 122090996 12 7243192 5 2404 "EEOEEOOOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (4521888+8957952*j) = 122090996+241864704*j by unfold Y; omega]
  exact liftAffine (z:=59049) book (by decide) (by decide) j

theorem r96_192R7 (j : Nat) :
    Path (X (6351732+12582912*j)) 22 (7243192+14348907*j) 13 8737414 "EOOOOEOEOEOEOEOOOOOEEE" := by
  have book : Path 19055198 22 7243192 13 8737414 "EOOOOEOEOEOEOEOOOOOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (6351732+12582912*j) = 19055198+37748736*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r96_192L8 (j : Nat) :
    Path (Y (6351732+12582912*j)) 22 (368+729*j) 2 32816 "EEEEOEEEEEEEEEEOEEEEEE" := by
  have book : Path 171496784 22 368 2 32816 "EEEEOEEEEEEEEEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (6351732+12582912*j) = 171496784+339738624*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r96_192R8 (j : Nat) :
    Path (Y (96+192*j)) 6 (368+729*j) 2 44 "EEOEEO" := by
  have book : Path 2612 6 368 2 44 "EEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (96+192*j) = 2612+5184*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid_r96_192_0 (rem : Outside0) (j : Nat) :
    Transfer (72+144*j) := by
  by_cases even : j%2=0
  · rw [show 72+144*j = 72+96*(0+3*(j/2)) by omega]
    exact transfer72_96 rem (0+3*(j/2))
  · rw [show 72+144*j = 24+96*(2+3*(j/2)) by omega]
    exact transfer24_96 rem (2+3*(j/2))

private theorem paid_r96_192_1 (rem : Outside0) (j : Nat) :
    Transfer (775+1536*j) := by
  have odd : (775+1536*j)%2=1 := by omega
  refine exterior rem ⟨0,777+1536*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r96_192_2 (rem : Outside0) (j : Nat) :
    Transfer (9304+18432*j) := by
  rw [show 9304+18432*j = 88+96*(96+192*j) by omega]
  exact transfer88_96 rem (96+192*j)

private theorem paid_r96_192_3 (rem : Outside0) (j : Nat) :
    Transfer (12405+24576*j) := by
  have odd : (12405+24576*j)%2=1 := by omega
  refine exterior rem ⟨0,12407+24576*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=3101+6144*j by omega]
    omega
  · exact odd

private theorem paid_r96_192_4 (rem : Outside0) (j : Nat) :
    Transfer (111651+221184*j) := by
  have odd : (111651+221184*j)%2=1 := by omega
  refine exterior rem ⟨0,111653+221184*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r96_192_5 (rem : Outside0) (j : Nat) :
    Transfer (2679640+5308416*j) := by
  rw [show 2679640+5308416*j = 88+96*(27912+55296*j) by omega]
  exact transfer88_96 rem (27912+55296*j)

private theorem paid_r96_192_6 (rem : Outside0) (j : Nat) :
    Transfer (4521888+8957952*j) := by
  rw [show 4521888+8957952*j = 672+768*(5887+11664*j) by omega]
  exact transfer672_768 rem (5887+11664*j)

private theorem paid_r96_192_7 (rem : Outside0) (j : Nat) :
    Transfer (6351732+12582912*j) := by
  rw [show 6351732+12582912*j = 84+96*(66163+131072*j) by omega]
  exact transfer84_96 rem (66163+131072*j)

theorem transfer96_192 (rem : Outside0) (j : Nat) :
    Transfer (96+192*j) := by
  have p0 : Transfer (72+144*j) := paid_r96_192_0 rem j
  have p1 : Transfer (775+1536*j) := paid_r96_192_1 rem j
  have p2 : Transfer (9304+18432*j) := paid_r96_192_2 rem j
  have p3 : Transfer (12405+24576*j) := paid_r96_192_3 rem j
  have p4 : Transfer (111651+221184*j) := paid_r96_192_4 rem j
  have p5 : Transfer (2679640+5308416*j) := paid_r96_192_5 rem j
  have p6 : Transfer (4521888+8957952*j) := paid_r96_192_6 rem j
  have p7 : Transfer (6351732+12582912*j) := paid_r96_192_7 rem j
  intro hx
  have h0 := p0 (transport (r96_192L0 j) (r96_192R0 j) hx)
  have h1 := p1 (transport (r96_192L1 j) (r96_192R1 j) h0)
  have h2 := p2 (transport (r96_192L2 j) (r96_192R2 j) h1)
  have h3 := p3 (transport (r96_192L3 j) (r96_192R3 j) h2)
  have h4 := p4 (transport (r96_192L4 j) (r96_192R4 j) h3)
  have h5 := p5 (transport (r96_192L5 j) (r96_192R5 j) h4)
  have h6 := p6 (transport (r96_192L6 j) (r96_192R6 j) h5)
  have h7 := p7 (transport (r96_192L7 j) (r96_192R7 j) h6)
  exact transport (r96_192L8 j) (r96_192R8 j) h7

-- 432 + 864*j, 4 physical meetings.
theorem r432_864L0 (j : Nat) :
    Path (X (432+864*j)) 5 (1097+2187*j) 3 58 "EOEOO" := by
  have book : Path 1298 5 1097 3 58 "EOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (432+864*j) = 1298+2592*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r432_864R0 (j : Nat) :
    Path (X (865+1728*j)) 6 (1097+2187*j) 3 89 "OEEEOO" := by
  have book : Path 2597 6 1097 3 89 "OEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (865+1728*j) = 2597+5184*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r432_864L1 (j : Nat) :
    Path (Y (865+1728*j)) 6 (29585+59049*j) 4 65 "OOOOEE" := by
  have book : Path 23375 6 29585 4 65 "OOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (865+1728*j) = 23375+46656*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r432_864R1 (j : Nat) :
    Path (X (6925+13824*j)) 9 (29585+59049*j) 6 1087 "OEOOOOOEE" := by
  have book : Path 20777 9 29585 6 1087 "OEOOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (6925+13824*j) = 20777+41472*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r432_864L2 (j : Nat) :
    Path (Y (6925+13824*j)) 9 (88751+177147*j) 5 727 "OOEEOEOEO" := by
  have book : Path 186995 9 88751 5 727 "OOEEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (6925+13824*j) = 186995+373248*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r432_864R2 (j : Nat) :
    Path (X (3151960+6291456*j)) 21 (88751+177147*j) 9 4211746 "EOEEEOEOOEEEEOEOOEOEO" := by
  have book : Path 9455882 21 88751 9 4211746 "EOEEEOEOOEEEEOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (3151960+6291456*j) = 9455882+18874368*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r432_864L3 (j : Nat) :
    Path (Y (3151960+6291456*j)) 21 (3287+6561*j) 4 484 "EEOOOEEEOEEEEEEEEEEEE" := by
  have book : Path 85102940 21 3287 4 484 "EEOOOEEEOEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3151960+6291456*j) = 85102940+169869312*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r432_864R3 (j : Nat) :
    Path (Y (432+864*j)) 5 (3287+6561*j) 2 28 "EEOEO" := by
  have book : Path 11684 5 3287 2 28 "EEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (432+864*j) = 11684+23328*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

private theorem paid_r432_864_0 (rem : Outside0) (j : Nat) :
    Transfer (865+1728*j) := by
  have odd : (865+1728*j)%2=1 := by omega
  refine exterior rem ⟨0,867+1728*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=216+432*j by omega]
    omega
  · exact odd

private theorem paid_r432_864_1 (rem : Outside0) (j : Nat) :
    Transfer (6925+13824*j) := by
  have odd : (6925+13824*j)%2=1 := by omega
  refine exterior rem ⟨0,6927+13824*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1731+3456*j by omega]
    omega
  · exact odd

private theorem paid_r432_864_2 (rem : Outside0) (j : Nat) :
    Transfer (3151960+6291456*j) := by
  rw [show 3151960+6291456*j = 88+96*(32832+65536*j) by omega]
  exact transfer88_96 rem (32832+65536*j)

theorem transfer432_864 (rem : Outside0) (j : Nat) :
    Transfer (432+864*j) := by
  have p0 : Transfer (865+1728*j) := paid_r432_864_0 rem j
  have p1 : Transfer (6925+13824*j) := paid_r432_864_1 rem j
  have p2 : Transfer (3151960+6291456*j) := paid_r432_864_2 rem j
  intro hx
  have h0 := p0 (transport (r432_864L0 j) (r432_864R0 j) hx)
  have h1 := p1 (transport (r432_864L1 j) (r432_864R1 j) h0)
  have h2 := p2 (transport (r432_864L2 j) (r432_864R2 j) h1)
  exact transport (r432_864L3 j) (r432_864R3 j) h2

-- 192 + 1152*j, 9 physical meetings.
theorem r192_1152L0 (j : Nat) :
    Path (X (192+1152*j)) 7 (368+2187*j) 4 286 "EOEOEOO" := by
  have book : Path 578 7 368 4 286 "EOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (192+1152*j) = 578+3456*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r192_1152R0 (j : Nat) :
    Path (X (385+2304*j)) 8 (368+2187*j) 4 491 "OEEEOEOO" := by
  have book : Path 1157 8 368 4 491 "OEEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (385+2304*j) = 1157+6912*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r192_1152L1 (j : Nat) :
    Path (Y (385+2304*j)) 8 (9887+59049*j) 5 227 "OOOOEOEE" := by
  have book : Path 10415 8 9887 5 227 "OOOOEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (385+2304*j) = 10415+62208*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r192_1152R1 (j : Nat) :
    Path (X (32917+196608*j)) 16 (9887+59049*j) 8 35999 "OEOEOEEOOOOOEEEE" := by
  have book : Path 98753 16 9887 8 35999 "OEOEOEEOOOOOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (32917+196608*j) = 98753+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r192_1152L2 (j : Nat) :
    Path (Y (32917+196608*j)) 16 (3296+19683*j) 5 33359 "OOEOEEEOEEEEEEEO" := by
  have book : Path 888779 16 3296 5 33359 "OOEOEEEOEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (32917+196608*j) = 888779+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r192_1152R2 (j : Nat) :
    Path (X (32904+196608*j)) 16 (3296+19683*j) 7 119138 "EOEEOEEOEEOOEOEO" := by
  have book : Path 98714 16 3296 7 119138 "EOEEOEEOEEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (32904+196608*j) = 98714+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r192_1152L3 (j : Nat) :
    Path (Y (32904+196608*j)) 16 (29648+177147*j) 7 19292 "EEOOEOOOOEEEEOEE" := by
  have book : Path 888428 16 29648 7 19292 "EEOOEOOOOEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (32904+196608*j) = 888428+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r192_1152R3 (j : Nat) :
    Path (X (20821+124416*j)) 9 (29648+177147*j) 5 781 "OEOEOEOEO" := by
  have book : Path 62465 9 29648 5 781 "OEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (20821+124416*j) = 62465+373248*j by unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r192_1152L4 (j : Nat) :
    Path (Y (20821+124416*j)) 9 (88940+531441*j) 4 133 "OOEOEEOEE" := by
  have book : Path 562187 9 88940 4 133 "OOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (20821+124416*j) = 562187+3359232*j by unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r192_1152R4 (j : Nat) :
    Path (X (197416+1179648*j)) 17 (88940+531441*j) 9 286930 "EOEEOOOEOEOEOEOEO" := by
  have book : Path 592250 17 88940 9 286930 "EOEEOOOEOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (197416+1179648*j) = 592250+3538944*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r192_1152L5 (j : Nat) :
    Path (Y (197416+1179648*j)) 17 (64835801+387420489*j) 13 14749276 "EEOOEEOOOOOOOOOOO" := by
  have book : Path 5330252 17 64835801 13 14749276 "EEOOEEOOOOOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (197416+1179648*j) = 5330252+31850496*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r192_1152R5 (j : Nat) :
    Path (X (296124+1769472*j)) 16 (64835801+387420489*j) 14 13751930 "EOOEOOOOOOOOOOOO" := by
  have book : Path 888374 16 64835801 14 13751930 "EOOEOOOOOOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (296124+1769472*j) = 888374+5308416*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r192_1152L6 (j : Nat) :
    Path (Y (296124+1769472*j)) 16 (21611933+129140163*j) 11 4185992 "EEEOEEOOOOOOOOOO" := by
  have book : Path 7995368 16 21611933 11 4185992 "EEEOEEOOOOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (296124+1769472*j) = 7995368+47775744*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r192_1152R6 (j : Nat) :
    Path (X (107937765+644972544*j)) 15 (21611933+129140163*j) 7 140005 "OEOEEEOEEEEOOOO" := by
  have book : Path 323813297 15 21611933 7 140005 "OEOEEEOEEEEOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (107937765+644972544*j) = 323813297+1934917632*j by unfold X; omega]
  exact liftAffine (z:=59049) book (by decide) (by decide) j

theorem r192_1152L7 (j : Nat) :
    Path (Y (107937765+644972544*j)) 15 (21611929+129140163*j) 5 8447 "OOEOOEEEEEEEEOE" := by
  have book : Path 2914319675 15 21611929 5 8447 "OOEOOEEEEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (107937765+644972544*j) = 2914319675+17414258688*j by unfold Y; omega]
  exact liftAffine (z:=531441) book (by decide) (by decide) j

theorem r192_1152R7 (j : Nat) :
    Path (X (1078160244+6442450944*j)) 31 (21611929+129140163*j) 15 883779254 "EOOOOEOEOEOEOEOEEOOOEOEEEEOEEOE" := by
  have book : Path 3234480734 31 21611929 15 883779254 "EOOOOEOEOEOEOEOEEOOOEOEEEEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (1078160244+6442450944*j) = 3234480734+19327352832*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r192_1152L8 (j : Nat) :
    Path (Y (1078160244+6442450944*j)) 31 (122+729*j) 2 65584 "EEEEOEEEEEEEEEEEOEEEEEEEEEEEEEE" := by
  have book : Path 29110326608 31 122 2 65584 "EEEEOEEEEEEEEEEEOEEEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1078160244+6442450944*j) = 29110326608+173946175488*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r192_1152R8 (j : Nat) :
    Path (Y (192+1152*j)) 7 (122+729*j) 1 4 "EEOEEEE" := by
  have book : Path 5204 7 122 1 4 "EEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (192+1152*j) = 5204+31104*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid_r192_1152_0 (rem : Outside0) (j : Nat) :
    Transfer (385+2304*j) := by
  have odd : (385+2304*j)%2=1 := by omega
  refine exterior rem ⟨0,387+2304*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=96+576*j by omega]
    omega
  · exact odd

private theorem paid_r192_1152_1 (rem : Outside0) (j : Nat) :
    Transfer (32917+196608*j) := by
  have odd : (32917+196608*j)%2=1 := by omega
  refine exterior rem ⟨0,32919+196608*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=8229+49152*j by omega]
    omega
  · exact odd

private theorem paid_r192_1152_2 (rem : Outside0) (j : Nat) :
    Transfer (32904+196608*j) := by
  rw [show 32904+196608*j = 72+96*(342+2048*j) by omega]
  exact transfer72_96 rem (342+2048*j)

private theorem paid_r192_1152_3 (rem : Outside0) (j : Nat) :
    Transfer (20821+124416*j) := by
  have odd : (20821+124416*j)%2=1 := by omega
  refine exterior rem ⟨0,20823+124416*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=5205+31104*j by omega]
    omega
  · exact odd

private theorem paid_r192_1152_4 (rem : Outside0) (j : Nat) :
    Transfer (197416+1179648*j) := by
  rw [show 197416+1179648*j = 40+96*(2056+12288*j) by omega]
  exact transfer40_96 rem (2056+12288*j)

private theorem paid_r192_1152_5 (rem : Outside0) (j : Nat) :
    Transfer (296124+1769472*j) := by
  rw [show 296124+1769472*j = 60+288*(1028+6144*j) by omega]
  exact transfer60_288 rem (1028+6144*j)

private theorem paid_r192_1152_6 (rem : Outside0) (j : Nat) :
    Transfer (107937765+644972544*j) := by
  have odd : (107937765+644972544*j)%2=1 := by omega
  refine exterior rem ⟨0,107937767+644972544*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=26984441+161243136*j by omega]
    omega
  · exact odd

private theorem paid_r192_1152_7 (rem : Outside0) (j : Nat) :
    Transfer (1078160244+6442450944*j) := by
  rw [show 1078160244+6442450944*j = 84+96*(11230835+67108864*j) by omega]
  exact transfer84_96 rem (11230835+67108864*j)

theorem transfer192_1152 (rem : Outside0) (j : Nat) :
    Transfer (192+1152*j) := by
  have p0 : Transfer (385+2304*j) := paid_r192_1152_0 rem j
  have p1 : Transfer (32917+196608*j) := paid_r192_1152_1 rem j
  have p2 : Transfer (32904+196608*j) := paid_r192_1152_2 rem j
  have p3 : Transfer (20821+124416*j) := paid_r192_1152_3 rem j
  have p4 : Transfer (197416+1179648*j) := paid_r192_1152_4 rem j
  have p5 : Transfer (296124+1769472*j) := paid_r192_1152_5 rem j
  have p6 : Transfer (107937765+644972544*j) := paid_r192_1152_6 rem j
  have p7 : Transfer (1078160244+6442450944*j) := paid_r192_1152_7 rem j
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

-- 576 + 1152*j, 12 physical meetings.
theorem r576_1152L0 (j : Nat) :
    Path (X (576+1152*j)) 7 (1097+2187*j) 4 286 "EOEOEOO" := by
  have book : Path 1730 7 1097 4 286 "EOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (576+1152*j) = 1730+3456*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r576_1152R0 (j : Nat) :
    Path (X (432+864*j)) 5 (1097+2187*j) 3 58 "EOEOO" := by
  have book : Path 1298 5 1097 3 58 "EOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (432+864*j) = 1298+2592*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r576_1152L1 (j : Nat) :
    Path (Y (432+864*j)) 5 (3287+6561*j) 2 28 "EEOEO" := by
  have book : Path 11684 5 3287 2 28 "EEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (432+864*j) = 11684+23328*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r576_1152R1 (j : Nat) :
    Path (X (2307+4608*j)) 9 (3287+6561*j) 5 655 "OOEOEEOEO" := by
  have book : Path 6923 9 3287 5 655 "OOEOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (2307+4608*j) = 6923+13824*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r576_1152L2 (j : Nat) :
    Path (Y (2307+4608*j)) 9 (3286+6561*j) 3 89 "OEEEOOEEE" := by
  have book : Path 62309 9 3286 3 89 "OEEEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2307+4608*j) = 62309+124416*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r576_1152R2 (j : Nat) :
    Path (X (13845+27648*j)) 10 (3286+6561*j) 4 367 "OEOEOEEEOE" := by
  have book : Path 41537 10 3286 4 367 "OEOEOEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (13845+27648*j) = 41537+82944*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r576_1152L3 (j : Nat) :
    Path (Y (13845+27648*j)) 10 (9857+19683*j) 3 23 "OOEOEEEEEE" := by
  have book : Path 373835 10 9857 3 23 "OOEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (13845+27648*j) = 373835+746496*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r576_1152R3 (j : Nat) :
    Path (X (24609+49152*j)) 14 (9857+19683*j) 7 33065 "OEEEOOEEOOEOEO" := by
  have book : Path 73829 14 9857 7 33065 "OEEEOOEEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (24609+49152*j) = 73829+147456*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r576_1152L4 (j : Nat) :
    Path (Y (24609+49152*j)) 14 (266087+531441*j) 8 27665 "OOOOEEEOEOEOEO" := by
  have book : Path 664463 14 266087 8 27665 "OOOOEEEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (24609+49152*j) = 664463+1327104*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r576_1152R4 (j : Nat) :
    Path (X (590632+1179648*j)) 17 (266087+531441*j) 9 286930 "EOEEOOOEOEOEOEOEO" := by
  have book : Path 1771898 17 266087 9 286930 "EOEEOOOEOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (590632+1179648*j) = 1771898+3538944*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r576_1152L5 (j : Nat) :
    Path (Y (590632+1179648*j)) 17 (193975964+387420489*j) 13 14749276 "EEOOEEOOOOOOOOOOO" := by
  have book : Path 15947084 17 193975964 13 14749276 "EEOOEEOOOOOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (590632+1179648*j) = 15947084+31850496*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r576_1152R5 (j : Nat) :
    Path (X (1453178853+2902376448*j)) 14 (193975964+387420489*j) 6 41207 "OEOEEEOEEEEOOO" := by
  have book : Path 4359536561 14 193975964 6 41207 "OEOEEEOEEEEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (1453178853+2902376448*j) = 4359536561+8707129344*j by unfold X; omega]
  exact liftAffine (z:=531441) book (by decide) (by decide) j

theorem r576_1152L6 (j : Nat) :
    Path (Y (1453178853+2902376448*j)) 14 (581927885+1162261467*j) 5 8447 "OOEOOEEEEEEEEO" := by
  have book : Path 39235829051 14 581927885 5 8447 "OOEOOEEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1453178853+2902376448*j) = 39235829051+78364164096*j by unfold Y; omega]
  exact liftAffine (z:=4782969) book (by decide) (by decide) j

theorem r576_1152R6 (j : Nat) :
    Path (X (204353275+408146688*j)) 8 (581927885+1162261467*j) 5 599 "OOEEOEOO" := by
  have book : Path 613059827 8 581927885 5 599 "OOEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (204353275+408146688*j) = 613059827+1224440064*j by unfold X; omega]
  exact liftAffine (z:=4782969) book (by decide) (by decide) j

theorem r576_1152L7 (j : Nat) :
    Path (Y (204353275+408146688*j)) 8 (193975961+387420489*j) 2 11 "OEEOEEEE" := by
  have book : Path 5517538445 8 193975961 2 11 "OEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (204353275+408146688*j) = 5517538445+11019960576*j by unfold Y; omega]
  exact liftAffine (z:=43046721) book (by decide) (by decide) j

theorem r576_1152R7 (j : Nat) :
    Path (X (3269652411+6530347008*j)) 12 (193975961+387420489*j) 4 221 "OOEEOEEOEEEE" := by
  have book : Path 9808957235 12 193975961 4 221 "OOEEOEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (3269652411+6530347008*j) = 9808957235+19591041024*j by unfold X; omega]
  exact liftAffine (z:=4782969) book (by decide) (by decide) j

theorem r576_1152L8 (j : Nat) :
    Path (Y (3269652411+6530347008*j)) 12 (15712052840+31381059609*j) 6 12347 "OEEOEEOEEOOO" := by
  have book : Path 88280615117 12 15712052840 6 12347 "OEEOEEOEEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (3269652411+6530347008*j) = 88280615117+176319369216*j by unfold Y; omega]
  exact liftAffine (z:=43046721) book (by decide) (by decide) j

theorem r576_1152R8 (j : Nat) :
    Path (X (39235828939+78364164096*j)) 14 (15712052840+31381059609*j) 7 57407 "OOEEEEEOOEEOOO" := by
  have book : Path 117707486819 14 15712052840 7 57407 "OOEEEEEOOEEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (39235828939+78364164096*j) = 117707486819+235092492288*j by unfold X; omega]
  exact liftAffine (z:=14348907) book (by decide) (by decide) j

theorem r576_1152L9 (j : Nat) :
    Path (Y (39235828939+78364164096*j)) 14 (424225426589+847288609443*j) 8 45923 "OEEOOOOEEEOEOO" := by
  have book : Path 1059367381373 14 424225426589 8 45923 "OEEOOOOEEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (39235828939+78364164096*j) = 1059367381373+2115832430592*j by unfold Y; omega]
  exact liftAffine (z:=129140163) book (by decide) (by decide) j

theorem r576_1152R9 (j : Nat) :
    Path (X (2383576608096+4760622968832*j)) 12 (424225426589+847288609443*j) 5 6074 "EOEOEEOEEEOO" := by
  have book : Path 7150729824290 12 424225426589 5 6074 "EOEOEEOEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (2383576608096+4760622968832*j) = 7150729824290+14281868906496*j by unfold X; omega]
  exact liftAffine (z:=3486784401) book (by decide) (by decide) j

theorem r576_1152L10 (j : Nat) :
    Path (Y (2383576608096+4760622968832*j)) 12 (1272676279763+2541865828329*j) 4 1676 "EEOEEOEEOOEE" := by
  have book : Path 64356568418612 12 1272676279763 4 1676 "EEOEEOEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2383576608096+4760622968832*j) = 64356568418612+128536820158464*j by unfold Y; omega]
  exact liftAffine (z:=31381059609) book (by decide) (by decide) j

theorem r576_1152R10 (j : Nat) :
    Path (X (422791622847348+844424930131968*j)) 48 (1272676279763+2541865828329*j) 24 15384919874402 "EOOOOEOEOEOEOEOEOEOEOEOEOEOEOEOOOOOEOEOOEEEEEEEE" := by
  have book : Path 1268374868542046 48 1272676279763 24 15384919874402 "EOOOOEOEOEOEOEOEOEOEOEOEOEOEOEOOOOOEOEOOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (422791622847348+844424930131968*j) = 1268374868542046+2533274790395904*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r576_1152L11 (j : Nat) :
    Path (Y (422791622847348+844424930131968*j)) 48 (365+729*j) 2 2147483696 "EEEEOEEEEEEEEEEEEEEEEEEEEEEEEEEOEEEEEEEEEEEEEEEE" := by
  have book : Path 11415373816878416 48 365 2 2147483696 "EEEEOEEEEEEEEEEEEEEEEEEEEEEEEEEOEEEEEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (422791622847348+844424930131968*j) = 11415373816878416+22799473113563136*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r576_1152R11 (j : Nat) :
    Path (Y (576+1152*j)) 7 (365+729*j) 1 4 "EEOEEEE" := by
  have book : Path 15572 7 365 1 4 "EEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (576+1152*j) = 15572+31104*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid_r576_1152_0 (rem : Outside0) (j : Nat) :
    Transfer (432+864*j) := by
  rw [show 432+864*j = 432+864*(0+1*j) by omega]
  exact transfer432_864 rem (0+1*j)

private theorem paid_r576_1152_1 (rem : Outside0) (j : Nat) :
    Transfer (2307+4608*j) := by
  have odd : (2307+4608*j)%2=1 := by omega
  refine exterior rem ⟨0,2309+4608*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r576_1152_2 (rem : Outside0) (j : Nat) :
    Transfer (13845+27648*j) := by
  have odd : (13845+27648*j)%2=1 := by omega
  refine exterior rem ⟨0,13847+27648*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=3461+6912*j by omega]
    omega
  · exact odd

private theorem paid_r576_1152_3 (rem : Outside0) (j : Nat) :
    Transfer (24609+49152*j) := by
  have odd : (24609+49152*j)%2=1 := by omega
  refine exterior rem ⟨0,24611+49152*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=6152+12288*j by omega]
    omega
  · exact odd

private theorem paid_r576_1152_4 (rem : Outside0) (j : Nat) :
    Transfer (590632+1179648*j) := by
  rw [show 590632+1179648*j = 40+96*(6152+12288*j) by omega]
  exact transfer40_96 rem (6152+12288*j)

private theorem paid_r576_1152_5 (rem : Outside0) (j : Nat) :
    Transfer (1453178853+2902376448*j) := by
  have odd : (1453178853+2902376448*j)%2=1 := by omega
  refine exterior rem ⟨0,1453178855+2902376448*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=363294713+725594112*j by omega]
    omega
  · exact odd

private theorem paid_r576_1152_6 (rem : Outside0) (j : Nat) :
    Transfer (204353275+408146688*j) := by
  have odd : (204353275+408146688*j)%2=1 := by omega
  refine exterior rem ⟨0,204353277+408146688*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r576_1152_7 (rem : Outside0) (j : Nat) :
    Transfer (3269652411+6530347008*j) := by
  have odd : (3269652411+6530347008*j)%2=1 := by omega
  refine exterior rem ⟨0,3269652413+6530347008*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r576_1152_8 (rem : Outside0) (j : Nat) :
    Transfer (39235828939+78364164096*j) := by
  have odd : (39235828939+78364164096*j)%2=1 := by omega
  refine exterior rem ⟨0,39235828941+78364164096*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    omega
  · exact odd

private theorem paid_r576_1152_9 (rem : Outside0) (j : Nat) :
    Transfer (2383576608096+4760622968832*j) := by
  rw [show 2383576608096+4760622968832*j = 96+192*(12414461500+24794911296*j) by omega]
  exact transfer96_192 rem (12414461500+24794911296*j)

private theorem paid_r576_1152_10 (rem : Outside0) (j : Nat) :
    Transfer (422791622847348+844424930131968*j) := by
  rw [show 422791622847348+844424930131968*j = 84+96*(4404079404659+8796093022208*j) by omega]
  exact transfer84_96 rem (4404079404659+8796093022208*j)

theorem transfer576_1152 (rem : Outside0) (j : Nat) :
    Transfer (576+1152*j) := by
  have p0 : Transfer (432+864*j) := paid_r576_1152_0 rem j
  have p1 : Transfer (2307+4608*j) := paid_r576_1152_1 rem j
  have p2 : Transfer (13845+27648*j) := paid_r576_1152_2 rem j
  have p3 : Transfer (24609+49152*j) := paid_r576_1152_3 rem j
  have p4 : Transfer (590632+1179648*j) := paid_r576_1152_4 rem j
  have p5 : Transfer (1453178853+2902376448*j) := paid_r576_1152_5 rem j
  have p6 : Transfer (204353275+408146688*j) := paid_r576_1152_6 rem j
  have p7 : Transfer (3269652411+6530347008*j) := paid_r576_1152_7 rem j
  have p8 : Transfer (39235828939+78364164096*j) := paid_r576_1152_8 rem j
  have p9 : Transfer (2383576608096+4760622968832*j) := paid_r576_1152_9 rem j
  have p10 : Transfer (422791622847348+844424930131968*j) := paid_r576_1152_10 rem j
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

-- 960 + 1152*j, 8 physical meetings.
theorem r960_1152L0 (j : Nat) :
    Path (X (960+1152*j)) 7 (1826+2187*j) 4 286 "EOEOEOO" := by
  have book : Path 2882 7 1826 4 286 "EOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (960+1152*j) = 2882+3456*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r960_1152R0 (j : Nat) :
    Path (X (1921+2304*j)) 8 (1826+2187*j) 4 491 "OEEEOEOO" := by
  have book : Path 5765 8 1826 4 491 "OEEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (1921+2304*j) = 5765+6912*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r960_1152L1 (j : Nat) :
    Path (Y (1921+2304*j)) 8 (49253+59049*j) 5 227 "OOOOEOEE" := by
  have book : Path 51887 8 49253 5 227 "OOOOEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1921+2304*j) = 51887+62208*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r960_1152R1 (j : Nat) :
    Path (X (163989+196608*j)) 16 (49253+59049*j) 8 35999 "OEOEOEEOOOOOEEEE" := by
  have book : Path 491969 16 49253 8 35999 "OEOEOEEOOOOOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (163989+196608*j) = 491969+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r960_1152L2 (j : Nat) :
    Path (Y (163989+196608*j)) 16 (16418+19683*j) 5 33359 "OOEOEEEOEEEEEEEO" := by
  have book : Path 4427723 16 16418 5 33359 "OOEOEEEOEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (163989+196608*j) = 4427723+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r960_1152R2 (j : Nat) :
    Path (X (40993+49152*j)) 14 (16418+19683*j) 7 33065 "OEEEOOEEOOEOEO" := by
  have book : Path 122981 14 16418 7 33065 "OEEEOOEEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (40993+49152*j) = 122981+147456*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r960_1152L3 (j : Nat) :
    Path (Y (40993+49152*j)) 14 (443234+531441*j) 8 27665 "OOOOEEEOEOEOEO" := by
  have book : Path 1106831 14 443234 8 27665 "OOOOEEEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (40993+49152*j) = 1106831+1327104*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r960_1152R3 (j : Nat) :
    Path (X (983848+1179648*j)) 17 (443234+531441*j) 9 286930 "EOEEOOOEOEOEOEOEO" := by
  have book : Path 2951546 17 443234 9 286930 "EOEEOOOEOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (983848+1179648*j) = 2951546+3538944*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r960_1152L4 (j : Nat) :
    Path (Y (983848+1179648*j)) 17 (323116127+387420489*j) 13 14749276 "EEOOEEOOOOOOOOOOO" := by
  have book : Path 26563916 17 323116127 13 14749276 "EEOOEEOOOOOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (983848+1179648*j) = 26563916+31850496*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r960_1152R4 (j : Nat) :
    Path (X (1475772+1769472*j)) 16 (323116127+387420489*j) 14 13751930 "EOOEOOOOOOOOOOOO" := by
  have book : Path 4427318 16 323116127 14 13751930 "EOOEOOOOOOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (1475772+1769472*j) = 4427318+5308416*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r960_1152L5 (j : Nat) :
    Path (Y (1475772+1769472*j)) 16 (107705375+129140163*j) 11 4185992 "EEEOEEOOOOOOOOOO" := by
  have book : Path 39845864 16 107705375 11 4185992 "EEEOEEOOOOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (1475772+1769472*j) = 39845864+47775744*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r960_1152R5 (j : Nat) :
    Path (X (537919461+644972544*j)) 15 (107705375+129140163*j) 7 140005 "OEOEEEOEEEEOOOO" := by
  have book : Path 1613758385 15 107705375 7 140005 "OEOEEEOEEEEOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (537919461+644972544*j) = 1613758385+1934917632*j by unfold X; omega]
  exact liftAffine (z:=59049) book (by decide) (by decide) j

theorem r960_1152L6 (j : Nat) :
    Path (Y (537919461+644972544*j)) 15 (107705371+129140163*j) 5 8447 "OOEOOEEEEEEEEOE" := by
  have book : Path 14523825467 15 107705371 5 8447 "OOEOOEEEEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (537919461+644972544*j) = 14523825467+17414258688*j by unfold Y; omega]
  exact liftAffine (z:=531441) book (by decide) (by decide) j

theorem r960_1152R6 (j : Nat) :
    Path (X (5373127540+6442450944*j)) 31 (107705371+129140163*j) 15 883779254 "EOOOOEOEOEOEOEOEEOOOEOEEEEOEEOE" := by
  have book : Path 16119382622 31 107705371 15 883779254 "EOOOOEOEOEOEOEOEEOOOEOEEEEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (5373127540+6442450944*j) = 16119382622+19327352832*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r960_1152L7 (j : Nat) :
    Path (Y (5373127540+6442450944*j)) 31 (608+729*j) 2 65584 "EEEEOEEEEEEEEEEEOEEEEEEEEEEEEEE" := by
  have book : Path 145074443600 31 608 2 65584 "EEEEOEEEEEEEEEEEOEEEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (5373127540+6442450944*j) = 145074443600+173946175488*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r960_1152R7 (j : Nat) :
    Path (Y (960+1152*j)) 7 (608+729*j) 1 4 "EEOEEEE" := by
  have book : Path 25940 7 608 1 4 "EEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (960+1152*j) = 25940+31104*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid_r960_1152_0 (rem : Outside0) (j : Nat) :
    Transfer (1921+2304*j) := by
  have odd : (1921+2304*j)%2=1 := by omega
  refine exterior rem ⟨0,1923+2304*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=480+576*j by omega]
    omega
  · exact odd

private theorem paid_r960_1152_1 (rem : Outside0) (j : Nat) :
    Transfer (163989+196608*j) := by
  have odd : (163989+196608*j)%2=1 := by omega
  refine exterior rem ⟨0,163991+196608*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=40997+49152*j by omega]
    omega
  · exact odd

private theorem paid_r960_1152_2 (rem : Outside0) (j : Nat) :
    Transfer (40993+49152*j) := by
  have odd : (40993+49152*j)%2=1 := by omega
  refine exterior rem ⟨0,40995+49152*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=10248+12288*j by omega]
    omega
  · exact odd

private theorem paid_r960_1152_3 (rem : Outside0) (j : Nat) :
    Transfer (983848+1179648*j) := by
  rw [show 983848+1179648*j = 40+96*(10248+12288*j) by omega]
  exact transfer40_96 rem (10248+12288*j)

private theorem paid_r960_1152_4 (rem : Outside0) (j : Nat) :
    Transfer (1475772+1769472*j) := by
  rw [show 1475772+1769472*j = 60+288*(5124+6144*j) by omega]
  exact transfer60_288 rem (5124+6144*j)

private theorem paid_r960_1152_5 (rem : Outside0) (j : Nat) :
    Transfer (537919461+644972544*j) := by
  have odd : (537919461+644972544*j)%2=1 := by omega
  refine exterior rem ⟨0,537919463+644972544*j,by decide,by omega,by omega⟩ ?_ (by omega) odd
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=134479865+161243136*j by omega]
    omega
  · exact odd

private theorem paid_r960_1152_6 (rem : Outside0) (j : Nat) :
    Transfer (5373127540+6442450944*j) := by
  rw [show 5373127540+6442450944*j = 52+96*(55970078+67108864*j) by omega]
  exact transfer52_96 rem (55970078+67108864*j)

theorem transfer960_1152 (rem : Outside0) (j : Nat) :
    Transfer (960+1152*j) := by
  have p0 : Transfer (1921+2304*j) := paid_r960_1152_0 rem j
  have p1 : Transfer (163989+196608*j) := paid_r960_1152_1 rem j
  have p2 : Transfer (40993+49152*j) := paid_r960_1152_2 rem j
  have p3 : Transfer (983848+1179648*j) := paid_r960_1152_3 rem j
  have p4 : Transfer (1475772+1769472*j) := paid_r960_1152_4 rem j
  have p5 : Transfer (537919461+644972544*j) := paid_r960_1152_5 rem j
  have p6 : Transfer (5373127540+6442450944*j) := paid_r960_1152_6 rem j
  intro hx
  have h0 := p0 (transport (r960_1152L0 j) (r960_1152R0 j) hx)
  have h1 := p1 (transport (r960_1152L1 j) (r960_1152R1 j) h0)
  have h2 := p2 (transport (r960_1152L2 j) (r960_1152R2 j) h1)
  have h3 := p3 (transport (r960_1152L3 j) (r960_1152R3 j) h2)
  have h4 := p4 (transport (r960_1152L4 j) (r960_1152R4 j) h3)
  have h5 := p5 (transport (r960_1152L5 j) (r960_1152R5 j) h4)
  have h6 := p6 (transport (r960_1152L6 j) (r960_1152R6 j) h5)
  exact transport (r960_1152L7 j) (r960_1152R7 j) h6

theorem transfer192mod384 (rem : Outside0) (j : Nat) : Transfer (192+384*j) := by
  by_cases zero : j%3=0
  · rw [show 192+384*j=192+1152*(j/3) by omega]
    exact transfer192_1152 rem (j/3)
  by_cases one : j%3=1
  · rw [show 192+384*j=576+1152*(j/3) by omega]
    exact transfer576_1152 rem (j/3)
  · rw [show 192+384*j=960+1152*(j/3) by omega]
    exact transfer960_1152 rem (j/3)

theorem transfer0 : Transfer 0 := by
  intro _
  exact ⟨6, by decide⟩

theorem highX (t : Nat) :
    Path (X (128*t)) 2 (X (96*t)) 1 2 "EO" := by
  have book : Path 2 2 2 1 2 "EO" := by unfold Path; decide +kernel
  rw [show X (128*t)=2+384*t by unfold X; omega,
      show X (96*t)=2+288*t by unfold X; omega]
  exact liftAffine (z:=96) book (by decide) (by decide) t

theorem highYb (t : Nat) :
    Path (Y (96*t)) 5 (243*t+2) 1 4 "EEOEE" := by
  have book : Path 20 5 2 1 4 "EEOEE" := by unfold Path; decide +kernel
  rw [show Y (96*t)=20+2592*t by unfold Y; omega,
      show 243*t+2=2+243*t by omega]
  exact liftAffine (z:=81) book (by decide) (by decide) t

theorem highYa (t : Nat) :
    Path (Y (128*t)) 7 (243*t+2) 2 76 "EEOEEEO" := by
  have book : Path 20 7 2 2 76 "EEOEEEO" := by unfold Path; decide +kernel
  rw [show Y (128*t)=20+3456*t by unfold Y; omega,
      show 243*t+2=2+243*t by omega]
  exact liftAffine (z:=27) book (by decide) (by decide) t

theorem transfer128 (rem : Outside0) (t : Nat) : Transfer (128*t) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases zero : t=0
    · subst t
      simpa using transfer0
    have pb : Transfer (96*t) := by
      by_cases four : t%4=0
      · let q := 3*(t/4)
        have smaller : q<t := by dsimp [q]; omega
        have eq : 96*t=128*q := by dsimp [q]; omega
        rw [eq]
        exact ih q smaller
      · by_cases odd : t%2=1
        · rw [show 96*t=96+192*(t/2) by omega]
          exact transfer96_192 rem (t/2)
        · rw [show 96*t=192+384*(t/4) by omega]
          exact transfer192mod384 rem (t/4)
    intro hx
    have hb : Converges (X (96*t)) := by
      have reached := (converges_shift (X (128*t)) 2).mpr hx
      rw [(highX t).1] at reached
      exact reached
    exact transport (highYb t) (highYa t) (pb hb)

theorem transferDiv96 (rem : Outside0) (i : Nat) (multiple : 96 ∣ i) : Transfer i := by
  obtain ⟨t,rfl⟩ := multiple
  by_cases four : t%4=0
  · rw [show 96*t=128*(3*(t/4)) by omega]
    exact transfer128 rem (3*(t/4))
  · by_cases odd : t%2=1
    · rw [show 96*t=96+192*(t/2) by omega]
      exact transfer96_192 rem (t/2)
    · rw [show 96*t=192+384*(t/4) by omega]
      exact transfer192mod384 rem (t/4)

end Base0Rank1_128
