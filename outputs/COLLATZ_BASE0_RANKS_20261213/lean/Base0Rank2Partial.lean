import CollatzResidualBase0Rank02

/-! Generated from the twelve pinned partial rank-2 rows by generar.py. -/
namespace Base0Rank2Partial

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768Complete (Removed support32 liftAffine)
open CollatzResidualBase0Inversion95 (Nexo Monks)
open Base0Variable620 (Path)

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def Outside01 : Prop :=
  ∀ i, LowRank i → Eligible0 i → ¬Removed i → i%32≠15 →
    ¬Base0Direct27.Direct i → ¬Nexo i → ¬Monks i →
    ¬(∃ j, i=6+96*j) → i%128≠84 → i%32≠6 → i%8≠6 → i%4≠2 → Transfer i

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

-- Progression 66+96*j, in the order of the input encounters.

theorem r66L0 (j : Nat) :
    Path (X (66+96*j)) 5 (19+27*j) 1 8 "EEEOE" := by
  have book : Path 200 5 19 1 8 "EEEOE" := by unfold Path; decide +kernel
  rw [show X (66+96*j) = 200+288*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r66R0 (j : Nat) :
    Path (X (16+24*j)) 3 (19+27*j) 1 2 "EOE" := by
  have book : Path 50 3 19 1 2 "EOE" := by unfold Path; decide +kernel
  rw [show X (16+24*j) = 50+72*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r66L1 (j : Nat) :
    Path (Y (16+24*j)) 3 (170+243*j) 1 4 "EEO" := by
  have book : Path 452 3 170 1 4 "EEO" := by unfold Path; decide +kernel
  rw [show Y (16+24*j) = 452+648*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r66R1 (j : Nat) :
    Path (X (267+384*j)) 7 (170+243*j) 3 79 "OOEEEEO" := by
  have book : Path 803 7 170 3 79 "OOEEEEO" := by unfold Path; decide +kernel
  rw [show X (267+384*j) = 803+1152*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r66L2 (j : Nat) :
    Path (Y (267+384*j)) 7 (4576+6561*j) 4 179 "OEEOOOE" := by
  have book : Path 7229 7 4576 4 179 "OEEOOOE" := by unfold Path; decide +kernel
  rw [show Y (267+384*j) = 7229+10368*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r66R2 (j : Nat) :
    Path (X (1204+1728*j)) 6 (4576+6561*j) 4 130 "EOOOOE" := by
  have book : Path 3614 6 4576 4 130 "EOOOOE" := by unfold Path; decide +kernel
  rw [show X (1204+1728*j) = 3614+5184*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r66L3 (j : Nat) :
    Path (Y (1204+1728*j)) 6 (1525+2187*j) 1 16 "EEEEOE" := by
  have book : Path 32528 6 1525 1 16 "EEEEOE" := by unfold Path; decide +kernel
  rw [show Y (1204+1728*j) = 32528+46656*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r66R3 (j : Nat) :
    Path (X (17128+24576*j)) 13 (1525+2187*j) 5 6002 "EOEEOOEEEEOOE" := by
  have book : Path 51386 13 1525 5 6002 "EOEEOOEEEEOOE" := by unfold Path; decide +kernel
  rw [show X (17128+24576*j) = 51386+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r66L4 (j : Nat) :
    Path (Y (17128+24576*j)) 13 (4573+6561*j) 4 1460 "EEOOEEEEOOEEE" := by
  have book : Path 462476 13 4573 4 1460 "EEOOEEEEOOEEE" := by unfold Path; decide +kernel
  rw [show Y (17128+24576*j) = 462476+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r66R4 (j : Nat) :
    Path (X (34251+49152*j)) 14 (4573+6561*j) 6 15637 "OOEEEEEOEOOEOE" := by
  have book : Path 102755 14 4573 6 15637 "OOEEEEEOEOOEOE" := by unfold Path; decide +kernel
  rw [show X (34251+49152*j) = 102755+147456*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r66L5 (j : Nat) :
    Path (Y (34251+49152*j)) 14 (123446+177147*j) 7 8225 "OEEOOOOEOEEOEE" := by
  have book : Path 924797 14 123446 7 8225 "OEEOOOOEOEEOEE" := by unfold Path; decide +kernel
  rw [show Y (34251+49152*j) = 924797+1327104*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r66R5 (j : Nat) :
    Path (X (154132+221184*j)) 13 (123446+177147*j) 7 5206 "EOOOOOEOEEOEE" := by
  have book : Path 462398 13 123446 7 5206 "EOOOOOEOEEOEE" := by unfold Path; decide +kernel
  rw [show X (154132+221184*j) = 462398+663552*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r66L6 (j : Nat) :
    Path (Y (154132+221184*j)) 13 (41149+59049*j) 4 4304 "EEEEOOEEEOEOE" := by
  have book : Path 4161584 13 41149 4 4304 "EEEEOOEEEOEOE" := by unfold Path; decide +kernel
  rw [show Y (154132+221184*j) = 4161584+5971968*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r66R6 (j : Nat) :
    Path (X (38532+55296*j)) 11 (41149+59049*j) 6 2210 "EOOOEOEOEOE" := by
  have book : Path 115598 11 41149 6 2210 "EOOOEOEOEOE" := by unfold Path; decide +kernel
  rw [show X (38532+55296*j) = 115598+165888*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r66L7 (j : Nat) :
    Path (Y (38532+55296*j)) 11 (508+729*j) 0 0 "EEEEEEEEEEE" := by
  have book : Path 1040384 11 508 0 0 "EEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (38532+55296*j) = 1040384+1492992*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r66R7 (j : Nat) :
    Path (X (2136+3072*j)) 10 (508+729*j) 4 982 "EOEEEOEOOE" := by
  have book : Path 6410 10 508 4 982 "EOEEEOEOOE" := by unfold Path; decide +kernel
  rw [show X (2136+3072*j) = 6410+9216*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r66L8 (j : Nat) :
    Path (Y (2136+3072*j)) 10 (4564+6561*j) 4 484 "EEOOOEEEOE" := by
  have book : Path 57692 10 4564 4 484 "EEOOOEEEOE" := by unfold Path; decide +kernel
  rw [show Y (2136+3072*j) = 57692+82944*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r66R8 (j : Nat) :
    Path (X (3204+4608*j)) 9 (4564+6561*j) 5 566 "EOOOEOEOE" := by
  have book : Path 9614 9 4564 5 566 "EOOOEOEOE" := by unfold Path; decide +kernel
  rw [show X (3204+4608*j) = 9614+13824*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r66L9 (j : Nat) :
    Path (Y (3204+4608*j)) 9 (169+243*j) 0 0 "EEEEEEEEE" := by
  have book : Path 86528 9 169 0 0 "EEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (3204+4608*j) = 86528+124416*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r66R9 (j : Nat) :
    Path (Y (66+96*j)) 5 (169+243*j) 1 2 "EOEEE" := by
  have book : Path 1802 5 169 1 2 "EOEEE" := by unfold Path; decide +kernel
  rw [show Y (66+96*j) = 1802+2592*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid66_0 (rem : Outside01) (j : Nat) : Transfer (16+24*j) := by
  refine exterior rem ⟨1, 9+12*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=4+6*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid66_1 (rem : Outside01) (j : Nat) : Transfer (267+384*j) := by
  refine exterior rem ⟨0, 269+384*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid66_2 (rem : Outside01) (j : Nat) : Transfer (1204+1728*j) := by
  refine exterior rem ⟨1, 603+864*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=301+432*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid66_3 (rem : Outside01) (j : Nat) : Transfer (17128+24576*j) := by
  refine exterior rem ⟨1, 8565+12288*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=4282+6144*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid66_4 (rem : Outside01) (j : Nat) : Transfer (34251+49152*j) := by
  refine exterior rem ⟨0, 34253+49152*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid66_5 (rem : Outside01) (j : Nat) : Transfer (154132+221184*j) := by
  refine exterior rem ⟨1, 77067+110592*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=38533+55296*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid66_6 (rem : Outside01) (j : Nat) : Transfer (38532+55296*j) := by
  refine exterior rem ⟨1, 19267+27648*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=9633+13824*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid66_7 (rem : Outside01) (j : Nat) : Transfer (2136+3072*j) := by
  refine exterior rem ⟨1, 1069+1536*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=534+768*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid66_8 (rem : Outside01) (j : Nat) : Transfer (3204+4608*j) := by
  refine exterior rem ⟨1, 1603+2304*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=801+1152*j by omega]
    constructor <;> omega
  · intro b eq
    omega

theorem transfer66 (rem : Outside01) (j : Nat) : Transfer (66+96*j) := by
  intro hx
  have h0 := paid66_0 rem j (transport (r66L0 j) (r66R0 j) hx)
  have h1 := paid66_1 rem j (transport (r66L1 j) (r66R1 j) h0)
  have h2 := paid66_2 rem j (transport (r66L2 j) (r66R2 j) h1)
  have h3 := paid66_3 rem j (transport (r66L3 j) (r66R3 j) h2)
  have h4 := paid66_4 rem j (transport (r66L4 j) (r66R4 j) h3)
  have h5 := paid66_5 rem j (transport (r66L5 j) (r66R5 j) h4)
  have h6 := paid66_6 rem j (transport (r66L6 j) (r66R6 j) h5)
  have h7 := paid66_7 rem j (transport (r66L7 j) (r66R7 j) h6)
  have h8 := paid66_8 rem j (transport (r66L8 j) (r66R8 j) h7)
  exact transport (r66L9 j) (r66R9 j) h8

-- Progression 34+192*j, in the order of the input encounters.

theorem r34L0 (j : Nat) :
    Path (X (34+192*j)) 6 (5+27*j) 1 8 "EEEOEE" := by
  have book : Path 104 6 5 1 8 "EEEOEE" := by unfold Path; decide +kernel
  rw [show X (34+192*j) = 104+576*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r34R0 (j : Nat) :
    Path (X (568+3072*j)) 10 (5+27*j) 1 2 "EOEEEEEEEE" := by
  have book : Path 1706 10 5 1 2 "EOEEEEEEEE" := by unfold Path; decide +kernel
  rw [show X (568+3072*j) = 1706+9216*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r34L1 (j : Nat) :
    Path (Y (568+3072*j)) 10 (98414+531441*j) 8 25220 "EEOOOOOOOO" := by
  have book : Path 15356 10 98414 8 25220 "EEOOOOOOOO" := by unfold Path; decide +kernel
  rw [show Y (568+3072*j) = 15356+82944*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r34R1 (j : Nat) :
    Path (X (4549+24576*j)) 13 (98414+531441*j) 10 247687 "OEOEEOOOOOOOO" := by
  have book : Path 13649 13 98414 10 247687 "OEOEEOOOOOOOO" := by unfold Path; decide +kernel
  rw [show X (4549+24576*j) = 13649+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r34L2 (j : Nat) :
    Path (Y (4549+24576*j)) 13 (295163+1594323*j) 9 56527 "OOEOOOEEEOOOO" := by
  have book : Path 122843 13 295163 9 56527 "OOEOOOEEEOOOO" := by unfold Path; decide +kernel
  rw [show Y (4549+24576*j) = 122843+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r34R2 (j : Nat) :
    Path (X (491380+2654208*j)) 15 (295163+1594323*j) 8 55522 "EOOOOEOEOEEEEOO" := by
  have book : Path 1474142 15 295163 8 55522 "EOOOOEOEOEEEEOO" := by unfold Path; decide +kernel
  rw [show X (491380+2654208*j) = 1474142+7962624*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r34L3 (j : Nat) :
    Path (Y (491380+2654208*j)) 15 (3644+19683*j) 2 1072 "EEEEOEEEEEOEEEE" := by
  have book : Path 13267280 15 3644 2 1072 "EEEEOEEEEEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (491380+2654208*j) = 13267280+71663616*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r34R3 (j : Nat) :
    Path (X (283+1536*j)) 9 (3644+19683*j) 7 4591 "OOEEOOOOO" := by
  have book : Path 851 9 3644 7 4591 "OOEEOOOOO" := by unfold Path; decide +kernel
  rw [show X (283+1536*j) = 851+4608*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r34L4 (j : Nat) :
    Path (Y (283+1536*j)) 9 (3638+19683*j) 5 1033 "OEEOEOOEO" := by
  have book : Path 7661 9 3638 5 1033 "OEEOEOOEO" := by unfold Path; decide +kernel
  rw [show Y (283+1536*j) = 7661+41472*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r34R4 (j : Nat) :
    Path (X (4539+24576*j)) 13 (3638+19683*j) 7 17743 "OOEEOEEOEOOEO" := by
  have book : Path 13619 13 3638 7 17743 "OOEEOEEOEOOEO" := by unfold Path; decide +kernel
  rw [show X (4539+24576*j) = 13619+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r34L5 (j : Nat) :
    Path (Y (4539+24576*j)) 13 (404+2187*j) 3 97 "OEEOEEOEEEEEE" := by
  have book : Path 122573 13 404 3 97 "OEEOEEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (4539+24576*j) = 122573+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r34R5 (j : Nat) :
    Path (X (9049+49152*j)) 14 (404+2187*j) 5 21929 "OEEOEEEOEEEEOO" := by
  have book : Path 27149 14 404 5 21929 "OEEOEEEOEEEEOO" := by unfold Path; decide +kernel
  rw [show X (9049+49152*j) = 27149+147456*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r34L6 (j : Nat) :
    Path (Y (9049+49152*j)) 14 (1208+6561*j) 4 89 "OOOEEOEEEEEEEE" := by
  have book : Path 244343 14 1208 4 89 "OOOEEOEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (9049+49152*j) = 244343+1327104*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r34R6 (j : Nat) :
    Path (X (211+1152*j)) 7 (1208+6561*j) 5 319 "OOEOOEO" := by
  have book : Path 635 7 1208 5 319 "OOEOOEO" := by unfold Path; decide +kernel
  rw [show X (211+1152*j) = 635+3456*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r34L7 (j : Nat) :
    Path (Y (211+1152*j)) 7 (134+729*j) 1 1 "OEEEEEE" := by
  have book : Path 5717 7 134 1 1 "OEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (211+1152*j) = 5717+31104*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r34R7 (j : Nat) :
    Path (X (139+768*j)) 8 (134+729*j) 4 365 "OOEEEEOO" := by
  have book : Path 419 8 134 4 365 "OOEEEEOO" := by unfold Path; decide +kernel
  rw [show X (139+768*j) = 419+2304*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r34L8 (j : Nat) :
    Path (Y (139+768*j)) 8 (3584+19683*j) 5 665 "OEEOOOEO" := by
  have book : Path 3773 8 3584 5 665 "OEEOOOEO" := by unfold Path; decide +kernel
  rw [show Y (139+768*j) = 3773+20736*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r34R8 (j : Nat) :
    Path (X (628+3456*j)) 7 (3584+19683*j) 5 454 "EOOOOEO" := by
  have book : Path 1886 7 3584 5 454 "EOOOOEO" := by unfold Path; decide +kernel
  rw [show X (628+3456*j) = 1886+10368*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r34L9 (j : Nat) :
    Path (Y (628+3456*j)) 7 (398+2187*j) 1 16 "EEEEOEE" := by
  have book : Path 16976 7 398 1 16 "EEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (628+3456*j) = 16976+93312*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r34R9 (j : Nat) :
    Path (X (556+3072*j)) 10 (398+2187*j) 5 1742 "EOOEEEOOEO" := by
  have book : Path 1670 10 398 5 1742 "EOOEEEOOEO" := by unfold Path; decide +kernel
  rw [show X (556+3072*j) = 1670+9216*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r34L10 (j : Nat) :
    Path (Y (556+3072*j)) 10 (1190+6561*j) 4 968 "EEEOOOEEEO" := by
  have book : Path 15032 10 1190 4 968 "EEEOOOEEEO" := by unfold Path; decide +kernel
  rw [show Y (556+3072*j) = 15032+82944*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r34R10 (j : Nat) :
    Path (X (8904+49152*j)) 14 (1190+6561*j) 6 22454 "EOEEOEOEEOEOEO" := by
  have book : Path 26714 14 1190 6 22454 "EOEEOEOEEOEOEO" := by unfold Path; decide +kernel
  rw [show X (8904+49152*j) = 26714+147456*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r34L11 (j : Nat) :
    Path (Y (8904+49152*j)) 14 (32096+177147*j) 7 44828 "EEOOEOEEEOOOEO" := by
  have book : Path 240428 14 32096 7 44828 "EEOOEOEEEOOOEO" := by unfold Path; decide +kernel
  rw [show Y (8904+49152*j) = 240428+1327104*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r34R11 (j : Nat) :
    Path (X (8452+46656*j)) 6 (32096+177147*j) 4 146 "EOOOEO" := by
  have book : Path 25358 6 32096 4 146 "EOOOEO" := by unfold Path; decide +kernel
  rw [show X (8452+46656*j) = 25358+139968*j by unfold X; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r34L12 (j : Nat) :
    Path (Y (8452+46656*j)) 6 (3566+19683*j) 0 0 "EEEEEE" := by
  have book : Path 228224 6 3566 0 0 "EEEEEE" := by unfold Path; decide +kernel
  rw [show Y (8452+46656*j) = 228224+1259712*j by unfold Y; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem r34R12 (j : Nat) :
    Path (X (1668+9216*j)) 10 (3566+19683*j) 6 2210 "EOOOEOEOEO" := by
  have book : Path 5006 10 3566 6 2210 "EOOOEOEOEO" := by unfold Path; decide +kernel
  rw [show X (1668+9216*j) = 5006+27648*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r34L13 (j : Nat) :
    Path (Y (1668+9216*j)) 10 (44+243*j) 0 0 "EEEEEEEEEE" := by
  have book : Path 45056 10 44 0 0 "EEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (1668+9216*j) = 45056+248832*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r34R13 (j : Nat) :
    Path (Y (34+192*j)) 6 (44+243*j) 1 2 "EOEEEE" := by
  have book : Path 938 6 44 1 2 "EOEEEE" := by unfold Path; decide +kernel
  rw [show Y (34+192*j) = 938+5184*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid34_0 (rem : Outside01) (j : Nat) : Transfer (568+3072*j) := by
  refine exterior rem ⟨1, 285+1536*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=142+768*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid34_1 (rem : Outside01) (j : Nat) : Transfer (4549+24576*j) := by
  refine exterior rem ⟨0, 4551+24576*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=1137+6144*j by omega]
    omega

private theorem paid34_2 (rem : Outside01) (j : Nat) : Transfer (491380+2654208*j) := by
  refine exterior rem ⟨1, 245691+1327104*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=122845+663552*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid34_3 (rem : Outside01) (j : Nat) : Transfer (283+1536*j) := by
  refine exterior rem ⟨0, 285+1536*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid34_4 (rem : Outside01) (j : Nat) : Transfer (4539+24576*j) := by
  refine exterior rem ⟨0, 4541+24576*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid34_5 (rem : Outside01) (j : Nat) : Transfer (9049+49152*j) := by
  refine exterior rem ⟨0, 9051+49152*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=2262+12288*j by omega]
    omega

private theorem paid34_6 (rem : Outside01) (j : Nat) : Transfer (211+1152*j) := by
  refine exterior rem ⟨0, 213+1152*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid34_7 (rem : Outside01) (j : Nat) : Transfer (139+768*j) := by
  refine exterior rem ⟨0, 141+768*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid34_8 (rem : Outside01) (j : Nat) : Transfer (628+3456*j) := by
  refine exterior rem ⟨1, 315+1728*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=157+864*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid34_9 (rem : Outside01) (j : Nat) : Transfer (556+3072*j) := by
  refine exterior rem ⟨1, 279+1536*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=139+768*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid34_10 (rem : Outside01) (j : Nat) : Transfer (8904+49152*j) := by
  refine exterior rem ⟨1, 4453+24576*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=2226+12288*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid34_11 (rem : Outside01) (j : Nat) : Transfer (8452+46656*j) := by
  refine exterior rem ⟨1, 4227+23328*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=2113+11664*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid34_12 (rem : Outside01) (j : Nat) : Transfer (1668+9216*j) := by
  refine exterior rem ⟨1, 835+4608*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=417+2304*j by omega]
    constructor <;> omega
  · intro b eq
    omega

theorem transfer34 (rem : Outside01) (j : Nat) : Transfer (34+192*j) := by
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
  exact transport (r34L13 j) (r34R13 j) h12

-- Progression 58+288*j, in the order of the input encounters.

theorem r58L0 (j : Nat) :
    Path (X (58+288*j)) 5 (17+81*j) 1 16 "EEEEO" := by
  have book : Path 176 5 17 1 16 "EEEEO" := by unfold Path; decide +kernel
  rw [show X (58+288*j) = 176+864*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r58R0 (j : Nat) :
    Path (X (160+768*j)) 8 (17+81*j) 2 14 "EOEOEEEE" := by
  have book : Path 482 8 17 2 14 "EOEOEEEE" := by unfold Path; decide +kernel
  rw [show X (160+768*j) = 482+2304*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r58L1 (j : Nat) :
    Path (Y (160+768*j)) 8 (1376+6561*j) 4 716 "EEOEEOOO" := by
  have book : Path 4340 8 1376 4 716 "EEOEEOOO" := by unfold Path; decide +kernel
  rw [show Y (160+768*j) = 4340+20736*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r58R1 (j : Nat) :
    Path (X (3861+18432*j)) 11 (1376+6561*j) 5 2893 "OEOEOEEEEOO" := by
  have book : Path 11585 11 1376 5 2893 "OEOEOEEEEOO" := by unfold Path; decide +kernel
  rw [show X (3861+18432*j) = 11585+55296*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r58L2 (j : Nat) :
    Path (Y (3861+18432*j)) 11 (4124+19683*j) 4 325 "OOEOEEEEOEE" := by
  have book : Path 104267 11 4124 4 325 "OOEOEEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (3861+18432*j) = 104267+497664*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r58R2 (j : Nat) :
    Path (X (723+3456*j)) 7 (4124+19683*j) 5 319 "OOEOOEO" := by
  have book : Path 2171 7 4124 5 319 "OOEOOEO" := by unfold Path; decide +kernel
  rw [show X (723+3456*j) = 2171+10368*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r58L3 (j : Nat) :
    Path (Y (723+3456*j)) 7 (458+2187*j) 1 1 "OEEEEEE" := by
  have book : Path 19541 7 458 1 1 "OEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (723+3456*j) = 19541+93312*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r58R3 (j : Nat) :
    Path (X (360+1728*j)) 6 (458+2187*j) 3 98 "EOEEOO" := by
  have book : Path 1082 6 458 3 98 "EOEEOO" := by unfold Path; decide +kernel
  rw [show X (360+1728*j) = 1082+5184*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r58L4 (j : Nat) :
    Path (Y (360+1728*j)) 6 (1370+6561*j) 2 20 "EEOOEE" := by
  have book : Path 9740 6 1370 2 20 "EEOOEE" := by unfold Path; decide +kernel
  rw [show Y (360+1728*j) = 9740+46656*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r58R4 (j : Nat) :
    Path (X (960+4608*j)) 9 (1370+6561*j) 5 1114 "EOEOEOOEO" := by
  have book : Path 2882 9 1370 5 1114 "EOEOEOOEO" := by unfold Path; decide +kernel
  rw [show X (960+4608*j) = 2882+13824*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r58L5 (j : Nat) :
    Path (Y (960+4608*j)) 9 (152+729*j) 1 4 "EEOEEEEEE" := by
  have book : Path 25940 9 152 1 4 "EEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (960+4608*j) = 25940+124416*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r58R5 (j : Nat) :
    Path (X (19+96*j)) 5 (152+729*j) 4 85 "OOEOO" := by
  have book : Path 59 5 152 4 85 "OOEOO" := by unfold Path; decide +kernel
  rw [show X (19+96*j) = 59+288*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r58L6 (j : Nat) :
    Path (Y (19+96*j)) 5 (50+243*j) 1 1 "OEEEE" := by
  have book : Path 533 5 50 1 1 "OEEEE" := by unfold Path; decide +kernel
  rw [show Y (19+96*j) = 533+2592*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r58R6 (j : Nat) :
    Path (X (472+2304*j)) 8 (50+243*j) 2 38 "EOEEEOEE" := by
  have book : Path 1418 8 50 2 38 "EOEEEOEE" := by unfold Path; decide +kernel
  rw [show X (472+2304*j) = 1418+6912*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r58L7 (j : Nat) :
    Path (Y (472+2304*j)) 8 (4040+19683*j) 4 356 "EEOOOEEO" := by
  have book : Path 12764 8 4040 4 356 "EEOOOEEO" := by unfold Path; decide +kernel
  rw [show Y (472+2304*j) = 12764+62208*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r58R7 (j : Nat) :
    Path (X (708+3456*j)) 7 (4040+19683*j) 5 502 "EOOOEOO" := by
  have book : Path 2126 7 4040 5 502 "EOOOEOO" := by unfold Path; decide +kernel
  rw [show X (708+3456*j) = 2126+10368*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r58L8 (j : Nat) :
    Path (Y (708+3456*j)) 7 (449+2187*j) 1 64 "EEEEEEO" := by
  have book : Path 19136 7 449 1 64 "EEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (708+3456*j) = 19136+93312*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r58R8 (j : Nat) :
    Path (X (313+1536*j)) 9 (449+2187*j) 5 1225 "OEEOEOEOO" := by
  have book : Path 941 9 449 5 1225 "OEEOEOEOO" := by unfold Path; decide +kernel
  rw [show X (313+1536*j) = 941+4608*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r58L9 (j : Nat) :
    Path (Y (313+1536*j)) 9 (4022+19683*j) 5 811 "OOOEEEEOO" := by
  have book : Path 8471 9 4022 5 811 "OOOEEEEOO" := by unfold Path; decide +kernel
  rw [show Y (313+1536*j) = 8471+41472*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r58R9 (j : Nat) :
    Path (X (7528+36864*j)) 12 (4022+19683*j) 6 8918 "EOEEOOEOEEOO" := by
  have book : Path 22586 12 4022 6 8918 "EOEEOOEOEEOO" := by unfold Path; decide +kernel
  rw [show X (7528+36864*j) = 22586+110592*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r58L10 (j : Nat) :
    Path (Y (7528+36864*j)) 12 (1340+6561*j) 3 188 "EEOOEEEOEEEE" := by
  have book : Path 203276 12 1340 3 188 "EEOOEEEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (7528+36864*j) = 203276+995328*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r58R10 (j : Nat) :
    Path (Y (58+288*j)) 5 (1340+6561*j) 3 58 "EOEOO" := by
  have book : Path 1586 5 1340 3 58 "EOEOO" := by unfold Path; decide +kernel
  rw [show Y (58+288*j) = 1586+7776*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid58_0 (rem : Outside01) (j : Nat) : Transfer (160+768*j) := by
  refine exterior rem ⟨1, 81+384*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=40+192*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid58_1 (rem : Outside01) (j : Nat) : Transfer (3861+18432*j) := by
  refine exterior rem ⟨0, 3863+18432*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=965+4608*j by omega]
    omega

private theorem paid58_2 (rem : Outside01) (j : Nat) : Transfer (723+3456*j) := by
  refine exterior rem ⟨0, 725+3456*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid58_3 (rem : Outside01) (j : Nat) : Transfer (360+1728*j) := by
  refine exterior rem ⟨1, 181+864*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=90+432*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid58_4 (rem : Outside01) (j : Nat) : Transfer (960+4608*j) := by
  refine exterior rem ⟨1, 481+2304*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=240+1152*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid58_5 (rem : Outside01) (j : Nat) : Transfer (19+96*j) := by
  refine exterior rem ⟨0, 21+96*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid58_6 (rem : Outside01) (j : Nat) : Transfer (472+2304*j) := by
  refine exterior rem ⟨1, 237+1152*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=118+576*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid58_7 (rem : Outside01) (j : Nat) : Transfer (708+3456*j) := by
  refine exterior rem ⟨1, 355+1728*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=177+864*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid58_8 (rem : Outside01) (j : Nat) : Transfer (313+1536*j) := by
  refine exterior rem ⟨0, 315+1536*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=78+384*j by omega]
    omega

private theorem paid58_9 (rem : Outside01) (j : Nat) : Transfer (7528+36864*j) := by
  refine exterior rem ⟨1, 3765+18432*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1882+9216*j by omega]
    constructor <;> omega
  · intro b eq
    omega

theorem transfer58 (rem : Outside01) (j : Nat) : Transfer (58+288*j) := by
  intro hx
  have h0 := paid58_0 rem j (transport (r58L0 j) (r58R0 j) hx)
  have h1 := paid58_1 rem j (transport (r58L1 j) (r58R1 j) h0)
  have h2 := paid58_2 rem j (transport (r58L2 j) (r58R2 j) h1)
  have h3 := paid58_3 rem j (transport (r58L3 j) (r58R3 j) h2)
  have h4 := paid58_4 rem j (transport (r58L4 j) (r58R4 j) h3)
  have h5 := paid58_5 rem j (transport (r58L5 j) (r58R5 j) h4)
  have h6 := paid58_6 rem j (transport (r58L6 j) (r58R6 j) h5)
  have h7 := paid58_7 rem j (transport (r58L7 j) (r58R7 j) h6)
  have h8 := paid58_8 rem j (transport (r58L8 j) (r58R8 j) h7)
  have h9 := paid58_9 rem j (transport (r58L9 j) (r58R9 j) h8)
  exact transport (r58L10 j) (r58R10 j) h9

-- Progression 154+288*j, in the order of the input encounters.

theorem r154L0 (j : Nat) :
    Path (X (154+288*j)) 5 (44+81*j) 1 16 "EEEEO" := by
  have book : Path 464 5 44 1 16 "EEEEO" := by unfold Path; decide +kernel
  rw [show X (154+288*j) = 464+864*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r154R0 (j : Nat) :
    Path (X (312+576*j)) 6 (44+81*j) 1 2 "EOEEEE" := by
  have book : Path 938 6 44 1 2 "EOEEEE" := by unfold Path; decide +kernel
  rw [show X (312+576*j) = 938+1728*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r154L1 (j : Nat) :
    Path (Y (312+576*j)) 6 (10691+19683*j) 4 260 "EEOOOO" := by
  have book : Path 8444 6 10691 4 260 "EEOOOO" := by unfold Path; decide +kernel
  rw [show Y (312+576*j) = 8444+15552*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r154R1 (j : Nat) :
    Path (X (960984+1769472*j)) 16 (10691+19683*j) 5 87554 "EOEEEOEEEOEEEEOO" := by
  have book : Path 2882954 16 10691 5 87554 "EOEEEOEEEOEEEEOO" := by unfold Path; decide +kernel
  rw [show X (960984+1769472*j) = 2882954+5308416*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r154L2 (j : Nat) :
    Path (Y (960984+1769472*j)) 16 (32069+59049*j) 4 356 "EEOOOEEOEEEEEEEE" := by
  have book : Path 25946588 16 32069 4 356 "EEOOOEEOEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (960984+1769472*j) = 25946588+47775744*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r154R2 (j : Nat) :
    Path (X (80076+147456*j)) 14 (32069+59049*j) 7 35486 "EOOEEOEEOEOOEO" := by
  have book : Path 240230 14 32069 7 35486 "EOOEEOEEOEOOEO" := by unfold Path; decide +kernel
  rw [show X (80076+147456*j) = 240230+442368*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r154L3 (j : Nat) :
    Path (Y (80076+147456*j)) 14 (3563+6561*j) 3 248 "EEEOOEEOEEEEEE" := by
  have book : Path 2162072 14 3563 3 248 "EEEOOEEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (80076+147456*j) = 2162072+3981312*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r154R3 (j : Nat) :
    Path (X (832+1536*j)) 9 (3563+6561*j) 6 3214 "EOEOEOOOO" := by
  have book : Path 2498 9 3563 6 3214 "EOEOEOOOO" := by unfold Path; decide +kernel
  rw [show X (832+1536*j) = 2498+4608*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r154L4 (j : Nat) :
    Path (Y (832+1536*j)) 9 (1187+2187*j) 3 676 "EEOEEEEOO" := by
  have book : Path 22484 9 1187 3 676 "EEOEEEEOO" := by unfold Path; decide +kernel
  rw [show Y (832+1536*j) = 22484+41472*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r154R4 (j : Nat) :
    Path (X (936+1728*j)) 6 (1187+2187*j) 3 98 "EOEEOO" := by
  have book : Path 2810 6 1187 3 98 "EOEEOO" := by unfold Path; decide +kernel
  rw [show X (936+1728*j) = 2810+5184*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r154L5 (j : Nat) :
    Path (Y (936+1728*j)) 6 (3557+6561*j) 2 20 "EEOOEE" := by
  have book : Path 25292 6 3557 2 20 "EEOOEE" := by unfold Path; decide +kernel
  rw [show Y (936+1728*j) = 25292+46656*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r154R5 (j : Nat) :
    Path (X (2496+4608*j)) 9 (3557+6561*j) 5 1114 "EOEOEOOEO" := by
  have book : Path 7490 9 3557 5 1114 "EOEOEOOEO" := by unfold Path; decide +kernel
  rw [show X (2496+4608*j) = 7490+13824*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r154L6 (j : Nat) :
    Path (Y (2496+4608*j)) 9 (395+729*j) 1 4 "EEOEEEEEE" := by
  have book : Path 67412 9 395 1 4 "EEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (2496+4608*j) = 67412+124416*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r154R6 (j : Nat) :
    Path (X (51+96*j)) 5 (395+729*j) 4 85 "OOEOO" := by
  have book : Path 155 5 395 4 85 "OOEOO" := by unfold Path; decide +kernel
  rw [show X (51+96*j) = 155+288*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r154L7 (j : Nat) :
    Path (Y (51+96*j)) 5 (131+243*j) 1 1 "OEEEE" := by
  have book : Path 1397 5 131 1 1 "OEEEE" := by unfold Path; decide +kernel
  rw [show Y (51+96*j) = 1397+2592*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r154R7 (j : Nat) :
    Path (X (1240+2304*j)) 8 (131+243*j) 2 38 "EOEEEOEE" := by
  have book : Path 3722 8 131 2 38 "EOEEEOEE" := by unfold Path; decide +kernel
  rw [show X (1240+2304*j) = 3722+6912*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r154L8 (j : Nat) :
    Path (Y (1240+2304*j)) 8 (10601+19683*j) 4 356 "EEOOOEEO" := by
  have book : Path 33500 8 10601 4 356 "EEOOOEEO" := by unfold Path; decide +kernel
  rw [show Y (1240+2304*j) = 33500+62208*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r154R8 (j : Nat) :
    Path (X (1860+3456*j)) 7 (10601+19683*j) 5 502 "EOOOEOO" := by
  have book : Path 5582 7 10601 5 502 "EOOOEOO" := by unfold Path; decide +kernel
  rw [show X (1860+3456*j) = 5582+10368*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r154L9 (j : Nat) :
    Path (Y (1860+3456*j)) 7 (1178+2187*j) 1 64 "EEEEEEO" := by
  have book : Path 50240 7 1178 1 64 "EEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (1860+3456*j) = 50240+93312*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r154R9 (j : Nat) :
    Path (X (825+1536*j)) 9 (1178+2187*j) 5 1225 "OEEOEOEOO" := by
  have book : Path 2477 9 1178 5 1225 "OEEOEOEOO" := by unfold Path; decide +kernel
  rw [show X (825+1536*j) = 2477+4608*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r154L10 (j : Nat) :
    Path (Y (825+1536*j)) 9 (10583+19683*j) 5 811 "OOOEEEEOO" := by
  have book : Path 22295 9 10583 5 811 "OOOEEEEOO" := by unfold Path; decide +kernel
  rw [show Y (825+1536*j) = 22295+41472*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r154R10 (j : Nat) :
    Path (X (19816+36864*j)) 12 (10583+19683*j) 6 8918 "EOEEOOEOEEOO" := by
  have book : Path 59450 12 10583 6 8918 "EOEEOOEOEEOO" := by unfold Path; decide +kernel
  rw [show X (19816+36864*j) = 59450+110592*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r154L11 (j : Nat) :
    Path (Y (19816+36864*j)) 12 (3527+6561*j) 3 188 "EEOOEEEOEEEE" := by
  have book : Path 535052 12 3527 3 188 "EEOOEEEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (19816+36864*j) = 535052+995328*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r154R11 (j : Nat) :
    Path (Y (154+288*j)) 5 (3527+6561*j) 3 58 "EOEOO" := by
  have book : Path 4178 5 3527 3 58 "EOEOO" := by unfold Path; decide +kernel
  rw [show Y (154+288*j) = 4178+7776*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid154_0 (rem : Outside01) (j : Nat) : Transfer (312+576*j) := by
  refine exterior rem ⟨1, 157+288*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=78+144*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid154_1 (rem : Outside01) (j : Nat) : Transfer (960984+1769472*j) := by
  refine exterior rem ⟨1, 480493+884736*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=240246+442368*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid154_2 (rem : Outside01) (j : Nat) : Transfer (80076+147456*j) := by
  refine exterior rem ⟨1, 40039+73728*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=20019+36864*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid154_3 (rem : Outside01) (j : Nat) : Transfer (832+1536*j) := by
  refine exterior rem ⟨1, 417+768*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=208+384*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid154_4 (rem : Outside01) (j : Nat) : Transfer (936+1728*j) := by
  refine exterior rem ⟨1, 469+864*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=234+432*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid154_5 (rem : Outside01) (j : Nat) : Transfer (2496+4608*j) := by
  refine exterior rem ⟨1, 1249+2304*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=624+1152*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid154_6 (rem : Outside01) (j : Nat) : Transfer (51+96*j) := by
  refine exterior rem ⟨0, 53+96*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid154_7 (rem : Outside01) (j : Nat) : Transfer (1240+2304*j) := by
  refine exterior rem ⟨1, 621+1152*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=310+576*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid154_8 (rem : Outside01) (j : Nat) : Transfer (1860+3456*j) := by
  refine exterior rem ⟨1, 931+1728*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=465+864*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid154_9 (rem : Outside01) (j : Nat) : Transfer (825+1536*j) := by
  refine exterior rem ⟨0, 827+1536*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=206+384*j by omega]
    omega

private theorem paid154_10 (rem : Outside01) (j : Nat) : Transfer (19816+36864*j) := by
  refine exterior rem ⟨1, 9909+18432*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=4954+9216*j by omega]
    constructor <;> omega
  · intro b eq
    omega

theorem transfer154 (rem : Outside01) (j : Nat) : Transfer (154+288*j) := by
  intro hx
  have h0 := paid154_0 rem j (transport (r154L0 j) (r154R0 j) hx)
  have h1 := paid154_1 rem j (transport (r154L1 j) (r154R1 j) h0)
  have h2 := paid154_2 rem j (transport (r154L2 j) (r154R2 j) h1)
  have h3 := paid154_3 rem j (transport (r154L3 j) (r154R3 j) h2)
  have h4 := paid154_4 rem j (transport (r154L4 j) (r154R4 j) h3)
  have h5 := paid154_5 rem j (transport (r154L5 j) (r154R5 j) h4)
  have h6 := paid154_6 rem j (transport (r154L6 j) (r154R6 j) h5)
  have h7 := paid154_7 rem j (transport (r154L7 j) (r154R7 j) h6)
  have h8 := paid154_8 rem j (transport (r154L8 j) (r154R8 j) h7)
  have h9 := paid154_9 rem j (transport (r154L9 j) (r154R9 j) h8)
  have h10 := paid154_10 rem j (transport (r154L10 j) (r154R10 j) h9)
  exact transport (r154L11 j) (r154R11 j) h10

-- Progression 250+288*j, in the order of the input encounters.

theorem r250L0 (j : Nat) :
    Path (X (250+288*j)) 5 (71+81*j) 1 16 "EEEEO" := by
  have book : Path 752 5 71 1 16 "EEEEO" := by unfold Path; decide +kernel
  rw [show X (250+288*j) = 752+864*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r250R0 (j : Nat) :
    Path (X (672+768*j)) 8 (71+81*j) 2 14 "EOEOEEEE" := by
  have book : Path 2018 8 71 2 14 "EOEOEEEE" := by unfold Path; decide +kernel
  rw [show X (672+768*j) = 2018+2304*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r250L1 (j : Nat) :
    Path (Y (672+768*j)) 8 (5750+6561*j) 4 716 "EEOEEOOO" := by
  have book : Path 18164 8 5750 4 716 "EEOEEOOO" := by unfold Path; decide +kernel
  rw [show Y (672+768*j) = 18164+20736*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r250R1 (j : Nat) :
    Path (X (1344+1536*j)) 9 (5750+6561*j) 6 3214 "EOEOEOOOO" := by
  have book : Path 4034 9 5750 6 3214 "EOEOEOOOO" := by unfold Path; decide +kernel
  rw [show X (1344+1536*j) = 4034+4608*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r250L2 (j : Nat) :
    Path (Y (1344+1536*j)) 9 (1916+2187*j) 3 676 "EEOEEEEOO" := by
  have book : Path 36308 9 1916 3 676 "EEOEEEEOO" := by unfold Path; decide +kernel
  rw [show Y (1344+1536*j) = 36308+41472*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r250R2 (j : Nat) :
    Path (X (1512+1728*j)) 6 (1916+2187*j) 3 98 "EOEEOO" := by
  have book : Path 4538 6 1916 3 98 "EOEEOO" := by unfold Path; decide +kernel
  rw [show X (1512+1728*j) = 4538+5184*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r250L3 (j : Nat) :
    Path (Y (1512+1728*j)) 6 (5744+6561*j) 2 20 "EEOOEE" := by
  have book : Path 40844 6 5744 2 20 "EEOOEE" := by unfold Path; decide +kernel
  rw [show Y (1512+1728*j) = 40844+46656*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r250R3 (j : Nat) :
    Path (X (4032+4608*j)) 9 (5744+6561*j) 5 1114 "EOEOEOOEO" := by
  have book : Path 12098 9 5744 5 1114 "EOEOEOOEO" := by unfold Path; decide +kernel
  rw [show X (4032+4608*j) = 12098+13824*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r250L4 (j : Nat) :
    Path (Y (4032+4608*j)) 9 (638+729*j) 1 4 "EEOEEEEEE" := by
  have book : Path 108884 9 638 1 4 "EEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (4032+4608*j) = 108884+124416*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r250R4 (j : Nat) :
    Path (X (2680+3072*j)) 10 (638+729*j) 4 1910 "EOEEEEOEOO" := by
  have book : Path 8042 10 638 4 1910 "EOEEEEOEOO" := by unfold Path; decide +kernel
  rw [show X (2680+3072*j) = 8042+9216*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r250L5 (j : Nat) :
    Path (Y (2680+3072*j)) 10 (17177+19683*j) 5 908 "EEOOOOEOEE" := by
  have book : Path 72380 10 17177 5 908 "EEOOOOEOEE" := by unfold Path; decide +kernel
  rw [show Y (2680+3072*j) = 72380+82944*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r250R5 (j : Nat) :
    Path (X (21445+24576*j)) 13 (17177+19683*j) 7 8965 "OEOEEOOOOEOEE" := by
  have book : Path 64337 13 17177 7 8965 "OEOEEOOOOEOEE" := by unfold Path; decide +kernel
  rw [show X (21445+24576*j) = 64337+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r250L6 (j : Nat) :
    Path (Y (21445+24576*j)) 13 (17176+19683*j) 5 287 "OOEOOOEEEEEEE" := by
  have book : Path 579035 13 17176 5 287 "OOEOOOEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (21445+24576*j) = 579035+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r250R6 (j : Nat) :
    Path (X (16083+18432*j)) 11 (17176+19683*j) 6 1469 "OOEOOEOEEOE" := by
  have book : Path 48251 11 17176 6 1469 "OOEOOEOEEOE" := by unfold Path; decide +kernel
  rw [show X (16083+18432*j) = 48251+55296*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r250L7 (j : Nat) :
    Path (Y (16083+18432*j)) 11 (5726+6561*j) 3 1801 "OEEEEEEEOEO" := by
  have book : Path 434261 11 5726 3 1801 "OEEEEEEEOEO" := by unfold Path; decide +kernel
  rw [show Y (16083+18432*j) = 434261+497664*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r250R7 (j : Nat) :
    Path (X (8040+9216*j)) 10 (5726+6561*j) 5 1778 "EOEEOOEOEO" := by
  have book : Path 24122 10 5726 5 1778 "EOEEOOEOEO" := by unfold Path; decide +kernel
  rw [show X (8040+9216*j) = 24122+27648*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r250L8 (j : Nat) :
    Path (Y (8040+9216*j)) 10 (17174+19683*j) 4 1076 "EEOOEEEOEO" := by
  have book : Path 217100 10 17174 4 1076 "EEOOEEEOEO" := by unfold Path; decide +kernel
  rw [show Y (8040+9216*j) = 217100+248832*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r250R8 (j : Nat) :
    Path (X (24121+27648*j)) 10 (17174+19683*j) 5 1481 "OEEOEOEOEO" := by
  have book : Path 72365 10 17174 5 1481 "OEEOEOEOEO" := by unfold Path; decide +kernel
  rw [show X (24121+27648*j) = 72365+82944*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r250L9 (j : Nat) :
    Path (Y (24121+27648*j)) 10 (51518+59049*j) 4 185 "OOOEEEEOEE" := by
  have book : Path 651287 10 51518 4 185 "OOOEEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (24121+27648*j) = 651287+746496*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r250R9 (j : Nat) :
    Path (X (36181+41472*j)) 9 (51518+59049*j) 5 781 "OEOEOEOEO" := by
  have book : Path 108545 9 51518 5 781 "OEOEOEOEO" := by unfold Path; decide +kernel
  rw [show X (36181+41472*j) = 108545+124416*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r250L10 (j : Nat) :
    Path (Y (36181+41472*j)) 9 (154550+177147*j) 4 133 "OOEOEEOEE" := by
  have book : Path 976907 9 154550 4 133 "OOEOEEOEE" := by unfold Path; decide +kernel
  rw [show Y (36181+41472*j) = 976907+1119744*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r250R10 (j : Nat) :
    Path (X (128644+147456*j)) 14 (154550+177147*j) 8 34226 "EOOOEOEOEOEOEO" := by
  have book : Path 385934 14 154550 8 34226 "EOOOEOEOEOEOEO" := by unfold Path; decide +kernel
  rw [show X (128644+147456*j) = 385934+442368*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r250L11 (j : Nat) :
    Path (Y (128644+147456*j)) 14 (212+243*j) 0 0 "EEEEEEEEEEEEEE" := by
  have book : Path 3473408 14 212 0 0 "EEEEEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (128644+147456*j) = 3473408+3981312*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r250R11 (j : Nat) :
    Path (X (2008+2304*j)) 8 (212+243*j) 2 38 "EOEEEOEE" := by
  have book : Path 6026 8 212 2 38 "EOEEEOEE" := by unfold Path; decide +kernel
  rw [show X (2008+2304*j) = 6026+6912*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r250L12 (j : Nat) :
    Path (Y (2008+2304*j)) 8 (17162+19683*j) 4 356 "EEOOOEEO" := by
  have book : Path 54236 8 17162 4 356 "EEOOOEEO" := by unfold Path; decide +kernel
  rw [show Y (2008+2304*j) = 54236+62208*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r250R12 (j : Nat) :
    Path (X (3012+3456*j)) 7 (17162+19683*j) 5 502 "EOOOEOO" := by
  have book : Path 9038 7 17162 5 502 "EOOOEOO" := by unfold Path; decide +kernel
  rw [show X (3012+3456*j) = 9038+10368*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r250L13 (j : Nat) :
    Path (Y (3012+3456*j)) 7 (1907+2187*j) 1 64 "EEEEEEO" := by
  have book : Path 81344 7 1907 1 64 "EEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (3012+3456*j) = 81344+93312*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r250R13 (j : Nat) :
    Path (X (501+576*j)) 6 (1907+2187*j) 4 143 "OEOEOO" := by
  have book : Path 1505 6 1907 4 143 "OEOEOO" := by unfold Path; decide +kernel
  rw [show X (501+576*j) = 1505+1728*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r250L14 (j : Nat) :
    Path (Y (501+576*j)) 6 (17147+19683*j) 4 101 "OOEOEO" := by
  have book : Path 13547 6 17147 4 101 "OOEOEO" := by unfold Path; decide +kernel
  rw [show Y (501+576*j) = 13547+15552*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r250R14 (j : Nat) :
    Path (X (171256+196608*j)) 16 (17147+19683*j) 7 130802 "EOEEEEOOEEOOEOEO" := by
  have book : Path 513770 16 17147 7 130802 "EOEEEEOOEEOOEOEO" := by unfold Path; decide +kernel
  rw [show X (171256+196608*j) = 513770+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r250L15 (j : Nat) :
    Path (Y (171256+196608*j)) 16 (462917+531441*j) 8 110660 "EEOOOOEEEOEOEOEO" := by
  have book : Path 4623932 16 462917 8 110660 "EEOOOOEEEOEOEOEO" := by unfold Path; decide +kernel
  rw [show Y (171256+196608*j) = 4623932+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r250R15 (j : Nat) :
    Path (X (256884+294912*j)) 15 (462917+531441*j) 9 81574 "EOOOOEOEOEOEOEO" := by
  have book : Path 770654 15 462917 9 81574 "EOOOOEOEOEOEOEO" := by unfold Path; decide +kernel
  rw [show X (256884+294912*j) = 770654+884736*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r250L16 (j : Nat) :
    Path (Y (256884+294912*j)) 15 (635+729*j) 1 16 "EEEEOEEEEEEEEEE" := by
  have book : Path 6935888 15 635 1 16 "EEEEOEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (256884+294912*j) = 6935888+7962624*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r250R16 (j : Nat) :
    Path (X (1504+1728*j)) 6 (635+729*j) 2 14 "EOEOEE" := by
  have book : Path 4514 6 635 2 14 "EOEOEE" := by unfold Path; decide +kernel
  rw [show X (1504+1728*j) = 4514+5184*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r250L17 (j : Nat) :
    Path (Y (1504+1728*j)) 6 (5714+6561*j) 2 44 "EEOEEO" := by
  have book : Path 40628 6 5714 2 44 "EEOEEO" := by unfold Path; decide +kernel
  rw [show Y (1504+1728*j) = 40628+46656*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r250R17 (j : Nat) :
    Path (Y (250+288*j)) 5 (5714+6561*j) 3 58 "EOEOO" := by
  have book : Path 6770 5 5714 3 58 "EOEOO" := by unfold Path; decide +kernel
  rw [show Y (250+288*j) = 6770+7776*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid250_0 (rem : Outside01) (j : Nat) : Transfer (672+768*j) := by
  refine exterior rem ⟨1, 337+384*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=168+192*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid250_1 (rem : Outside01) (j : Nat) : Transfer (1344+1536*j) := by
  refine exterior rem ⟨1, 673+768*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=336+384*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid250_2 (rem : Outside01) (j : Nat) : Transfer (1512+1728*j) := by
  refine exterior rem ⟨1, 757+864*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=378+432*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid250_3 (rem : Outside01) (j : Nat) : Transfer (4032+4608*j) := by
  refine exterior rem ⟨1, 2017+2304*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1008+1152*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid250_4 (rem : Outside01) (j : Nat) : Transfer (2680+3072*j) := by
  refine exterior rem ⟨1, 1341+1536*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=670+768*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid250_5 (rem : Outside01) (j : Nat) : Transfer (21445+24576*j) := by
  refine exterior rem ⟨0, 21447+24576*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=5361+6144*j by omega]
    omega

private theorem paid250_6 (rem : Outside01) (j : Nat) : Transfer (16083+18432*j) := by
  refine exterior rem ⟨0, 16085+18432*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid250_7 (rem : Outside01) (j : Nat) : Transfer (8040+9216*j) := by
  refine exterior rem ⟨1, 4021+4608*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=2010+2304*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid250_8 (rem : Outside01) (j : Nat) : Transfer (24121+27648*j) := by
  refine exterior rem ⟨0, 24123+27648*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=6030+6912*j by omega]
    omega

private theorem paid250_9 (rem : Outside01) (j : Nat) : Transfer (36181+41472*j) := by
  refine exterior rem ⟨0, 36183+41472*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=9045+10368*j by omega]
    omega

private theorem paid250_10 (rem : Outside01) (j : Nat) : Transfer (128644+147456*j) := by
  refine exterior rem ⟨1, 64323+73728*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=32161+36864*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid250_11 (rem : Outside01) (j : Nat) : Transfer (2008+2304*j) := by
  refine exterior rem ⟨1, 1005+1152*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=502+576*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid250_12 (rem : Outside01) (j : Nat) : Transfer (3012+3456*j) := by
  refine exterior rem ⟨1, 1507+1728*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=753+864*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid250_13 (rem : Outside01) (j : Nat) : Transfer (501+576*j) := by
  refine exterior rem ⟨0, 503+576*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=125+144*j by omega]
    omega

private theorem paid250_14 (rem : Outside01) (j : Nat) : Transfer (171256+196608*j) := by
  refine exterior rem ⟨1, 85629+98304*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=42814+49152*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid250_15 (rem : Outside01) (j : Nat) : Transfer (256884+294912*j) := by
  refine exterior rem ⟨1, 128443+147456*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=64221+73728*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid250_16 (rem : Outside01) (j : Nat) : Transfer (1504+1728*j) := by
  refine exterior rem ⟨1, 753+864*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=376+432*j by omega]
    constructor <;> omega
  · intro b eq
    omega

theorem transfer250 (rem : Outside01) (j : Nat) : Transfer (250+288*j) := by
  intro hx
  have h0 := paid250_0 rem j (transport (r250L0 j) (r250R0 j) hx)
  have h1 := paid250_1 rem j (transport (r250L1 j) (r250R1 j) h0)
  have h2 := paid250_2 rem j (transport (r250L2 j) (r250R2 j) h1)
  have h3 := paid250_3 rem j (transport (r250L3 j) (r250R3 j) h2)
  have h4 := paid250_4 rem j (transport (r250L4 j) (r250R4 j) h3)
  have h5 := paid250_5 rem j (transport (r250L5 j) (r250R5 j) h4)
  have h6 := paid250_6 rem j (transport (r250L6 j) (r250R6 j) h5)
  have h7 := paid250_7 rem j (transport (r250L7 j) (r250R7 j) h6)
  have h8 := paid250_8 rem j (transport (r250L8 j) (r250R8 j) h7)
  have h9 := paid250_9 rem j (transport (r250L9 j) (r250R9 j) h8)
  have h10 := paid250_10 rem j (transport (r250L10 j) (r250R10 j) h9)
  have h11 := paid250_11 rem j (transport (r250L11 j) (r250R11 j) h10)
  have h12 := paid250_12 rem j (transport (r250L12 j) (r250R12 j) h11)
  have h13 := paid250_13 rem j (transport (r250L13 j) (r250R13 j) h12)
  have h14 := paid250_14 rem j (transport (r250L14 j) (r250R14 j) h13)
  have h15 := paid250_15 rem j (transport (r250L15 j) (r250R15 j) h14)
  have h16 := paid250_16 rem j (transport (r250L16 j) (r250R16 j) h15)
  exact transport (r250L17 j) (r250R17 j) h16

-- Progression 82+288*j, in the order of the input encounters.

theorem r82L0 (j : Nat) :
    Path (X (82+288*j)) 5 (71+243*j) 2 40 "EEEOO" := by
  have book : Path 248 5 71 2 40 "EEEOO" := by unfold Path; decide +kernel
  rw [show X (82+288*j) = 248+864*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r82R0 (j : Nat) :
    Path (X (27+96*j)) 5 (71+243*j) 3 31 "OOEEO" := by
  have book : Path 83 5 71 3 31 "OOEEO" := by unfold Path; decide +kernel
  rw [show X (27+96*j) = 83+288*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r82L1 (j : Nat) :
    Path (Y (27+96*j)) 5 (211+729*j) 2 11 "OEEOE" := by
  have book : Path 749 5 211 2 11 "OEEOE" := by unfold Path; decide +kernel
  rw [show Y (27+96*j) = 749+2592*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r82R1 (j : Nat) :
    Path (X (3544+12288*j)) 12 (211+729*j) 4 2902 "EOEEEOEEEOOE" := by
  have book : Path 10634 12 211 4 2902 "EOEEEOEEEOOE" := by unfold Path; decide +kernel
  rw [show X (3544+12288*j) = 10634+36864*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r82L2 (j : Nat) :
    Path (Y (3544+12288*j)) 12 (17036+59049*j) 6 8324 "EEOOOEEOEEOO" := by
  have book : Path 95708 12 17036 6 8324 "EEOOOEEOEEOO" := by unfold Path; decide +kernel
  rw [show Y (3544+12288*j) = 95708+331776*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r82R2 (j : Nat) :
    Path (X (5316+18432*j)) 11 (17036+59049*j) 7 7078 "EOOOEOOEEOO" := by
  have book : Path 15950 11 17036 7 7078 "EOOOEOOEEOO" := by unfold Path; decide +kernel
  rw [show X (5316+18432*j) = 15950+55296*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r82L3 (j : Nat) :
    Path (Y (5316+18432*j)) 11 (631+2187*j) 2 320 "EEEEEEOOEEE" := by
  have book : Path 143552 11 631 2 320 "EEEEEEOOEEE" := by unfold Path; decide +kernel
  rw [show Y (5316+18432*j) = 143552+497664*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r82R3 (j : Nat) :
    Path (X (2656+9216*j)) 10 (631+2187*j) 4 574 "EOEOEEOEOE" := by
  have book : Path 7970 10 631 4 574 "EOEOEEOEOE" := by unfold Path; decide +kernel
  rw [show X (2656+9216*j) = 7970+27648*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r82L4 (j : Nat) :
    Path (Y (2656+9216*j)) 10 (1892+6561*j) 3 644 "EEOEEOEEEO" := by
  have book : Path 71732 10 1892 3 644 "EEOEEOEEEO" := by unfold Path; decide +kernel
  rw [show Y (2656+9216*j) = 71732+248832*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r82R4 (j : Nat) :
    Path (X (28332+98304*j)) 15 (1892+6561*j) 6 33514 "EOOEEEOEOEEEOEO" := by
  have book : Path 84998 15 1892 6 33514 "EOOEEEOEOEEEOEO" := by unfold Path; decide +kernel
  rw [show X (28332+98304*j) = 84998+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r82L5 (j : Nat) :
    Path (Y (28332+98304*j)) 15 (1891+6561*j) 4 584 "EEEOOOEOEEEEEEE" := by
  have book : Path 764984 15 1891 4 584 "EEEOOOEOEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (28332+98304*j) = 764984+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r82R5 (j : Nat) :
    Path (X (56632+196608*j)) 16 (1891+6561*j) 6 72934 "EOEEEEEEOOOEOEOE" := by
  have book : Path 169898 16 1891 6 72934 "EOEEEEEEOOOEOEOE" := by unfold Path; decide +kernel
  rw [show X (56632+196608*j) = 169898+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r82L6 (j : Nat) :
    Path (Y (56632+196608*j)) 16 (459245+1594323*j) 9 119948 "EEOOOOOOEEOOEEEO" := by
  have book : Path 1529084 16 459245 9 119948 "EEOOOOOOEEOOEEEO" := by unfold Path; decide +kernel
  rw [show Y (56632+196608*j) = 1529084+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r82R6 (j : Nat) :
    Path (X (63711+221184*j)) 13 (459245+1594323*j) 9 24835 "OOOOOEOOOEEEO" := by
  have book : Path 191135 13 459245 9 24835 "OOOOOEOOOEEEO" := by unfold Path; decide +kernel
  rw [show X (63711+221184*j) = 191135+663552*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r82L7 (j : Nat) :
    Path (Y (63711+221184*j)) 13 (17009+59049*j) 4 151 "OEOOEEOEEEEEE" := by
  have book : Path 1720217 13 17009 4 151 "OEOOEEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (63711+221184*j) = 1720217+5971968*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r82R7 (j : Nat) :
    Path (X (14152+49152*j)) 14 (17009+59049*j) 8 108518 "EOEEOEOOEEOOOO" := by
  have book : Path 42458 14 17009 8 108518 "EOEEOEOOEEOOOO" := by unfold Path; decide +kernel
  rw [show X (14152+49152*j) = 42458+147456*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r82L8 (j : Nat) :
    Path (Y (14152+49152*j)) 14 (17003+59049*j) 6 8756 "EEOOEOEOEEOOEE" := by
  have book : Path 382124 14 17003 6 8756 "EEOOEOEOEEOOEE" := by unfold Path; decide +kernel
  rw [show Y (14152+49152*j) = 382124+1327104*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r82R8 (j : Nat) :
    Path (X (31840+110592*j)) 12 (17003+59049*j) 6 8750 "EOEOEEOEOOEO" := by
  have book : Path 95522 12 17003 6 8750 "EOEOEEOEOOEO" := by unfold Path; decide +kernel
  rw [show X (31840+110592*j) = 95522+331776*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r82L9 (j : Nat) :
    Path (Y (31840+110592*j)) 12 (1889+6561*j) 2 44 "EEOEEOEEEEEE" := by
  have book : Path 859700 12 1889 2 44 "EEOEEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (31840+110592*j) = 859700+2985984*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r82R9 (j : Nat) :
    Path (X (3531+12288*j)) 12 (1889+6561*j) 6 13589 "OOEEEEEOEOOO" := by
  have book : Path 10595 12 1889 6 13589 "OOEEEEEOEOOO" := by unfold Path; decide +kernel
  rw [show X (3531+12288*j) = 10595+36864*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r82L10 (j : Nat) :
    Path (Y (3531+12288*j)) 12 (16972+59049*j) 6 2059 "OEEOOOOEOEEE" := by
  have book : Path 95357 12 16972 6 2059 "OEEOOOOEOEEE" := by unfold Path; decide +kernel
  rw [show Y (3531+12288*j) = 95357+331776*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r82R10 (j : Nat) :
    Path (X (15892+55296*j)) 11 (16972+59049*j) 6 1394 "EOOOOOEOEEE" := by
  have book : Path 47678 11 16972 6 1394 "EOOOOOEOEEE" := by unfold Path; decide +kernel
  rw [show X (15892+55296*j) = 47678+165888*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r82L11 (j : Nat) :
    Path (Y (15892+55296*j)) 11 (16973+59049*j) 4 3280 "EEEEOOEEEOO" := by
  have book : Path 429104 11 16973 4 3280 "EEEEOOEEEOO" := by unfold Path; decide +kernel
  rw [show Y (15892+55296*j) = 429104+1492992*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r82R11 (j : Nat) :
    Path (X (3972+13824*j)) 9 (16973+59049*j) 6 1954 "EOOOEOEOO" := by
  have book : Path 11918 9 16973 6 1954 "EOOOEOEOO" := by unfold Path; decide +kernel
  rw [show X (3972+13824*j) = 11918+41472*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r82L12 (j : Nat) :
    Path (Y (3972+13824*j)) 9 (629+2187*j) 1 256 "EEEEEEEEO" := by
  have book : Path 107264 9 629 1 256 "EEEEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (3972+13824*j) = 107264+373248*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r82R12 (j : Nat) :
    Path (Y (82+288*j)) 5 (629+2187*j) 2 22 "EOEEO" := by
  have book : Path 2234 5 629 2 22 "EOEEO" := by unfold Path; decide +kernel
  rw [show Y (82+288*j) = 2234+7776*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid82_0 (rem : Outside01) (j : Nat) : Transfer (27+96*j) := by
  refine exterior rem ⟨0, 29+96*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid82_1 (rem : Outside01) (j : Nat) : Transfer (3544+12288*j) := by
  refine exterior rem ⟨1, 1773+6144*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=886+3072*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid82_2 (rem : Outside01) (j : Nat) : Transfer (5316+18432*j) := by
  refine exterior rem ⟨1, 2659+9216*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1329+4608*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid82_3 (rem : Outside01) (j : Nat) : Transfer (2656+9216*j) := by
  refine exterior rem ⟨1, 1329+4608*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=664+2304*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid82_4 (rem : Outside01) (j : Nat) : Transfer (28332+98304*j) := by
  refine exterior rem ⟨1, 14167+49152*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=7083+24576*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid82_5 (rem : Outside01) (j : Nat) : Transfer (56632+196608*j) := by
  refine exterior rem ⟨1, 28317+98304*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=14158+49152*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid82_6 (rem : Outside01) (j : Nat) : Transfer (63711+221184*j) := by
  refine exterior rem ⟨0, 63713+221184*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid82_7 (rem : Outside01) (j : Nat) : Transfer (14152+49152*j) := by
  refine exterior rem ⟨1, 7077+24576*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=3538+12288*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid82_8 (rem : Outside01) (j : Nat) : Transfer (31840+110592*j) := by
  refine exterior rem ⟨1, 15921+55296*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=7960+27648*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid82_9 (rem : Outside01) (j : Nat) : Transfer (3531+12288*j) := by
  refine exterior rem ⟨0, 3533+12288*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid82_10 (rem : Outside01) (j : Nat) : Transfer (15892+55296*j) := by
  refine exterior rem ⟨1, 7947+27648*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=3973+13824*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid82_11 (rem : Outside01) (j : Nat) : Transfer (3972+13824*j) := by
  refine exterior rem ⟨1, 1987+6912*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=993+3456*j by omega]
    constructor <;> omega
  · intro b eq
    omega

theorem transfer82 (rem : Outside01) (j : Nat) : Transfer (82+288*j) := by
  intro hx
  have h0 := paid82_0 rem j (transport (r82L0 j) (r82R0 j) hx)
  have h1 := paid82_1 rem j (transport (r82L1 j) (r82R1 j) h0)
  have h2 := paid82_2 rem j (transport (r82L2 j) (r82R2 j) h1)
  have h3 := paid82_3 rem j (transport (r82L3 j) (r82R3 j) h2)
  have h4 := paid82_4 rem j (transport (r82L4 j) (r82R4 j) h3)
  have h5 := paid82_5 rem j (transport (r82L5 j) (r82R5 j) h4)
  have h6 := paid82_6 rem j (transport (r82L6 j) (r82R6 j) h5)
  have h7 := paid82_7 rem j (transport (r82L7 j) (r82R7 j) h6)
  have h8 := paid82_8 rem j (transport (r82L8 j) (r82R8 j) h7)
  have h9 := paid82_9 rem j (transport (r82L9 j) (r82R9 j) h8)
  have h10 := paid82_10 rem j (transport (r82L10 j) (r82R10 j) h9)
  have h11 := paid82_11 rem j (transport (r82L11 j) (r82R11 j) h10)
  exact transport (r82L12 j) (r82R12 j) h11

-- Progression 274+288*j, in the order of the input encounters.

theorem r274L0 (j : Nat) :
    Path (X (274+288*j)) 5 (233+243*j) 2 40 "EEEOO" := by
  have book : Path 824 5 233 2 40 "EEEOO" := by unfold Path; decide +kernel
  rw [show X (274+288*j) = 824+864*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r274R0 (j : Nat) :
    Path (X (91+96*j)) 5 (233+243*j) 3 31 "OOEEO" := by
  have book : Path 275 5 233 3 31 "OOEEO" := by unfold Path; decide +kernel
  rw [show X (91+96*j) = 275+288*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r274L1 (j : Nat) :
    Path (Y (91+96*j)) 5 (697+729*j) 2 11 "OEEOE" := by
  have book : Path 2477 5 697 2 11 "OEEOE" := by unfold Path; decide +kernel
  rw [show Y (91+96*j) = 2477+2592*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r274R1 (j : Nat) :
    Path (X (11736+12288*j)) 12 (697+729*j) 4 2902 "EOEEEOEEEOOE" := by
  have book : Path 35210 12 697 4 2902 "EOEEEOEEEOOE" := by unfold Path; decide +kernel
  rw [show X (11736+12288*j) = 35210+36864*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r274L2 (j : Nat) :
    Path (Y (11736+12288*j)) 12 (56402+59049*j) 6 8324 "EEOOOEEOEEOO" := by
  have book : Path 316892 12 56402 6 8324 "EEOOOEEOEEOO" := by unfold Path; decide +kernel
  rw [show Y (11736+12288*j) = 316892+331776*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r274R2 (j : Nat) :
    Path (X (17604+18432*j)) 11 (56402+59049*j) 7 7078 "EOOOEOOEEOO" := by
  have book : Path 52814 11 56402 7 7078 "EOOOEOOEEOO" := by unfold Path; decide +kernel
  rw [show X (17604+18432*j) = 52814+55296*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r274L3 (j : Nat) :
    Path (Y (17604+18432*j)) 11 (2089+2187*j) 2 320 "EEEEEEOOEEE" := by
  have book : Path 475328 11 2089 2 320 "EEEEEEOOEEE" := by unfold Path; decide +kernel
  rw [show Y (17604+18432*j) = 475328+497664*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r274R3 (j : Nat) :
    Path (X (8800+9216*j)) 10 (2089+2187*j) 4 574 "EOEOEEOEOE" := by
  have book : Path 26402 10 2089 4 574 "EOEOEEOEOE" := by unfold Path; decide +kernel
  rw [show X (8800+9216*j) = 26402+27648*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r274L4 (j : Nat) :
    Path (Y (8800+9216*j)) 10 (6266+6561*j) 3 644 "EEOEEOEEEO" := by
  have book : Path 237620 10 6266 3 644 "EEOEEOEEEO" := by unfold Path; decide +kernel
  rw [show Y (8800+9216*j) = 237620+248832*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r274R4 (j : Nat) :
    Path (X (93868+98304*j)) 15 (6266+6561*j) 6 33514 "EOOEEEOEOEEEOEO" := by
  have book : Path 281606 15 6266 6 33514 "EOOEEEOEOEEEOEO" := by unfold Path; decide +kernel
  rw [show X (93868+98304*j) = 281606+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r274L5 (j : Nat) :
    Path (Y (93868+98304*j)) 15 (6265+6561*j) 4 584 "EEEOOOEOEEEEEEE" := by
  have book : Path 2534456 15 6265 4 584 "EEEOOOEOEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (93868+98304*j) = 2534456+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r274R5 (j : Nat) :
    Path (X (2932+3072*j)) 10 (6265+6561*j) 6 1618 "EOOOOEOEOE" := by
  have book : Path 8798 10 6265 6 1618 "EOOOOEOEOE" := by unfold Path; decide +kernel
  rw [show X (2932+3072*j) = 8798+9216*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r274L6 (j : Nat) :
    Path (Y (2932+3072*j)) 10 (232+243*j) 1 16 "EEEEOEEEEE" := by
  have book : Path 79184 10 232 1 16 "EEEEOEEEEE" := by unfold Path; decide +kernel
  rw [show Y (2932+3072*j) = 79184+82944*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r274R6 (j : Nat) :
    Path (X (1465+1536*j)) 9 (232+243*j) 3 65 "OEEOEOEEE" := by
  have book : Path 4397 9 232 3 65 "OEEOEOEEE" := by unfold Path; decide +kernel
  rw [show X (1465+1536*j) = 4397+4608*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r274L7 (j : Nat) :
    Path (Y (1465+1536*j)) 9 (2087+2187*j) 3 19 "OOOEEEEEE" := by
  have book : Path 39575 9 2087 3 19 "OOOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (1465+1536*j) = 39575+41472*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r274R7 (j : Nat) :
    Path (Y (274+288*j)) 5 (2087+2187*j) 2 22 "EOEEO" := by
  have book : Path 7418 5 2087 2 22 "EOEEO" := by unfold Path; decide +kernel
  rw [show Y (274+288*j) = 7418+7776*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid274_0 (rem : Outside01) (j : Nat) : Transfer (91+96*j) := by
  refine exterior rem ⟨0, 93+96*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid274_1 (rem : Outside01) (j : Nat) : Transfer (11736+12288*j) := by
  refine exterior rem ⟨1, 5869+6144*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=2934+3072*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid274_2 (rem : Outside01) (j : Nat) : Transfer (17604+18432*j) := by
  refine exterior rem ⟨1, 8803+9216*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=4401+4608*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid274_3 (rem : Outside01) (j : Nat) : Transfer (8800+9216*j) := by
  refine exterior rem ⟨1, 4401+4608*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=2200+2304*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid274_4 (rem : Outside01) (j : Nat) : Transfer (93868+98304*j) := by
  refine exterior rem ⟨1, 46935+49152*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=23467+24576*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid274_5 (rem : Outside01) (j : Nat) : Transfer (2932+3072*j) := by
  refine exterior rem ⟨1, 1467+1536*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=733+768*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid274_6 (rem : Outside01) (j : Nat) : Transfer (1465+1536*j) := by
  refine exterior rem ⟨0, 1467+1536*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=366+384*j by omega]
    omega

theorem transfer274 (rem : Outside01) (j : Nat) : Transfer (274+288*j) := by
  intro hx
  have h0 := paid274_0 rem j (transport (r274L0 j) (r274R0 j) hx)
  have h1 := paid274_1 rem j (transport (r274L1 j) (r274R1 j) h0)
  have h2 := paid274_2 rem j (transport (r274L2 j) (r274R2 j) h1)
  have h3 := paid274_3 rem j (transport (r274L3 j) (r274R3 j) h2)
  have h4 := paid274_4 rem j (transport (r274L4 j) (r274R4 j) h3)
  have h5 := paid274_5 rem j (transport (r274L5 j) (r274R5 j) h4)
  have h6 := paid274_6 rem j (transport (r274L6 j) (r274R6 j) h5)
  exact transport (r274L7 j) (r274R7 j) h6

-- Progression 394+768*j, in the order of the input encounters.

theorem r394L0 (j : Nat) :
    Path (X (394+768*j)) 8 (14+27*j) 1 32 "EEEEEOEE" := by
  have book : Path 1184 8 14 1 32 "EEEEEOEE" := by unfold Path; decide +kernel
  rw [show X (394+768*j) = 1184+2304*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r394R0 (j : Nat) :
    Path (X (24+48*j)) 4 (14+27*j) 1 2 "EOEE" := by
  have book : Path 74 4 14 1 2 "EOEE" := by unfold Path; decide +kernel
  rw [show X (24+48*j) = 74+144*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r394L1 (j : Nat) :
    Path (Y (24+48*j)) 4 (377+729*j) 2 20 "EEOO" := by
  have book : Path 668 4 377 2 20 "EEOO" := by unfold Path; decide +kernel
  rw [show Y (24+48*j) = 668+1296*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r394R1 (j : Nat) :
    Path (X (12664+24576*j)) 13 (377+729*j) 4 10870 "EOEEEEOEEEEOO" := by
  have book : Path 37994 13 377 4 10870 "EOEEEEOEEEEOO" := by unfold Path; decide +kernel
  rw [show X (12664+24576*j) = 37994+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r394L2 (j : Nat) :
    Path (Y (12664+24576*j)) 13 (273871+531441*j) 8 30404 "EEOOOOEOOOEOE" := by
  have book : Path 341948 13 273871 8 30404 "EEOOOOEOOOEOE" := by unfold Path; decide +kernel
  rw [show Y (12664+24576*j) = 341948+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r394R2 (j : Nat) :
    Path (X (56991+110592*j)) 12 (273871+531441*j) 8 8641 "OOOOOEEOOEOE" := by
  have book : Path 170975 12 273871 8 8641 "OOOOOEEOOEOE" := by unfold Path; decide +kernel
  rw [show X (56991+110592*j) = 170975+331776*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r394L3 (j : Nat) :
    Path (Y (56991+110592*j)) 12 (30430+59049*j) 4 343 "OEOOEEEEOEEE" := by
  have book : Path 1538777 12 30430 4 343 "OEOOEEEEOEEE" := by unfold Path; decide +kernel
  rw [show Y (56991+110592*j) = 1538777+2985984*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r394R3 (j : Nat) :
    Path (X (75987+147456*j)) 14 (30430+59049*j) 7 10039 "OOEOOEOEEEOEOE" := by
  have book : Path 227963 14 30430 7 10039 "OOEOOEOEEEOEOE" := by unfold Path; decide +kernel
  rw [show X (75987+147456*j) = 227963+442368*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r394L4 (j : Nat) :
    Path (Y (75987+147456*j)) 14 (30431+59049*j) 5 25937 "OEEEEEEEOOEOEO" := by
  have book : Path 2051669 14 30431 5 25937 "OEEEEEEEOOEOEO" := by unfold Path; decide +kernel
  rw [show Y (75987+147456*j) = 2051669+3981312*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r394R4 (j : Nat) :
    Path (X (7123+13824*j)) 9 (30431+59049*j) 6 1213 "OOEOOEOEO" := by
  have book : Path 21371 9 30431 6 1213 "OOEOOEOEO" := by unfold Path; decide +kernel
  rw [show X (7123+13824*j) = 21371+41472*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r394L5 (j : Nat) :
    Path (Y (7123+13824*j)) 9 (1127+2187*j) 1 1 "OEEEEEEEE" := by
  have book : Path 192341 9 1127 1 1 "OEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (7123+13824*j) = 192341+373248*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r394R5 (j : Nat) :
    Path (X (3160+6144*j)) 11 (1127+2187*j) 5 3970 "EOEEEOEOOEO" := by
  have book : Path 9482 11 1127 5 3970 "EOEEEOEOOEO" := by unfold Path; decide +kernel
  rw [show X (3160+6144*j) = 9482+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r394L6 (j : Nat) :
    Path (Y (3160+6144*j)) 11 (10127+19683*j) 5 2476 "EEOOOEEEOEO" := by
  have book : Path 85340 11 10127 5 2476 "EEOOOEEEOEO" := by unfold Path; decide +kernel
  rw [show Y (3160+6144*j) = 85340+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r394R6 (j : Nat) :
    Path (X (4740+9216*j)) 10 (10127+19683*j) 6 2210 "EOOOEOEOEO" := by
  have book : Path 14222 10 10127 6 2210 "EOOOEOEOEO" := by unfold Path; decide +kernel
  rw [show X (4740+9216*j) = 14222+27648*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r394L7 (j : Nat) :
    Path (Y (4740+9216*j)) 10 (125+243*j) 0 0 "EEEEEEEEEE" := by
  have book : Path 128000 10 125 0 0 "EEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (4740+9216*j) = 128000+248832*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r394R7 (j : Nat) :
    Path (X (789+1536*j)) 9 (125+243*j) 3 37 "OEOEOEEEE" := by
  have book : Path 2369 9 125 3 37 "OEOEOEEEE" := by unfold Path; decide +kernel
  rw [show X (789+1536*j) = 2369+4608*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r394L8 (j : Nat) :
    Path (Y (789+1536*j)) 9 (3374+6561*j) 4 325 "OOEOEEEEO" := by
  have book : Path 21323 9 3374 4 325 "OOEOEEEEO" := by unfold Path; decide +kernel
  rw [show Y (789+1536*j) = 21323+41472*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r394R8 (j : Nat) :
    Path (Y (394+768*j)) 8 (3374+6561*j) 4 446 "EOEOEEOO" := by
  have book : Path 10658 8 3374 4 446 "EOEOEEOO" := by unfold Path; decide +kernel
  rw [show Y (394+768*j) = 10658+20736*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

private theorem paid394_0 (rem : Outside01) (j : Nat) : Transfer (24+48*j) := by
  refine exterior rem ⟨1, 13+24*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=6+12*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid394_1 (rem : Outside01) (j : Nat) : Transfer (12664+24576*j) := by
  refine exterior rem ⟨1, 6333+12288*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=3166+6144*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid394_2 (rem : Outside01) (j : Nat) : Transfer (56991+110592*j) := by
  refine exterior rem ⟨0, 56993+110592*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid394_3 (rem : Outside01) (j : Nat) : Transfer (75987+147456*j) := by
  refine exterior rem ⟨0, 75989+147456*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid394_4 (rem : Outside01) (j : Nat) : Transfer (7123+13824*j) := by
  refine exterior rem ⟨0, 7125+13824*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid394_5 (rem : Outside01) (j : Nat) : Transfer (3160+6144*j) := by
  refine exterior rem ⟨1, 1581+3072*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=790+1536*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid394_6 (rem : Outside01) (j : Nat) : Transfer (4740+9216*j) := by
  refine exterior rem ⟨1, 2371+4608*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1185+2304*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid394_7 (rem : Outside01) (j : Nat) : Transfer (789+1536*j) := by
  refine exterior rem ⟨0, 791+1536*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=197+384*j by omega]
    omega

theorem transfer394 (rem : Outside01) (j : Nat) : Transfer (394+768*j) := by
  intro hx
  have h0 := paid394_0 rem j (transport (r394L0 j) (r394R0 j) hx)
  have h1 := paid394_1 rem j (transport (r394L1 j) (r394R1 j) h0)
  have h2 := paid394_2 rem j (transport (r394L2 j) (r394R2 j) h1)
  have h3 := paid394_3 rem j (transport (r394L3 j) (r394R3 j) h2)
  have h4 := paid394_4 rem j (transport (r394L4 j) (r394R4 j) h3)
  have h5 := paid394_5 rem j (transport (r394L5 j) (r394R5 j) h4)
  have h6 := paid394_6 rem j (transport (r394L6 j) (r394R6 j) h5)
  have h7 := paid394_7 rem j (transport (r394L7 j) (r394R7 j) h6)
  exact transport (r394L8 j) (r394R8 j) h7

-- Progression 178+1152*j, in the order of the input encounters.

theorem r178L0 (j : Nat) :
    Path (X (178+1152*j)) 7 (38+243*j) 2 40 "EEEOOEE" := by
  have book : Path 536 7 38 2 40 "EEEOOEE" := by unfold Path; decide +kernel
  rw [show X (178+1152*j) = 536+3456*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r178R0 (j : Nat) :
    Path (X (33+216*j)) 3 (38+243*j) 1 1 "OEE" := by
  have book : Path 101 3 38 1 1 "OEE" := by unfold Path; decide +kernel
  rw [show X (33+216*j) = 101+648*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r178L1 (j : Nat) :
    Path (Y (33+216*j)) 3 (3077+19683*j) 3 19 "OOO" := by
  have book : Path 911 3 3077 3 19 "OOO" := by unfold Path; decide +kernel
  rw [show Y (33+216*j) = 911+5832*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r178R1 (j : Nat) :
    Path (X (3832+24576*j)) 13 (3077+19683*j) 7 60658 "EOEEEEOOEOOOO" := by
  have book : Path 11498 13 3077 7 60658 "EOEEEEOOEOOOO" := by unfold Path; decide +kernel
  rw [show X (3832+24576*j) = 11498+73728*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r178L2 (j : Nat) :
    Path (Y (3832+24576*j)) 13 (3070+19683*j) 5 2828 "EEOOOOEEEEEOE" := by
  have book : Path 103484 13 3070 5 2828 "EEOOOOEEEEEOE" := by unfold Path; decide +kernel
  rw [show Y (3832+24576*j) = 103484+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r178R2 (j : Nat) :
    Path (X (5748+36864*j)) 12 (3070+19683*j) 6 2386 "EOOOOEOEEEOE" := by
  have book : Path 17246 12 3070 6 2386 "EOOOOEOEEEOE" := by unfold Path; decide +kernel
  rw [show X (5748+36864*j) = 17246+110592*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r178L3 (j : Nat) :
    Path (Y (5748+36864*j)) 12 (3071+19683*j) 4 6320 "EEEEOEEEOOEO" := by
  have book : Path 155216 12 3071 4 6320 "EEEEOEEEOOEO" := by unfold Path; decide +kernel
  rw [show Y (5748+36864*j) = 155216+995328*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r178R3 (j : Nat) :
    Path (X (1915+12288*j)) 12 (3071+19683*j) 7 10127 "OOEEOEOEOOEO" := by
  have book : Path 5747 12 3071 7 10127 "OOEEOEOEOOEO" := by unfold Path; decide +kernel
  rw [show X (1915+12288*j) = 5747+36864*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r178L4 (j : Nat) :
    Path (Y (1915+12288*j)) 12 (341+2187*j) 3 161 "OEEOEEEOEEEE" := by
  have book : Path 51725 12 341 3 161 "OEEOEEEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (1915+12288*j) = 51725+331776*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r178R4 (j : Nat) :
    Path (X (715+4608*j)) 9 (341+2187*j) 4 685 "OOEEEEEOO" := by
  have book : Path 2147 9 341 4 685 "OOEEEEEOO" := by unfold Path; decide +kernel
  rw [show X (715+4608*j) = 2147+13824*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r178L5 (j : Nat) :
    Path (Y (715+4608*j)) 9 (9173+59049*j) 5 601 "OEEOOOOEE" := by
  have book : Path 19325 9 9173 5 601 "OEEOOOOEE" := by unfold Path; decide +kernel
  rw [show Y (715+4608*j) = 19325+124416*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r178R5 (j : Nat) :
    Path (X (7632+49152*j)) 14 (9173+59049*j) 8 56654 "EOEOOEOEEOOOEO" := by
  have book : Path 22898 14 9173 8 56654 "EOEOOEOEEOOOEO" := by unfold Path; decide +kernel
  rw [show X (7632+49152*j) = 22898+147456*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r178L6 (j : Nat) :
    Path (Y (7632+49152*j)) 14 (1019+6561*j) 4 2492 "EEOEOEOEEEEOEE" := by
  have book : Path 206084 14 1019 4 2492 "EEOEOEOEEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (7632+49152*j) = 206084+1327104*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r178R6 (j : Nat) :
    Path (Y (178+1152*j)) 7 (1019+6561*j) 3 130 "EOEEOEO" := by
  have book : Path 4826 7 1019 3 130 "EOEEOEO" := by unfold Path; decide +kernel
  rw [show Y (178+1152*j) = 4826+31104*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid178_0 (rem : Outside01) (j : Nat) : Transfer (33+216*j) := by
  refine exterior rem ⟨0, 35+216*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=8+54*j by omega]
    omega

private theorem paid178_1 (rem : Outside01) (j : Nat) : Transfer (3832+24576*j) := by
  refine exterior rem ⟨1, 1917+12288*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=958+6144*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid178_2 (rem : Outside01) (j : Nat) : Transfer (5748+36864*j) := by
  refine exterior rem ⟨1, 2875+18432*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1437+9216*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid178_3 (rem : Outside01) (j : Nat) : Transfer (1915+12288*j) := by
  refine exterior rem ⟨0, 1917+12288*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid178_4 (rem : Outside01) (j : Nat) : Transfer (715+4608*j) := by
  refine exterior rem ⟨0, 717+4608*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid178_5 (rem : Outside01) (j : Nat) : Transfer (7632+49152*j) := by
  refine exterior rem ⟨1, 3817+24576*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1908+12288*j by omega]
    constructor <;> omega
  · intro b eq
    omega

theorem transfer178 (rem : Outside01) (j : Nat) : Transfer (178+1152*j) := by
  intro hx
  have h0 := paid178_0 rem j (transport (r178L0 j) (r178R0 j) hx)
  have h1 := paid178_1 rem j (transport (r178L1 j) (r178R1 j) h0)
  have h2 := paid178_2 rem j (transport (r178L2 j) (r178R2 j) h1)
  have h3 := paid178_3 rem j (transport (r178L3 j) (r178R3 j) h2)
  have h4 := paid178_4 rem j (transport (r178L4 j) (r178R4 j) h3)
  have h5 := paid178_5 rem j (transport (r178L5 j) (r178R5 j) h4)
  exact transport (r178L6 j) (r178R6 j) h5

-- Progression 466+1152*j, in the order of the input encounters.

theorem r466L0 (j : Nat) :
    Path (X (466+1152*j)) 7 (890+2187*j) 4 520 "EEEOOOO" := by
  have book : Path 1400 7 890 4 520 "EEEOOOO" := by unfold Path; decide +kernel
  rw [show X (466+1152*j) = 1400+3456*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r466R0 (j : Nat) :
    Path (X (2808+6912*j)) 8 (890+2187*j) 3 338 "EOEEEEOO" := by
  have book : Path 8426 8 890 3 338 "EOEEEEOO" := by unfold Path; decide +kernel
  rw [show X (2808+6912*j) = 8426+20736*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r466L1 (j : Nat) :
    Path (Y (2808+6912*j)) 8 (23996+59049*j) 4 260 "EEOOOOEE" := by
  have book : Path 75836 8 23996 4 260 "EEOOOOEE" := by unfold Path; decide +kernel
  rw [show Y (2808+6912*j) = 75836+186624*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r466R1 (j : Nat) :
    Path (X (4212+10368*j)) 7 (23996+59049*j) 5 454 "EOOOOEO" := by
  have book : Path 12638 7 23996 5 454 "EOOOOEO" := by unfold Path; decide +kernel
  rw [show X (4212+10368*j) = 12638+31104*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r466L2 (j : Nat) :
    Path (Y (4212+10368*j)) 7 (2666+6561*j) 1 16 "EEEEOEE" := by
  have book : Path 113744 7 2666 1 16 "EEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (4212+10368*j) = 113744+279936*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r466R2 (j : Nat) :
    Path (X (79833+196608*j)) 16 (2666+6561*j) 6 122747 "OEEOEEEEEEOEOOEO" := by
  have book : Path 239501 16 2666 6 122747 "OEEOEEEEEEOEOOEO" := by unfold Path; decide +kernel
  rw [show X (79833+196608*j) = 239501+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r466L3 (j : Nat) :
    Path (Y (79833+196608*j)) 16 (215795+531441*j) 8 33449 "OOOEEOEOOEEEOOEE" := by
  have book : Path 2155511 16 215795 8 33449 "OOOEEOEOOEEEOOEE" := by unfold Path; decide +kernel
  rw [show Y (79833+196608*j) = 2155511+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r466R3 (j : Nat) :
    Path (X (1437004+3538944*j)) 17 (215795+531441*j) 8 119386 "EOOEEOEOOEOEOEEEO" := by
  have book : Path 4311014 17 215795 8 119386 "EOOEEOEOOEOEOEEEO" := by unfold Path; decide +kernel
  rw [show X (1437004+3538944*j) = 4311014+10616832*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r466L4 (j : Nat) :
    Path (Y (1437004+3538944*j)) 17 (23978+59049*j) 4 115048 "EEEOOEEEEEEEEEOEO" := by
  have book : Path 38799128 17 23978 4 115048 "EEEOOEEEEEEEEEOEO" := by unfold Path; decide +kernel
  rw [show Y (1437004+3538944*j) = 38799128+95551488*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r466R4 (j : Nat) :
    Path (X (159660+393216*j)) 17 (23978+59049*j) 8 243514 "EOOEEEOEEOOEOEOEO" := by
  have book : Path 478982 17 23978 8 243514 "EOOEEEOEEOOEOEOEO" := by unfold Path; decide +kernel
  rw [show X (159660+393216*j) = 478982+1179648*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r466L5 (j : Nat) :
    Path (Y (159660+393216*j)) 17 (215786+531441*j) 8 81352 "EEEOOOEOOOEOEEOEE" := by
  have book : Path 4310840 17 215786 8 81352 "EEEOOOEOOOEOEEOEE" := by unfold Path; decide +kernel
  rw [show Y (159660+393216*j) = 4310840+10616832*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r466R5 (j : Nat) :
    Path (X (404139+995328*j)) 12 (215786+531441*j) 6 6005 "OOEEEOEOEOEO" := by
  have book : Path 1212419 12 215786 6 6005 "OOEEEOEOEOEO" := by unfold Path; decide +kernel
  rw [show X (404139+995328*j) = 1212419+2985984*j by unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r466L6 (j : Nat) :
    Path (Y (404139+995328*j)) 12 (647354+1594323*j) 5 1145 "OEEOOEOEEOEE" := by
  have book : Path 10911773 12 647354 5 1145 "OEEOOEOEEOEE" := by unfold Path; decide +kernel
  rw [show Y (404139+995328*j) = 10911773+26873856*j by unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r466R6 (j : Nat) :
    Path (X (718468+1769472*j)) 16 (647354+1594323*j) 9 135446 "EOOOEOEOEOEOEOEO" := by
  have book : Path 2155406 16 647354 9 135446 "EOOOEOEOEOEOEOEO" := by unfold Path; decide +kernel
  rw [show X (718468+1769472*j) = 2155406+5308416*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r466L7 (j : Nat) :
    Path (Y (718468+1769472*j)) 16 (296+729*j) 0 0 "EEEEEEEEEEEEEEEE" := by
  have book : Path 19398656 16 296 0 0 "EEEEEEEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (718468+1769472*j) = 19398656+47775744*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r466R7 (j : Nat) :
    Path (X (933+2304*j)) 8 (296+729*j) 3 149 "OEOEEEEO" := by
  have book : Path 2801 8 296 3 149 "OEOEEEEO" := by unfold Path; decide +kernel
  rw [show X (933+2304*j) = 2801+6912*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r466L8 (j : Nat) :
    Path (Y (933+2304*j)) 8 (23932+59049*j) 5 319 "OOEOOEOE" := by
  have book : Path 25211 8 23932 5 319 "OOEOOEOE" := by unfold Path; decide +kernel
  rw [show Y (933+2304*j) = 25211+62208*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r466R8 (j : Nat) :
    Path (X (8403+20736*j)) 8 (23932+59049*j) 5 319 "OOEOOEOE" := by
  have book : Path 25211 8 23932 5 319 "OOEOOEOE" := by unfold Path; decide +kernel
  rw [show X (8403+20736*j) = 25211+62208*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r466L9 (j : Nat) :
    Path (Y (8403+20736*j)) 8 (2659+6561*j) 1 1 "OEEEEEEE" := by
  have book : Path 226901 8 2659 1 1 "OEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (8403+20736*j) = 226901+559872*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r466R9 (j : Nat) :
    Path (Y (466+1152*j)) 7 (2659+6561*j) 3 98 "EOEEOOE" := by
  have book : Path 12602 7 2659 3 98 "EOEEOOE" := by unfold Path; decide +kernel
  rw [show Y (466+1152*j) = 12602+31104*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid466_0 (rem : Outside01) (j : Nat) : Transfer (2808+6912*j) := by
  refine exterior rem ⟨1, 1405+3456*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=702+1728*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid466_1 (rem : Outside01) (j : Nat) : Transfer (4212+10368*j) := by
  refine exterior rem ⟨1, 2107+5184*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1053+2592*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid466_2 (rem : Outside01) (j : Nat) : Transfer (79833+196608*j) := by
  refine exterior rem ⟨0, 79835+196608*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=19958+49152*j by omega]
    omega

private theorem paid466_3 (rem : Outside01) (j : Nat) : Transfer (1437004+3538944*j) := by
  refine exterior rem ⟨1, 718503+1769472*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=359251+884736*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid466_4 (rem : Outside01) (j : Nat) : Transfer (159660+393216*j) := by
  refine exterior rem ⟨1, 79831+196608*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=39915+98304*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid466_5 (rem : Outside01) (j : Nat) : Transfer (404139+995328*j) := by
  refine exterior rem ⟨0, 404141+995328*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid466_6 (rem : Outside01) (j : Nat) : Transfer (718468+1769472*j) := by
  refine exterior rem ⟨1, 359235+884736*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=179617+442368*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid466_7 (rem : Outside01) (j : Nat) : Transfer (933+2304*j) := by
  refine exterior rem ⟨0, 935+2304*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=233+576*j by omega]
    omega

private theorem paid466_8 (rem : Outside01) (j : Nat) : Transfer (8403+20736*j) := by
  refine exterior rem ⟨0, 8405+20736*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

theorem transfer466 (rem : Outside01) (j : Nat) : Transfer (466+1152*j) := by
  intro hx
  have h0 := paid466_0 rem j (transport (r466L0 j) (r466R0 j) hx)
  have h1 := paid466_1 rem j (transport (r466L1 j) (r466R1 j) h0)
  have h2 := paid466_2 rem j (transport (r466L2 j) (r466R2 j) h1)
  have h3 := paid466_3 rem j (transport (r466L3 j) (r466R3 j) h2)
  have h4 := paid466_4 rem j (transport (r466L4 j) (r466R4 j) h3)
  have h5 := paid466_5 rem j (transport (r466L5 j) (r466R5 j) h4)
  have h6 := paid466_6 rem j (transport (r466L6 j) (r466R6 j) h5)
  have h7 := paid466_7 rem j (transport (r466L7 j) (r466R7 j) h6)
  have h8 := paid466_8 rem j (transport (r466L8 j) (r466R8 j) h7)
  exact transport (r466L9 j) (r466R9 j) h8

-- Progression 754+1152*j, in the order of the input encounters.

theorem r754L0 (j : Nat) :
    Path (X (754+1152*j)) 7 (479+729*j) 3 184 "EEEOOEO" := by
  have book : Path 2264 7 479 3 184 "EEEOOEO" := by unfold Path; decide +kernel
  rw [show X (754+1152*j) = 2264+3456*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r754R0 (j : Nat) :
    Path (X (4024+6144*j)) 11 (479+729*j) 4 2998 "EOEEEEEOOEO" := by
  have book : Path 12074 11 479 4 2998 "EOEEEEEOOEO" := by unfold Path; decide +kernel
  rw [show X (4024+6144*j) = 12074+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r754L1 (j : Nat) :
    Path (Y (4024+6144*j)) 11 (116048+177147*j) 7 9388 "EEOOOOOEOEO" := by
  have book : Path 108668 11 116048 7 9388 "EEOOOOOEOEO" := by unfold Path; decide +kernel
  rw [show Y (4024+6144*j) = 108668+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r754R1 (j : Nat) :
    Path (X (18111+27648*j)) 10 (116048+177147*j) 7 2507 "OOOOOOEEEO" := by
  have book : Path 54335 10 116048 7 2507 "OOOOOOEEEO" := by unfold Path; decide +kernel
  rw [show X (18111+27648*j) = 54335+82944*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r754L2 (j : Nat) :
    Path (Y (18111+27648*j)) 10 (348140+531441*j) 6 1967 "OEOOEOEOEO" := by
  have book : Path 489017 10 348140 6 1967 "OEOOEOEOEO" := by unfold Path; decide +kernel
  rw [show Y (18111+27648*j) = 489017+746496*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r754R2 (j : Nat) :
    Path (X (193191+294912*j)) 15 (348140+531441*j) 9 76795 "OOOEEOEOOEOEOEO" := by
  have book : Path 579575 15 348140 9 76795 "OOOEEOEOOEOEOEO" := by unfold Path; decide +kernel
  rw [show X (193191+294912*j) = 579575+884736*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r754L3 (j : Nat) :
    Path (Y (193191+294912*j)) 15 (4298+6561*j) 3 85 "OEOEEEOEEEEEEEE" := by
  have book : Path 5216177 15 4298 3 85 "OEOEEEOEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (193191+294912*j) = 5216177+7962624*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r754R3 (j : Nat) :
    Path (X (12072+18432*j)) 11 (4298+6561*j) 5 1330 "EOEEOOOEOEE" := by
  have book : Path 36218 11 4298 5 1330 "EOEEOOOEOEE" := by unfold Path; decide +kernel
  rw [show X (12072+18432*j) = 36218+55296*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r754L4 (j : Nat) :
    Path (Y (12072+18432*j)) 11 (116032+177147*j) 6 5780 "EEOOEEOOOOE" := by
  have book : Path 325964 11 116032 6 5780 "EEOOEEOOOOE" := by unfold Path; decide +kernel
  rw [show Y (12072+18432*j) = 325964+497664*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r754R4 (j : Nat) :
    Path (X (13581+20736*j)) 8 (116032+177147*j) 6 1087 "OEOOOOOE" := by
  have book : Path 40745 8 116032 6 1087 "OEOOOOOE" := by unfold Path; decide +kernel
  rw [show X (13581+20736*j) = 40745+62208*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r754L5 (j : Nat) :
    Path (Y (13581+20736*j)) 8 (116029+177147*j) 4 157 "OOEEOEOE" := by
  have book : Path 366707 8 116029 4 157 "OOEEOEOE" := by unfold Path; decide +kernel
  rw [show Y (13581+20736*j) = 366707+559872*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r754R5 (j : Nat) :
    Path (X (257548+393216*j)) 17 (116029+177147*j) 9 161870 "EOOEEOOEOOOEEOEOE" := by
  have book : Path 772646 17 116029 9 161870 "EOOEEOOEOOOEEOEOE" := by unfold Path; decide +kernel
  rw [show X (257548+393216*j) = 772646+1179648*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r754L6 (j : Nat) :
    Path (Y (257548+393216*j)) 17 (12892+19683*j) 5 2936 "EEEOOEOEOOEEEEEEE" := by
  have book : Path 6953816 17 12892 5 2936 "EEEOOEOEOOEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (257548+393216*j) = 6953816+10616832*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r754R6 (j : Nat) :
    Path (X (162976+248832*j)) 10 (12892+19683*j) 3 298 "EOEOEEEEOE" := by
  have book : Path 488930 10 12892 3 298 "EOEOEEEEOE" := by unfold Path; decide +kernel
  rw [show X (162976+248832*j) = 488930+746496*j by unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r754L7 (j : Nat) :
    Path (Y (162976+248832*j)) 10 (348077+531441*j) 4 716 "EEOEEOOOEE" := by
  have book : Path 4400372 10 348077 4 716 "EEOEEOOOEE" := by unfold Path; decide +kernel
  rw [show Y (162976+248832*j) = 4400372+6718464*j by unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem r754R7 (j : Nat) :
    Path (X (193156+294912*j)) 15 (348077+531441*j) 9 79126 "EOOOEOEOEOOOOEE" := by
  have book : Path 579470 15 348077 9 79126 "EOOOEOEOEOOOOEE" := by unfold Path; decide +kernel
  rw [show X (193156+294912*j) = 579470+884736*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r754L8 (j : Nat) :
    Path (Y (193156+294912*j)) 15 (1433+2187*j) 2 19456 "EEEEEEEEEEOEEEO" := by
  have book : Path 5215232 15 1433 2 19456 "EEEEEEEEEEOEEEO" := by unfold Path; decide +kernel
  rw [show Y (193156+294912*j) = 5215232+7962624*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r754R8 (j : Nat) :
    Path (Y (754+1152*j)) 7 (1433+2187*j) 2 22 "EOEEOEE" := by
  have book : Path 20378 7 1433 2 22 "EOEEOEE" := by unfold Path; decide +kernel
  rw [show Y (754+1152*j) = 20378+31104*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid754_0 (rem : Outside01) (j : Nat) : Transfer (4024+6144*j) := by
  refine exterior rem ⟨1, 2013+3072*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1006+1536*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid754_1 (rem : Outside01) (j : Nat) : Transfer (18111+27648*j) := by
  refine exterior rem ⟨0, 18113+27648*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid754_2 (rem : Outside01) (j : Nat) : Transfer (193191+294912*j) := by
  refine exterior rem ⟨0, 193193+294912*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid754_3 (rem : Outside01) (j : Nat) : Transfer (12072+18432*j) := by
  refine exterior rem ⟨1, 6037+9216*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=3018+4608*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid754_4 (rem : Outside01) (j : Nat) : Transfer (13581+20736*j) := by
  refine exterior rem ⟨0, 13583+20736*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=3395+5184*j by omega]
    omega

private theorem paid754_5 (rem : Outside01) (j : Nat) : Transfer (257548+393216*j) := by
  refine exterior rem ⟨1, 128775+196608*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=64387+98304*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid754_6 (rem : Outside01) (j : Nat) : Transfer (162976+248832*j) := by
  refine exterior rem ⟨1, 81489+124416*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=40744+62208*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid754_7 (rem : Outside01) (j : Nat) : Transfer (193156+294912*j) := by
  refine exterior rem ⟨1, 96579+147456*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=48289+73728*j by omega]
    constructor <;> omega
  · intro b eq
    omega

theorem transfer754 (rem : Outside01) (j : Nat) : Transfer (754+1152*j) := by
  intro hx
  have h0 := paid754_0 rem j (transport (r754L0 j) (r754R0 j) hx)
  have h1 := paid754_1 rem j (transport (r754L1 j) (r754R1 j) h0)
  have h2 := paid754_2 rem j (transport (r754L2 j) (r754R2 j) h1)
  have h3 := paid754_3 rem j (transport (r754L3 j) (r754R3 j) h2)
  have h4 := paid754_4 rem j (transport (r754L4 j) (r754R4 j) h3)
  have h5 := paid754_5 rem j (transport (r754L5 j) (r754R5 j) h4)
  have h6 := paid754_6 rem j (transport (r754L6 j) (r754R6 j) h5)
  have h7 := paid754_7 rem j (transport (r754L7 j) (r754R7 j) h6)
  exact transport (r754L8 j) (r754R8 j) h7

-- Progression 1042+1152*j, in the order of the input encounters.

theorem r1042L0 (j : Nat) :
    Path (X (1042+1152*j)) 7 (661+729*j) 3 152 "EEEOOOE" := by
  have book : Path 3128 7 661 3 152 "EEEOOOE" := by unfold Path; decide +kernel
  rw [show X (1042+1152*j) = 3128+3456*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1042R0 (j : Nat) :
    Path (X (5560+6144*j)) 11 (661+729*j) 4 2486 "EOEEEEEOOOE" := by
  have book : Path 16682 11 661 4 2486 "EOEEEEEOOOE" := by unfold Path; decide +kernel
  rw [show X (5560+6144*j) = 16682+18432*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1042L1 (j : Nat) :
    Path (Y (5560+6144*j)) 11 (481004+531441*j) 8 27652 "EEOOOOOEOOO" := by
  have book : Path 150140 11 481004 8 27652 "EEOOOOOEOOO" := by unfold Path; decide +kernel
  rw [show Y (5560+6144*j) = 150140+165888*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1042R1 (j : Nat) :
    Path (X (25023+27648*j)) 10 (481004+531441*j) 8 7265 "OOOOOOEEOO" := by
  have book : Path 75071 10 481004 8 7265 "OOOOOOEEOO" := by unfold Path; decide +kernel
  rw [show X (25023+27648*j) = 75071+82944*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1042L2 (j : Nat) :
    Path (Y (25023+27648*j)) 10 (481000+531441*j) 6 1711 "OEOOEOEOOE" := by
  have book : Path 675641 10 481000 6 1711 "OEOOEOEOOE" := by unfold Path; decide +kernel
  rw [show Y (25023+27648*j) = 675641+746496*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1042R2 (j : Nat) :
    Path (X (266919+294912*j)) 15 (481000+531441*j) 9 68603 "OOOEEOEOOEOEOOE" := by
  have book : Path 800759 15 481000 9 68603 "OOOEEOEOOEOEOOE" := by unfold Path; decide +kernel
  rw [show X (266919+294912*j) = 800759+884736*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1042L3 (j : Nat) :
    Path (Y (266919+294912*j)) 15 (17815+19683*j) 4 8447 "OEOEEEOEEEEEEOE" := by
  have book : Path 7206833 15 17815 4 8447 "OEOEEEOEEEEEEOE" := by unfold Path; decide +kernel
  rw [show Y (266919+294912*j) = 7206833+7962624*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1042R3 (j : Nat) :
    Path (X (16680+18432*j)) 11 (17815+19683*j) 6 4502 "EOEEOOOEOOE" := by
  have book : Path 50042 11 17815 6 4502 "EOEEOOOEOOE" := by unfold Path; decide +kernel
  rw [show X (16680+18432*j) = 50042+55296*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1042L4 (j : Nat) :
    Path (Y (16680+18432*j)) 11 (160319+177147*j) 6 6292 "EEOOEEOOOEO" := by
  have book : Path 450380 11 160319 6 6292 "EEOOEEOOOEO" := by unfold Path; decide +kernel
  rw [show Y (16680+18432*j) = 450380+497664*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1042R4 (j : Nat) :
    Path (X (177927+196608*j)) 16 (160319+177147*j) 9 215195 "OOOEEEEOOEEOOOEO" := by
  have book : Path 533783 16 160319 9 215195 "OOOEEEEOOEEOOOEO" := by unfold Path; decide +kernel
  rw [show X (177927+196608*j) = 533783+589824*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1042L5 (j : Nat) :
    Path (Y (177927+196608*j)) 16 (17813+19683*j) 5 8861 "OEOEEOOEEEEEEOEE" := by
  have book : Path 4804049 16 17813 5 8861 "OEOEEOOEEEEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (177927+196608*j) = 4804049+5308416*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1042R5 (j : Nat) :
    Path (X (9607897+10616832*j)) 17 (17813+19683*j) 4 66403 "OEEOEEEEOEEEEEEEO" := by
  have book : Path 28823693 17 17813 4 66403 "OEEOEEEEOEEEEEEEO" := by unfold Path; decide +kernel
  rw [show X (9607897+10616832*j) = 28823693+31850496*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1042L6 (j : Nat) :
    Path (Y (9607897+10616832*j)) 17 (1442812+1594323*j) 6 3233 "OOOEEOEOEEEOEEEEE" := by
  have book : Path 259413239 17 1442812 6 3233 "OOOEEOEOEEEOEEEEE" := by unfold Path; decide +kernel
  rw [show Y (9607897+10616832*j) = 259413239+286654464*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r1042R6 (j : Nat) :
    Path (X (266884+294912*j)) 15 (1442812+1594323*j) 10 245570 "EOOOEOEOEOOOOOE" := by
  have book : Path 800654 15 1442812 10 245570 "EOOOEOEOEOOOOOE" := by unfold Path; decide +kernel
  rw [show X (266884+294912*j) = 800654+884736*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r1042L7 (j : Nat) :
    Path (Y (266884+294912*j)) 15 (5939+6561*j) 3 50176 "EEEEEEEEEEOEEOO" := by
  have book : Path 7205888 15 5939 3 50176 "EEEEEEEEEEOEEOO" := by unfold Path; decide +kernel
  rw [show Y (266884+294912*j) = 7205888+7962624*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1042R7 (j : Nat) :
    Path (X (800856+884736*j)) 15 (5939+6561*j) 4 982 "EOEEEOEOOEEEEEE" := by
  have book : Path 2402570 15 5939 4 982 "EOEEEOEOOEEEEEE" := by unfold Path; decide +kernel
  rw [show X (800856+884736*j) = 2402570+2654208*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1042L8 (j : Nat) :
    Path (Y (800856+884736*j)) 15 (481058+531441*j) 6 45316 "EEOOOEEEOEEEEOO" := by
  have book : Path 21623132 15 481058 6 45316 "EEOOOEEEOEEEEOO" := by unfold Path; decide +kernel
  rw [show Y (800856+884736*j) = 21623132+23887872*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1042R8 (j : Nat) :
    Path (X (50052+55296*j)) 11 (481058+531441*j) 8 20146 "EOOOEOEOOOO" := by
  have book : Path 150158 11 481058 8 20146 "EOOOEOEOOOO" := by unfold Path; decide +kernel
  rw [show X (50052+55296*j) = 150158+165888*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1042L9 (j : Nat) :
    Path (Y (50052+55296*j)) 11 (17819+19683*j) 3 4864 "EEEEEEEEOOO" := by
  have book : Path 1351424 11 17819 3 4864 "EEEEEEEEOOO" := by unfold Path; decide +kernel
  rw [show Y (50052+55296*j) = 1351424+1492992*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1042R9 (j : Nat) :
    Path (Y (1042+1152*j)) 7 (17819+19683*j) 4 358 "EOEEOOO" := by
  have book : Path 28154 7 17819 4 358 "EOEEOOO" := by unfold Path; decide +kernel
  rw [show Y (1042+1152*j) = 28154+31104*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

private theorem paid1042_0 (rem : Outside01) (j : Nat) : Transfer (5560+6144*j) := by
  refine exterior rem ⟨1, 2781+3072*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=1390+1536*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid1042_1 (rem : Outside01) (j : Nat) : Transfer (25023+27648*j) := by
  refine exterior rem ⟨0, 25025+27648*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid1042_2 (rem : Outside01) (j : Nat) : Transfer (266919+294912*j) := by
  refine exterior rem ⟨0, 266921+294912*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid1042_3 (rem : Outside01) (j : Nat) : Transfer (16680+18432*j) := by
  refine exterior rem ⟨1, 8341+9216*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=4170+4608*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid1042_4 (rem : Outside01) (j : Nat) : Transfer (177927+196608*j) := by
  refine exterior rem ⟨0, 177929+196608*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    omega

private theorem paid1042_5 (rem : Outside01) (j : Nat) : Transfer (9607897+10616832*j) := by
  refine exterior rem ⟨0, 9607899+10616832*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    exfalso
    omega
  · intro b eq
    rw [show b=2401974+2654208*j by omega]
    omega

private theorem paid1042_6 (rem : Outside01) (j : Nat) : Transfer (266884+294912*j) := by
  refine exterior rem ⟨1, 133443+147456*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=66721+73728*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid1042_7 (rem : Outside01) (j : Nat) : Transfer (800856+884736*j) := by
  refine exterior rem ⟨1, 400429+442368*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=200214+221184*j by omega]
    constructor <;> omega
  · intro b eq
    omega

private theorem paid1042_8 (rem : Outside01) (j : Nat) : Transfer (50052+55296*j) := by
  refine exterior rem ⟨1, 25027+27648*j,
    by decide, by omega, by omega⟩ ?_ (by omega) (by omega) (by omega) (by omega)
  apply eligible
  · omega
  · omega
  · intro b eq
    rw [show b=12513+13824*j by omega]
    constructor <;> omega
  · intro b eq
    omega

theorem transfer1042 (rem : Outside01) (j : Nat) : Transfer (1042+1152*j) := by
  intro hx
  have h0 := paid1042_0 rem j (transport (r1042L0 j) (r1042R0 j) hx)
  have h1 := paid1042_1 rem j (transport (r1042L1 j) (r1042R1 j) h0)
  have h2 := paid1042_2 rem j (transport (r1042L2 j) (r1042R2 j) h1)
  have h3 := paid1042_3 rem j (transport (r1042L3 j) (r1042R3 j) h2)
  have h4 := paid1042_4 rem j (transport (r1042L4 j) (r1042R4 j) h3)
  have h5 := paid1042_5 rem j (transport (r1042L5 j) (r1042R5 j) h4)
  have h6 := paid1042_6 rem j (transport (r1042L6 j) (r1042R6 j) h5)
  have h7 := paid1042_7 rem j (transport (r1042L7 j) (r1042R7 j) h6)
  have h8 := paid1042_8 rem j (transport (r1042L8 j) (r1042R8 j) h7)
  exact transport (r1042L9 j) (r1042R9 j) h8

-- Reassemble only subdivisions already certified in this file.
theorem transfer58mod96 (rem : Outside01) (j : Nat) : Transfer (58+96*j) := by
  by_cases zero : j%3=0
  · rw [show 58+96*j=58+288*(j/3) by omega]
    exact transfer58 rem (j/3)
  by_cases one : j%3=1
  · rw [show 58+96*j=154+288*(j/3) by omega]
    exact transfer154 rem (j/3)
  · rw [show 58+96*j=250+288*(j/3) by omega]
    exact transfer250 rem (j/3)

private theorem transfer178mod288 (rem : Outside01) (j : Nat) :
    Transfer (178+288*j) := by
  by_cases zero : j%4=0
  · rw [show 178+288*j=178+1152*(j/4) by omega]
    exact transfer178 rem (j/4)
  by_cases one : j%4=1
  · rw [show 178+288*j=466+1152*(j/4) by omega]
    exact transfer466 rem (j/4)
  by_cases two : j%4=2
  · rw [show 178+288*j=754+1152*(j/4) by omega]
    exact transfer754 rem (j/4)
  · rw [show 178+288*j=1042+1152*(j/4) by omega]
    exact transfer1042 rem (j/4)

theorem transfer82mod96 (rem : Outside01) (j : Nat) : Transfer (82+96*j) := by
  by_cases zero : j%3=0
  · rw [show 82+96*j=82+288*(j/3) by omega]
    exact transfer82 rem (j/3)
  by_cases one : j%3=1
  · rw [show 82+96*j=178+288*(j/3) by omega]
    exact transfer178mod288 rem (j/3)
  · rw [show 82+96*j=274+288*(j/3) by omega]
    exact transfer274 rem (j/3)

end Base0Rank2Partial
