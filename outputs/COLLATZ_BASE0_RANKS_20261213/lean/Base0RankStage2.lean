import CollatzResidualBase0Full70

namespace Base0RankStage2
open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768Complete (Removed support32 liftAffine)
open CollatzResidualBase0Inversion95 (Nexo Monks)
open Base0Variable620 (Path)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def Outside : Prop :=
  ∀ i, LowRank i → Eligible0 i → ¬Removed i → i%32≠15 →
    ¬Base0Direct27.Direct i → ¬Nexo i → ¬Monks i →
    ¬(∃ j, i=6+96*j) → i%128≠84 → i%32≠6 → i%8≠6 → Transfer i

private theorem neighbor_two {i : Nat} (two : i%4=2) :
    ¬Fusion701Pruned.NeighborGuard i := by
  rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega

private theorem neighbor_odd_book {i b : Nat} (eq : i=4*b) (odd : (9*b+1)%2=1) :
    ¬Fusion701Pruned.NeighborGuard i := by
  rintro (⟨c,k,d,h,book,_⟩ | ⟨c,_,_,h,_,_⟩)
  · have same : c=b := by omega
    subst c
    have even : 9*b+1 = 2*(4^k*d) := by simpa [Nat.mul_assoc] using book
    omega
  · omega

private theorem neighbor_even_book {i b core : Nat} (eq : i=4*b)
    (value : 9*b+1=2*core) (odd : core%2=1) (phase : core%8≠1) :
    ¬Fusion701Pruned.NeighborGuard i := by
  rintro (⟨c,k,d,h,book,guard⟩ | ⟨c,_,_,h,_,_⟩)
  · have same : c=b := by omega
    subst c
    cases k with
    | zero =>
      simp at book guard
      omega
    | succ k =>
      have multiple : 9*b+1 = 8*(4^k*d) := by
        calc
          9*b+1 = 2*4^(k+1)*d := book
          _ = 2*(4^k*4)*d := by rw [Nat.pow_succ]
          _ = (2*4)*(4^k*d) := by ac_rfl
          _ = 8*(4^k*d) := rfl
      omega
  · omega

private theorem exterior (rem : Outside) {i : Nat}
    (low : LowRank i) (eligible : Eligible0 i)
    (no6 : i%32≠6) (no15 : i%32≠15) (no28 : i%32≠28)
    (no84 : i%128≠84) (no8 : i%8≠6) : Transfer i := by
  by_cases direct : Base0Direct27.Direct i
  · exact Base0Direct27.transfer i direct
  · refine rem i low eligible (fun hit => no28 (support32 hit)) no15 direct
      (fun hit => no84 (CollatzResidualBase0Six84.nexo_in_phase84 hit))
      (fun hit => no84 (CollatzResidualBase0Six84.monks_in_phase84 hit))
      ?_ no84 no6 no8
    rintro ⟨j,rfl⟩
    exact no6 (by omega)

private theorem transport {x y m k l ox oy bx by' : Nat} {wx wy : String}
    (left : Path x k m ox bx wx) (right : Path y l m oy by' wy)
    (hx : Converges x) : Converges y := by
  have reached := (converges_shift x k).mpr hx
  rw [left.1] at reached
  exact (converges_shift y l).mp (by rwa [right.1])

def a22 (j : Nat) := 22+96*j
def u22_1 (j : Nat) := 738+3072*j
def u22_2 (j : Nat) := 1474+6144*j
def u22_3 (j : Nat) := 5866+24576*j
def u22_4 (j : Nat) := 29700+124416*j
def u22_5 (j : Nat) := 2932+12288*j
def u22_6 (j : Nat) := 546+2304*j
def t22_0 (j : Nat) := 20+81*j
def t22_1 (j : Nat) := 1579+6561*j
def t22_2 (j : Nat) := 175+729*j
def t22_3 (j : Nat) := 42290+177147*j
def t22_4 (j : Nat) := 4699+19683*j
def t22_5 (j : Nat) := 58+243*j
def t22_6 (j : Nat) := 173+729*j

def a54 (j : Nat) := 54+96*j
def u54_1 (j : Nat) := 1762+3072*j
def u54_2 (j : Nat) := 3522+6144*j
def u54_3 (j : Nat) := 2634+4608*j
def u54_4 (j : Nat) := 1755+3072*j
def u54_5 (j : Nat) := 84234+147456*j
def u54_6 (j : Nat) := 5262+9216*j
def u54_7 (j : Nat) := 17760+31104*j
def u54_8 (j : Nat) := 2273322+3981312*j
def u54_9 (j : Nat) := 112260+196608*j
def u54_10 (j : Nat) := 1314+2304*j
def t54_0 (j : Nat) := 47+81*j
def t54_1 (j : Nat) := 3766+6561*j
def t54_2 (j : Nat) := 418+729*j
def t54_3 (j : Nat) := 3752+6561*j
def t54_4 (j : Nat) := 1250+2187*j
def t54_5 (j : Nat) := 3748+6561*j
def t54_6 (j : Nat) := 11240+19683*j
def t54_7 (j : Nat) := 33718+59049*j
def t54_8 (j : Nat) := 303452+531441*j
def t54_9 (j : Nat) := 139+243*j
def t54_10 (j : Nat) := 416+729*j

theorem e22_0_left (j : Nat) :
    Path (X (a22 j)) 5 (t22_0 j) 2 28 "EEOEO" := by
  have book : Path 68 5 20 2 28 "EEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (a22 j) = 68+288*j by unfold X a22; omega,
      show t22_0 j = 20+81*j by rfl]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem e22_0_right (j : Nat) :
    Path (X (u22_1 j)) 10 (t22_0 j) 2 536 "EEEOEEEEEO" := by
  have book : Path 2216 10 20 2 536 "EEEOEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (u22_1 j) = 2216+9216*j by unfold X u22_1; omega,
      show t22_0 j = 20+81*j by rfl]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem e22_1_left (j : Nat) :
    Path (Y (u22_1 j)) 10 (t22_1 j) 4 1270 "EOEEEEOOOE" := by
  have book : Path 19946 10 1579 4 1270 "EOEEEEOOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (u22_1 j) = 19946+82944*j by unfold Y u22_1; omega,
      show t22_1 j = 1579+6561*j by rfl]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem e22_1_right (j : Nat) :
    Path (X (u22_2 j)) 11 (t22_1 j) 6 8696 "EEEOEOOOOOE" := by
  have book : Path 4424 11 1579 6 8696 "EEEOEOOOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (u22_2 j) = 4424+18432*j by unfold X u22_2; omega,
      show t22_1 j = 1579+6561*j by rfl]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem e22_2_left (j : Nat) :
    Path (Y (u22_2 j)) 11 (t22_2 j) 2 38 "EOEEEOEEEEE" := by
  have book : Path 39818 11 175 2 38 "EOEEEOEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (u22_2 j) = 39818+165888*j by unfold Y u22_2; omega,
      show t22_2 j = 175+729*j by rfl]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem e22_2_right (j : Nat) :
    Path (X (u22_3 j)) 13 (t22_2 j) 4 8000 "EEEEEEOOEEOOE" := by
  have book : Path 17600 13 175 4 8000 "EEEEEEOOEEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (u22_3 j) = 17600+73728*j by unfold X u22_3; omega,
      show t22_2 j = 175+729*j by rfl]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem e22_3_left (j : Nat) :
    Path (Y (u22_3 j)) 13 (t22_3 j) 7 14506 "EOEOEOOOEOEEO" := by
  have book : Path 158402 13 42290 7 14506 "EOEOEOOOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (u22_3 j) = 158402+663552*j by unfold Y u22_3; omega,
      show t22_3 j = 42290+177147*j by rfl]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem e22_3_right (j : Nat) :
    Path (X (u22_4 j)) 9 (t22_3 j) 5 694 "EOOOEOEEO" := by
  have book : Path 89102 9 42290 5 694 "EOOOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (u22_4 j) = 89102+373248*j by unfold X u22_4; omega,
      show t22_3 j = 42290+177147*j by rfl]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem e22_4_left (j : Nat) :
    Path (Y (u22_4 j)) 9 (t22_4 j) 1 128 "EEEEEEEOE" := by
  have book : Path 801920 9 4699 1 128 "EEEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (u22_4 j) = 801920+3359232*j by unfold Y u22_4; omega,
      show t22_4 j = 4699+19683*j by rfl]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem e22_4_right (j : Nat) :
    Path (X (u22_5 j)) 12 (t22_4 j) 7 5878 "EOOOOEOEOEOE" := by
  have book : Path 8798 12 4699 7 5878 "EOOOOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (u22_5 j) = 8798+36864*j by unfold X u22_5; omega,
      show t22_4 j = 4699+19683*j by rfl]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem e22_5_left (j : Nat) :
    Path (Y (u22_5 j)) 12 (t22_5 j) 1 16 "EEEEOEEEEEEE" := by
  have book : Path 79184 12 58 1 16 "EEEEOEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (u22_5 j) = 79184+331776*j by unfold Y u22_5; omega,
      show t22_5 j = 58+243*j by rfl]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem e22_5_right (j : Nat) :
    Path (X (u22_6 j)) 8 (t22_5 j) 2 88 "EEEOEEOE" := by
  have book : Path 1640 8 58 2 88 "EEEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (u22_6 j) = 1640+6912*j by unfold X u22_6; omega,
      show t22_5 j = 58+243*j by rfl]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem e22_6_left (j : Nat) :
    Path (Y (u22_6 j)) 8 (t22_6 j) 1 2 "EOEEEEEE" := by
  have book : Path 14762 8 173 1 2 "EOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (u22_6 j) = 14762+62208*j by unfold Y u22_6; omega,
      show t22_6 j = 173+729*j by rfl]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem e22_6_right (j : Nat) :
    Path (Y (a22 j)) 5 (t22_6 j) 2 10 "EOOEE" := by
  have book : Path 614 5 173 2 10 "EOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (a22 j) = 614+2592*j by unfold Y a22; omega,
      show t22_6 j = 173+729*j by rfl]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem e54_0_left (j : Nat) :
    Path (X (a54 j)) 5 (t54_0 j) 2 28 "EEOEO" := by
  have book : Path 164 5 47 2 28 "EEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (a54 j) = 164+288*j by unfold X a54; omega,
      show t54_0 j = 47+81*j by rfl]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem e54_0_right (j : Nat) :
    Path (X (u54_1 j)) 10 (t54_0 j) 2 536 "EEEOEEEEEO" := by
  have book : Path 5288 10 47 2 536 "EEEOEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (u54_1 j) = 5288+9216*j by unfold X u54_1; omega,
      show t54_0 j = 47+81*j by rfl]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem e54_1_left (j : Nat) :
    Path (Y (u54_1 j)) 10 (t54_1 j) 4 1270 "EOEEEEOOOE" := by
  have book : Path 47594 10 3766 4 1270 "EOEEEEOOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (u54_1 j) = 47594+82944*j by unfold Y u54_1; omega,
      show t54_1 j = 3766+6561*j by rfl]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem e54_1_right (j : Nat) :
    Path (X (u54_2 j)) 11 (t54_1 j) 6 8696 "EEEOEOOOOOE" := by
  have book : Path 10568 11 3766 6 8696 "EEEOEOOOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (u54_2 j) = 10568+18432*j by unfold X u54_2; omega,
      show t54_1 j = 3766+6561*j by rfl]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem e54_2_left (j : Nat) :
    Path (Y (u54_2 j)) 11 (t54_2 j) 2 38 "EOEEEOEEEEE" := by
  have book : Path 95114 11 418 2 38 "EOEEEOEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (u54_2 j) = 95114+165888*j by unfold Y u54_2; omega,
      show t54_2 j = 418+729*j by rfl]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem e54_2_right (j : Nat) :
    Path (X (u54_3 j)) 9 (t54_2 j) 3 608 "EEEEEOOOE" := by
  have book : Path 7904 9 418 3 608 "EEEEEOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (u54_3 j) = 7904+13824*j by unfold X u54_3; omega,
      show t54_2 j = 418+729*j by rfl]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem e54_3_left (j : Nat) :
    Path (Y (u54_3 j)) 9 (t54_3 j) 3 298 "EOEOEEEEO" := by
  have book : Path 71138 9 3752 3 298 "EOEOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (u54_3 j) = 71138+124416*j by unfold Y u54_3; omega,
      show t54_3 j = 3752+6561*j by rfl]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem e54_3_right (j : Nat) :
    Path (X (u54_4 j)) 10 (t54_3 j) 6 2405 "OOEEOOEEOO" := by
  have book : Path 5267 10 3752 6 2405 "OOEEOOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (u54_4 j) = 5267+9216*j by unfold X u54_4; omega,
      show t54_3 j = 3752+6561*j by rfl]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem e54_4_left (j : Nat) :
    Path (Y (u54_4 j)) 10 (t54_4 j) 3 65 "OEEOEOEEEE" := by
  have book : Path 47405 10 1250 3 65 "OEEOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (u54_4 j) = 47405+82944*j by unfold Y u54_4; omega,
      show t54_4 j = 1250+2187*j by rfl]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem e54_4_right (j : Nat) :
    Path (X (u54_5 j)) 14 (t54_4 j) 4 10976 "EEEEEOEOOEEEEO" := by
  have book : Path 252704 14 1250 4 10976 "EEEEEOEOOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (u54_5 j) = 252704+442368*j by unfold X u54_5; omega,
      show t54_4 j = 1250+2187*j by rfl]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem e54_5_left (j : Nat) :
    Path (Y (u54_5 j)) 14 (t54_5 j) 3 106 "EOEOEEOEEEEEEE" := by
  have book : Path 2274338 14 3748 3 106 "EOEOEEOEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (u54_5 j) = 2274338+3981312*j by unfold Y u54_5; omega,
      show t54_5 j = 3748+6561*j by rfl]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem e54_5_right (j : Nat) :
    Path (X (u54_6 j)) 10 (t54_5 j) 5 1468 "EEOOEOEOOE" := by
  have book : Path 15788 10 3748 5 1468 "EEOOEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (u54_6 j) = 15788+27648*j by unfold X u54_6; omega,
      show t54_5 j = 3748+6561*j by rfl]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem e54_6_left (j : Nat) :
    Path (Y (u54_6 j)) 10 (t54_6 j) 4 146 "EOOOEOEEEE" := by
  have book : Path 142094 10 11240 4 146 "EOOOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (u54_6 j) = 142094+248832*j by unfold Y u54_6; omega,
      show t54_6 j = 11240+19683*j by rfl]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem e54_6_right (j : Nat) :
    Path (X (u54_7 j)) 7 (t54_6 j) 3 106 "EOEOEEO" := by
  have book : Path 53282 7 11240 3 106 "EOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (u54_7 j) = 53282+93312*j by unfold X u54_7; omega,
      show t54_6 j = 11240+19683*j by rfl]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem e54_7_left (j : Nat) :
    Path (Y (u54_7 j)) 7 (t54_7 j) 2 44 "EEOEEOE" := by
  have book : Path 479540 7 33718 2 44 "EEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (u54_7 j) = 479540+839808*j by unfold Y u54_7; omega,
      show t54_7 j = 33718+59049*j by rfl]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem e54_7_right (j : Nat) :
    Path (X (u54_8 j)) 14 (t54_7 j) 4 18304 "EEEEEEEOEOEOOE" := by
  have book : Path 6819968 14 33718 4 18304 "EEEEEEEOEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (u54_8 j) = 6819968+11943936*j by unfold X u54_8; omega,
      show t54_7 j = 33718+59049*j by rfl]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem e54_8_left (j : Nat) :
    Path (Y (u54_8 j)) 14 (t54_8 j) 4 734 "EOEOEOEEEOEEEE" := by
  have book : Path 61379714 14 303452 4 734 "EOEOEOEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (u54_8 j) = 61379714+107495424*j by unfold Y u54_8; omega,
      show t54_8 j = 303452+531441*j by rfl]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem e54_8_right (j : Nat) :
    Path (X (u54_9 j)) 16 (t54_8 j) 10 389954 "EOOOEOEOEOEOEOOO" := by
  have book : Path 336782 16 303452 10 389954 "EOOOEOEOEOEOEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (u54_9 j) = 336782+589824*j by unfold X u54_9; omega,
      show t54_8 j = 303452+531441*j by rfl]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem e54_9_left (j : Nat) :
    Path (Y (u54_9 j)) 16 (t54_9 j) 1 16384 "EEEEEEEEEEEEEEOE" := by
  have book : Path 3031040 16 139 1 16384 "EEEEEEEEEEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (u54_9 j) = 3031040+5308416*j by unfold Y u54_9; omega,
      show t54_9 j = 139+243*j by rfl]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem e54_9_right (j : Nat) :
    Path (X (u54_10 j)) 8 (t54_9 j) 2 88 "EEEOEEOE" := by
  have book : Path 3944 8 139 2 88 "EEEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (u54_10 j) = 3944+6912*j by unfold X u54_10; omega,
      show t54_9 j = 139+243*j by rfl]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem e54_10_left (j : Nat) :
    Path (Y (u54_10 j)) 8 (t54_10 j) 1 2 "EOEEEEEE" := by
  have book : Path 35498 8 416 1 2 "EOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (u54_10 j) = 35498+62208*j by unfold Y u54_10; omega,
      show t54_10 j = 416+729*j by rfl]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem e54_10_right (j : Nat) :
    Path (Y (a54 j)) 5 (t54_10 j) 2 10 "EOOEE" := by
  have book : Path 1478 5 416 2 10 "EOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (a54 j) = 1478+2592*j by unfold Y a54; omega,
      show t54_10 j = 416+729*j by rfl]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem u22_1_admitted (j : Nat) : LowRank (u22_1 j) ∧ Eligible0 (u22_1 j) := by
  refine ⟨⟨2,185+768*j,by decide,by omega,by unfold u22_1; omega⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m,hm⟩
    unfold u22_1 at hm
    omega
  · rintro ⟨m,hm⟩
    unfold u22_1 at hm
    omega
  · exact neighbor_two (by unfold u22_1; omega)

theorem u22_2_admitted (j : Nat) : LowRank (u22_2 j) ∧ Eligible0 (u22_2 j) := by
  refine ⟨⟨2,369+1536*j,by decide,by omega,by unfold u22_2; omega⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m,hm⟩
    unfold u22_2 at hm
    omega
  · rintro ⟨m,hm⟩
    unfold u22_2 at hm
    omega
  · exact neighbor_two (by unfold u22_2; omega)

theorem u22_3_admitted (j : Nat) : LowRank (u22_3 j) ∧ Eligible0 (u22_3 j) := by
  refine ⟨⟨2,1467+6144*j,by decide,by omega,by unfold u22_3; omega⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m,hm⟩
    unfold u22_3 at hm
    omega
  · rintro ⟨m,hm⟩
    unfold u22_3 at hm
    omega
  · exact neighbor_two (by unfold u22_3; omega)

theorem u22_4_admitted (j : Nat) : LowRank (u22_4 j) ∧ Eligible0 (u22_4 j) := by
  refine ⟨⟨1,14851+62208*j,by decide,by omega,by unfold u22_4; omega⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m,hm⟩
    unfold u22_4 at hm
    omega
  · rintro ⟨m,hm⟩
    unfold u22_4 at hm
    omega
  · exact neighbor_even_book (b:=7425+31104*j)
      (core:=33413+139968*j)
      (by unfold u22_4; omega) (by omega) (by omega) (by omega)

theorem u22_5_admitted (j : Nat) : LowRank (u22_5 j) ∧ Eligible0 (u22_5 j) := by
  refine ⟨⟨1,1467+6144*j,by decide,by omega,by unfold u22_5; omega⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m,hm⟩
    unfold u22_5 at hm
    omega
  · rintro ⟨m,hm⟩
    unfold u22_5 at hm
    omega
  · exact neighbor_even_book (b:=733+3072*j)
      (core:=3299+13824*j)
      (by unfold u22_5; omega) (by omega) (by omega) (by omega)

theorem u22_6_admitted (j : Nat) : LowRank (u22_6 j) ∧ Eligible0 (u22_6 j) := by
  refine ⟨⟨2,137+576*j,by decide,by omega,by unfold u22_6; omega⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m,hm⟩
    unfold u22_6 at hm
    omega
  · rintro ⟨m,hm⟩
    unfold u22_6 at hm
    omega
  · exact neighbor_two (by unfold u22_6; omega)

theorem u54_1_admitted (j : Nat) : LowRank (u54_1 j) ∧ Eligible0 (u54_1 j) := by
  refine ⟨⟨2,441+768*j,by decide,by omega,by unfold u54_1; omega⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m,hm⟩
    unfold u54_1 at hm
    omega
  · rintro ⟨m,hm⟩
    unfold u54_1 at hm
    omega
  · exact neighbor_two (by unfold u54_1; omega)

theorem u54_2_admitted (j : Nat) : LowRank (u54_2 j) ∧ Eligible0 (u54_2 j) := by
  refine ⟨⟨2,881+1536*j,by decide,by omega,by unfold u54_2; omega⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m,hm⟩
    unfold u54_2 at hm
    omega
  · rintro ⟨m,hm⟩
    unfold u54_2 at hm
    omega
  · exact neighbor_two (by unfold u54_2; omega)

theorem u54_3_admitted (j : Nat) : LowRank (u54_3 j) ∧ Eligible0 (u54_3 j) := by
  refine ⟨⟨2,659+1152*j,by decide,by omega,by unfold u54_3; omega⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m,hm⟩
    unfold u54_3 at hm
    omega
  · rintro ⟨m,hm⟩
    unfold u54_3 at hm
    omega
  · exact neighbor_two (by unfold u54_3; omega)

theorem u54_4_admitted (j : Nat) : LowRank (u54_4 j) ∧ Eligible0 (u54_4 j) := by
  refine ⟨⟨0,1757+3072*j,by decide,by omega,by unfold u54_4; omega⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m,hm⟩
    unfold u54_4 at hm
    omega
  · rintro ⟨m,hm⟩
    unfold u54_4 at hm
    omega
  · rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩)
    · unfold u54_4 at eq; omega
    · unfold u54_4 at eq; omega

theorem u54_5_admitted (j : Nat) : LowRank (u54_5 j) ∧ Eligible0 (u54_5 j) := by
  refine ⟨⟨2,21059+36864*j,by decide,by omega,by unfold u54_5; omega⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m,hm⟩
    unfold u54_5 at hm
    omega
  · rintro ⟨m,hm⟩
    unfold u54_5 at hm
    omega
  · exact neighbor_two (by unfold u54_5; omega)

theorem u54_6_admitted (j : Nat) : LowRank (u54_6 j) ∧ Eligible0 (u54_6 j) := by
  refine ⟨⟨4,329+576*j,by decide,by omega,by unfold u54_6; omega⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m,hm⟩
    unfold u54_6 at hm
    omega
  · rintro ⟨m,hm⟩
    unfold u54_6 at hm
    omega
  · exact neighbor_two (by unfold u54_6; omega)

theorem u54_7_admitted (j : Nat) : LowRank (u54_7 j) ∧ Eligible0 (u54_7 j) := by
  refine ⟨⟨1,8881+15552*j,by decide,by omega,by unfold u54_7; omega⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m,hm⟩
    unfold u54_7 at hm
    omega
  · rintro ⟨m,hm⟩
    unfold u54_7 at hm
    omega
  · exact neighbor_odd_book (b:=4440+7776*j)
      (by unfold u54_7; omega) (by omega)

theorem u54_8_admitted (j : Nat) : LowRank (u54_8 j) ∧ Eligible0 (u54_8 j) := by
  refine ⟨⟨2,568331+995328*j,by decide,by omega,by unfold u54_8; omega⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m,hm⟩
    unfold u54_8 at hm
    omega
  · rintro ⟨m,hm⟩
    unfold u54_8 at hm
    omega
  · exact neighbor_two (by unfold u54_8; omega)

theorem u54_9_admitted (j : Nat) : LowRank (u54_9 j) ∧ Eligible0 (u54_9 j) := by
  refine ⟨⟨1,56131+98304*j,by decide,by omega,by unfold u54_9; omega⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m,hm⟩
    unfold u54_9 at hm
    omega
  · rintro ⟨m,hm⟩
    unfold u54_9 at hm
    omega
  · exact neighbor_even_book (b:=28065+49152*j)
      (core:=126293+221184*j)
      (by unfold u54_9; omega) (by omega) (by omega) (by omega)

theorem u54_10_admitted (j : Nat) : LowRank (u54_10 j) ∧ Eligible0 (u54_10 j) := by
  refine ⟨⟨2,329+576*j,by decide,by omega,by unfold u54_10; omega⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m,hm⟩
    unfold u54_10 at hm
    omega
  · rintro ⟨m,hm⟩
    unfold u54_10 at hm
    omega
  · exact neighbor_two (by unfold u54_10; omega)

theorem transfer22 (rem : Outside)
    (_phase14 : ∀ i, Eligible0 i → i%32=14 → Transfer i)
    (j : Nat) : Transfer (a22 j) := by
  have p1 : Transfer (u22_1 j) :=
    exterior rem (u22_1_admitted j).1 (u22_1_admitted j).2
      (by unfold u22_1; omega) (by unfold u22_1; omega)
      (by unfold u22_1; omega) (by unfold u22_1; omega)
      (by unfold u22_1; omega)
  have p2 : Transfer (u22_2 j) :=
    exterior rem (u22_2_admitted j).1 (u22_2_admitted j).2
      (by unfold u22_2; omega) (by unfold u22_2; omega)
      (by unfold u22_2; omega) (by unfold u22_2; omega)
      (by unfold u22_2; omega)
  have p3 : Transfer (u22_3 j) :=
    exterior rem (u22_3_admitted j).1 (u22_3_admitted j).2
      (by unfold u22_3; omega) (by unfold u22_3; omega)
      (by unfold u22_3; omega) (by unfold u22_3; omega)
      (by unfold u22_3; omega)
  have p4 : Transfer (u22_4 j) :=
    exterior rem (u22_4_admitted j).1 (u22_4_admitted j).2
      (by unfold u22_4; omega) (by unfold u22_4; omega)
      (by unfold u22_4; omega) (by unfold u22_4; omega)
      (by unfold u22_4; omega)
  have p5 : Transfer (u22_5 j) :=
    exterior rem (u22_5_admitted j).1 (u22_5_admitted j).2
      (by unfold u22_5; omega) (by unfold u22_5; omega)
      (by unfold u22_5; omega) (by unfold u22_5; omega)
      (by unfold u22_5; omega)
  have p6 : Transfer (u22_6 j) :=
    exterior rem (u22_6_admitted j).1 (u22_6_admitted j).2
      (by unfold u22_6; omega) (by unfold u22_6; omega)
      (by unfold u22_6; omega) (by unfold u22_6; omega)
      (by unfold u22_6; omega)
  intro hx
  have h1 := p1 (transport (e22_0_left j) (e22_0_right j) hx)
  have h2 := p2 (transport (e22_1_left j) (e22_1_right j) h1)
  have h3 := p3 (transport (e22_2_left j) (e22_2_right j) h2)
  have h4 := p4 (transport (e22_3_left j) (e22_3_right j) h3)
  have h5 := p5 (transport (e22_4_left j) (e22_4_right j) h4)
  have h6 := p6 (transport (e22_5_left j) (e22_5_right j) h5)
  exact transport (e22_6_left j) (e22_6_right j) h6

theorem transfer54 (rem : Outside)
    (phase14 : ∀ i, Eligible0 i → i%32=14 → Transfer i)
    (j : Nat) : Transfer (a54 j) := by
  have p1 : Transfer (u54_1 j) :=
    exterior rem (u54_1_admitted j).1 (u54_1_admitted j).2
      (by unfold u54_1; omega) (by unfold u54_1; omega)
      (by unfold u54_1; omega) (by unfold u54_1; omega)
      (by unfold u54_1; omega)
  have p2 : Transfer (u54_2 j) :=
    exterior rem (u54_2_admitted j).1 (u54_2_admitted j).2
      (by unfold u54_2; omega) (by unfold u54_2; omega)
      (by unfold u54_2; omega) (by unfold u54_2; omega)
      (by unfold u54_2; omega)
  have p3 : Transfer (u54_3 j) :=
    exterior rem (u54_3_admitted j).1 (u54_3_admitted j).2
      (by unfold u54_3; omega) (by unfold u54_3; omega)
      (by unfold u54_3; omega) (by unfold u54_3; omega)
      (by unfold u54_3; omega)
  have p4 : Transfer (u54_4 j) :=
    exterior rem (u54_4_admitted j).1 (u54_4_admitted j).2
      (by unfold u54_4; omega) (by unfold u54_4; omega)
      (by unfold u54_4; omega) (by unfold u54_4; omega)
      (by unfold u54_4; omega)
  have p5 : Transfer (u54_5 j) :=
    exterior rem (u54_5_admitted j).1 (u54_5_admitted j).2
      (by unfold u54_5; omega) (by unfold u54_5; omega)
      (by unfold u54_5; omega) (by unfold u54_5; omega)
      (by unfold u54_5; omega)
  have p6 : Transfer (u54_6 j) :=
    phase14 (u54_6 j) (u54_6_admitted j).2 (by unfold u54_6; omega)
  have p7 : Transfer (u54_7 j) :=
    exterior rem (u54_7_admitted j).1 (u54_7_admitted j).2
      (by unfold u54_7; omega) (by unfold u54_7; omega)
      (by unfold u54_7; omega) (by unfold u54_7; omega)
      (by unfold u54_7; omega)
  have p8 : Transfer (u54_8 j) :=
    exterior rem (u54_8_admitted j).1 (u54_8_admitted j).2
      (by unfold u54_8; omega) (by unfold u54_8; omega)
      (by unfold u54_8; omega) (by unfold u54_8; omega)
      (by unfold u54_8; omega)
  have p9 : Transfer (u54_9 j) :=
    exterior rem (u54_9_admitted j).1 (u54_9_admitted j).2
      (by unfold u54_9; omega) (by unfold u54_9; omega)
      (by unfold u54_9; omega) (by unfold u54_9; omega)
      (by unfold u54_9; omega)
  have p10 : Transfer (u54_10 j) :=
    exterior rem (u54_10_admitted j).1 (u54_10_admitted j).2
      (by unfold u54_10; omega) (by unfold u54_10; omega)
      (by unfold u54_10; omega) (by unfold u54_10; omega)
      (by unfold u54_10; omega)
  intro hx
  have h1 := p1 (transport (e54_0_left j) (e54_0_right j) hx)
  have h2 := p2 (transport (e54_1_left j) (e54_1_right j) h1)
  have h3 := p3 (transport (e54_2_left j) (e54_2_right j) h2)
  have h4 := p4 (transport (e54_3_left j) (e54_3_right j) h3)
  have h5 := p5 (transport (e54_4_left j) (e54_4_right j) h4)
  have h6 := p6 (transport (e54_5_left j) (e54_5_right j) h5)
  have h7 := p7 (transport (e54_6_left j) (e54_6_right j) h6)
  have h8 := p8 (transport (e54_7_left j) (e54_7_right j) h7)
  have h9 := p9 (transport (e54_8_left j) (e54_8_right j) h8)
  have h10 := p10 (transport (e54_9_left j) (e54_9_right j) h9)
  exact transport (e54_10_left j) (e54_10_right j) h10

theorem restore22 (rem : Outside)
    (phase14 : ∀ i, Eligible0 i → i%32=14 → Transfer i)
    (i : Nat) (eligible : Eligible0 i) (phase : i%32=22) : Transfer i := by
  have no86 : i%96≠86 := by
    intro hit
    exact eligible.1 ⟨(i+1)/3, by omega⟩
  have split : i%96=22 ∨ i%96=54 := by omega
  rcases split with first | second
  · obtain ⟨j,hj⟩ : ∃ j, i=22+96*j := ⟨i/96, by omega⟩
    rw [hj]
    exact transfer22 rem phase14 j
  · obtain ⟨j,hj⟩ : ∃ j, i=54+96*j := ⟨i/96, by omega⟩
    rw [hj]
    exact transfer54 rem phase14 j

end Base0RankStage2
