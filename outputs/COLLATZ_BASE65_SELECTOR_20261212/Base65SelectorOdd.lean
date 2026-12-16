import CollatzResidualBase0W768Complete

/-! Generated from the 32 odd rows of the pinned selector by generate.py. -/
namespace Base65SelectorOdd

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (Remaining0 outside liftAffine)

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

private theorem eligible {x : Nat} (ternary : (x+1)%3 ≠ 0)
    (reserve : (x+1)%8192 ≠ 0)
    (zeroGuard : ∀ b, x=4*b → (9*b+1)%8 ≠ 0 ∧ (9*b+1)%16 ≠ 2)
    (oneGuard : ∀ b, x=4*b+1 → (81*b+25)%32 ≠ 0) : Eligible0 x := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    omega
  · rintro ⟨m, hm⟩
    omega
  · rintro (⟨b, k, c, entry, eq, phase⟩ | ⟨b, k, c, entry, eq, _⟩)
    · obtain ⟨noEight, noTwo⟩ := zeroGuard b entry
      cases k with
      | zero =>
        simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul] at eq phase
        omega
      | succ k =>
        have scaled : 2*4^(k+1)*c = 8*(4^k*c) := by
          rw [Nat.pow_succ, show (8 : Nat) = 2*4 by decide]
          ac_rfl
        rw [scaled] at eq
        omega
    · have blocked := oneGuard b entry
      rw [Nat.mul_assoc] at eq
      omega

private theorem meet {x y z j k s t costX costY : Nat} {wordX wordY : String}
    (left : Path x j z s costX wordX) (right : Path y k z t costY wordY) :
    Converges x ↔ Converges y := by
  have hx := converges_shift x j
  have hy := converges_shift y k
  rw [left.1] at hx
  rw [right.1] at hy
  exact hx.symm.trans hy

private theorem transport {a u v : Nat}
    (left : Converges (X a) ↔ Converges (X u))
    (middle : Converges (Y u) ↔ Converges (X v))
    (right : Converges (Y v) ↔ Converges (Y a))
    (hu : Transfer u) (hv : Transfer v) : Transfer a :=
  fun ha => right.mp (hv (middle.mp (hu (left.mp ha))))

private theorem row01 (rem : Remaining0) (j : Nat) : Transfer (65+5184*j) := by
  have ax : Path (X (65+5184*j)) 1
      (296+23328*j) 1 1 "O" := by
    have book : Path 197 1 296 1 1 "O" := by
      unfold Path
      decide +kernel
    rw [show X (65+5184*j) = 197+15552*j by unfold X; omega]
    exact liftAffine (z:=7776) book (by decide) (by decide) j
  have ux : Path (X (11224+884736*j)) 10
      (296+23328*j) 2 38 "EOEEEOEEEE" := by
    have book : Path 33674 10 296 2 38 "EOEEEOEEEE" := by
      unfold Path
      decide +kernel
    rw [show X (11224+884736*j) = 33674+2654208*j by unfold X; omega]
    exact liftAffine (z:=2592) book (by decide) (by decide) j
  have uy : Path (Y (11224+884736*j)) 2
      (75767+5971968*j) 0 0 "EE" := by
    have book : Path 303068 2 75767 0 0 "EE" := by
      unfold Path
      decide +kernel
    rw [show Y (11224+884736*j) = 303068+23887872*j by unfold Y; omega]
    exact liftAffine (z:=5971968) book (by decide) (by decide) j
  have vx : Path (X (25255+1990656*j)) 0
      (75767+5971968*j) 0 0 "" := by
    have book : Path 75767 0 75767 0 0 "" := by
      unfold Path
      decide +kernel
    rw [show X (25255+1990656*j) = 75767+5971968*j by unfold X; omega]
    exact liftAffine (z:=5971968) book (by decide) (by decide) j
  have vy : Path (Y (25255+1990656*j)) 11
      (8990+708588*j) 3 85 "OEOEEEOEEEE" := by
    have book : Path 681905 11 8990 3 85 "OEOEEEOEEEE" := by
      unfold Path
      decide +kernel
    rw [show Y (25255+1990656*j) = 681905+53747712*j by unfold Y; omega]
    exact liftAffine (z:=26244) book (by decide) (by decide) j
  have ay : Path (Y (65+5184*j)) 4
      (8990+708588*j) 4 65 "OOOO" := by
    have book : Path 1775 4 8990 4 65 "OOOO" := by
      unfold Path
      decide +kernel
    rw [show Y (65+5184*j) = 1775+139968*j by unfold Y; omega]
    exact liftAffine (z:=8748) book (by decide) (by decide) j
  have paidU : Transfer (11224+884736*j) := by
    apply outside rem
    · exact ⟨1, 5613+442368*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  have paidV : Transfer (25255+1990656*j) := by
    apply outside rem
    · exact ⟨0, 25257+1990656*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  exact transport (meet ax ux) (meet uy vx) (meet vy ay) paidU paidV

private theorem row03 (rem : Remaining0) (j : Nat) : Transfer (2819+5184*j) := by
  have ax : Path (X (2819+5184*j)) 2
      (19034+34992*j) 2 5 "OO" := by
    have book : Path 8459 2 19034 2 5 "OO" := by
      unfold Path
      decide +kernel
    rw [show X (2819+5184*j) = 8459+15552*j by unfold X; omega]
    exact liftAffine (z:=3888) book (by decide) (by decide) j
  have ux : Path (X (25378+46656*j)) 2
      (19034+34992*j) 0 0 "EE" := by
    have book : Path 76136 2 19034 0 0 "EE" := by
      unfold Path
      decide +kernel
    rw [show X (25378+46656*j) = 76136+139968*j by unfold X; omega]
    exact liftAffine (z:=34992) book (by decide) (by decide) j
  have uy : Path (Y (25378+46656*j)) 0
      (685226+1259712*j) 0 0 "" := by
    have book : Path 685226 0 685226 0 0 "" := by
      unfold Path
      decide +kernel
    rw [show Y (25378+46656*j) = 685226+1259712*j by unfold Y; omega]
    exact liftAffine (z:=1259712) book (by decide) (by decide) j
  have vx : Path (X (240627+442368*j)) 8
      (685226+1259712*j) 5 287 "OOEOOOEE" := by
    have book : Path 721883 8 685226 5 287 "OOEOOOEE" := by
      unfold Path
      decide +kernel
    rw [show X (240627+442368*j) = 721883+1327104*j by unfold X; omega]
    exact liftAffine (z:=5184) book (by decide) (by decide) j
  have vy : Path (Y (240627+442368*j)) 14
      (32120+59049*j) 4 1211 "OEEEEOEOEOEEEE" := by
    have book : Path 6496949 14 32120 4 1211 "OEEEEOEOEOEEEE" := by
      unfold Path
      decide +kernel
    rw [show Y (240627+442368*j) = 6496949+11943936*j by unfold Y; omega]
    exact liftAffine (z:=729) book (by decide) (by decide) j
  have ay : Path (Y (2819+5184*j)) 6
      (32120+59049*j) 3 89 "OEEEOO" := by
    have book : Path 76133 6 32120 3 89 "OEEEOO" := by
      unfold Path
      decide +kernel
    rw [show Y (2819+5184*j) = 76133+139968*j by unfold Y; omega]
    exact liftAffine (z:=2187) book (by decide) (by decide) j
  have paidU : Transfer (25378+46656*j) := by
    apply outside rem
    · exact ⟨2, 6345+11664*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  have paidV : Transfer (240627+442368*j) := by
    apply outside rem
    · exact ⟨0, 240629+442368*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  exact transport (meet ax ux) (meet uy vx) (meet vy ay) paidU paidV

private theorem row05 (rem : Remaining0) (j : Nat) : Transfer (389+5184*j) := by
  have ax : Path (X (389+5184*j)) 1
      (1754+23328*j) 1 1 "O" := by
    have book : Path 1169 1 1754 1 1 "O" := by
      unfold Path
      decide +kernel
    rw [show X (389+5184*j) = 1169+15552*j by unfold X; omega]
    exact liftAffine (z:=7776) book (by decide) (by decide) j
  have ux : Path (X (12472+165888*j)) 6
      (1754+23328*j) 1 2 "EOEEEE" := by
    have book : Path 37418 6 1754 1 2 "EOEEEE" := by
      unfold Path
      decide +kernel
    rw [show X (12472+165888*j) = 37418+497664*j by unfold X; omega]
    exact liftAffine (z:=7776) book (by decide) (by decide) j
  have uy : Path (Y (12472+165888*j)) 0
      (336764+4478976*j) 0 0 "" := by
    have book : Path 336764 0 336764 0 0 "" := by
      unfold Path
      decide +kernel
    rw [show Y (12472+165888*j) = 336764+4478976*j by unfold Y; omega]
    exact liftAffine (z:=4478976) book (by decide) (by decide) j
  have vx : Path (X (399126+5308416*j)) 5
      (336764+4478976*j) 2 28 "EEOEO" := by
    have book : Path 1197380 5 336764 2 28 "EEOEO" := by
      unfold Path
      decide +kernel
    rw [show X (399126+5308416*j) = 1197380+15925248*j by unfold X; omega]
    exact liftAffine (z:=497664) book (by decide) (by decide) j
  have vy : Path (Y (399126+5308416*j)) 14
      (17759+236196*j) 3 62 "EOOEEOEEEEEEEE" := by
    have book : Path 10776422 14 17759 3 62 "EOOEEOEEEEEEEE" := by
      unfold Path
      decide +kernel
    rw [show Y (399126+5308416*j) = 10776422+143327232*j by unfold Y; omega]
    exact liftAffine (z:=8748) book (by decide) (by decide) j
  have ay : Path (Y (389+5184*j)) 4
      (17759+236196*j) 3 23 "OOEO" := by
    have book : Path 10523 4 17759 3 23 "OOEO" := by
      unfold Path
      decide +kernel
    rw [show Y (389+5184*j) = 10523+139968*j by unfold Y; omega]
    exact liftAffine (z:=8748) book (by decide) (by decide) j
  have paidU : Transfer (12472+165888*j) := by
    apply outside rem
    · exact ⟨1, 6237+82944*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  have paidV : Transfer (399126+5308416*j) := by
    apply outside rem
    · exact ⟨3, 49891+663552*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  exact transport (meet ax ux) (meet uy vx) (meet vy ay) paidU paidV

private theorem row07 (rem : Remaining0) (j : Nat) : Transfer (3143+5184*j) := by
  have ax : Path (X (3143+5184*j)) 1
      (14147+23328*j) 1 1 "O" := by
    have book : Path 9431 1 14147 1 1 "O" := by
      unfold Path
      decide +kernel
    rw [show X (3143+5184*j) = 9431+15552*j by unfold X; omega]
    exact liftAffine (z:=7776) book (by decide) (by decide) j
  have ux : Path (X (402402+663552*j)) 8
      (14147+23328*j) 1 8 "EEEOEEEE" := by
    have book : Path 1207208 8 14147 1 8 "EEEOEEEE" := by
      unfold Path
      decide +kernel
    rw [show X (402402+663552*j) = 1207208+1990656*j by unfold X; omega]
    exact liftAffine (z:=7776) book (by decide) (by decide) j
  have uy : Path (Y (402402+663552*j)) 6
      (509291+839808*j) 1 2 "EOEEEE" := by
    have book : Path 10864874 6 509291 1 2 "EOEEEE" := by
      unfold Path
      decide +kernel
    rw [show Y (402402+663552*j) = 10864874+17915904*j by unfold Y; omega]
    exact liftAffine (z:=279936) book (by decide) (by decide) j
  have vx : Path (X (150900+248832*j)) 3
      (509291+839808*j) 2 10 "EOO" := by
    have book : Path 452702 3 509291 2 10 "EOO" := by
      unfold Path
      decide +kernel
    rw [show X (150900+248832*j) = 452702+746496*j by unfold X; omega]
    exact liftAffine (z:=93312) book (by decide) (by decide) j
  have vy : Path (Y (150900+248832*j)) 7
      (95492+157464*j) 1 16 "EEEEOEE" := by
    have book : Path 4074320 7 95492 1 16 "EEEEOEE" := by
      unfold Path
      decide +kernel
    rw [show Y (150900+248832*j) = 4074320+6718464*j by unfold Y; omega]
    exact liftAffine (z:=52488) book (by decide) (by decide) j
  have ay : Path (Y (3143+5184*j)) 3
      (95492+157464*j) 2 7 "OEO" := by
    have book : Path 84881 3 95492 2 7 "OEO" := by
      unfold Path
      decide +kernel
    rw [show Y (3143+5184*j) = 84881+139968*j by unfold Y; omega]
    exact liftAffine (z:=17496) book (by decide) (by decide) j
  have paidU : Transfer (402402+663552*j) := by
    apply outside rem
    · exact ⟨2, 100601+165888*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  have paidV : Transfer (150900+248832*j) := by
    apply outside rem
    · exact ⟨1, 75451+124416*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  exact transport (meet ax ux) (meet uy vx) (meet vy ay) paidU paidV

private theorem row09 (rem : Remaining0) (j : Nat) : Transfer (713+5184*j) := by
  have ax : Path (X (713+5184*j)) 1
      (3212+23328*j) 1 1 "O" := by
    have book : Path 2141 1 3212 1 1 "O" := by
      unfold Path
      decide +kernel
    rw [show X (713+5184*j) = 2141+15552*j by unfold X; omega]
    exact liftAffine (z:=7776) book (by decide) (by decide) j
  have ux : Path (X (22840+165888*j)) 6
      (3212+23328*j) 1 2 "EOEEEE" := by
    have book : Path 68522 6 3212 1 2 "EOEEEE" := by
      unfold Path
      decide +kernel
    rw [show X (22840+165888*j) = 68522+497664*j by unfold X; omega]
    exact liftAffine (z:=7776) book (by decide) (by decide) j
  have uy : Path (Y (22840+165888*j)) 0
      (616700+4478976*j) 0 0 "" := by
    have book : Path 616700 0 616700 0 0 "" := by
      unfold Path
      decide +kernel
    rw [show Y (22840+165888*j) = 616700+4478976*j by unfold Y; omega]
    exact liftAffine (z:=4478976) book (by decide) (by decide) j
  have vx : Path (X (730902+5308416*j)) 5
      (616700+4478976*j) 2 28 "EEOEO" := by
    have book : Path 2192708 5 616700 2 28 "EEOEO" := by
      unfold Path
      decide +kernel
    rw [show X (730902+5308416*j) = 2192708+15925248*j by unfold X; omega]
    exact liftAffine (z:=497664) book (by decide) (by decide) j
  have vy : Path (Y (730902+5308416*j)) 15
      (48782+354294*j) 4 4282 "EOOEEOEEEEEEOEE" := by
    have book : Path 19734374 15 48782 4 4282 "EOOEEOEEEEEEOEE" := by
      unfold Path
      decide +kernel
    rw [show Y (730902+5308416*j) = 19734374+143327232*j by unfold Y; omega]
    exact liftAffine (z:=4374) book (by decide) (by decide) j
  have ay : Path (Y (713+5184*j)) 5
      (48782+354294*j) 4 73 "OOOEO" := by
    have book : Path 19271 5 48782 4 73 "OOOEO" := by
      unfold Path
      decide +kernel
    rw [show Y (713+5184*j) = 19271+139968*j by unfold Y; omega]
    exact liftAffine (z:=4374) book (by decide) (by decide) j
  have paidU : Transfer (22840+165888*j) := by
    apply outside rem
    · exact ⟨1, 11421+82944*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  have paidV : Transfer (730902+5308416*j) := by
    apply outside rem
    · exact ⟨3, 91363+663552*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  exact transport (meet ax ux) (meet uy vx) (meet vy ay) paidU paidV

private theorem row11 (rem : Remaining0) (j : Nat) : Transfer (3467+5184*j) := by
  have ax : Path (X (3467+5184*j)) 1
      (15605+23328*j) 1 1 "O" := by
    have book : Path 10403 1 15605 1 1 "O" := by
      unfold Path
      decide +kernel
    rw [show X (3467+5184*j) = 10403+15552*j by unfold X; omega]
    exact liftAffine (z:=7776) book (by decide) (by decide) j
  have ux : Path (X (20806+31104*j)) 2
      (15605+23328*j) 0 0 "EE" := by
    have book : Path 62420 2 15605 0 0 "EE" := by
      unfold Path
      decide +kernel
    rw [show X (20806+31104*j) = 62420+93312*j by unfold X; omega]
    exact liftAffine (z:=23328) book (by decide) (by decide) j
  have uy : Path (Y (20806+31104*j)) 0
      (561782+839808*j) 0 0 "" := by
    have book : Path 561782 0 561782 0 0 "" := by
      unfold Path
      decide +kernel
    rw [show Y (20806+31104*j) = 561782+839808*j by unfold Y; omega]
    exact liftAffine (z:=839808) book (by decide) (by decide) j
  have vx : Path (X (3551010+5308416*j)) 9
      (561782+839808*j) 3 520 "EEEOEEOEO" := by
    have book : Path 10653032 9 561782 3 520 "EEEOEEOEO" := by
      unfold Path
      decide +kernel
    rw [show X (3551010+5308416*j) = 10653032+15925248*j by unfold X; omega]
    exact liftAffine (z:=31104) book (by decide) (by decide) j
  have vy : Path (Y (3551010+5308416*j)) 14
      (52667+78732*j) 2 518 "EOEEEEEEEOEEEE" := by
    have book : Path 95877290 14 52667 2 518 "EOEEEEEEEOEEEE" := by
      unfold Path
      decide +kernel
    rw [show Y (3551010+5308416*j) = 95877290+143327232*j by unfold Y; omega]
    exact liftAffine (z:=8748) book (by decide) (by decide) j
  have ay : Path (Y (3467+5184*j)) 4
      (52667+78732*j) 2 11 "OEEO" := by
    have book : Path 93629 4 52667 2 11 "OEEO" := by
      unfold Path
      decide +kernel
    rw [show Y (3467+5184*j) = 93629+139968*j by unfold Y; omega]
    exact liftAffine (z:=8748) book (by decide) (by decide) j
  have paidU : Transfer (20806+31104*j) := by
    apply outside rem
    · exact ⟨3, 2601+3888*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  have paidV : Transfer (3551010+5308416*j) := by
    apply outside rem
    · exact ⟨2, 887753+1327104*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  exact transport (meet ax ux) (meet uy vx) (meet vy ay) paidU paidV

private theorem row13 (rem : Remaining0) (j : Nat) : Transfer (1037+5184*j) := by
  have ax : Path (X (1037+5184*j)) 1
      (4670+23328*j) 1 1 "O" := by
    have book : Path 3113 1 4670 1 1 "O" := by
      unfold Path
      decide +kernel
    rw [show X (1037+5184*j) = 3113+15552*j by unfold X; omega]
    exact liftAffine (z:=7776) book (by decide) (by decide) j
  have ux : Path (X (24906+124416*j)) 4
      (4670+23328*j) 0 0 "EEEE" := by
    have book : Path 74720 4 4670 0 0 "EEEE" := by
      unfold Path
      decide +kernel
    rw [show X (24906+124416*j) = 74720+373248*j by unfold X; omega]
    exact liftAffine (z:=23328) book (by decide) (by decide) j
  have uy : Path (Y (24906+124416*j)) 0
      (672482+3359232*j) 0 0 "" := by
    have book : Path 672482 0 672482 0 0 "" := by
      unfold Path
      decide +kernel
    rw [show Y (24906+124416*j) = 672482+3359232*j by unfold Y; omega]
    exact liftAffine (z:=3359232) book (by decide) (by decide) j
  have vx : Path (X (354228+1769472*j)) 7
      (672482+3359232*j) 4 130 "EOOOOEE" := by
    have book : Path 1062686 7 672482 4 130 "EOOOOEE" := by
      unfold Path
      decide +kernel
    rw [show X (354228+1769472*j) = 1062686+5308416*j by unfold X; omega]
    exact liftAffine (z:=41472) book (by decide) (by decide) j
  have vy : Path (Y (354228+1769472*j)) 15
      (23642+118098*j) 4 2800 "EEEEOEOEOEOEEEE" := by
    have book : Path 9564176 15 23642 4 2800 "EEEEOEOEOEOEEEE" := by
      unfold Path
      decide +kernel
    rw [show Y (354228+1769472*j) = 9564176+47775744*j by unfold Y; omega]
    exact liftAffine (z:=1458) book (by decide) (by decide) j
  have ay : Path (Y (1037+5184*j)) 5
      (23642+118098*j) 3 31 "OOEEO" := by
    have book : Path 28019 5 23642 3 31 "OOEEO" := by
      unfold Path
      decide +kernel
    rw [show Y (1037+5184*j) = 28019+139968*j by unfold Y; omega]
    exact liftAffine (z:=4374) book (by decide) (by decide) j
  have paidU : Transfer (24906+124416*j) := by
    apply outside rem
    · exact ⟨2, 6227+31104*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  have paidV : Transfer (354228+1769472*j) := by
    apply outside rem
    · exact ⟨1, 177115+884736*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  exact transport (meet ax ux) (meet uy vx) (meet vy ay) paidU paidV

private theorem row15 (rem : Remaining0) (j : Nat) : Transfer (3791+5184*j) := by
  have ax : Path (X (3791+5184*j)) 1
      (17063+23328*j) 1 1 "O" := by
    have book : Path 11375 1 17063 1 1 "O" := by
      unfold Path
      decide +kernel
    rw [show X (3791+5184*j) = 11375+15552*j by unfold X; omega]
    exact liftAffine (z:=7776) book (by decide) (by decide) j
  have ux : Path (X (22750+31104*j)) 2
      (17063+23328*j) 0 0 "EE" := by
    have book : Path 68252 2 17063 0 0 "EE" := by
      unfold Path
      decide +kernel
    rw [show X (22750+31104*j) = 68252+93312*j by unfold X; omega]
    exact liftAffine (z:=23328) book (by decide) (by decide) j
  have uy : Path (Y (22750+31104*j)) 0
      (614270+839808*j) 0 0 "" := by
    have book : Path 614270 0 614270 0 0 "" := by
      unfold Path
      decide +kernel
    rw [show Y (22750+31104*j) = 614270+839808*j by unfold Y; omega]
    exact liftAffine (z:=839808) book (by decide) (by decide) j
  have vx : Path (X (1092034+1492992*j)) 4
      (614270+839808*j) 1 8 "EEEO" := by
    have book : Path 3276104 4 614270 1 8 "EEEO" := by
      unfold Path
      decide +kernel
    rw [show X (1092034+1492992*j) = 3276104+4478976*j by unfold X; omega]
    exact liftAffine (z:=279936) book (by decide) (by decide) j
  have vy : Path (Y (1092034+1492992*j)) 10
      (259145+354294*j) 2 38 "EOEEEOEEEE" := by
    have book : Path 29484938 10 259145 2 38 "EOEEEOEEEE" := by
      unfold Path
      decide +kernel
    rw [show Y (1092034+1492992*j) = 29484938+40310784*j by unfold Y; omega]
    exact liftAffine (z:=39366) book (by decide) (by decide) j
  have ay : Path (Y (3791+5184*j)) 5
      (259145+354294*j) 4 103 "OEOOO" := by
    have book : Path 102377 5 259145 4 103 "OEOOO" := by
      unfold Path
      decide +kernel
    rw [show Y (3791+5184*j) = 102377+139968*j by unfold Y; omega]
    exact liftAffine (z:=4374) book (by decide) (by decide) j
  have paidU : Transfer (22750+31104*j) := by
    apply outside rem
    · exact ⟨5, 711+972*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  have paidV : Transfer (1092034+1492992*j) := by
    apply outside rem
    · exact ⟨2, 273009+373248*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  exact transport (meet ax ux) (meet uy vx) (meet vy ay) paidU paidV

private theorem row17 (rem : Remaining0) (j : Nat) : Transfer (1361+5184*j) := by
  have ax : Path (X (1361+5184*j)) 1
      (6128+23328*j) 1 1 "O" := by
    have book : Path 4085 1 6128 1 1 "O" := by
      unfold Path
      decide +kernel
    rw [show X (1361+5184*j) = 4085+15552*j by unfold X; omega]
    exact liftAffine (z:=7776) book (by decide) (by decide) j
  have ux : Path (X (232408+884736*j)) 10
      (6128+23328*j) 2 38 "EOEEEOEEEE" := by
    have book : Path 697226 10 6128 2 38 "EOEEEOEEEE" := by
      unfold Path
      decide +kernel
    rw [show X (232408+884736*j) = 697226+2654208*j by unfold X; omega]
    exact liftAffine (z:=2592) book (by decide) (by decide) j
  have uy : Path (Y (232408+884736*j)) 2
      (1568759+5971968*j) 0 0 "EE" := by
    have book : Path 6275036 2 1568759 0 0 "EE" := by
      unfold Path
      decide +kernel
    rw [show Y (232408+884736*j) = 6275036+23887872*j by unfold Y; omega]
    exact liftAffine (z:=5971968) book (by decide) (by decide) j
  have vx : Path (X (522919+1990656*j)) 0
      (1568759+5971968*j) 0 0 "" := by
    have book : Path 1568759 0 1568759 0 0 "" := by
      unfold Path
      decide +kernel
    rw [show X (522919+1990656*j) = 1568759+5971968*j by unfold X; omega]
    exact liftAffine (z:=5971968) book (by decide) (by decide) j
  have vy : Path (Y (522919+1990656*j)) 11
      (186137+708588*j) 3 85 "OEOEEEOEEEE" := by
    have book : Path 14118833 11 186137 3 85 "OEOEEEOEEEE" := by
      unfold Path
      decide +kernel
    rw [show Y (522919+1990656*j) = 14118833+53747712*j by unfold Y; omega]
    exact liftAffine (z:=26244) book (by decide) (by decide) j
  have ay : Path (Y (1361+5184*j)) 4
      (186137+708588*j) 4 65 "OOOO" := by
    have book : Path 36767 4 186137 4 65 "OOOO" := by
      unfold Path
      decide +kernel
    rw [show Y (1361+5184*j) = 36767+139968*j by unfold Y; omega]
    exact liftAffine (z:=8748) book (by decide) (by decide) j
  have paidU : Transfer (232408+884736*j) := by
    apply outside rem
    · exact ⟨1, 116205+442368*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  have paidV : Transfer (522919+1990656*j) := by
    apply outside rem
    · exact ⟨0, 522921+1990656*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  exact transport (meet ax ux) (meet uy vx) (meet vy ay) paidU paidV

private theorem row19 (rem : Remaining0) (j : Nat) : Transfer (4115+5184*j) := by
  have ax : Path (X (4115+5184*j)) 4
      (20837+26244*j) 3 23 "OOEO" := by
    have book : Path 12347 4 20837 3 23 "OOEO" := by
      unfold Path
      decide +kernel
    rw [show X (4115+5184*j) = 12347+15552*j by unfold X; omega]
    exact liftAffine (z:=972) book (by decide) (by decide) j
  have ux : Path (X (87802+110592*j)) 10
      (20837+26244*j) 4 1040 "EEEEOOOOEE" := by
    have book : Path 263408 10 20837 4 1040 "EEEEOOOOEE" := by
      unfold Path
      decide +kernel
    rw [show X (87802+110592*j) = 263408+331776*j by unfold X; omega]
    exact liftAffine (z:=324) book (by decide) (by decide) j
  have uy : Path (Y (87802+110592*j)) 0
      (2370674+2985984*j) 0 0 "" := by
    have book : Path 2370674 0 2370674 0 0 "" := by
      unfold Path
      decide +kernel
    rw [show Y (87802+110592*j) = 2370674+2985984*j by unfold Y; omega]
    exact liftAffine (z:=2985984) book (by decide) (by decide) j
  have vx : Path (X (4994998+6291456*j)) 9
      (2370674+2985984*j) 4 412 "EEOEOOOEE" := by
    have book : Path 14984996 9 2370674 4 412 "EEOEOOOEE" := by
      unfold Path
      decide +kernel
    rw [show X (4994998+6291456*j) = 14984996+18874368*j by unfold X; omega]
    exact liftAffine (z:=36864) book (by decide) (by decide) j
  have vy : Path (Y (4994998+6291456*j)) 16
      (166688+209952*j) 4 2522 "EOOEEEEOEEEOEEEE" := by
    have book : Path 134864966 16 166688 4 2522 "EOOEEEEOEEEOEEEE" := by
      unfold Path
      decide +kernel
    rw [show Y (4994998+6291456*j) = 134864966+169869312*j by unfold Y; omega]
    exact liftAffine (z:=2592) book (by decide) (by decide) j
  have ay : Path (Y (4115+5184*j)) 1
      (166688+209952*j) 1 1 "O" := by
    have book : Path 111125 1 166688 1 1 "O" := by
      unfold Path
      decide +kernel
    rw [show Y (4115+5184*j) = 111125+139968*j by unfold Y; omega]
    exact liftAffine (z:=69984) book (by decide) (by decide) j
  have paidU : Transfer (87802+110592*j) := by
    apply outside rem
    · exact ⟨2, 21951+27648*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  have paidV : Transfer (4994998+6291456*j) := by
    apply outside rem
    · exact ⟨3, 624375+786432*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  exact transport (meet ax ux) (meet uy vx) (meet vy ay) paidU paidV

private theorem row21 (rem : Remaining0) (j : Nat) : Transfer (1685+5184*j) := by
  have ax : Path (X (1685+5184*j)) 1
      (7586+23328*j) 1 1 "O" := by
    have book : Path 5057 1 7586 1 1 "O" := by
      unfold Path
      decide +kernel
    rw [show X (1685+5184*j) = 5057+15552*j by unfold X; omega]
    exact liftAffine (z:=7776) book (by decide) (by decide) j
  have ux : Path (X (53944+165888*j)) 6
      (7586+23328*j) 1 2 "EOEEEE" := by
    have book : Path 161834 6 7586 1 2 "EOEEEE" := by
      unfold Path
      decide +kernel
    rw [show X (53944+165888*j) = 161834+497664*j by unfold X; omega]
    exact liftAffine (z:=7776) book (by decide) (by decide) j
  have uy : Path (Y (53944+165888*j)) 0
      (1456508+4478976*j) 0 0 "" := by
    have book : Path 1456508 0 1456508 0 0 "" := by
      unfold Path
      decide +kernel
    rw [show Y (53944+165888*j) = 1456508+4478976*j by unfold Y; omega]
    exact liftAffine (z:=4478976) book (by decide) (by decide) j
  have vx : Path (X (1726230+5308416*j)) 5
      (1456508+4478976*j) 2 28 "EEOEO" := by
    have book : Path 5178692 5 1456508 2 28 "EEOEO" := by
      unfold Path
      decide +kernel
    rw [show X (1726230+5308416*j) = 5178692+15925248*j by unfold X; omega]
    exact liftAffine (z:=497664) book (by decide) (by decide) j
  have vy : Path (Y (1726230+5308416*j)) 14
      (76808+236196*j) 3 62 "EOOEEOEEEEEEEE" := by
    have book : Path 46608230 14 76808 3 62 "EOOEEOEEEEEEEE" := by
      unfold Path
      decide +kernel
    rw [show Y (1726230+5308416*j) = 46608230+143327232*j by unfold Y; omega]
    exact liftAffine (z:=8748) book (by decide) (by decide) j
  have ay : Path (Y (1685+5184*j)) 4
      (76808+236196*j) 3 23 "OOEO" := by
    have book : Path 45515 4 76808 3 23 "OOEO" := by
      unfold Path
      decide +kernel
    rw [show Y (1685+5184*j) = 45515+139968*j by unfold Y; omega]
    exact liftAffine (z:=8748) book (by decide) (by decide) j
  have paidU : Transfer (53944+165888*j) := by
    apply outside rem
    · exact ⟨1, 26973+82944*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  have paidV : Transfer (1726230+5308416*j) := by
    apply outside rem
    · exact ⟨3, 215779+663552*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  exact transport (meet ax ux) (meet uy vx) (meet vy ay) paidU paidV

private theorem row23 (rem : Remaining0) (j : Nat) : Transfer (4439+5184*j) := by
  have ax : Path (X (4439+5184*j)) 1
      (19979+23328*j) 1 1 "O" := by
    have book : Path 13319 1 19979 1 1 "O" := by
      unfold Path
      decide +kernel
    rw [show X (4439+5184*j) = 13319+15552*j by unfold X; omega]
    exact liftAffine (z:=7776) book (by decide) (by decide) j
  have ux : Path (X (26638+31104*j)) 2
      (19979+23328*j) 0 0 "EE" := by
    have book : Path 79916 2 19979 0 0 "EE" := by
      unfold Path
      decide +kernel
    rw [show X (26638+31104*j) = 79916+93312*j by unfold X; omega]
    exact liftAffine (z:=23328) book (by decide) (by decide) j
  have uy : Path (Y (26638+31104*j)) 0
      (719246+839808*j) 0 0 "" := by
    have book : Path 719246 0 719246 0 0 "" := by
      unfold Path
      decide +kernel
    rw [show Y (26638+31104*j) = 719246+839808*j by unfold Y; omega]
    exact liftAffine (z:=839808) book (by decide) (by decide) j
  have vx : Path (X (239748+279936*j)) 0
      (719246+839808*j) 0 0 "" := by
    have book : Path 719246 0 719246 0 0 "" := by
      unfold Path
      decide +kernel
    rw [show X (239748+279936*j) = 719246+839808*j by unfold X; omega]
    exact liftAffine (z:=839808) book (by decide) (by decide) j
  have vy : Path (Y (239748+279936*j)) 6
      (101144+118098*j) 0 0 "EEEEEE" := by
    have book : Path 6473216 6 101144 0 0 "EEEEEE" := by
      unfold Path
      decide +kernel
    rw [show Y (239748+279936*j) = 6473216+7558272*j by unfold Y; omega]
    exact liftAffine (z:=118098) book (by decide) (by decide) j
  have ay : Path (Y (4439+5184*j)) 5
      (101144+118098*j) 3 37 "OEOEO" := by
    have book : Path 119873 5 101144 3 37 "OEOEO" := by
      unfold Path
      decide +kernel
    rw [show Y (4439+5184*j) = 119873+139968*j by unfold Y; omega]
    exact liftAffine (z:=4374) book (by decide) (by decide) j
  have paidU : Transfer (26638+31104*j) := by
    apply outside rem
    · exact ⟨4, 1665+1944*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  have paidV : Transfer (239748+279936*j) := by
    apply outside rem
    · exact ⟨1, 119875+139968*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  exact transport (meet ax ux) (meet uy vx) (meet vy ay) paidU paidV

private theorem row25 (rem : Remaining0) (j : Nat) : Transfer (2009+5184*j) := by
  have ax : Path (X (2009+5184*j)) 1
      (9044+23328*j) 1 1 "O" := by
    have book : Path 6029 1 9044 1 1 "O" := by
      unfold Path
      decide +kernel
    rw [show X (2009+5184*j) = 6029+15552*j by unfold X; omega]
    exact liftAffine (z:=7776) book (by decide) (by decide) j
  have ux : Path (X (48234+124416*j)) 4
      (9044+23328*j) 0 0 "EEEE" := by
    have book : Path 144704 4 9044 0 0 "EEEE" := by
      unfold Path
      decide +kernel
    rw [show X (48234+124416*j) = 144704+373248*j by unfold X; omega]
    exact liftAffine (z:=23328) book (by decide) (by decide) j
  have uy : Path (Y (48234+124416*j)) 0
      (1302338+3359232*j) 0 0 "" := by
    have book : Path 1302338 0 1302338 0 0 "" := by
      unfold Path
      decide +kernel
    rw [show Y (48234+124416*j) = 1302338+3359232*j by unfold Y; omega]
    exact liftAffine (z:=3359232) book (by decide) (by decide) j
  have vx : Path (X (434112+1119744*j)) 0
      (1302338+3359232*j) 0 0 "" := by
    have book : Path 1302338 0 1302338 0 0 "" := by
      unfold Path
      decide +kernel
    rw [show X (434112+1119744*j) = 1302338+3359232*j by unfold X; omega]
    exact liftAffine (z:=3359232) book (by decide) (by decide) j
  have vy : Path (Y (434112+1119744*j)) 9
      (68678+177147*j) 1 4 "EEOEEEEEE" := by
    have book : Path 11721044 9 68678 1 4 "EEOEEEEEE" := by
      unfold Path
      decide +kernel
    rw [show Y (434112+1119744*j) = 11721044+30233088*j by unfold Y; omega]
    exact liftAffine (z:=59049) book (by decide) (by decide) j
  have ay : Path (Y (2009+5184*j)) 6
      (68678+177147*j) 4 89 "OOOEEO" := by
    have book : Path 54263 6 68678 4 89 "OOOEEO" := by
      unfold Path
      decide +kernel
    rw [show Y (2009+5184*j) = 54263+139968*j by unfold Y; omega]
    exact liftAffine (z:=2187) book (by decide) (by decide) j
  have paidU : Transfer (48234+124416*j) := by
    apply outside rem
    · exact ⟨2, 12059+31104*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  have paidV : Transfer (434112+1119744*j) := by
    apply outside rem
    · exact ⟨1, 217057+559872*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  exact transport (meet ax ux) (meet uy vx) (meet vy ay) paidU paidV

private theorem row27 (rem : Remaining0) (j : Nat) : Transfer (4763+5184*j) := by
  have ax : Path (X (4763+5184*j)) 1
      (21437+23328*j) 1 1 "O" := by
    have book : Path 14291 1 21437 1 1 "O" := by
      unfold Path
      decide +kernel
    rw [show X (4763+5184*j) = 14291+15552*j by unfold X; omega]
    exact liftAffine (z:=7776) book (by decide) (by decide) j
  have ux : Path (X (28582+31104*j)) 2
      (21437+23328*j) 0 0 "EE" := by
    have book : Path 85748 2 21437 0 0 "EE" := by
      unfold Path
      decide +kernel
    rw [show X (28582+31104*j) = 85748+93312*j by unfold X; omega]
    exact liftAffine (z:=23328) book (by decide) (by decide) j
  have uy : Path (Y (28582+31104*j)) 0
      (771734+839808*j) 0 0 "" := by
    have book : Path 771734 0 771734 0 0 "" := by
      unfold Path
      decide +kernel
    rw [show Y (28582+31104*j) = 771734+839808*j by unfold Y; omega]
    exact liftAffine (z:=839808) book (by decide) (by decide) j
  have vx : Path (X (4878114+5308416*j)) 9
      (771734+839808*j) 3 520 "EEEOEEOEO" := by
    have book : Path 14634344 9 771734 3 520 "EEEOEEOEO" := by
      unfold Path
      decide +kernel
    rw [show X (4878114+5308416*j) = 14634344+15925248*j by unfold X; omega]
    exact liftAffine (z:=31104) book (by decide) (by decide) j
  have vy : Path (Y (4878114+5308416*j)) 14
      (72350+78732*j) 2 518 "EOEEEEEEEOEEEE" := by
    have book : Path 131709098 14 72350 2 518 "EOEEEEEEEOEEEE" := by
      unfold Path
      decide +kernel
    rw [show Y (4878114+5308416*j) = 131709098+143327232*j by unfold Y; omega]
    exact liftAffine (z:=8748) book (by decide) (by decide) j
  have ay : Path (Y (4763+5184*j)) 4
      (72350+78732*j) 2 11 "OEEO" := by
    have book : Path 128621 4 72350 2 11 "OEEO" := by
      unfold Path
      decide +kernel
    rw [show Y (4763+5184*j) = 128621+139968*j by unfold Y; omega]
    exact liftAffine (z:=8748) book (by decide) (by decide) j
  have paidU : Transfer (28582+31104*j) := by
    apply outside rem
    · exact ⟨3, 3573+3888*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  have paidV : Transfer (4878114+5308416*j) := by
    apply outside rem
    · exact ⟨2, 1219529+1327104*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  exact transport (meet ax ux) (meet uy vx) (meet vy ay) paidU paidV

private theorem row29 (rem : Remaining0) (j : Nat) : Transfer (2333+5184*j) := by
  have ax : Path (X (2333+5184*j)) 1
      (10502+23328*j) 1 1 "O" := by
    have book : Path 7001 1 10502 1 1 "O" := by
      unfold Path
      decide +kernel
    rw [show X (2333+5184*j) = 7001+15552*j by unfold X; omega]
    exact liftAffine (z:=7776) book (by decide) (by decide) j
  have ux : Path (X (298722+663552*j)) 8
      (10502+23328*j) 1 8 "EEEOEEEE" := by
    have book : Path 896168 8 10502 1 8 "EEEOEEEE" := by
      unfold Path
      decide +kernel
    rw [show X (298722+663552*j) = 896168+1990656*j by unfold X; omega]
    exact liftAffine (z:=7776) book (by decide) (by decide) j
  have uy : Path (Y (298722+663552*j)) 6
      (378071+839808*j) 1 2 "EOEEEE" := by
    have book : Path 8065514 6 378071 1 2 "EOEEEE" := by
      unfold Path
      decide +kernel
    rw [show Y (298722+663552*j) = 8065514+17915904*j by unfold Y; omega]
    exact liftAffine (z:=279936) book (by decide) (by decide) j
  have vx : Path (X (597442+1327104*j)) 7
      (378071+839808*j) 3 232 "EEEOEOO" := by
    have book : Path 1792328 7 378071 3 232 "EEEOEOO" := by
      unfold Path
      decide +kernel
    rw [show X (597442+1327104*j) = 1792328+3981312*j by unfold X; omega]
    exact liftAffine (z:=31104) book (by decide) (by decide) j
  have vy : Path (Y (597442+1327104*j)) 10
      (141776+314928*j) 2 38 "EOEEEOEEEE" := by
    have book : Path 16130954 10 141776 2 38 "EOEEEOEEEE" := by
      unfold Path
      decide +kernel
    rw [show Y (597442+1327104*j) = 16130954+35831808*j by unfold Y; omega]
    exact liftAffine (z:=34992) book (by decide) (by decide) j
  have ay : Path (Y (2333+5184*j)) 2
      (141776+314928*j) 2 5 "OO" := by
    have book : Path 63011 2 141776 2 5 "OO" := by
      unfold Path
      decide +kernel
    rw [show Y (2333+5184*j) = 63011+139968*j by unfold Y; omega]
    exact liftAffine (z:=34992) book (by decide) (by decide) j
  have paidU : Transfer (298722+663552*j) := by
    apply outside rem
    · exact ⟨2, 74681+165888*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  have paidV : Transfer (597442+1327104*j) := by
    apply outside rem
    · exact ⟨2, 149361+331776*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  exact transport (meet ax ux) (meet uy vx) (meet vy ay) paidU paidV

private theorem row31 (rem : Remaining0) (j : Nat) : Transfer (5087+5184*j) := by
  have ax : Path (X (5087+5184*j)) 1
      (22895+23328*j) 1 1 "O" := by
    have book : Path 15263 1 22895 1 1 "O" := by
      unfold Path
      decide +kernel
    rw [show X (5087+5184*j) = 15263+15552*j by unfold X; omega]
    exact liftAffine (z:=7776) book (by decide) (by decide) j
  have ux : Path (X (122106+124416*j)) 4
      (22895+23328*j) 0 0 "EEEE" := by
    have book : Path 366320 4 22895 0 0 "EEEE" := by
      unfold Path
      decide +kernel
    rw [show X (122106+124416*j) = 366320+373248*j by unfold X; omega]
    exact liftAffine (z:=23328) book (by decide) (by decide) j
  have uy : Path (Y (122106+124416*j)) 0
      (3296882+3359232*j) 0 0 "" := by
    have book : Path 3296882 0 3296882 0 0 "" := by
      unfold Path
      decide +kernel
    rw [show Y (122106+124416*j) = 3296882+3359232*j by unfold Y; omega]
    exact liftAffine (z:=3359232) book (by decide) (by decide) j
  have vx : Path (X (651235+663552*j)) 4
      (3296882+3359232*j) 3 23 "OOEO" := by
    have book : Path 1953707 4 3296882 3 23 "OOEO" := by
      unfold Path
      decide +kernel
    rw [show X (651235+663552*j) = 1953707+1990656*j by unfold X; omega]
    exact liftAffine (z:=124416) book (by decide) (by decide) j
  have vy : Path (Y (651235+663552*j)) 11
      (231812+236196*j) 3 121 "OEEEOEOEEEE" := by
    have book : Path 17583365 11 231812 3 121 "OEEEOEOEEEE" := by
      unfold Path
      decide +kernel
    rw [show Y (651235+663552*j) = 17583365+17915904*j by unfold Y; omega]
    exact liftAffine (z:=8748) book (by decide) (by decide) j
  have ay : Path (Y (5087+5184*j)) 4
      (231812+236196*j) 3 29 "OEOO" := by
    have book : Path 137369 4 231812 3 29 "OEOO" := by
      unfold Path
      decide +kernel
    rw [show Y (5087+5184*j) = 137369+139968*j by unfold Y; omega]
    exact liftAffine (z:=8748) book (by decide) (by decide) j
  have paidU : Transfer (122106+124416*j) := by
    apply outside rem
    · exact ⟨2, 30527+31104*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  have paidV : Transfer (651235+663552*j) := by
    apply outside rem
    · exact ⟨0, 651237+663552*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  exact transport (meet ax ux) (meet uy vx) (meet vy ay) paidU paidV

private theorem row33 (rem : Remaining0) (j : Nat) : Transfer (2657+5184*j) := by
  have ax : Path (X (2657+5184*j)) 1
      (11960+23328*j) 1 1 "O" := by
    have book : Path 7973 1 11960 1 1 "O" := by
      unfold Path
      decide +kernel
    rw [show X (2657+5184*j) = 7973+15552*j by unfold X; omega]
    exact liftAffine (z:=7776) book (by decide) (by decide) j
  have ux : Path (X (453592+884736*j)) 10
      (11960+23328*j) 2 38 "EOEEEOEEEE" := by
    have book : Path 1360778 10 11960 2 38 "EOEEEOEEEE" := by
      unfold Path
      decide +kernel
    rw [show X (453592+884736*j) = 1360778+2654208*j by unfold X; omega]
    exact liftAffine (z:=2592) book (by decide) (by decide) j
  have uy : Path (Y (453592+884736*j)) 2
      (3061751+5971968*j) 0 0 "EE" := by
    have book : Path 12247004 2 3061751 0 0 "EE" := by
      unfold Path
      decide +kernel
    rw [show Y (453592+884736*j) = 12247004+23887872*j by unfold Y; omega]
    exact liftAffine (z:=5971968) book (by decide) (by decide) j
  have vx : Path (X (1020583+1990656*j)) 0
      (3061751+5971968*j) 0 0 "" := by
    have book : Path 3061751 0 3061751 0 0 "" := by
      unfold Path
      decide +kernel
    rw [show X (1020583+1990656*j) = 3061751+5971968*j by unfold X; omega]
    exact liftAffine (z:=5971968) book (by decide) (by decide) j
  have vy : Path (Y (1020583+1990656*j)) 11
      (363284+708588*j) 3 85 "OEOEEEOEEEE" := by
    have book : Path 27555761 11 363284 3 85 "OEOEEEOEEEE" := by
      unfold Path
      decide +kernel
    rw [show Y (1020583+1990656*j) = 27555761+53747712*j by unfold Y; omega]
    exact liftAffine (z:=26244) book (by decide) (by decide) j
  have ay : Path (Y (2657+5184*j)) 4
      (363284+708588*j) 4 65 "OOOO" := by
    have book : Path 71759 4 363284 4 65 "OOOO" := by
      unfold Path
      decide +kernel
    rw [show Y (2657+5184*j) = 71759+139968*j by unfold Y; omega]
    exact liftAffine (z:=8748) book (by decide) (by decide) j
  have paidU : Transfer (453592+884736*j) := by
    apply outside rem
    · exact ⟨1, 226797+442368*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  have paidV : Transfer (1020583+1990656*j) := by
    apply outside rem
    · exact ⟨0, 1020585+1990656*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  exact transport (meet ax ux) (meet uy vx) (meet vy ay) paidU paidV

private theorem row35 (rem : Remaining0) (j : Nat) : Transfer (227+5184*j) := by
  have ax : Path (X (227+5184*j)) 4
      (1154+26244*j) 3 23 "OOEO" := by
    have book : Path 683 4 1154 3 23 "OOEO" := by
      unfold Path
      decide +kernel
    rw [show X (227+5184*j) = 683+15552*j by unfold X; omega]
    exact liftAffine (z:=972) book (by decide) (by decide) j
  have ux : Path (X (303+6912*j)) 6
      (1154+26244*j) 4 65 "OOOOEE" := by
    have book : Path 911 6 1154 4 65 "OOOOEE" := by
      unfold Path
      decide +kernel
    rw [show X (303+6912*j) = 911+20736*j by unfold X; omega]
    exact liftAffine (z:=324) book (by decide) (by decide) j
  have uy : Path (Y (303+6912*j)) 3
      (9227+209952*j) 2 7 "OEO" := by
    have book : Path 8201 3 9227 2 7 "OEO" := by
      unfold Path
      decide +kernel
    rw [show Y (303+6912*j) = 8201+186624*j by unfold Y; omega]
    exact liftAffine (z:=23328) book (by decide) (by decide) j
  have vx : Path (X (29160+663552*j)) 8
      (9227+209952*j) 3 98 "EOEEOOEE" := by
    have book : Path 87482 8 9227 3 98 "EOEEOOEE" := by
      unfold Path
      decide +kernel
    rw [show X (29160+663552*j) = 87482+1990656*j by unfold X; omega]
    exact liftAffine (z:=7776) book (by decide) (by decide) j
  have vy : Path (Y (29160+663552*j)) 12
      (1730+39366*j) 2 20 "EEOOEEEEEEEE" := by
    have book : Path 787340 12 1730 2 20 "EEOOEEEEEEEE" := by
      unfold Path
      decide +kernel
    rw [show Y (29160+663552*j) = 787340+17915904*j by unfold Y; omega]
    exact liftAffine (z:=4374) book (by decide) (by decide) j
  have ay : Path (Y (227+5184*j)) 5
      (1730+39366*j) 2 19 "OEEEO" := by
    have book : Path 6149 5 1730 2 19 "OEEEO" := by
      unfold Path
      decide +kernel
    rw [show Y (227+5184*j) = 6149+139968*j by unfold Y; omega]
    exact liftAffine (z:=4374) book (by decide) (by decide) j
  have paidU : Transfer (303+6912*j) := by
    apply outside rem
    · exact ⟨0, 305+6912*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  have paidV : Transfer (29160+663552*j) := by
    apply outside rem
    · exact ⟨1, 14581+331776*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  exact transport (meet ax ux) (meet uy vx) (meet vy ay) paidU paidV

private theorem row37 (rem : Remaining0) (j : Nat) : Transfer (2981+5184*j) := by
  have ax : Path (X (2981+5184*j)) 1
      (13418+23328*j) 1 1 "O" := by
    have book : Path 8945 1 13418 1 1 "O" := by
      unfold Path
      decide +kernel
    rw [show X (2981+5184*j) = 8945+15552*j by unfold X; omega]
    exact liftAffine (z:=7776) book (by decide) (by decide) j
  have ux : Path (X (95416+165888*j)) 6
      (13418+23328*j) 1 2 "EOEEEE" := by
    have book : Path 286250 6 13418 1 2 "EOEEEE" := by
      unfold Path
      decide +kernel
    rw [show X (95416+165888*j) = 286250+497664*j by unfold X; omega]
    exact liftAffine (z:=7776) book (by decide) (by decide) j
  have uy : Path (Y (95416+165888*j)) 0
      (2576252+4478976*j) 0 0 "" := by
    have book : Path 2576252 0 2576252 0 0 "" := by
      unfold Path
      decide +kernel
    rw [show Y (95416+165888*j) = 2576252+4478976*j by unfold Y; omega]
    exact liftAffine (z:=4478976) book (by decide) (by decide) j
  have vx : Path (X (3053334+5308416*j)) 5
      (2576252+4478976*j) 2 28 "EEOEO" := by
    have book : Path 9160004 5 2576252 2 28 "EEOEO" := by
      unfold Path
      decide +kernel
    rw [show X (3053334+5308416*j) = 9160004+15925248*j by unfold X; omega]
    exact liftAffine (z:=497664) book (by decide) (by decide) j
  have vy : Path (Y (3053334+5308416*j)) 14
      (135857+236196*j) 3 62 "EOOEEOEEEEEEEE" := by
    have book : Path 82440038 14 135857 3 62 "EOOEEOEEEEEEEE" := by
      unfold Path
      decide +kernel
    rw [show Y (3053334+5308416*j) = 82440038+143327232*j by unfold Y; omega]
    exact liftAffine (z:=8748) book (by decide) (by decide) j
  have ay : Path (Y (2981+5184*j)) 4
      (135857+236196*j) 3 23 "OOEO" := by
    have book : Path 80507 4 135857 3 23 "OOEO" := by
      unfold Path
      decide +kernel
    rw [show Y (2981+5184*j) = 80507+139968*j by unfold Y; omega]
    exact liftAffine (z:=8748) book (by decide) (by decide) j
  have paidU : Transfer (95416+165888*j) := by
    apply outside rem
    · exact ⟨1, 47709+82944*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  have paidV : Transfer (3053334+5308416*j) := by
    apply outside rem
    · exact ⟨3, 381667+663552*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  exact transport (meet ax ux) (meet uy vx) (meet vy ay) paidU paidV

private theorem row39 (rem : Remaining0) (j : Nat) : Transfer (551+5184*j) := by
  have ax : Path (X (551+5184*j)) 1
      (2483+23328*j) 1 1 "O" := by
    have book : Path 1655 1 2483 1 1 "O" := by
      unfold Path
      decide +kernel
    rw [show X (551+5184*j) = 1655+15552*j by unfold X; omega]
    exact liftAffine (z:=7776) book (by decide) (by decide) j
  have ux : Path (X (70626+663552*j)) 8
      (2483+23328*j) 1 8 "EEEOEEEE" := by
    have book : Path 211880 8 2483 1 8 "EEEOEEEE" := by
      unfold Path
      decide +kernel
    rw [show X (70626+663552*j) = 211880+1990656*j by unfold X; omega]
    exact liftAffine (z:=7776) book (by decide) (by decide) j
  have uy : Path (Y (70626+663552*j)) 6
      (89387+839808*j) 1 2 "EOEEEE" := by
    have book : Path 1906922 6 89387 1 2 "EOEEEE" := by
      unfold Path
      decide +kernel
    rw [show Y (70626+663552*j) = 1906922+17915904*j by unfold Y; omega]
    exact liftAffine (z:=279936) book (by decide) (by decide) j
  have vx : Path (X (26484+248832*j)) 3
      (89387+839808*j) 2 10 "EOO" := by
    have book : Path 79454 3 89387 2 10 "EOO" := by
      unfold Path
      decide +kernel
    rw [show X (26484+248832*j) = 79454+746496*j by unfold X; omega]
    exact liftAffine (z:=93312) book (by decide) (by decide) j
  have vy : Path (Y (26484+248832*j)) 7
      (16760+157464*j) 1 16 "EEEEOEE" := by
    have book : Path 715088 7 16760 1 16 "EEEEOEE" := by
      unfold Path
      decide +kernel
    rw [show Y (26484+248832*j) = 715088+6718464*j by unfold Y; omega]
    exact liftAffine (z:=52488) book (by decide) (by decide) j
  have ay : Path (Y (551+5184*j)) 3
      (16760+157464*j) 2 7 "OEO" := by
    have book : Path 14897 3 16760 2 7 "OEO" := by
      unfold Path
      decide +kernel
    rw [show Y (551+5184*j) = 14897+139968*j by unfold Y; omega]
    exact liftAffine (z:=17496) book (by decide) (by decide) j
  have paidU : Transfer (70626+663552*j) := by
    apply outside rem
    · exact ⟨2, 17657+165888*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  have paidV : Transfer (26484+248832*j) := by
    apply outside rem
    · exact ⟨1, 13243+124416*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  exact transport (meet ax ux) (meet uy vx) (meet vy ay) paidU paidV

private theorem row41 (rem : Remaining0) (j : Nat) : Transfer (3305+5184*j) := by
  have ax : Path (X (3305+5184*j)) 1
      (14876+23328*j) 1 1 "O" := by
    have book : Path 9917 1 14876 1 1 "O" := by
      unfold Path
      decide +kernel
    rw [show X (3305+5184*j) = 9917+15552*j by unfold X; omega]
    exact liftAffine (z:=7776) book (by decide) (by decide) j
  have ux : Path (X (79338+124416*j)) 4
      (14876+23328*j) 0 0 "EEEE" := by
    have book : Path 238016 4 14876 0 0 "EEEE" := by
      unfold Path
      decide +kernel
    rw [show X (79338+124416*j) = 238016+373248*j by unfold X; omega]
    exact liftAffine (z:=23328) book (by decide) (by decide) j
  have uy : Path (Y (79338+124416*j)) 0
      (2142146+3359232*j) 0 0 "" := by
    have book : Path 2142146 0 2142146 0 0 "" := by
      unfold Path
      decide +kernel
    rw [show Y (79338+124416*j) = 2142146+3359232*j by unfold Y; omega]
    exact liftAffine (z:=3359232) book (by decide) (by decide) j
  have vx : Path (X (1692558+2654208*j)) 6
      (2142146+3359232*j) 3 92 "EEOOEO" := by
    have book : Path 5077676 6 2142146 3 92 "EEOOEO" := by
      unfold Path
      decide +kernel
    rw [show X (1692558+2654208*j) = 5077676+7962624*j by unfold X; omega]
    exact liftAffine (z:=124416) book (by decide) (by decide) j
  have vy : Path (Y (1692558+2654208*j)) 15
      (338894+531441*j) 5 694 "EOOOEOEEOEEEEEE" := by
    have book : Path 45699086 15 338894 5 694 "EOOOEOEEOEEEEEE" := by
      unfold Path
      decide +kernel
    rw [show Y (1692558+2654208*j) = 45699086+71663616*j by unfold Y; omega]
    exact liftAffine (z:=2187) book (by decide) (by decide) j
  have ay : Path (Y (3305+5184*j)) 6
      (338894+531441*j) 5 251 "OOOEOO" := by
    have book : Path 89255 6 338894 5 251 "OOOEOO" := by
      unfold Path
      decide +kernel
    rw [show Y (3305+5184*j) = 89255+139968*j by unfold Y; omega]
    exact liftAffine (z:=2187) book (by decide) (by decide) j
  have paidU : Transfer (79338+124416*j) := by
    apply outside rem
    · exact ⟨2, 19835+31104*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  have paidV : Transfer (1692558+2654208*j) := by
    apply outside rem
    · exact ⟨4, 105785+165888*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  exact transport (meet ax ux) (meet uy vx) (meet vy ay) paidU paidV

private theorem row43 (rem : Remaining0) (j : Nat) : Transfer (875+5184*j) := by
  have ax : Path (X (875+5184*j)) 1
      (3941+23328*j) 1 1 "O" := by
    have book : Path 2627 1 3941 1 1 "O" := by
      unfold Path
      decide +kernel
    rw [show X (875+5184*j) = 2627+15552*j by unfold X; omega]
    exact liftAffine (z:=7776) book (by decide) (by decide) j
  have ux : Path (X (5254+31104*j)) 2
      (3941+23328*j) 0 0 "EE" := by
    have book : Path 15764 2 3941 0 0 "EE" := by
      unfold Path
      decide +kernel
    rw [show X (5254+31104*j) = 15764+93312*j by unfold X; omega]
    exact liftAffine (z:=23328) book (by decide) (by decide) j
  have uy : Path (Y (5254+31104*j)) 0
      (141878+839808*j) 0 0 "" := by
    have book : Path 141878 0 141878 0 0 "" := by
      unfold Path
      decide +kernel
    rw [show Y (5254+31104*j) = 141878+839808*j by unfold Y; omega]
    exact liftAffine (z:=839808) book (by decide) (by decide) j
  have vx : Path (X (896802+5308416*j)) 9
      (141878+839808*j) 3 520 "EEEOEEOEO" := by
    have book : Path 2690408 9 141878 3 520 "EEEOEEOEO" := by
      unfold Path
      decide +kernel
    rw [show X (896802+5308416*j) = 2690408+15925248*j by unfold X; omega]
    exact liftAffine (z:=31104) book (by decide) (by decide) j
  have vy : Path (Y (896802+5308416*j)) 14
      (13301+78732*j) 2 518 "EOEEEEEEEOEEEE" := by
    have book : Path 24213674 14 13301 2 518 "EOEEEEEEEOEEEE" := by
      unfold Path
      decide +kernel
    rw [show Y (896802+5308416*j) = 24213674+143327232*j by unfold Y; omega]
    exact liftAffine (z:=8748) book (by decide) (by decide) j
  have ay : Path (Y (875+5184*j)) 4
      (13301+78732*j) 2 11 "OEEO" := by
    have book : Path 23645 4 13301 2 11 "OEEO" := by
      unfold Path
      decide +kernel
    rw [show Y (875+5184*j) = 23645+139968*j by unfold Y; omega]
    exact liftAffine (z:=8748) book (by decide) (by decide) j
  have paidU : Transfer (5254+31104*j) := by
    apply outside rem
    · exact ⟨3, 657+3888*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  have paidV : Transfer (896802+5308416*j) := by
    apply outside rem
    · exact ⟨2, 224201+1327104*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  exact transport (meet ax ux) (meet uy vx) (meet vy ay) paidU paidV

private theorem row45 (rem : Remaining0) (j : Nat) : Transfer (3629+5184*j) := by
  have ax : Path (X (3629+5184*j)) 1
      (16334+23328*j) 1 1 "O" := by
    have book : Path 10889 1 16334 1 1 "O" := by
      unfold Path
      decide +kernel
    rw [show X (3629+5184*j) = 10889+15552*j by unfold X; omega]
    exact liftAffine (z:=7776) book (by decide) (by decide) j
  have ux : Path (X (87114+124416*j)) 4
      (16334+23328*j) 0 0 "EEEE" := by
    have book : Path 261344 4 16334 0 0 "EEEE" := by
      unfold Path
      decide +kernel
    rw [show X (87114+124416*j) = 261344+373248*j by unfold X; omega]
    exact liftAffine (z:=23328) book (by decide) (by decide) j
  have uy : Path (Y (87114+124416*j)) 0
      (2352098+3359232*j) 0 0 "" := by
    have book : Path 2352098 0 2352098 0 0 "" := by
      unfold Path
      decide +kernel
    rw [show Y (87114+124416*j) = 2352098+3359232*j by unfold Y; omega]
    exact liftAffine (z:=3359232) book (by decide) (by decide) j
  have vx : Path (X (1238964+1769472*j)) 7
      (2352098+3359232*j) 4 130 "EOOOOEE" := by
    have book : Path 3716894 7 2352098 4 130 "EOOOOEE" := by
      unfold Path
      decide +kernel
    rw [show X (1238964+1769472*j) = 3716894+5308416*j by unfold X; omega]
    exact liftAffine (z:=41472) book (by decide) (by decide) j
  have vy : Path (Y (1238964+1769472*j)) 15
      (82691+118098*j) 4 2800 "EEEEOEOEOEOEEEE" := by
    have book : Path 33452048 15 82691 4 2800 "EEEEOEOEOEOEEEE" := by
      unfold Path
      decide +kernel
    rw [show Y (1238964+1769472*j) = 33452048+47775744*j by unfold Y; omega]
    exact liftAffine (z:=1458) book (by decide) (by decide) j
  have ay : Path (Y (3629+5184*j)) 5
      (82691+118098*j) 3 31 "OOEEO" := by
    have book : Path 98003 5 82691 3 31 "OOEEO" := by
      unfold Path
      decide +kernel
    rw [show Y (3629+5184*j) = 98003+139968*j by unfold Y; omega]
    exact liftAffine (z:=4374) book (by decide) (by decide) j
  have paidU : Transfer (87114+124416*j) := by
    apply outside rem
    · exact ⟨2, 21779+31104*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  have paidV : Transfer (1238964+1769472*j) := by
    apply outside rem
    · exact ⟨1, 619483+884736*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  exact transport (meet ax ux) (meet uy vx) (meet vy ay) paidU paidV

private theorem row47 (rem : Remaining0) (j : Nat) : Transfer (1199+5184*j) := by
  have ax : Path (X (1199+5184*j)) 1
      (5399+23328*j) 1 1 "O" := by
    have book : Path 3599 1 5399 1 1 "O" := by
      unfold Path
      decide +kernel
    rw [show X (1199+5184*j) = 3599+15552*j by unfold X; omega]
    exact liftAffine (z:=7776) book (by decide) (by decide) j
  have ux : Path (X (7198+31104*j)) 2
      (5399+23328*j) 0 0 "EE" := by
    have book : Path 21596 2 5399 0 0 "EE" := by
      unfold Path
      decide +kernel
    rw [show X (7198+31104*j) = 21596+93312*j by unfold X; omega]
    exact liftAffine (z:=23328) book (by decide) (by decide) j
  have uy : Path (Y (7198+31104*j)) 0
      (194366+839808*j) 0 0 "" := by
    have book : Path 194366 0 194366 0 0 "" := by
      unfold Path
      decide +kernel
    rw [show Y (7198+31104*j) = 194366+839808*j by unfold Y; omega]
    exact liftAffine (z:=839808) book (by decide) (by decide) j
  have vx : Path (X (345538+1492992*j)) 4
      (194366+839808*j) 1 8 "EEEO" := by
    have book : Path 1036616 4 194366 1 8 "EEEO" := by
      unfold Path
      decide +kernel
    rw [show X (345538+1492992*j) = 1036616+4478976*j by unfold X; omega]
    exact liftAffine (z:=279936) book (by decide) (by decide) j
  have vy : Path (Y (345538+1492992*j)) 10
      (81998+354294*j) 2 38 "EOEEEOEEEE" := by
    have book : Path 9329546 10 81998 2 38 "EOEEEOEEEE" := by
      unfold Path
      decide +kernel
    rw [show Y (345538+1492992*j) = 9329546+40310784*j by unfold Y; omega]
    exact liftAffine (z:=39366) book (by decide) (by decide) j
  have ay : Path (Y (1199+5184*j)) 5
      (81998+354294*j) 4 103 "OEOOO" := by
    have book : Path 32393 5 81998 4 103 "OEOOO" := by
      unfold Path
      decide +kernel
    rw [show Y (1199+5184*j) = 32393+139968*j by unfold Y; omega]
    exact liftAffine (z:=4374) book (by decide) (by decide) j
  have paidU : Transfer (7198+31104*j) := by
    apply outside rem
    · exact ⟨5, 225+972*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  have paidV : Transfer (345538+1492992*j) := by
    apply outside rem
    · exact ⟨2, 86385+373248*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  exact transport (meet ax ux) (meet uy vx) (meet vy ay) paidU paidV

private theorem row49 (rem : Remaining0) (j : Nat) : Transfer (3953+5184*j) := by
  have ax : Path (X (3953+5184*j)) 1
      (17792+23328*j) 1 1 "O" := by
    have book : Path 11861 1 17792 1 1 "O" := by
      unfold Path
      decide +kernel
    rw [show X (3953+5184*j) = 11861+15552*j by unfold X; omega]
    exact liftAffine (z:=7776) book (by decide) (by decide) j
  have ux : Path (X (674776+884736*j)) 10
      (17792+23328*j) 2 38 "EOEEEOEEEE" := by
    have book : Path 2024330 10 17792 2 38 "EOEEEOEEEE" := by
      unfold Path
      decide +kernel
    rw [show X (674776+884736*j) = 2024330+2654208*j by unfold X; omega]
    exact liftAffine (z:=2592) book (by decide) (by decide) j
  have uy : Path (Y (674776+884736*j)) 2
      (4554743+5971968*j) 0 0 "EE" := by
    have book : Path 18218972 2 4554743 0 0 "EE" := by
      unfold Path
      decide +kernel
    rw [show Y (674776+884736*j) = 18218972+23887872*j by unfold Y; omega]
    exact liftAffine (z:=5971968) book (by decide) (by decide) j
  have vx : Path (X (1518247+1990656*j)) 0
      (4554743+5971968*j) 0 0 "" := by
    have book : Path 4554743 0 4554743 0 0 "" := by
      unfold Path
      decide +kernel
    rw [show X (1518247+1990656*j) = 4554743+5971968*j by unfold X; omega]
    exact liftAffine (z:=5971968) book (by decide) (by decide) j
  have vy : Path (Y (1518247+1990656*j)) 11
      (540431+708588*j) 3 85 "OEOEEEOEEEE" := by
    have book : Path 40992689 11 540431 3 85 "OEOEEEOEEEE" := by
      unfold Path
      decide +kernel
    rw [show Y (1518247+1990656*j) = 40992689+53747712*j by unfold Y; omega]
    exact liftAffine (z:=26244) book (by decide) (by decide) j
  have ay : Path (Y (3953+5184*j)) 4
      (540431+708588*j) 4 65 "OOOO" := by
    have book : Path 106751 4 540431 4 65 "OOOO" := by
      unfold Path
      decide +kernel
    rw [show Y (3953+5184*j) = 106751+139968*j by unfold Y; omega]
    exact liftAffine (z:=8748) book (by decide) (by decide) j
  have paidU : Transfer (674776+884736*j) := by
    apply outside rem
    · exact ⟨1, 337389+442368*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  have paidV : Transfer (1518247+1990656*j) := by
    apply outside rem
    · exact ⟨0, 1518249+1990656*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  exact transport (meet ax ux) (meet uy vx) (meet vy ay) paidU paidV

private theorem row51 (rem : Remaining0) (j : Nat) : Transfer (1523+5184*j) := by
  have ax : Path (X (1523+5184*j)) 2
      (10286+34992*j) 2 5 "OO" := by
    have book : Path 4571 2 10286 2 5 "OO" := by
      unfold Path
      decide +kernel
    rw [show X (1523+5184*j) = 4571+15552*j by unfold X; omega]
    exact liftAffine (z:=3888) book (by decide) (by decide) j
  have ux : Path (X (13714+46656*j)) 2
      (10286+34992*j) 0 0 "EE" := by
    have book : Path 41144 2 10286 0 0 "EE" := by
      unfold Path
      decide +kernel
    rw [show X (13714+46656*j) = 41144+139968*j by unfold X; omega]
    exact liftAffine (z:=34992) book (by decide) (by decide) j
  have uy : Path (Y (13714+46656*j)) 0
      (370298+1259712*j) 0 0 "" := by
    have book : Path 370298 0 370298 0 0 "" := by
      unfold Path
      decide +kernel
    rw [show Y (13714+46656*j) = 370298+1259712*j by unfold Y; omega]
    exact liftAffine (z:=1259712) book (by decide) (by decide) j
  have vx : Path (X (173380+589824*j)) 10
      (370298+1259712*j) 6 1634 "EOOOEOOOEE" := by
    have book : Path 520142 10 370298 6 1634 "EOOOEOOOEE" := by
      unfold Path
      decide +kernel
    rw [show X (173380+589824*j) = 520142+1769472*j by unfold X; omega]
    exact liftAffine (z:=1728) book (by decide) (by decide) j
  have vy : Path (Y (173380+589824*j)) 16
      (5786+19683*j) 4 7616 "EEEEEEOEOOEOEEEE" := by
    have book : Path 4681280 16 5786 4 7616 "EEEEEEOEOOEOEEEE" := by
      unfold Path
      decide +kernel
    rw [show Y (173380+589824*j) = 4681280+15925248*j by unfold Y; omega]
    exact liftAffine (z:=243) book (by decide) (by decide) j
  have ay : Path (Y (1523+5184*j)) 6
      (5786+19683*j) 2 35 "OEEEEO" := by
    have book : Path 41141 6 5786 2 35 "OEEEEO" := by
      unfold Path
      decide +kernel
    rw [show Y (1523+5184*j) = 41141+139968*j by unfold Y; omega]
    exact liftAffine (z:=2187) book (by decide) (by decide) j
  have paidU : Transfer (13714+46656*j) := by
    apply outside rem
    · exact ⟨2, 3429+11664*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  have paidV : Transfer (173380+589824*j) := by
    apply outside rem
    · exact ⟨1, 86691+294912*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  exact transport (meet ax ux) (meet uy vx) (meet vy ay) paidU paidV

private theorem row53 (rem : Remaining0) (j : Nat) : Transfer (4277+5184*j) := by
  have ax : Path (X (4277+5184*j)) 1
      (19250+23328*j) 1 1 "O" := by
    have book : Path 12833 1 19250 1 1 "O" := by
      unfold Path
      decide +kernel
    rw [show X (4277+5184*j) = 12833+15552*j by unfold X; omega]
    exact liftAffine (z:=7776) book (by decide) (by decide) j
  have ux : Path (X (25666+31104*j)) 2
      (19250+23328*j) 0 0 "EE" := by
    have book : Path 77000 2 19250 0 0 "EE" := by
      unfold Path
      decide +kernel
    rw [show X (25666+31104*j) = 77000+93312*j by unfold X; omega]
    exact liftAffine (z:=23328) book (by decide) (by decide) j
  have uy : Path (Y (25666+31104*j)) 0
      (693002+839808*j) 0 0 "" := by
    have book : Path 693002 0 693002 0 0 "" := by
      unfold Path
      decide +kernel
    rw [show Y (25666+31104*j) = 693002+839808*j by unfold Y; omega]
    exact liftAffine (z:=839808) book (by decide) (by decide) j
  have vx : Path (X (205333+248832*j)) 3
      (693002+839808*j) 2 7 "OEO" := by
    have book : Path 616001 3 693002 2 7 "OEO" := by
      unfold Path
      decide +kernel
    rw [show X (205333+248832*j) = 616001+746496*j by unfold X; omega]
    exact liftAffine (z:=93312) book (by decide) (by decide) j
  have vy : Path (Y (205333+248832*j)) 10
      (146180+177147*j) 3 23 "OOEOEEEEEE" := by
    have book : Path 5544011 10 146180 3 23 "OOEOEEEEEE" := by
      unfold Path
      decide +kernel
    rw [show Y (205333+248832*j) = 5544011+6718464*j by unfold Y; omega]
    exact liftAffine (z:=6561) book (by decide) (by decide) j
  have ay : Path (Y (4277+5184*j)) 6
      (146180+177147*j) 4 101 "OOEOEO" := by
    have book : Path 115499 6 146180 4 101 "OOEOEO" := by
      unfold Path
      decide +kernel
    rw [show Y (4277+5184*j) = 115499+139968*j by unfold Y; omega]
    exact liftAffine (z:=2187) book (by decide) (by decide) j
  have paidU : Transfer (25666+31104*j) := by
    apply outside rem
    · exact ⟨2, 6417+7776*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  have paidV : Transfer (205333+248832*j) := by
    apply outside rem
    · exact ⟨0, 205335+248832*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  exact transport (meet ax ux) (meet uy vx) (meet vy ay) paidU paidV

private theorem row55 (rem : Remaining0) (j : Nat) : Transfer (1847+5184*j) := by
  have ax : Path (X (1847+5184*j)) 1
      (8315+23328*j) 1 1 "O" := by
    have book : Path 5543 1 8315 1 1 "O" := by
      unfold Path
      decide +kernel
    rw [show X (1847+5184*j) = 5543+15552*j by unfold X; omega]
    exact liftAffine (z:=7776) book (by decide) (by decide) j
  have ux : Path (X (11086+31104*j)) 2
      (8315+23328*j) 0 0 "EE" := by
    have book : Path 33260 2 8315 0 0 "EE" := by
      unfold Path
      decide +kernel
    rw [show X (11086+31104*j) = 33260+93312*j by unfold X; omega]
    exact liftAffine (z:=23328) book (by decide) (by decide) j
  have uy : Path (Y (11086+31104*j)) 0
      (299342+839808*j) 0 0 "" := by
    have book : Path 299342 0 299342 0 0 "" := by
      unfold Path
      decide +kernel
    rw [show Y (11086+31104*j) = 299342+839808*j by unfold Y; omega]
    exact liftAffine (z:=839808) book (by decide) (by decide) j
  have vx : Path (X (99780+279936*j)) 0
      (299342+839808*j) 0 0 "" := by
    have book : Path 299342 0 299342 0 0 "" := by
      unfold Path
      decide +kernel
    rw [show X (99780+279936*j) = 299342+839808*j by unfold X; omega]
    exact liftAffine (z:=839808) book (by decide) (by decide) j
  have vy : Path (Y (99780+279936*j)) 6
      (42095+118098*j) 0 0 "EEEEEE" := by
    have book : Path 2694080 6 42095 0 0 "EEEEEE" := by
      unfold Path
      decide +kernel
    rw [show Y (99780+279936*j) = 2694080+7558272*j by unfold Y; omega]
    exact liftAffine (z:=118098) book (by decide) (by decide) j
  have ay : Path (Y (1847+5184*j)) 5
      (42095+118098*j) 3 37 "OEOEO" := by
    have book : Path 49889 5 42095 3 37 "OEOEO" := by
      unfold Path
      decide +kernel
    rw [show Y (1847+5184*j) = 49889+139968*j by unfold Y; omega]
    exact liftAffine (z:=4374) book (by decide) (by decide) j
  have paidU : Transfer (11086+31104*j) := by
    apply outside rem
    · exact ⟨4, 693+1944*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  have paidV : Transfer (99780+279936*j) := by
    apply outside rem
    · exact ⟨1, 49891+139968*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  exact transport (meet ax ux) (meet uy vx) (meet vy ay) paidU paidV

private theorem row57 (rem : Remaining0) (j : Nat) : Transfer (4601+5184*j) := by
  have ax : Path (X (4601+5184*j)) 1
      (20708+23328*j) 1 1 "O" := by
    have book : Path 13805 1 20708 1 1 "O" := by
      unfold Path
      decide +kernel
    rw [show X (4601+5184*j) = 13805+15552*j by unfold X; omega]
    exact liftAffine (z:=7776) book (by decide) (by decide) j
  have ux : Path (X (589026+663552*j)) 8
      (20708+23328*j) 1 8 "EEEOEEEE" := by
    have book : Path 1767080 8 20708 1 8 "EEEOEEEE" := by
      unfold Path
      decide +kernel
    rw [show X (589026+663552*j) = 1767080+1990656*j by unfold X; omega]
    exact liftAffine (z:=7776) book (by decide) (by decide) j
  have uy : Path (Y (589026+663552*j)) 6
      (745487+839808*j) 1 2 "EOEEEE" := by
    have book : Path 15903722 6 745487 1 2 "EOEEEE" := by
      unfold Path
      decide +kernel
    rw [show Y (589026+663552*j) = 15903722+17915904*j by unfold Y; omega]
    exact liftAffine (z:=279936) book (by decide) (by decide) j
  have vx : Path (X (1178050+1327104*j)) 7
      (745487+839808*j) 3 232 "EEEOEOO" := by
    have book : Path 3534152 7 745487 3 232 "EEEOEOO" := by
      unfold Path
      decide +kernel
    rw [show X (1178050+1327104*j) = 3534152+3981312*j by unfold X; omega]
    exact liftAffine (z:=31104) book (by decide) (by decide) j
  have vy : Path (Y (1178050+1327104*j)) 10
      (279557+314928*j) 2 38 "EOEEEOEEEE" := by
    have book : Path 31807370 10 279557 2 38 "EOEEEOEEEE" := by
      unfold Path
      decide +kernel
    rw [show Y (1178050+1327104*j) = 31807370+35831808*j by unfold Y; omega]
    exact liftAffine (z:=34992) book (by decide) (by decide) j
  have ay : Path (Y (4601+5184*j)) 2
      (279557+314928*j) 2 5 "OO" := by
    have book : Path 124247 2 279557 2 5 "OO" := by
      unfold Path
      decide +kernel
    rw [show Y (4601+5184*j) = 124247+139968*j by unfold Y; omega]
    exact liftAffine (z:=34992) book (by decide) (by decide) j
  have paidU : Transfer (589026+663552*j) := by
    apply outside rem
    · exact ⟨2, 147257+165888*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  have paidV : Transfer (1178050+1327104*j) := by
    apply outside rem
    · exact ⟨2, 294513+331776*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  exact transport (meet ax ux) (meet uy vx) (meet vy ay) paidU paidV

private theorem row59 (rem : Remaining0) (j : Nat) : Transfer (2171+5184*j) := by
  have ax : Path (X (2171+5184*j)) 0
      (6515+15552*j) 0 0 "" := by
    have book : Path 6515 0 6515 0 0 "" := by
      unfold Path
      decide +kernel
    rw [show X (2171+5184*j) = 6515+15552*j by unfold X; omega]
    exact liftAffine (z:=15552) book (by decide) (by decide) j
  have ux : Path (X (30885+73728*j)) 7
      (6515+15552*j) 2 7 "OEOEEEE" := by
    have book : Path 92657 7 6515 2 7 "OEOEEEE" := by
      unfold Path
      decide +kernel
    rw [show X (30885+73728*j) = 92657+221184*j by unfold X; omega]
    exact liftAffine (z:=1728) book (by decide) (by decide) j
  have uy : Path (Y (30885+73728*j)) 0
      (833915+1990656*j) 0 0 "" := by
    have book : Path 833915 0 833915 0 0 "" := by
      unfold Path
      decide +kernel
    rw [show Y (30885+73728*j) = 833915+1990656*j by unfold Y; omega]
    exact liftAffine (z:=1990656) book (by decide) (by decide) j
  have vx : Path (X (277971+663552*j)) 0
      (833915+1990656*j) 0 0 "" := by
    have book : Path 833915 0 833915 0 0 "" := by
      unfold Path
      decide +kernel
    rw [show X (277971+663552*j) = 833915+1990656*j by unfold X; omega]
    exact liftAffine (z:=1990656) book (by decide) (by decide) j
  have vy : Path (Y (277971+663552*j)) 13
      (8246+19683*j) 2 4099 "OEEEEEEEEEEEO" := by
    have book : Path 7505237 13 8246 2 4099 "OEEEEEEEEEEEO" := by
      unfold Path
      decide +kernel
    rw [show Y (277971+663552*j) = 7505237+17915904*j by unfold Y; omega]
    exact liftAffine (z:=2187) book (by decide) (by decide) j
  have ay : Path (Y (2171+5184*j)) 6
      (8246+19683*j) 2 11 "OEEOEE" := by
    have book : Path 58637 6 8246 2 11 "OEEOEE" := by
      unfold Path
      decide +kernel
    rw [show Y (2171+5184*j) = 58637+139968*j by unfold Y; omega]
    exact liftAffine (z:=2187) book (by decide) (by decide) j
  have paidU : Transfer (30885+73728*j) := by
    apply outside rem
    · exact ⟨0, 30887+73728*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  have paidV : Transfer (277971+663552*j) := by
    apply outside rem
    · exact ⟨0, 277973+663552*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  exact transport (meet ax ux) (meet uy vx) (meet vy ay) paidU paidV

private theorem row61 (rem : Remaining0) (j : Nat) : Transfer (4925+5184*j) := by
  have ax : Path (X (4925+5184*j)) 3
      (16625+17496*j) 2 7 "OEO" := by
    have book : Path 14777 3 16625 2 7 "OEO" := by
      unfold Path
      decide +kernel
    rw [show X (4925+5184*j) = 14777+15552*j by unfold X; omega]
    exact liftAffine (z:=1944) book (by decide) (by decide) j
  have ux : Path (X (6567+6912*j)) 5
      (16625+17496*j) 3 19 "OOOEE" := by
    have book : Path 19703 5 16625 3 19 "OOOEE" := by
      unfold Path
      decide +kernel
    rw [show X (6567+6912*j) = 19703+20736*j by unfold X; omega]
    exact liftAffine (z:=648) book (by decide) (by decide) j
  have uy : Path (Y (6567+6912*j)) 0
      (177329+186624*j) 0 0 "" := by
    have book : Path 177329 0 177329 0 0 "" := by
      unfold Path
      decide +kernel
    rw [show Y (6567+6912*j) = 177329+186624*j by unfold Y; omega]
    exact liftAffine (z:=186624) book (by decide) (by decide) j
  have vx : Path (X (315250+331776*j)) 4
      (177329+186624*j) 1 8 "EEEO" := by
    have book : Path 945752 4 177329 1 8 "EEEO" := by
      unfold Path
      decide +kernel
    rw [show X (315250+331776*j) = 945752+995328*j by unfold X; omega]
    exact liftAffine (z:=62208) book (by decide) (by decide) j
  have vy : Path (Y (315250+331776*j)) 12
      (56108+59049*j) 3 578 "EOEEOEEEEOEE" := by
    have book : Path 8511770 12 56108 3 578 "EOEEOEEEEOEE" := by
      unfold Path
      decide +kernel
    rw [show Y (315250+331776*j) = 8511770+8957952*j by unfold Y; omega]
    exact liftAffine (z:=2187) book (by decide) (by decide) j
  have ay : Path (Y (4925+5184*j)) 6
      (56108+59049*j) 3 47 "OOEEEO" := by
    have book : Path 132995 6 56108 3 47 "OOEEEO" := by
      unfold Path
      decide +kernel
    rw [show Y (4925+5184*j) = 132995+139968*j by unfold Y; omega]
    exact liftAffine (z:=2187) book (by decide) (by decide) j
  have paidU : Transfer (6567+6912*j) := by
    apply outside rem
    · exact ⟨0, 6569+6912*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  have paidV : Transfer (315250+331776*j) := by
    apply outside rem
    · exact ⟨2, 78813+82944*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  exact transport (meet ax ux) (meet uy vx) (meet vy ay) paidU paidV

private theorem row63 (rem : Remaining0) (j : Nat) : Transfer (2495+5184*j) := by
  have ax : Path (X (2495+5184*j)) 1
      (11231+23328*j) 1 1 "O" := by
    have book : Path 7487 1 11231 1 1 "O" := by
      unfold Path
      decide +kernel
    rw [show X (2495+5184*j) = 7487+15552*j by unfold X; omega]
    exact liftAffine (z:=7776) book (by decide) (by decide) j
  have ux : Path (X (59898+124416*j)) 4
      (11231+23328*j) 0 0 "EEEE" := by
    have book : Path 179696 4 11231 0 0 "EEEE" := by
      unfold Path
      decide +kernel
    rw [show X (59898+124416*j) = 179696+373248*j by unfold X; omega]
    exact liftAffine (z:=23328) book (by decide) (by decide) j
  have uy : Path (Y (59898+124416*j)) 0
      (1617266+3359232*j) 0 0 "" := by
    have book : Path 1617266 0 1617266 0 0 "" := by
      unfold Path
      decide +kernel
    rw [show Y (59898+124416*j) = 1617266+3359232*j by unfold Y; omega]
    exact liftAffine (z:=3359232) book (by decide) (by decide) j
  have vx : Path (X (319459+663552*j)) 4
      (1617266+3359232*j) 3 23 "OOEO" := by
    have book : Path 958379 4 1617266 3 23 "OOEO" := by
      unfold Path
      decide +kernel
    rw [show X (319459+663552*j) = 958379+1990656*j by unfold X; omega]
    exact liftAffine (z:=124416) book (by decide) (by decide) j
  have vy : Path (Y (319459+663552*j)) 11
      (113714+236196*j) 3 121 "OEEEOEOEEEE" := by
    have book : Path 8625413 11 113714 3 121 "OEEEOEOEEEE" := by
      unfold Path
      decide +kernel
    rw [show Y (319459+663552*j) = 8625413+17915904*j by unfold Y; omega]
    exact liftAffine (z:=8748) book (by decide) (by decide) j
  have ay : Path (Y (2495+5184*j)) 4
      (113714+236196*j) 3 29 "OEOO" := by
    have book : Path 67385 4 113714 3 29 "OEOO" := by
      unfold Path
      decide +kernel
    rw [show Y (2495+5184*j) = 67385+139968*j by unfold Y; omega]
    exact liftAffine (z:=8748) book (by decide) (by decide) j
  have paidU : Transfer (59898+124416*j) := by
    apply outside rem
    · exact ⟨2, 14975+31104*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  have paidV : Transfer (319459+663552*j) := by
    apply outside rem
    · exact ⟨0, 319461+663552*j, by decide, by omega, by omega⟩
    · exact eligible (by omega) (by omega)
        (by intro b eq; constructor <;> omega) (by intro b eq; omega)
    · omega
  exact transport (meet ax ux) (meet uy vx) (meet vy ay) paidU paidV

private theorem dispatch (rem : Remaining0) (j r : Nat) (bound : r<32) :
    Transfer (65+162*r+5184*j) := by
  by_cases h16 : r < 16
  · by_cases h8 : r < 8
    · by_cases h4 : r < 4
      · by_cases h2 : r < 2
        · by_cases h1 : r < 1
          · have entry : 65+162*r+5184*j = 65+5184*j := by omega
            rw [entry]
            exact row01 rem j
          · have entry : 65+162*r+5184*j = 227+5184*j := by omega
            rw [entry]
            exact row35 rem j
        · by_cases h3 : r < 3
          · have entry : 65+162*r+5184*j = 389+5184*j := by omega
            rw [entry]
            exact row05 rem j
          · have entry : 65+162*r+5184*j = 551+5184*j := by omega
            rw [entry]
            exact row39 rem j
      · by_cases h6 : r < 6
        · by_cases h5 : r < 5
          · have entry : 65+162*r+5184*j = 713+5184*j := by omega
            rw [entry]
            exact row09 rem j
          · have entry : 65+162*r+5184*j = 875+5184*j := by omega
            rw [entry]
            exact row43 rem j
        · by_cases h7 : r < 7
          · have entry : 65+162*r+5184*j = 1037+5184*j := by omega
            rw [entry]
            exact row13 rem j
          · have entry : 65+162*r+5184*j = 1199+5184*j := by omega
            rw [entry]
            exact row47 rem j
    · by_cases h12 : r < 12
      · by_cases h10 : r < 10
        · by_cases h9 : r < 9
          · have entry : 65+162*r+5184*j = 1361+5184*j := by omega
            rw [entry]
            exact row17 rem j
          · have entry : 65+162*r+5184*j = 1523+5184*j := by omega
            rw [entry]
            exact row51 rem j
        · by_cases h11 : r < 11
          · have entry : 65+162*r+5184*j = 1685+5184*j := by omega
            rw [entry]
            exact row21 rem j
          · have entry : 65+162*r+5184*j = 1847+5184*j := by omega
            rw [entry]
            exact row55 rem j
      · by_cases h14 : r < 14
        · by_cases h13 : r < 13
          · have entry : 65+162*r+5184*j = 2009+5184*j := by omega
            rw [entry]
            exact row25 rem j
          · have entry : 65+162*r+5184*j = 2171+5184*j := by omega
            rw [entry]
            exact row59 rem j
        · by_cases h15 : r < 15
          · have entry : 65+162*r+5184*j = 2333+5184*j := by omega
            rw [entry]
            exact row29 rem j
          · have entry : 65+162*r+5184*j = 2495+5184*j := by omega
            rw [entry]
            exact row63 rem j
  · by_cases h24 : r < 24
    · by_cases h20 : r < 20
      · by_cases h18 : r < 18
        · by_cases h17 : r < 17
          · have entry : 65+162*r+5184*j = 2657+5184*j := by omega
            rw [entry]
            exact row33 rem j
          · have entry : 65+162*r+5184*j = 2819+5184*j := by omega
            rw [entry]
            exact row03 rem j
        · by_cases h19 : r < 19
          · have entry : 65+162*r+5184*j = 2981+5184*j := by omega
            rw [entry]
            exact row37 rem j
          · have entry : 65+162*r+5184*j = 3143+5184*j := by omega
            rw [entry]
            exact row07 rem j
      · by_cases h22 : r < 22
        · by_cases h21 : r < 21
          · have entry : 65+162*r+5184*j = 3305+5184*j := by omega
            rw [entry]
            exact row41 rem j
          · have entry : 65+162*r+5184*j = 3467+5184*j := by omega
            rw [entry]
            exact row11 rem j
        · by_cases h23 : r < 23
          · have entry : 65+162*r+5184*j = 3629+5184*j := by omega
            rw [entry]
            exact row45 rem j
          · have entry : 65+162*r+5184*j = 3791+5184*j := by omega
            rw [entry]
            exact row15 rem j
    · by_cases h28 : r < 28
      · by_cases h26 : r < 26
        · by_cases h25 : r < 25
          · have entry : 65+162*r+5184*j = 3953+5184*j := by omega
            rw [entry]
            exact row49 rem j
          · have entry : 65+162*r+5184*j = 4115+5184*j := by omega
            rw [entry]
            exact row19 rem j
        · by_cases h27 : r < 27
          · have entry : 65+162*r+5184*j = 4277+5184*j := by omega
            rw [entry]
            exact row53 rem j
          · have entry : 65+162*r+5184*j = 4439+5184*j := by omega
            rw [entry]
            exact row23 rem j
      · by_cases h30 : r < 30
        · by_cases h29 : r < 29
          · have entry : 65+162*r+5184*j = 4601+5184*j := by omega
            rw [entry]
            exact row57 rem j
          · have entry : 65+162*r+5184*j = 4763+5184*j := by omega
            rw [entry]
            exact row27 rem j
        · by_cases h31 : r < 31
          · have entry : 65+162*r+5184*j = 4925+5184*j := by omega
            rw [entry]
            exact row61 rem j
          · have entry : 65+162*r+5184*j = 5087+5184*j := by omega
            rw [entry]
            exact row31 rem j

theorem transfer (rem : CollatzResidualBase0W768Complete.Remaining0)
    (a : Nat) (phase : a%81=65) (odd : a%2=1) : Transfer a := by
  let s := (a/81)/2
  have entry : a = 65+81*(a/81) := by omega
  have shape : a = 65+162*s := by unfold s; omega
  have form : a = 65+162*(s%32)+5184*(s/32) := by rw [shape]; omega
  rw [form]
  exact dispatch rem (s/32) (s%32) (Nat.mod_lt _ (by decide))

end Base65SelectorOdd
