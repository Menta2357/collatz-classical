import Base0A11855Leaves
import Base0Rank1Complete

namespace Base0A11855Network

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)

private theorem transport {x y m k l ox oy bx by' : Nat} {wx wy : String}
    (left : Path x k m ox bx wx) (right : Path y l m oy by' wy)
    (hx : Converges x) : Converges y := by
  have reached := (converges_shift x k).mpr hx
  rw [left.1] at reached
  exact (converges_shift y l).mp (by rwa [right.1])

/-- Row 0: 12+96j, physical composition only. -/
theorem row0 (j : Nat)
    (p0 : Transfer (9+72*j))
    (p1 : Transfer (103+768*j))
    (p2 : Transfer (465+3456*j))
    (p3 : Transfer (8383+62208*j))
    (p4 : Transfer (134139+995328*j))
    (p5 : Transfer (238425+1769472*j))
    (p6 : Transfer (5587+41472*j))
    (p7 : Transfer (309+2304*j))
    (p8 : Transfer (3303+24576*j))
    : Transfer (12+96*j) := by
  intro hx
  have h0 := p0 (transport (Base0Rank1_128.r12_96L0 j)
    (Base0Rank1_128.r12_96R0 j) hx)
  have h1 := p1 (transport (Base0Rank1_128.r12_96L1 j)
    (Base0Rank1_128.r12_96R1 j) h0)
  have h2 := p2 (transport (Base0Rank1_128.r12_96L2 j)
    (Base0Rank1_128.r12_96R2 j) h1)
  have h3 := p3 (transport (Base0Rank1_128.r12_96L3 j)
    (Base0Rank1_128.r12_96R3 j) h2)
  have h4 := p4 (transport (Base0Rank1_128.r12_96L4 j)
    (Base0Rank1_128.r12_96R4 j) h3)
  have h5 := p5 (transport (Base0Rank1_128.r12_96L5 j)
    (Base0Rank1_128.r12_96R5 j) h4)
  have h6 := p6 (transport (Base0Rank1_128.r12_96L6 j)
    (Base0Rank1_128.r12_96R6 j) h5)
  have h7 := p7 (transport (Base0Rank1_128.r12_96L7 j)
    (Base0Rank1_128.r12_96R7 j) h6)
  have h8 := p8 (transport (Base0Rank1_128.r12_96L8 j)
    (Base0Rank1_128.r12_96R8 j) h7)
  exact transport (Base0Rank1_128.r12_96L9 j) (Base0Rank1_128.r12_96R9 j) h8

/-- Row 1: 24+96j, physical composition only. -/
theorem row1 (j : Nat)
    (p0 : Transfer (49+192*j))
    (p1 : Transfer (172005+663552*j))
    (p2 : Transfer (21499+82944*j))
    (p3 : Transfer (6361+24576*j))
    (p4 : Transfer (50893+196608*j))
    (p5 : Transfer (1341+5184*j))
    (p6 : Transfer (25441+98304*j))
    (p7 : Transfer (128797+497664*j))
    (p8 : Transfer (76323+294912*j))
    : Transfer (24+96*j) := by
  intro hx
  have h0 := p0 (transport (Base0Rank1_128.r24_96L0 j)
    (Base0Rank1_128.r24_96R0 j) hx)
  have h1 := p1 (transport (Base0Rank1_128.r24_96L1 j)
    (Base0Rank1_128.r24_96R1 j) h0)
  have h2 := p2 (transport (Base0Rank1_128.r24_96L2 j)
    (Base0Rank1_128.r24_96R2 j) h1)
  have h3 := p3 (transport (Base0Rank1_128.r24_96L3 j)
    (Base0Rank1_128.r24_96R3 j) h2)
  have h4 := p4 (transport (Base0Rank1_128.r24_96L4 j)
    (Base0Rank1_128.r24_96R4 j) h3)
  have h5 := p5 (transport (Base0Rank1_128.r24_96L5 j)
    (Base0Rank1_128.r24_96R5 j) h4)
  have h6 := p6 (transport (Base0Rank1_128.r24_96L6 j)
    (Base0Rank1_128.r24_96R6 j) h5)
  have h7 := p7 (transport (Base0Rank1_128.r24_96L7 j)
    (Base0Rank1_128.r24_96R7 j) h6)
  have h8 := p8 (transport (Base0Rank1_128.r24_96L8 j)
    (Base0Rank1_128.r24_96R8 j) h7)
  exact transport (Base0Rank1_128.r24_96L9 j) (Base0Rank1_128.r24_96R9 j) h8

/-- Row 2: 40+96j, physical composition only. -/
theorem row2 (j : Nat)
    (p0 : Transfer (81+192*j))
    (p1 : Transfer (188389+442368*j))
    (p2 : Transfer (23547+55296*j))
    (p3 : Transfer (31389+73728*j))
    (p4 : Transfer (41851+98304*j))
    (p5 : Transfer (20923+49152*j))
    (p6 : Transfer (41817+98304*j))
    (p7 : Transfer (979+2304*j))
    : Transfer (40+96*j) := by
  intro hx
  have h0 := p0 (transport (Base0Rank1_128.r40_96L0 j)
    (Base0Rank1_128.r40_96R0 j) hx)
  have h1 := p1 (transport (Base0Rank1_128.r40_96L1 j)
    (Base0Rank1_128.r40_96R1 j) h0)
  have h2 := p2 (transport (Base0Rank1_128.r40_96L2 j)
    (Base0Rank1_128.r40_96R2 j) h1)
  have h3 := p3 (transport (Base0Rank1_128.r40_96L3 j)
    (Base0Rank1_128.r40_96R3 j) h2)
  have h4 := p4 (transport (Base0Rank1_128.r40_96L4 j)
    (Base0Rank1_128.r40_96R4 j) h3)
  have h5 := p5 (transport (Base0Rank1_128.r40_96L5 j)
    (Base0Rank1_128.r40_96R5 j) h4)
  have h6 := p6 (transport (Base0Rank1_128.r40_96L6 j)
    (Base0Rank1_128.r40_96R6 j) h5)
  have h7 := p7 (transport (Base0Rank1_128.r40_96L7 j)
    (Base0Rank1_128.r40_96R7 j) h6)
  exact transport (Base0Rank1_128.r40_96L8 j) (Base0Rank1_128.r40_96R8 j) h7

/-- Row 3: 52+96j, physical composition only. -/
theorem row3 (j : Nat)
    (p0 : Transfer (2545+4608*j))
    (p1 : Transfer (20365+36864*j))
    (p2 : Transfer (183291+331776*j))
    (p3 : Transfer (40725+73728*j))
    (p4 : Transfer (7635+13824*j))
    (p5 : Transfer (211+384*j))
    : Transfer (52+96*j) := by
  intro hx
  have h0 := p0 (transport (Base0Rank1_128.r52_96L0 j)
    (Base0Rank1_128.r52_96R0 j) hx)
  have h1 := p1 (transport (Base0Rank1_128.r52_96L1 j)
    (Base0Rank1_128.r52_96R1 j) h0)
  have h2 := p2 (transport (Base0Rank1_128.r52_96L2 j)
    (Base0Rank1_128.r52_96R2 j) h1)
  have h3 := p3 (transport (Base0Rank1_128.r52_96L3 j)
    (Base0Rank1_128.r52_96R3 j) h2)
  have h4 := p4 (transport (Base0Rank1_128.r52_96L4 j)
    (Base0Rank1_128.r52_96R4 j) h3)
  have h5 := p5 (transport (Base0Rank1_128.r52_96L5 j)
    (Base0Rank1_128.r52_96R5 j) h4)
  exact transport (Base0Rank1_128.r52_96L6 j) (Base0Rank1_128.r52_96R6 j) h5

/-- Row 4: 76+96j, physical composition only. -/
theorem row4 (j : Nat)
    (p0 : Transfer (57+72*j))
    (p1 : Transfer (615+768*j))
    (p2 : Transfer (2461+3072*j))
    (p3 : Transfer (1845+2304*j))
    (p4 : Transfer (19687+24576*j))
    : Transfer (76+96*j) := by
  intro hx
  have h0 := p0 (transport (Base0Rank1Complete.r76_96L0 j)
    (Base0Rank1Complete.r76_96R0 j) hx)
  have h1 := p1 (transport (Base0Rank1Complete.r76_96L1 j)
    (Base0Rank1Complete.r76_96R1 j) h0)
  have h2 := p2 (transport (Base0Rank1Complete.r76_96L2 j)
    (Base0Rank1Complete.r76_96R2 j) h1)
  have h3 := p3 (transport (Base0Rank1Complete.r76_96L3 j)
    (Base0Rank1Complete.r76_96R3 j) h2)
  have h4 := p4 (transport (Base0Rank1Complete.r76_96L4 j)
    (Base0Rank1Complete.r76_96R4 j) h3)
  exact transport (Base0Rank1Complete.r76_96L5 j) (Base0Rank1Complete.r76_96R5 j) h4

/-- Row 5: 84+96j, physical composition only. -/
theorem row5 (j : Nat)
    (p0 : Transfer (4081+4608*j))
    (p1 : Transfer (32653+36864*j))
    (p2 : Transfer (293883+331776*j))
    (p3 : Transfer (65301+73728*j))
    (p4 : Transfer (12243+13824*j))
    (p5 : Transfer (339+384*j))
    : Transfer (84+96*j) := by
  intro hx
  have h0 := p0 (transport (Base0Rank1_128.r84_96L0 j)
    (Base0Rank1_128.r84_96R0 j) hx)
  have h1 := p1 (transport (Base0Rank1_128.r84_96L1 j)
    (Base0Rank1_128.r84_96R1 j) h0)
  have h2 := p2 (transport (Base0Rank1_128.r84_96L2 j)
    (Base0Rank1_128.r84_96R2 j) h1)
  have h3 := p3 (transport (Base0Rank1_128.r84_96L3 j)
    (Base0Rank1_128.r84_96R3 j) h2)
  have h4 := p4 (transport (Base0Rank1_128.r84_96L4 j)
    (Base0Rank1_128.r84_96R4 j) h3)
  have h5 := p5 (transport (Base0Rank1_128.r84_96L5 j)
    (Base0Rank1_128.r84_96R5 j) h4)
  exact transport (Base0Rank1_128.r84_96L6 j) (Base0Rank1_128.r84_96R6 j) h5

/-- Row 6: 88+96j, physical composition only. -/
theorem row6 (j : Nat)
    (p0 : Transfer (177+192*j))
    (p1 : Transfer (614373+663552*j))
    (p2 : Transfer (76795+82944*j))
    (p3 : Transfer (68253+73728*j))
    (p4 : Transfer (91003+98304*j))
    (p5 : Transfer (45499+49152*j))
    (p6 : Transfer (90969+98304*j))
    (p7 : Transfer (2131+2304*j))
    : Transfer (88+96*j) := by
  intro hx
  have h0 := p0 (transport (Base0Rank1_128.r88_96L0 j)
    (Base0Rank1_128.r88_96R0 j) hx)
  have h1 := p1 (transport (Base0Rank1_128.r88_96L1 j)
    (Base0Rank1_128.r88_96R1 j) h0)
  have h2 := p2 (transport (Base0Rank1_128.r88_96L2 j)
    (Base0Rank1_128.r88_96R2 j) h1)
  have h3 := p3 (transport (Base0Rank1_128.r88_96L3 j)
    (Base0Rank1_128.r88_96R3 j) h2)
  have h4 := p4 (transport (Base0Rank1_128.r88_96L4 j)
    (Base0Rank1_128.r88_96R4 j) h3)
  have h5 := p5 (transport (Base0Rank1_128.r88_96L5 j)
    (Base0Rank1_128.r88_96R5 j) h4)
  have h6 := p6 (transport (Base0Rank1_128.r88_96L6 j)
    (Base0Rank1_128.r88_96R6 j) h5)
  have h7 := p7 (transport (Base0Rank1_128.r88_96L7 j)
    (Base0Rank1_128.r88_96R7 j) h6)
  exact transport (Base0Rank1_128.r88_96L8 j) (Base0Rank1_128.r88_96R8 j) h7

/-- Row 7: 72+96j, physical composition only. -/
theorem row7 (j : Nat)
    (p0 : Transfer (145+192*j))
    (p1 : Transfer (335845+442368*j))
    (p2 : Transfer (41979+55296*j))
    (p3 : Transfer (3496+4608*j))
    (p4 : Transfer (149176+196608*j))
    (p5 : Transfer (223764+294912*j))
    (p6 : Transfer (37293+49152*j))
    (p7 : Transfer (167821+221184*j))
    (p8 : Transfer (1510395+1990656*j))
    (p9 : Transfer (15732+20736*j))
    (p10 : Transfer (1747+2304*j))
    : Transfer (72+96*j) := by
  intro hx
  have h0 := p0 (transport (Base0Rank1_128.r72_96L0 j)
    (Base0Rank1_128.r72_96R0 j) hx)
  have h1 := p1 (transport (Base0Rank1_128.r72_96L1 j)
    (Base0Rank1_128.r72_96R1 j) h0)
  have h2 := p2 (transport (Base0Rank1_128.r72_96L2 j)
    (Base0Rank1_128.r72_96R2 j) h1)
  have h3 := p3 (transport (Base0Rank1_128.r72_96L3 j)
    (Base0Rank1_128.r72_96R3 j) h2)
  have h4 := p4 (transport (Base0Rank1_128.r72_96L4 j)
    (Base0Rank1_128.r72_96R4 j) h3)
  have h5 := p5 (transport (Base0Rank1_128.r72_96L5 j)
    (Base0Rank1_128.r72_96R5 j) h4)
  have h6 := p6 (transport (Base0Rank1_128.r72_96L6 j)
    (Base0Rank1_128.r72_96R6 j) h5)
  have h7 := p7 (transport (Base0Rank1_128.r72_96L7 j)
    (Base0Rank1_128.r72_96R7 j) h6)
  have h8 := p8 (transport (Base0Rank1_128.r72_96L8 j)
    (Base0Rank1_128.r72_96R8 j) h7)
  have h9 := p9 (transport (Base0Rank1_128.r72_96L9 j)
    (Base0Rank1_128.r72_96R9 j) h8)
  have h10 := p10 (transport (Base0Rank1_128.r72_96L10 j)
    (Base0Rank1_128.r72_96R10 j) h9)
  exact transport (Base0Rank1_128.r72_96L11 j) (Base0Rank1_128.r72_96R11 j) h10

theorem r28_288L0 (j : Nat) :
    Path (X (28+288*j)) 5 (74+729*j) 3 46 "EOOEO" := by
  have book : Path 86 5 74 3 46 "EOOEO" := by unfold Path; decide +kernel
  rw [show X (28+288*j)=86+864*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r28_288R0 (j : Nat) :
    Path (X (76+768*j)) 8 (74+729*j) 4 314 "EOOEEOEO" := by
  have book : Path 230 8 74 4 314 "EOOEEOEO" := by unfold Path; decide +kernel
  rw [show X (76+768*j)=230+2304*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r28_288L1 (j : Nat) :
    Path (Y (76+768*j)) 8 (73+729*j) 2 40 "EEEOOEEE" := by
  have book : Path 2072 8 73 2 40 "EEEOOEEE" := by unfold Path; decide +kernel
  rw [show Y (76+768*j)=2072+20736*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r28_288R1 (j : Nat) :
    Path (Y (28+288*j)) 5 (73+729*j) 1 8 "EEEOE" := by
  have book : Path 776 5 73 1 8 "EEEOE" := by unfold Path; decide +kernel
  rw [show Y (28+288*j)=776+7776*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

/-- Row 10: 28+288j, physical composition only. -/
theorem row10 (j : Nat)
    (p0 : Transfer (76+768*j))
    : Transfer (28+288*j) := by
  intro hx
  have h0 := p0 (transport (Base0A11855Network.r28_288L0 j)
    (Base0A11855Network.r28_288R0 j) hx)
  exact transport (Base0A11855Network.r28_288L1 j) (Base0A11855Network.r28_288R1 j) h0

theorem r220_288L0 (j : Nat) :
    Path (X (220+288*j)) 5 (560+729*j) 3 46 "EOOEO" := by
  have book : Path 662 5 560 3 46 "EOOEO" := by unfold Path; decide +kernel
  rw [show X (220+288*j)=662+864*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r220_288R0 (j : Nat) :
    Path (X (588+768*j)) 8 (560+729*j) 4 314 "EOOEEOEO" := by
  have book : Path 1766 8 560 4 314 "EOOEEOEO" := by unfold Path; decide +kernel
  rw [show X (588+768*j)=1766+2304*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r220_288L1 (j : Nat) :
    Path (Y (588+768*j)) 8 (559+729*j) 2 40 "EEEOOEEE" := by
  have book : Path 15896 8 559 2 40 "EEEOOEEE" := by unfold Path; decide +kernel
  rw [show Y (588+768*j)=15896+20736*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r220_288R1 (j : Nat) :
    Path (Y (220+288*j)) 5 (559+729*j) 1 8 "EEEOE" := by
  have book : Path 5960 5 559 1 8 "EEEOE" := by unfold Path; decide +kernel
  rw [show Y (220+288*j)=5960+7776*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

/-- Row 11: 220+288j, physical composition only. -/
theorem row11 (j : Nat)
    (p0 : Transfer (588+768*j))
    : Transfer (220+288*j) := by
  intro hx
  have h0 := p0 (transport (Base0A11855Network.r220_288L0 j)
    (Base0A11855Network.r220_288R0 j) hx)
  exact transport (Base0A11855Network.r220_288L1 j) (Base0A11855Network.r220_288R1 j) h0

/-- Row 14: 60+288j, physical composition only. -/
theorem row14 (j : Nat)
    (p0 : Transfer (121+576*j))
    (p1 : Transfer (2920+13824*j))
    (p2 : Transfer (2595+12288*j))
    : Transfer (60+288*j) := by
  intro hx
  have h0 := p0 (transport (Base0Rank1_128.r60_288L0 j)
    (Base0Rank1_128.r60_288R0 j) hx)
  have h1 := p1 (transport (Base0Rank1_128.r60_288L1 j)
    (Base0Rank1_128.r60_288R1 j) h0)
  have h2 := p2 (transport (Base0Rank1_128.r60_288L2 j)
    (Base0Rank1_128.r60_288R2 j) h1)
  exact transport (Base0Rank1_128.r60_288L3 j) (Base0Rank1_128.r60_288R3 j) h2

theorem r480_768L0 (j : Nat) :
    Path (X (480+768*j)) 8 (458+729*j) 4 446 "EOEOEEOO" := by
  have book : Path 1442 8 458 4 446 "EOEOEEOO" := by unfold Path; decide +kernel
  rw [show X (480+768*j)=1442+2304*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r480_768R0 (j : Nat) :
    Path (X (721+1152*j)) 7 (458+729*j) 3 169 "OEEEEOO" := by
  have book : Path 2165 7 458 3 169 "OEEEEOO" := by unfold Path; decide +kernel
  rw [show X (721+1152*j)=2165+3456*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem r480_768L1 (j : Nat) :
    Path (Y (721+1152*j)) 7 (110990+177147*j) 6 697 "OOOOOEO" := by
  have book : Path 19487 7 110990 6 697 "OOOOOEO" := by unfold Path; decide +kernel
  rw [show Y (721+1152*j)=19487+31104*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r480_768R1 (j : Nat) :
    Path (X (12991+20736*j)) 8 (110990+177147*j) 6 665 "OOOOOOEE" := by
  have book : Path 38975 8 110990 6 665 "OOOOOOEE" := by unfold Path; decide +kernel
  rw [show X (12991+20736*j)=38975+62208*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r480_768L2 (j : Nat) :
    Path (Y (12991+20736*j)) 8 (332966+531441*j) 5 485 "OEOOEOEO" := by
  have book : Path 350777 8 332966 5 485 "OEOOEOEO" := by unfold Path; decide +kernel
  rw [show Y (12991+20736*j)=350777+559872*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r480_768R2 (j : Nat) :
    Path (X (207867+331776*j)) 12 (332966+531441*j) 7 8975 "OOEEOEOOEOEO" := by
  have book : Path 623603 12 332966 7 8975 "OOEEOEOOEOEO" := by unfold Path; decide +kernel
  rw [show X (207867+331776*j)=623603+995328*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r480_768L3 (j : Nat) :
    Path (Y (207867+331776*j)) 12 (12332+19683*j) 2 11 "OEEOEEEEEEEE" := by
  have book : Path 5612429 12 12332 2 11 "OEEOEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (207867+331776*j)=5612429+8957952*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r480_768R3 (j : Nat) :
    Path (X (2164+3456*j)) 7 (12332+19683*j) 5 454 "EOOOOEO" := by
  have book : Path 6494 7 12332 5 454 "EOOOOEO" := by unfold Path; decide +kernel
  rw [show X (2164+3456*j)=6494+10368*j by unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r480_768L4 (j : Nat) :
    Path (Y (2164+3456*j)) 7 (1370+2187*j) 1 16 "EEEEOEE" := by
  have book : Path 58448 7 1370 1 16 "EEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (2164+3456*j)=58448+93312*j by unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r480_768R4 (j : Nat) :
    Path (Y (480+768*j)) 8 (1370+2187*j) 3 260 "EEOEEOEO" := by
  have book : Path 12980 8 1370 3 260 "EEOEEOEO" := by unfold Path; decide +kernel
  rw [show Y (480+768*j)=12980+20736*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

/-- Row 16: 480+768j, physical composition only. -/
theorem row16 (j : Nat)
    (p0 : Transfer (721+1152*j))
    (p1 : Transfer (12991+20736*j))
    (p2 : Transfer (207867+331776*j))
    (p3 : Transfer (2164+3456*j))
    : Transfer (480+768*j) := by
  intro hx
  have h0 := p0 (transport (Base0A11855Network.r480_768L0 j)
    (Base0A11855Network.r480_768R0 j) hx)
  have h1 := p1 (transport (Base0A11855Network.r480_768L1 j)
    (Base0A11855Network.r480_768R1 j) h0)
  have h2 := p2 (transport (Base0A11855Network.r480_768L2 j)
    (Base0A11855Network.r480_768R2 j) h1)
  have h3 := p3 (transport (Base0A11855Network.r480_768L3 j)
    (Base0A11855Network.r480_768R3 j) h2)
  exact transport (Base0A11855Network.r480_768L4 j) (Base0A11855Network.r480_768R4 j) h3

/-- Row 17: 672+768j, physical composition only. -/
theorem row17 (j : Nat)
    (p0 : Transfer (504+576*j))
    (p1 : Transfer (1550808+1769472*j))
    (p2 : Transfer (129228+147456*j))
    : Transfer (672+768*j) := by
  intro hx
  have h0 := p0 (transport (Base0Rank1_128.r672_768L0 j)
    (Base0Rank1_128.r672_768R0 j) hx)
  have h1 := p1 (transport (Base0Rank1_128.r672_768L1 j)
    (Base0Rank1_128.r672_768R1 j) h0)
  have h2 := p2 (transport (Base0Rank1_128.r672_768L2 j)
    (Base0Rank1_128.r672_768R2 j) h1)
  exact transport (Base0Rank1_128.r672_768L3 j) (Base0Rank1_128.r672_768R3 j) h2

/-- Row 18: 96+192j, physical composition only. -/
theorem row18 (j : Nat)
    (p0 : Transfer (72+144*j))
    (p1 : Transfer (775+1536*j))
    (p2 : Transfer (9304+18432*j))
    (p3 : Transfer (12405+24576*j))
    (p4 : Transfer (111651+221184*j))
    (p5 : Transfer (2679640+5308416*j))
    (p6 : Transfer (4521888+8957952*j))
    (p7 : Transfer (6351732+12582912*j))
    : Transfer (96+192*j) := by
  intro hx
  have h0 := p0 (transport (Base0Rank1_128.r96_192L0 j)
    (Base0Rank1_128.r96_192R0 j) hx)
  have h1 := p1 (transport (Base0Rank1_128.r96_192L1 j)
    (Base0Rank1_128.r96_192R1 j) h0)
  have h2 := p2 (transport (Base0Rank1_128.r96_192L2 j)
    (Base0Rank1_128.r96_192R2 j) h1)
  have h3 := p3 (transport (Base0Rank1_128.r96_192L3 j)
    (Base0Rank1_128.r96_192R3 j) h2)
  have h4 := p4 (transport (Base0Rank1_128.r96_192L4 j)
    (Base0Rank1_128.r96_192R4 j) h3)
  have h5 := p5 (transport (Base0Rank1_128.r96_192L5 j)
    (Base0Rank1_128.r96_192R5 j) h4)
  have h6 := p6 (transport (Base0Rank1_128.r96_192L6 j)
    (Base0Rank1_128.r96_192R6 j) h5)
  have h7 := p7 (transport (Base0Rank1_128.r96_192L7 j)
    (Base0Rank1_128.r96_192R7 j) h6)
  exact transport (Base0Rank1_128.r96_192L8 j) (Base0Rank1_128.r96_192R8 j) h7

/-- Row 19: 432+864j, physical composition only. -/
theorem row19 (j : Nat)
    (p0 : Transfer (865+1728*j))
    (p1 : Transfer (6925+13824*j))
    (p2 : Transfer (3151960+6291456*j))
    : Transfer (432+864*j) := by
  intro hx
  have h0 := p0 (transport (Base0Rank1_128.r432_864L0 j)
    (Base0Rank1_128.r432_864R0 j) hx)
  have h1 := p1 (transport (Base0Rank1_128.r432_864L1 j)
    (Base0Rank1_128.r432_864R1 j) h0)
  have h2 := p2 (transport (Base0Rank1_128.r432_864L2 j)
    (Base0Rank1_128.r432_864R2 j) h1)
  exact transport (Base0Rank1_128.r432_864L3 j) (Base0Rank1_128.r432_864R3 j) h2

/-- Row 20: 192+1152j, physical composition only. -/
theorem row20 (j : Nat)
    (p0 : Transfer (385+2304*j))
    (p1 : Transfer (32917+196608*j))
    (p2 : Transfer (32904+196608*j))
    (p3 : Transfer (20821+124416*j))
    (p4 : Transfer (197416+1179648*j))
    (p5 : Transfer (296124+1769472*j))
    (p6 : Transfer (107937765+644972544*j))
    (p7 : Transfer (1078160244+6442450944*j))
    : Transfer (192+1152*j) := by
  intro hx
  have h0 := p0 (transport (Base0Rank1_128.r192_1152L0 j)
    (Base0Rank1_128.r192_1152R0 j) hx)
  have h1 := p1 (transport (Base0Rank1_128.r192_1152L1 j)
    (Base0Rank1_128.r192_1152R1 j) h0)
  have h2 := p2 (transport (Base0Rank1_128.r192_1152L2 j)
    (Base0Rank1_128.r192_1152R2 j) h1)
  have h3 := p3 (transport (Base0Rank1_128.r192_1152L3 j)
    (Base0Rank1_128.r192_1152R3 j) h2)
  have h4 := p4 (transport (Base0Rank1_128.r192_1152L4 j)
    (Base0Rank1_128.r192_1152R4 j) h3)
  have h5 := p5 (transport (Base0Rank1_128.r192_1152L5 j)
    (Base0Rank1_128.r192_1152R5 j) h4)
  have h6 := p6 (transport (Base0Rank1_128.r192_1152L6 j)
    (Base0Rank1_128.r192_1152R6 j) h5)
  have h7 := p7 (transport (Base0Rank1_128.r192_1152L7 j)
    (Base0Rank1_128.r192_1152R7 j) h6)
  exact transport (Base0Rank1_128.r192_1152L8 j) (Base0Rank1_128.r192_1152R8 j) h7

/-- Row 21: 576+1152j, physical composition only. -/
theorem row21 (j : Nat)
    (p0 : Transfer (432+864*j))
    (p1 : Transfer (2307+4608*j))
    (p2 : Transfer (13845+27648*j))
    (p3 : Transfer (24609+49152*j))
    (p4 : Transfer (590632+1179648*j))
    (p5 : Transfer (1453178853+2902376448*j))
    (p6 : Transfer (204353275+408146688*j))
    (p7 : Transfer (3269652411+6530347008*j))
    (p8 : Transfer (39235828939+78364164096*j))
    (p9 : Transfer (2383576608096+4760622968832*j))
    (p10 : Transfer (422791622847348+844424930131968*j))
    : Transfer (576+1152*j) := by
  intro hx
  have h0 := p0 (transport (Base0Rank1_128.r576_1152L0 j)
    (Base0Rank1_128.r576_1152R0 j) hx)
  have h1 := p1 (transport (Base0Rank1_128.r576_1152L1 j)
    (Base0Rank1_128.r576_1152R1 j) h0)
  have h2 := p2 (transport (Base0Rank1_128.r576_1152L2 j)
    (Base0Rank1_128.r576_1152R2 j) h1)
  have h3 := p3 (transport (Base0Rank1_128.r576_1152L3 j)
    (Base0Rank1_128.r576_1152R3 j) h2)
  have h4 := p4 (transport (Base0Rank1_128.r576_1152L4 j)
    (Base0Rank1_128.r576_1152R4 j) h3)
  have h5 := p5 (transport (Base0Rank1_128.r576_1152L5 j)
    (Base0Rank1_128.r576_1152R5 j) h4)
  have h6 := p6 (transport (Base0Rank1_128.r576_1152L6 j)
    (Base0Rank1_128.r576_1152R6 j) h5)
  have h7 := p7 (transport (Base0Rank1_128.r576_1152L7 j)
    (Base0Rank1_128.r576_1152R7 j) h6)
  have h8 := p8 (transport (Base0Rank1_128.r576_1152L8 j)
    (Base0Rank1_128.r576_1152R8 j) h7)
  have h9 := p9 (transport (Base0Rank1_128.r576_1152L9 j)
    (Base0Rank1_128.r576_1152R9 j) h8)
  have h10 := p10 (transport (Base0Rank1_128.r576_1152L10 j)
    (Base0Rank1_128.r576_1152R10 j) h9)
  exact transport (Base0Rank1_128.r576_1152L11 j) (Base0Rank1_128.r576_1152R11 j) h10

/-- Row 22: 960+1152j, physical composition only. -/
theorem row22 (j : Nat)
    (p0 : Transfer (1921+2304*j))
    (p1 : Transfer (163989+196608*j))
    (p2 : Transfer (40993+49152*j))
    (p3 : Transfer (983848+1179648*j))
    (p4 : Transfer (1475772+1769472*j))
    (p5 : Transfer (537919461+644972544*j))
    (p6 : Transfer (5373127540+6442450944*j))
    : Transfer (960+1152*j) := by
  intro hx
  have h0 := p0 (transport (Base0Rank1_128.r960_1152L0 j)
    (Base0Rank1_128.r960_1152R0 j) hx)
  have h1 := p1 (transport (Base0Rank1_128.r960_1152L1 j)
    (Base0Rank1_128.r960_1152R1 j) h0)
  have h2 := p2 (transport (Base0Rank1_128.r960_1152L2 j)
    (Base0Rank1_128.r960_1152R2 j) h1)
  have h3 := p3 (transport (Base0Rank1_128.r960_1152L3 j)
    (Base0Rank1_128.r960_1152R3 j) h2)
  have h4 := p4 (transport (Base0Rank1_128.r960_1152L4 j)
    (Base0Rank1_128.r960_1152R4 j) h3)
  have h5 := p5 (transport (Base0Rank1_128.r960_1152L5 j)
    (Base0Rank1_128.r960_1152R5 j) h4)
  have h6 := p6 (transport (Base0Rank1_128.r960_1152L6 j)
    (Base0Rank1_128.r960_1152R6 j) h5)
  exact transport (Base0Rank1_128.r960_1152L7 j) (Base0Rank1_128.r960_1152R7 j) h6

/-- Row 24: 28+96j, physical composition only. -/
theorem row24 (j : Nat)
    (p0 : Transfer (57+192*j))
    (p1 : Transfer (1384+4608*j))
    (p2 : Transfer (1845+6144*j))
    (p3 : Transfer (177192+589824*j))
    (p4 : Transfer (199339+663552*j))
    (p5 : Transfer (797355+2654208*j))
    (p6 : Transfer (945012+3145728*j))
    : Transfer (28+96*j) := by
  intro hx
  have h0 := p0 (transport (Base0Rank1Complete.r28_96L0 j)
    (Base0Rank1Complete.r28_96R0 j) hx)
  have h1 := p1 (transport (Base0Rank1Complete.r28_96L1 j)
    (Base0Rank1Complete.r28_96R1 j) h0)
  have h2 := p2 (transport (Base0Rank1Complete.r28_96L2 j)
    (Base0Rank1Complete.r28_96R2 j) h1)
  have h3 := p3 (transport (Base0Rank1Complete.r28_96L3 j)
    (Base0Rank1Complete.r28_96R3 j) h2)
  have h4 := p4 (transport (Base0Rank1Complete.r28_96L4 j)
    (Base0Rank1Complete.r28_96R4 j) h3)
  have h5 := p5 (transport (Base0Rank1Complete.r28_96L5 j)
    (Base0Rank1Complete.r28_96R5 j) h4)
  have h6 := p6 (transport (Base0Rank1Complete.r28_96L6 j)
    (Base0Rank1Complete.r28_96R6 j) h5)
  exact transport (Base0Rank1Complete.r28_96L7 j) (Base0Rank1Complete.r28_96R7 j) h6

/-- Row 32: 228+288j, physical composition only. -/
theorem row32 (j : Nat)
    (p0 : Transfer (2440+3072*j))
    (p1 : Transfer (10983+13824*j))
    (p2 : Transfer (78091+98304*j))
    (p3 : Transfer (312328+393216*j))
    (p4 : Transfer (936981+1179648*j))
    (p5 : Transfer (18528+23328*j))
    (p6 : Transfer (37056+46656*j))
    (p7 : Transfer (78076+98304*j))
    : Transfer (228+288*j) := by
  intro hx
  have h0 := p0 (transport (Base0Rank1Complete.r228_288L0 j)
    (Base0Rank1Complete.r228_288R0 j) hx)
  have h1 := p1 (transport (Base0Rank1Complete.r228_288L1 j)
    (Base0Rank1Complete.r228_288R1 j) h0)
  have h2 := p2 (transport (Base0Rank1Complete.r228_288L2 j)
    (Base0Rank1Complete.r228_288R2 j) h1)
  have h3 := p3 (transport (Base0Rank1Complete.r228_288L3 j)
    (Base0Rank1Complete.r228_288R3 j) h2)
  have h4 := p4 (transport (Base0Rank1Complete.r228_288L4 j)
    (Base0Rank1Complete.r228_288R4 j) h3)
  have h5 := p5 (transport (Base0Rank1Complete.r228_288L5 j)
    (Base0Rank1Complete.r228_288R5 j) h4)
  have h6 := p6 (transport (Base0Rank1Complete.r228_288L6 j)
    (Base0Rank1Complete.r228_288R6 j) h5)
  have h7 := p7 (transport (Base0Rank1Complete.r228_288L7 j)
    (Base0Rank1Complete.r228_288R7 j) h6)
  exact transport (Base0Rank1Complete.r228_288L8 j) (Base0Rank1Complete.r228_288R8 j) h7

/-- Row 38: 1540+1728j, physical composition only. -/
theorem row38 (j : Nat)
    (p0 : Transfer (43825+49152*j))
    (p1 : Transfer (187200+209952*j))
    (p2 : Transfer (2804832+3145728*j))
    : Transfer (1540+1728*j) := by
  intro hx
  have h0 := p0 (transport (Base0Rank1Complete.r1540_1728L0 j)
    (Base0Rank1Complete.r1540_1728R0 j) hx)
  have h1 := p1 (transport (Base0Rank1Complete.r1540_1728L1 j)
    (Base0Rank1Complete.r1540_1728R1 j) h0)
  have h2 := p2 (transport (Base0Rank1Complete.r1540_1728L2 j)
    (Base0Rank1Complete.r1540_1728R2 j) h1)
  exact transport (Base0Rank1Complete.r1540_1728L3 j) (Base0Rank1Complete.r1540_1728R3 j) h2

end Base0A11855Network
