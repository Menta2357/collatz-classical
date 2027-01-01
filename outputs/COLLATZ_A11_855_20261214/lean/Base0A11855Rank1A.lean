import Base0A11855Outer

namespace Base0A11855Rank1

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open Base0Variable620 (Path)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- Complete row 0 in the reachable rank-one dependency DAG. -/
theorem payRow0 (rem : Base0A11855.Remaining0) (j : Nat) :
    Transfer (12+96*j) := by
  have p0 : Transfer (9+72*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p1 : Transfer (103+768*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p2 : Transfer (465+3456*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p3 : Transfer (8383+62208*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p4 : Transfer (134139+995328*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p5 : Transfer (238425+1769472*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p6 : Transfer (5587+41472*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p7 : Transfer (309+2304*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p8 : Transfer (3303+24576*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  exact Base0A11855Network.row0 j p0 p1 p2 p3 p4 p5 p6 p7 p8

/-- Complete row 1 in the reachable rank-one dependency DAG. -/
theorem payRow1 (rem : Base0A11855.Remaining0) (j : Nat) :
    Transfer (24+96*j) := by
  have p0 : Transfer (49+192*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p1 : Transfer (172005+663552*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p2 : Transfer (21499+82944*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p3 : Transfer (6361+24576*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p4 : Transfer (50893+196608*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p5 : Transfer (1341+5184*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p6 : Transfer (25441+98304*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p7 : Transfer (128797+497664*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p8 : Transfer (76323+294912*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  exact Base0A11855Network.row1 j p0 p1 p2 p3 p4 p5 p6 p7 p8

/-- Complete row 2 in the reachable rank-one dependency DAG. -/
theorem payRow2 (rem : Base0A11855.Remaining0) (j : Nat) :
    Transfer (40+96*j) := by
  have p0 : Transfer (81+192*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p1 : Transfer (188389+442368*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p2 : Transfer (23547+55296*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p3 : Transfer (31389+73728*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p4 : Transfer (41851+98304*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p5 : Transfer (20923+49152*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p6 : Transfer (41817+98304*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p7 : Transfer (979+2304*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  exact Base0A11855Network.row2 j p0 p1 p2 p3 p4 p5 p6 p7

/-- Complete row 3 in the reachable rank-one dependency DAG. -/
theorem payRow3 (rem : Base0A11855.Remaining0) (j : Nat) :
    Transfer (52+96*j) := by
  have p0 : Transfer (2545+4608*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p1 : Transfer (20365+36864*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p2 : Transfer (183291+331776*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p3 : Transfer (40725+73728*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p4 : Transfer (7635+13824*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p5 : Transfer (211+384*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  exact Base0A11855Network.row3 j p0 p1 p2 p3 p4 p5

/-- Complete row 4 in the reachable rank-one dependency DAG. -/
theorem payRow4 (rem : Base0A11855.Remaining0) (j : Nat) :
    Transfer (76+96*j) := by
  have p0 : Transfer (57+72*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p1 : Transfer (615+768*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p2 : Transfer (2461+3072*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p3 : Transfer (1845+2304*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p4 : Transfer (19687+24576*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  exact Base0A11855Network.row4 j p0 p1 p2 p3 p4

/-- Complete row 5 in the reachable rank-one dependency DAG. -/
theorem payRow5 (rem : Base0A11855.Remaining0) (j : Nat) :
    Transfer (84+96*j) := by
  have p0 : Transfer (4081+4608*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p1 : Transfer (32653+36864*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p2 : Transfer (293883+331776*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p3 : Transfer (65301+73728*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p4 : Transfer (12243+13824*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p5 : Transfer (339+384*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  exact Base0A11855Network.row5 j p0 p1 p2 p3 p4 p5

/-- Complete row 6 in the reachable rank-one dependency DAG. -/
theorem payRow6 (rem : Base0A11855.Remaining0) (j : Nat) :
    Transfer (88+96*j) := by
  have p0 : Transfer (177+192*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p1 : Transfer (614373+663552*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p2 : Transfer (76795+82944*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p3 : Transfer (68253+73728*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p4 : Transfer (91003+98304*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p5 : Transfer (45499+49152*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p6 : Transfer (90969+98304*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p7 : Transfer (2131+2304*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  exact Base0A11855Network.row6 j p0 p1 p2 p3 p4 p5 p6 p7

/-- Complete row 7 in the reachable rank-one dependency DAG. -/
theorem payRow7 (rem : Base0A11855.Remaining0) (j : Nat) :
    Transfer (72+96*j) := by
  have p0 : Transfer (145+192*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p1 : Transfer (335845+442368*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p2 : Transfer (41979+55296*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p3 : Transfer (3496+4608*j) := by
    rw [show 3496+4608*j=40+96*(36+48*j) by omega]
    exact payRow2 rem (36+48*j)
  have p4 : Transfer (149176+196608*j) := by
    rw [show 149176+196608*j=88+96*(1553+2048*j) by omega]
    exact payRow6 rem (1553+2048*j)
  have p5 : Transfer (223764+294912*j) := by
    rw [show 223764+294912*j=84+96*(2330+3072*j) by omega]
    exact payRow5 rem (2330+3072*j)
  have p6 : Transfer (37293+49152*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p7 : Transfer (167821+221184*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p8 : Transfer (1510395+1990656*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p9 : Transfer (15732+20736*j) := by
    rw [show 15732+20736*j=84+96*(163+216*j) by omega]
    exact payRow5 rem (163+216*j)
  have p10 : Transfer (1747+2304*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  exact Base0A11855Network.row7 j p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10

/-- Complete row 10 in the reachable rank-one dependency DAG. -/
theorem payRow10 (rem : Base0A11855.Remaining0) (j : Nat) :
    Transfer (28+288*j) := by
  have p0 : Transfer (76+768*j) := by
    rw [show 76+768*j=76+96*(0+8*j) by omega]
    exact payRow4 rem (0+8*j)
  exact Base0A11855Network.row10 j p0

/-- Complete row 11 in the reachable rank-one dependency DAG. -/
theorem payRow11 (rem : Base0A11855.Remaining0) (j : Nat) :
    Transfer (220+288*j) := by
  have p0 : Transfer (588+768*j) := by
    rw [show 588+768*j=12+96*(6+8*j) by omega]
    exact payRow0 rem (6+8*j)
  exact Base0A11855Network.row11 j p0

/-- Complete row 14 in the reachable rank-one dependency DAG. -/
theorem payRow14 (rem : Base0A11855.Remaining0) (j : Nat) :
    Transfer (60+288*j) := by
  have p0 : Transfer (121+576*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p1 : Transfer (2920+13824*j) := by
    rw [show 2920+13824*j=40+96*(30+144*j) by omega]
    exact payRow2 rem (30+144*j)
  have p2 : Transfer (2595+12288*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  exact Base0A11855Network.row14 j p0 p1 p2

/-- Complete row 16 in the reachable rank-one dependency DAG. -/
theorem payRow16 (rem : Base0A11855.Remaining0) (j : Nat) :
    Transfer (480+768*j) := by
  have p0 : Transfer (721+1152*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p1 : Transfer (12991+20736*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p2 : Transfer (207867+331776*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p3 : Transfer (2164+3456*j) := by
    rw [show 2164+3456*j=52+96*(22+36*j) by omega]
    exact payRow3 rem (22+36*j)
  exact Base0A11855Network.row16 j p0 p1 p2 p3

/-- Complete row 17 in the reachable rank-one dependency DAG. -/
theorem payRow17 (rem : Base0A11855.Remaining0) (j : Nat) :
    Transfer (672+768*j) := by
  have p0 : Transfer (504+576*j) := by
    rw [show 504+576*j=24+96*(5+6*j) by omega]
    exact payRow1 rem (5+6*j)
  have p1 : Transfer (1550808+1769472*j) := by
    rw [show 1550808+1769472*j=24+96*(16154+18432*j) by omega]
    exact payRow1 rem (16154+18432*j)
  have p2 : Transfer (129228+147456*j) := by
    rw [show 129228+147456*j=12+96*(1346+1536*j) by omega]
    exact payRow0 rem (1346+1536*j)
  exact Base0A11855Network.row17 j p0 p1 p2

end Base0A11855Rank1
