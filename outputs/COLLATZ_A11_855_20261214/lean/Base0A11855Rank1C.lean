import Base0A11855Rank1B

namespace Base0A11855Rank1

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open Base0Variable620 (Path)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- Complete row 24 in the reachable rank-one dependency DAG. -/
theorem payRow24 (rem : Base0A11855.Remaining0) (j : Nat) :
    Transfer (28+96*j) := by
  have p0 : Transfer (57+192*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p1 : Transfer (1384+4608*j) := by
    rw [show 1384+4608*j=40+96*(14+48*j) by omega]
    exact payRow2 rem (14+48*j)
  have p2 : Transfer (1845+6144*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p3 : Transfer (177192+589824*j) := by
    rw [show 177192+589824*j=72+96*(1845+6144*j) by omega]
    exact payRow7 rem (1845+6144*j)
  have p4 : Transfer (199339+663552*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p5 : Transfer (797355+2654208*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p6 : Transfer (945012+3145728*j) := by
    rw [show 945012+3145728*j=84+96*(9843+32768*j) by omega]
    exact payRow5 rem (9843+32768*j)
  exact Base0A11855Network.row24 j p0 p1 p2 p3 p4 p5 p6

/-- Complete row 32 in the reachable rank-one dependency DAG. -/
theorem payRow32 (rem : Base0A11855.Remaining0) (j : Nat) :
    Transfer (228+288*j) := by
  have p0 : Transfer (2440+3072*j) := by
    rw [show 2440+3072*j=40+96*(25+32*j) by omega]
    exact payRow2 rem (25+32*j)
  have p1 : Transfer (10983+13824*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p2 : Transfer (78091+98304*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p3 : Transfer (312328+393216*j) := by
    rw [show 312328+393216*j=40+96*(3253+4096*j) by omega]
    exact payRow2 rem (3253+4096*j)
  have p4 : Transfer (936981+1179648*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p5 : Transfer (18528+23328*j) := by
    exact payDiv96 rem _ ⟨193+243*j, by omega⟩
  have p6 : Transfer (37056+46656*j) := by
    exact payDiv96 rem _ ⟨386+486*j, by omega⟩
  have p7 : Transfer (78076+98304*j) := by
    rw [show 78076+98304*j=28+96*(813+1024*j) by omega]
    exact payRow24 rem (813+1024*j)
  exact Base0A11855Network.row32 j p0 p1 p2 p3 p4 p5 p6 p7

/-- Complete row 38 in the reachable rank-one dependency DAG. -/
theorem payRow38 (rem : Base0A11855.Remaining0) (j : Nat) :
    Transfer (1540+1728*j) := by
  have p0 : Transfer (43825+49152*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p1 : Transfer (187200+209952*j) := by
    exact payDiv96 rem _ ⟨1950+2187*j, by omega⟩
  have p2 : Transfer (2804832+3145728*j) := by
    rw [show 2804832+3145728*j=96+192*(14608+16384*j) by omega]
    exact payRow18 rem (14608+16384*j)
  exact Base0A11855Network.row38 j p0 p1 p2

end Base0A11855Rank1
