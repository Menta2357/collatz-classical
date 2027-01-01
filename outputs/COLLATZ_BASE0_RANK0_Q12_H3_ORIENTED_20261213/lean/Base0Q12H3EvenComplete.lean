import Base0Q12H3EvenHigh6

namespace Base0Q12H3EvenComplete

open CollatzCharacterBridge.CoberturaInverted
open Base0Q12H3Even (CleanOdd)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- The entire even sector divisible by three, under the odd-leaf interface. -/
theorem transferEvenDiv3 (clean : CleanOdd) (i : Nat)
    (even : i%2=0) (tri : i%3=0) : Transfer i := by
  by_cases four : i%4=0
  · exact Base0Q12H3EvenRank1Complete.transferMult4 clean i four (by omega)
  by_cases two : i%8=2
  · exact Base0Q12H3EvenRank2Selector.transferRank2 clean i two tri
  have six : i%8=6 := by omega
  by_cases h6 : i%96=6
  · have eq : i=6+96*(i/96) := by omega
    rw [eq]
    exact Base0Q12H3EvenHigh6.transfer6 clean (i/96)
  by_cases h30 : i%96=30
  · have eq : i=30+96*(i/96) := by omega
    rw [eq]
    exact Base0Q12H3EvenHigh.transfer30_96 clean (i/96)
  by_cases h54 : i%96=54
  · have eq : i=54+96*(i/96) := by omega
    rw [eq]
    exact Base0Q12H3EvenHigh.transfer54_96 clean (i/96)
  by_cases h78 : i%96=78
  · have eq : i=78+96*(i/96) := by omega
    rw [eq]
    exact Base0Q12H3EvenHigh.transfer78_96 clean (i/96)
  omega

/-- Requested Q12 h=3, M=3 even phases. -/
theorem transferEven09 (clean : CleanOdd) (i : Nat)
    (even : i%2=0) (phase : i%9=0 ∨ i%9=6) : Transfer i := by
  exact transferEvenDiv3 clean i even (by omega)

end Base0Q12H3EvenComplete
