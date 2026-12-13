import Base0Q12H3EvenRank1Selector
import Base0Q12H3Alt

namespace Base0Q12H3EvenRank1Complete

open CollatzCharacterBridge.CoberturaInverted
open Base0Q12H3Even (CleanOdd)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem transferMult4 (clean : CleanOdd) (i : Nat)
    (div4 : i%4=0) (phase : i%3≠2) : Transfer i := by
  classical
  by_cases c12 : ∃ q, i=Base0Q12H3Alt.base12 q
  · obtain ⟨q,eq⟩ := c12
    rw [eq]
    exact Base0Q12H3Alt.edge12 clean q
  have no12 : Base0Q12H3EvenRank1Selector.NoBad12 i := by
    intro q eq
    exact c12 ⟨q, by simpa [Base0Q12H3Alt.base12] using eq⟩
  by_cases c88 : ∃ q, i=Base0Q12H3Alt.base88 q
  · obtain ⟨q,eq⟩ := c88
    rw [eq]
    exact Base0Q12H3Alt.edge88 clean q
  have no88 : Base0Q12H3EvenRank1Selector.NoBad88 i := by
    intro q eq
    exact c88 ⟨q, by simpa [Base0Q12H3Alt.base88] using eq⟩
  exact Base0Q12H3EvenRank1Selector.transferMult4 clean i div4 phase no12 no88

end Base0Q12H3EvenRank1Complete
