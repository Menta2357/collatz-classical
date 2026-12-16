import CollatzResidualBase65Zero63
import Base65SelectorOdd
import Base65SelectorTwo

namespace CollatzResidualBase65Selector

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768Complete (Remaining0 Removed)

theorem transfer (rem : Remaining0) (a : Nat) (phase : a%81=65) : Transfer a := by
  by_cases odd : a%2=1
  · exact Base65SelectorOdd.transfer rem a phase odd
  by_cases two : a%4=2
  · exact Base65SelectorTwo.transfer rem a phase two
  have zero : a%4=0 := by omega
  obtain ⟨s,rfl⟩ :=
    (CollatzResidualBase65RankOne.covered_iff a).mpr ⟨phase,by omega⟩
  exact CollatzResidualBase65RankOne.transferFamily rem s

theorem lowResidual65 (rem : Remaining0) : LowResidual65 := by
  intro i _ eligible
  exact transfer rem i eligible.1

theorem remaining65 (rem : Remaining0) : CollatzResidualBase65Zero63.Remaining65 := by
  intro i former _ _ _ _ _
  exact transfer rem i former.2.1.1

theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining0 := by
  constructor
  · intro convergence
    exact (CollatzResidualBase65Zero63.convergence_iff_remaining.mp convergence).1
  · intro rem
    exact CollatzResidualBase65Zero63.convergence_iff_remaining.mpr ⟨rem,remaining65 rem⟩

theorem convergence_iff_exterior :
    (∀ n : Nat, 0<n → Converges n) ↔
      (∀ i, LowRank i → Eligible0 i → ¬Removed i → Transfer i) :=
  convergence_iff_remaining

end CollatzResidualBase65Selector
