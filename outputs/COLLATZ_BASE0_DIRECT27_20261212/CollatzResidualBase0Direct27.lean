import CollatzResidualBase65Selector
import Base0Direct27
import Base0Outside15

namespace CollatzResidualBase0Direct27

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768Complete (Removed)

def RemSin15 : Prop :=
  ∀ i, LowRank i → Eligible0 i → ¬Removed i → i%32≠15 → Transfer i

def Remaining0 : Prop :=
  ∀ i, LowRank i → Eligible0 i → ¬Removed i →
    i%32≠15 → ¬Base0Direct27.Direct i → Transfer i

theorem restoreSin15 (rem : Remaining0) : RemSin15 := by
  intro i low eligible outside no15
  by_cases direct : Base0Direct27.Direct i
  · exact Base0Direct27.transfer i direct
  · exact rem i low eligible outside no15 direct

theorem restore (rem : Remaining0) : CollatzResidualBase0W768Complete.Remaining0 := by
  have without15 := restoreSin15 rem
  intro i low eligible outside
  by_cases phase : i%32=15
  · exact Base0Outside15.transfer without15 i phase
  · exact without15 i low eligible outside phase

theorem remaining_iff : CollatzResidualBase0W768Complete.Remaining0 ↔ Remaining0 := by
  constructor
  · exact fun old i low eligible outside _ _ => old i low eligible outside
  · exact restore

theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase65Selector.convergence_iff_remaining.trans remaining_iff

theorem convergence_iff_exterior :
    (∀ n : Nat, 0<n → Converges n) ↔
      (∀ i, LowRank i → Eligible0 i → ¬CollatzResidualBase0W768Complete.Removed i →
        i%32≠15 → ¬Base0Direct27.Direct i → Transfer i) :=
  convergence_iff_remaining

end CollatzResidualBase0Direct27
