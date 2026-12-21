import Phase51Routes
import Phase51Prices

namespace CollatzResidualBase0Rank0P53Phase51Total
open CollatzCharacterBridge.CoberturaInverted

def Remaining0 : Prop := Phase51Adapter.Rest51

theorem remaining_iff : CollatzResidualBase0Rank0P53R23Even.Remaining0 ↔ Remaining0 :=
  Phase51Routes.remaining_iff_rest

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53R23Even.Remaining0 :=
  remaining_iff.mpr rem

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53R23Even.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (P53Balance.Live i ∧ ¬R107Adaptive.Added135 i ∧ ¬Nexo51EightCuts.Covered i ∧
      ¬(Joint51.Extra i ∨ R23Label205.Family i) ∧ ¬(i%2048≠51)) ↔
    (P53Balance.Live i ∧ ¬R107Adaptive.Added135 i ∧ ¬Nexo51EightCuts.Covered i ∧
      ¬(Joint51.Extra i ∨ R23Label205.Family i) ∧ i%2048=51) := by
  classical
  simp

end CollatzResidualBase0Rank0P53Phase51Total
