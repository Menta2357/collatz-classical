import Phase829Complete
import Phase829Operational
import Phase829Incoming

namespace CollatzResidualBase0Rank0P53Phase829
open CollatzCharacterBridge.CoberturaInverted

def Remaining0 : Prop := Phase829.Rest829

theorem remaining_iff : CollatzResidualBase0Rank0P53MultiPhase523.Remaining0 ↔ Remaining0 :=
  Phase829Complete.remaining_iff_rest829

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53MultiPhase523.Remaining0 :=
  remaining_iff.mpr rem

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53MultiPhase523.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (P53Balance.Live i ∧ ¬R107Adaptive.Added135 i ∧ i%2048≠51 ∧ i%2048≠1569 ∧
      ¬MultiPhase523.Block i ∧ Phase829.Removed i) ↔
    (P53Balance.Live i ∧ ¬R107Adaptive.Added135 i ∧ i%2048≠51 ∧ i%2048≠1569 ∧
      ¬MultiPhase523.Block i ∧ i%2048=829) := by
  constructor
  · rintro ⟨hl,ha,h51,h1569,hb,h⟩
    exact ⟨hl,ha,h51,h1569,hb,h.resolve_left hb⟩
  · rintro ⟨hl,ha,h51,h1569,hb,h⟩
    exact ⟨hl,ha,h51,h1569,hb,Or.inr h⟩

end CollatzResidualBase0Rank0P53Phase829
