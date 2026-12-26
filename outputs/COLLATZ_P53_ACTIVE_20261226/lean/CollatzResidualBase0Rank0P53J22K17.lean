import CollatzResidualBase0Rank0P53No1001_149
import J22Rest20Lag3K17Bridge

namespace CollatzResidualBase0Rank0P53J22K17
open CollatzCharacterBridge.CoberturaInverted

def Remaining0 : Prop := CentralBridge.Rest J22Rest20Lag3K17Bridge.Cut

theorem remaining_iff : CollatzResidualBase0Rank0P53No1001_149.Remaining0 ↔ Remaining0 :=
  J22Rest20Lag3K17Bridge.remaining_iff

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53No1001_149.Remaining0 :=
  remaining_iff.mpr rem

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53No1001_149.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (CentralBridge.LiveNow i ∧ ¬Joint1001.Candidate i ∧ J22Rest20Lag3K17Bridge.Cut i) ↔
      J22Rest20Lag3K17Bridge.Proposed i :=
  J22Rest20Lag3K17Bridge.exact_delta i

end CollatzResidualBase0Rank0P53J22K17
