import Net11Down
import Net11Disjoint
import CollatzResidualBase0Rank0P53Net15

namespace CollatzResidualBase0Rank0P53Net11
open CollatzCharacterBridge.CoberturaInverted

def Remaining0 : Prop := CentralBridge.Rest Net11.Removed

theorem remaining_iff : CollatzResidualBase0Rank0P53Net15.Remaining0 ↔ Remaining0 :=
  Net11.remaining_iff

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53Net15.Remaining0 :=
  remaining_iff.mpr rem

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53Net15.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (CentralBridge.LiveNow i ∧ ¬Net15.Removed i ∧ Net11.Removed i) ↔
      CentralBridge.LiveNow i ∧ ¬Net15.Removed i ∧ Net11.PortCut i := by
  constructor
  · rintro ⟨hl,old,h⟩
    exact ⟨hl,old,h.resolve_left old⟩
  · rintro ⟨hl,old,port⟩
    exact ⟨hl,old,Or.inr port⟩

end CollatzResidualBase0Rank0P53Net11
