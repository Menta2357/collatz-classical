import Net15Down
import CollatzResidualBase0Rank0P53Ports45

namespace CollatzResidualBase0Rank0P53Net15
open CollatzCharacterBridge.CoberturaInverted

def Remaining0 : Prop := CentralBridge.Rest Net15.Removed

theorem remaining_iff : CollatzResidualBase0Rank0P53Ports45.Remaining0 ↔ Remaining0 :=
  Net15.remaining_iff

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53Ports45.Remaining0 :=
  remaining_iff.mpr rem

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53Ports45.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (CentralBridge.LiveNow i ∧ ¬HostPorts61Joint.Cut i ∧ Net15.Removed i) ↔
      CentralBridge.LiveNow i ∧ ¬HostPorts61Joint.Cut i ∧ Net15.PortCut i := by
  constructor
  · rintro ⟨hl,old,h⟩
    exact ⟨hl,old,h.resolve_left old⟩
  · rintro ⟨hl,old,port⟩
    exact ⟨hl,old,Or.inr port⟩

end CollatzResidualBase0Rank0P53Net15
