import HostPorts61Joint
import CollatzResidualBase0Rank0P53J61

namespace CollatzResidualBase0Rank0P53Ports45
open CollatzCharacterBridge.CoberturaInverted

def Remaining0 : Prop := CentralBridge.Rest HostPorts61Joint.Cut

theorem remaining_iff : CollatzResidualBase0Rank0P53J61.Remaining0 ↔ Remaining0 :=
  HostPorts61Joint.remaining_iff_from61

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53J61.Remaining0 :=
  remaining_iff.mpr rem

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53J61.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (CentralBridge.LiveNow i ∧ ¬Host61Compose.Cut i ∧ HostPorts61Joint.Cut i) ↔
      CentralBridge.LiveNow i ∧ ¬Host61Compose.Cut i ∧ Ports45.PortCut i := by
  constructor
  · rintro ⟨hl,old,h⟩
    refine ⟨hl,old,?_⟩
    rcases h with (hm | port) | j61
    · exact False.elim (old (Or.inl hm))
    · exact port
    · exact False.elim (old (Or.inr j61))
  · rintro ⟨hl,old,port⟩
    exact ⟨hl,old,Or.inl (Or.inr port)⟩

end CollatzResidualBase0Rank0P53Ports45
