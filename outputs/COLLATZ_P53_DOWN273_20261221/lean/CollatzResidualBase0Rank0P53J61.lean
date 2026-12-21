import Host61Compose
import CollatzResidualBase0Rank0P53HostMulti

namespace CollatzResidualBase0Rank0P53J61
open CollatzCharacterBridge.CoberturaInverted

def Remaining0 : Prop := CentralBridge.Rest Host61Compose.Cut

theorem remaining_iff : CollatzResidualBase0Rank0P53HostMulti.Remaining0 ↔ Remaining0 :=
  Host61Compose.remaining_iff

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53HostMulti.Remaining0 :=
  remaining_iff.mpr rem

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53HostMulti.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (CentralBridge.LiveNow i ∧ ¬HostMulti.Removed i ∧ Host61Compose.Cut i) ↔
      CentralBridge.LiveNow i ∧ ∃ u, i = HostMulti.J61 u := by
  constructor
  · rintro ⟨hl,old,h⟩
    exact ⟨hl,h.resolve_left old⟩
  · rintro ⟨hl,u,rfl⟩
    exact ⟨hl,HostMulti.separate61 u,Or.inr ⟨u,rfl⟩⟩
end CollatzResidualBase0Rank0P53J61
