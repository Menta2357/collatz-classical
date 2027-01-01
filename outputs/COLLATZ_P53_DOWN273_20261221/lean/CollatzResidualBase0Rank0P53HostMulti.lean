import HostMulti
import CollatzResidualBase0Rank0P53HostAll

namespace CollatzResidualBase0Rank0P53HostMulti
open CollatzCharacterBridge.CoberturaInverted

def Remaining0 : Prop := CentralBridge.Rest HostMulti.Removed

theorem remaining_iff : CollatzResidualBase0Rank0P53HostAll.Remaining0 ↔ Remaining0 :=
  HostMulti.remaining_iff

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53HostAll.Remaining0 :=
  remaining_iff.mpr rem

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53HostAll.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (CentralBridge.LiveNow i ∧ ¬HostAll.Cut i ∧ HostMulti.Removed i) ↔
      CentralBridge.LiveNow i ∧ ¬HostAll.Cut i ∧
        (HostMulti.P295 i ∨ HostMulti.P109 i ∨ HostMulti.P627 i ∨
         HostMulti.P567 i ∨ HostMulti.P141 i ∨ HostMulti.P619 i ∨
         HostMulti.P345 i ∨ HostMulti.P415 i ∨ HostMulti.P2009 i) := by
  constructor
  · rintro ⟨hl,old,h⟩
    exact ⟨hl,old,h.resolve_left old⟩
  · rintro ⟨hl,old,h⟩
    exact ⟨hl,old,Or.inr h⟩

theorem retained61 (rem : Remaining0) (u : Nat) :
    HostMulti.J61 u % 2048 = 61 ∧ ¬HostMulti.Removed (HostMulti.J61 u) ∧
      Transfer (HostMulti.J61 u) :=
  ⟨by unfold HostMulti.J61; omega, HostMulti.separate61 u, HostMulti.external61 rem u⟩
end CollatzResidualBase0Rank0P53HostMulti
