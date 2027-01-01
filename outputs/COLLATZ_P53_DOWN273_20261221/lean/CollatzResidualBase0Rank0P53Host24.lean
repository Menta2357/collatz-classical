import Host24
import CollatzResidualBase0Rank0P53FrontierOuterFull

namespace CollatzResidualBase0Rank0P53Host24
open CollatzCharacterBridge.CoberturaInverted

def Remaining0 : Prop := CentralBridge.Rest Host24.Cut

theorem remaining_iff : CollatzResidualBase0Rank0P53FrontierOuterFull.Remaining0 ↔ Remaining0 :=
  Host24.remaining_iff

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53FrontierOuterFull.Remaining0 :=
  remaining_iff.mpr rem

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53FrontierOuterFull.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (CentralBridge.LiveNow i ∧ ¬FrontierOuterFull.Cut i ∧ Host24.Cut i) ↔
      CentralBridge.LiveNow i ∧ ¬FrontierOuterFull.Cut i ∧
        ∃ u, i = Frontier2047HostPartition.H u ∧
          (¬Frontier2047HostPartition.Gap u ∨ u%27=24) := by
  constructor
  · rintro ⟨hl,old,h⟩
    exact ⟨hl,old,h.resolve_left old⟩
  · rintro ⟨hl,old,h⟩
    exact ⟨hl,old,Or.inr h⟩

theorem retained2009 (rem : Remaining0) (t : Nat) :
    Host24.J t % 2048 = 2009 ∧ Transfer (Host24.J t) := by
  exact ⟨by unfold Host24.J; omega, Host24.externalJ rem t⟩

end CollatzResidualBase0Rank0P53Host24
