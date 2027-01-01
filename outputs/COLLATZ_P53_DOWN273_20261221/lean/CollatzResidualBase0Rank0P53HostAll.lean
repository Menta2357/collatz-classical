import HostAll
import CollatzResidualBase0Rank0P53Host24

namespace CollatzResidualBase0Rank0P53HostAll
open CollatzCharacterBridge.CoberturaInverted

def Remaining0 : Prop := CentralBridge.Rest HostAll.Cut

theorem remaining_iff : CollatzResidualBase0Rank0P53Host24.Remaining0 ↔ Remaining0 :=
  HostAll.remaining_iff_exact

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53Host24.Remaining0 :=
  remaining_iff.mpr rem

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53Host24.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (CentralBridge.LiveNow i ∧ ¬Host24.Cut i ∧
      ¬(CentralBridge.LiveNow i ∧ ¬HostAll.Cut i)) ↔
    CentralBridge.LiveNow i ∧ ¬Host24.Cut i ∧ HostAll.Cut i := by
  classical
  by_cases live : CentralBridge.LiveNow i <;> simp [live]

theorem retained109 (rem : Remaining0) (u : Nat) :
    HostAll.J u % 2048 = 109 ∧ Transfer (HostAll.J u) := by
  exact ⟨by unfold HostAll.J; omega, HostAll.externalJ rem u⟩

end CollatzResidualBase0Rank0P53HostAll
