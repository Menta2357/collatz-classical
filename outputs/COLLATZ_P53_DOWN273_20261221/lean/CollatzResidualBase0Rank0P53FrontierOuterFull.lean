import FrontierOuterFull

namespace CollatzResidualBase0Rank0P53FrontierOuterFull
open CollatzCharacterBridge.CoberturaInverted

def Remaining0 : Prop := CentralBridge.Rest FrontierOuterFull.Cut

theorem remaining_iff : CollatzResidualBase0Rank0P53Phase1107Nine.Remaining0 ↔ Remaining0 :=
  FrontierOuterFull.remaining_iff

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53Phase1107Nine.Remaining0 :=
  remaining_iff.mpr rem

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53Phase1107Nine.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (CentralBridge.LiveNow i ∧ ¬(CentralBridge.LiveNow i ∧ ¬FrontierOuterFull.Cut i)) ↔
      CentralBridge.LiveNow i ∧ FrontierOuterFull.Cut i := by
  classical
  by_cases live : CentralBridge.LiveNow i <;> simp [live]

theorem fresh :
    CentralBridge.LiveNow (NineCRT.origin 3) ∧ FrontierOuterFull.Cut (NineCRT.origin 3) :=
  ⟨FrontierOuterFull.strict_over_outer.2.1, FrontierOuterFull.strict_over_outer.1⟩

end CollatzResidualBase0Rank0P53FrontierOuterFull
