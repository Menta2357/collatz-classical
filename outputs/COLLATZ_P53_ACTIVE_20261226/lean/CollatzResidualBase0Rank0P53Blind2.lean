import Blind2
import CollatzResidualBase0Rank0P53Down273

namespace CollatzResidualBase0Rank0P53Blind2
open CollatzCharacterBridge.CoberturaInverted

def Remaining0 : Prop := CentralBridge.Rest Blind2.Removed

theorem remaining_iff : CollatzResidualBase0Rank0P53Down273.Remaining0 ↔ Remaining0 :=
  Blind2.remaining_iff

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53Down273.Remaining0 :=
  remaining_iff.mpr rem

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53Down273.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (CentralBridge.LiveNow i ∧ ¬Down273.Removed i ∧ Blind2.Removed i) ↔
      CentralBridge.LiveNow i ∧ ¬Down273.Removed i ∧ Blind2.Cut i := by
  constructor
  · rintro ⟨hl,old,h⟩
    exact ⟨hl,old,h.resolve_left old⟩
  · rintro ⟨hl,old,h⟩
    exact ⟨hl,old,Or.inr h⟩
end CollatzResidualBase0Rank0P53Blind2
