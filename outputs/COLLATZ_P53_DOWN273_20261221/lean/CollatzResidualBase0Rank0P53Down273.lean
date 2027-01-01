import Down273
import CollatzResidualBase0Rank0P53Net11

namespace CollatzResidualBase0Rank0P53Down273
open CollatzCharacterBridge.CoberturaInverted

def Remaining0 : Prop := CentralBridge.Rest Down273.Removed

theorem remaining_iff : CollatzResidualBase0Rank0P53Net11.Remaining0 ↔ Remaining0 :=
  Down273.remaining_iff

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53Net11.Remaining0 :=
  remaining_iff.mpr rem

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53Net11.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (CentralBridge.LiveNow i ∧ ¬Net11.Removed i ∧ Down273.Removed i) ↔
      CentralBridge.LiveNow i ∧ ¬Net11.Removed i ∧ (Down273.JCut i ∨ Down273.ACut i) := by
  constructor
  · rintro ⟨hl,old,(base | j) | a⟩
    · exact False.elim (old base)
    · exact ⟨hl,old,Or.inl j⟩
    · exact ⟨hl,old,Or.inr a⟩
  · rintro ⟨hl,old,j | a⟩
    · exact ⟨hl,old,Or.inl (Or.inr j)⟩
    · exact ⟨hl,old,Or.inr a⟩
end CollatzResidualBase0Rank0P53Down273
