import Joint51

namespace CollatzResidualBase0Rank0P53Phase51
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (Live)
open R107Adaptive (Added135)
open Nexo51EightCuts (Covered)

def Remaining0 : Prop := Dual51.Rest Joint51.Extra

theorem remaining_iff : CollatzResidualBase0Rank0R107Added135.Remaining0 ↔ Remaining0 :=
  Joint51.residual_iff

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0R107Added135.Remaining0 :=
  remaining_iff.mpr rem

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0R107Added135.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (Live i ∧ ¬Added135 i ∧ ¬(¬Covered i ∧ ¬Joint51.Extra i)) ↔
      Live i ∧ ¬Added135 i ∧ (Covered i ∨ Joint51.Extra i) := by
  classical
  by_cases h : Covered i <;> simp [h]

theorem stillOpen (v : Nat) :
    let i := Adaptive51.origin (2+55296*v)
    Live i ∧ ¬Added135 i ∧ ¬Covered i ∧ ¬Joint51.Extra i :=
  Joint51.stillOpen v

end CollatzResidualBase0Rank0P53Phase51
