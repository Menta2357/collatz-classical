import CollatzResidualBase0Rank0P53Phase1793_721
import No1855

namespace CollatzResidualBase0Rank0P53No1855
open CollatzCharacterBridge.CoberturaInverted

def Remaining0 : Prop := CentralBridge.Rest No1855.Candidate

theorem remaining_iff : CollatzResidualBase0Rank0P53Phase1793_721.Remaining0 ↔ Remaining0 :=
  No1855.remaining_iff

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53Phase1793_721.Remaining0 :=
  remaining_iff.mpr rem

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53Phase1793_721.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (CentralBridge.LiveNow i ∧ ¬Post1793.Candidate i ∧ No1855.Candidate i) ↔
      No1855.Cut i :=
  No1855.exact_delta i

theorem delta_progression (i : Nat) :
    (CentralBridge.LiveNow i ∧ ¬Post1793.Candidate i ∧ No1855.Candidate i) ↔
      ∃ t : Nat, i = 22335 + 5015306502144 * t :=
  exact_delta i

end CollatzResidualBase0Rank0P53No1855
