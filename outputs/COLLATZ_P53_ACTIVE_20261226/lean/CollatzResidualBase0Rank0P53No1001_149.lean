import CollatzResidualBase0Rank0P53No1855
import Joint1001

namespace CollatzResidualBase0Rank0P53No1001_149
open CollatzCharacterBridge.CoberturaInverted

def Remaining0 : Prop := CentralBridge.Rest Joint1001.Candidate

theorem remaining_iff : CollatzResidualBase0Rank0P53No1855.Remaining0 ↔ Remaining0 :=
  Joint1001.remaining_iff

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53No1855.Remaining0 :=
  Joint1001.restore rem

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53No1855.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (CentralBridge.LiveNow i ∧ ¬No1855.Candidate i ∧ Joint1001.Candidate i) ↔
      Joint1001.Cut i :=
  Joint1001.exact_delta i

theorem delta_progressions (i : Nat) :
    (CentralBridge.LiveNow i ∧ ¬No1855.Candidate i ∧ Joint1001.Candidate i) ↔
      (∃ t : Nat, i = 23529 + 5283615080448 * t) ∨
      (∃ t : Nat, i = 176277 + 39582418599936 * t) :=
  exact_delta i

end CollatzResidualBase0Rank0P53No1001_149
