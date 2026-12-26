import No1873

namespace CollatzResidualBase0Rank0P53No1873
open CollatzCharacterBridge.CoberturaInverted

def Remaining0 : Prop := CentralBridge.Rest No1873.Candidate

theorem remaining_iff : CollatzResidualBase0Rank0P53Full2065.Remaining0 ↔ Remaining0 :=
  No1873.remaining_iff

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53Full2065.Remaining0 :=
  remaining_iff.mpr rem

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53Full2065.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (CentralBridge.LiveNow i ∧ ¬Full2065.Candidate i ∧ No1873.Candidate i) ↔ No1873.Cut i :=
  No1873.exact_delta i

end CollatzResidualBase0Rank0P53No1873
