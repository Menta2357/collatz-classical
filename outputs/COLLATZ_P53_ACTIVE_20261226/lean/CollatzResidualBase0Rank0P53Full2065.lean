import Full2065

namespace CollatzResidualBase0Rank0P53Full2065
open CollatzCharacterBridge.CoberturaInverted

def Remaining0 : Prop := CentralBridge.Rest Full2065.Candidate

theorem remaining_iff : CollatzResidualBase0Rank0P53Level41.Remaining0 ↔ Remaining0 :=
  Full2065.remaining_iff

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53Level41.Remaining0 :=
  remaining_iff.mpr rem

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53Level41.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (CentralBridge.LiveNow i ∧ ¬Level41.Candidate i ∧ Full2065.Candidate i) ↔
      (∃ t, i=Full2065.a t ∧ t%2^41≠0) :=
  Full2065.exact_delta i

end CollatzResidualBase0Rank0P53Full2065
