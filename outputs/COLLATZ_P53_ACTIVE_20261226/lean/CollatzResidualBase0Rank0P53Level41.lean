import Level41

namespace CollatzResidualBase0Rank0P53Level41
open CollatzCharacterBridge.CoberturaInverted

def Remaining0 : Prop := CentralBridge.Rest Level41.Candidate

theorem remaining_iff : CollatzResidualBase0Rank0P53Level42.Remaining0 ↔ Remaining0 :=
  Level41.remaining_iff

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53Level42.Remaining0 :=
  remaining_iff.mpr rem

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53Level42.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (CentralBridge.LiveNow i ∧ ¬Level41.Base42 i ∧ Level41.Candidate i) ↔ Level41.Half41 i :=
  Level41.exact_delta i

theorem accumulated (i : Nat) :
    Level41.Candidate i ↔ Blind2.Removed i ∨ Level41.Level41 i := by
  unfold Level41.Candidate Level41.Base42
  rw [Level41.partition i]
  exact or_assoc

end CollatzResidualBase0Rank0P53Level41
