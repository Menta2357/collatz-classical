import Phase1569Routes

namespace CollatzResidualBase0Rank0P53Phase1569
open CollatzCharacterBridge.CoberturaInverted

def Remaining0 : Prop := Phase1569Adapter.Rest1569

theorem remaining_iff : CollatzResidualBase0Rank0P53Phase51Total.Remaining0 ↔ Remaining0 :=
  Phase1569Routes.remaining_iff_rest1569

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53Phase51Total.Remaining0 :=
  remaining_iff.mpr rem

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53Phase51Total.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (P53Balance.Live i ∧ ¬R107Adaptive.Added135 i ∧ i%2048≠51 ∧ ¬(i%2048≠1569)) ↔
      P53Balance.Live i ∧ ¬R107Adaptive.Added135 i ∧ i%2048≠51 ∧ i%2048=1569 := by
  simp

end CollatzResidualBase0Rank0P53Phase1569
