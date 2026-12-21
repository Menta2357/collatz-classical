import MultiPhaseRoutes

namespace CollatzResidualBase0Rank0P53MultiPhase523
open CollatzCharacterBridge.CoberturaInverted

def Remaining0 : Prop := MultiPhase523.RestBlock

theorem remaining_iff : CollatzResidualBase0Rank0P53Phase1569.Remaining0 ↔ Remaining0 :=
  MultiPhaseRoutes.remaining_iff_restBlock

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53Phase1569.Remaining0 :=
  remaining_iff.mpr rem

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53Phase1569.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (P53Balance.Live i ∧ ¬R107Adaptive.Added135 i ∧ i%2048≠51 ∧ i%2048≠1569 ∧ ¬¬MultiPhase523.Block i) ↔
      P53Balance.Live i ∧ ¬R107Adaptive.Added135 i ∧ i%2048≠51 ∧ i%2048≠1569 ∧ MultiPhase523.Block i := by
  classical
  simp

end CollatzResidualBase0Rank0P53MultiPhase523
