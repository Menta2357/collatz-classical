import Nine1107Witness

namespace CollatzResidualBase0Rank0P53Phase1107Nine
open CollatzCharacterBridge.CoberturaInverted

def Remaining0 : Prop := Nine1107Complete.RestNine

theorem remaining_iff : CollatzResidualBase0Rank0P53Phase1107Net56.Remaining0 ↔ Remaining0 :=
  Nine1107Complete.remaining_iff

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53Phase1107Net56.Remaining0 :=
  remaining_iff.mpr rem

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53Phase1107Net56.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (Salida545875.Pending i ∧ ¬(Salida545875.Pending i ∧ ¬NineCRT.Cut i)) ↔
      Salida545875.Pending i ∧ NineCRT.Cut i := by
  classical
  by_cases pending : Salida545875.Pending i <;> simp [pending]

theorem fresh : Salida545875.Pending 8518897731886941492307 ∧ NineCRT.Cut 8518897731886941492307 :=
  ⟨Nine1107Witness.strict.2.1, Nine1107Witness.strict.1⟩
end CollatzResidualBase0Rank0P53Phase1107Nine
