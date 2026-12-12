import CollatzResidualR5Shadow32
import MonksResiduoUno

namespace CollatzResidualMonks89

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals

theorem outside_r5 (r : Nat) :
    ¬ CollatzResidualR5Shadow32.CoveredR5 (MonksResiduoUno.index r) := by
  rintro ⟨h, same⟩
  have shape := EncuentroAntecedentes.left_shape (MonksResiduoUno.parameter r)
  change 3 * MonksResiduoUno.index r + 2 = _ at shape
  rw [same] at shape
  unfold K2DoubleShadow46R5Complement.u at shape
  omega

def Remaining65 : Prop :=
  ∀ i, LowRank i → Eligible65 i → (¬ ∃ s, i = K2Transfer16.u s) →
    (¬ ∃ h, i = K2D12LowResidual.u h) →
    (¬ ∃ t, t % 4096 = 3293 ∧ i = Base65K2.originalIndex t) →
    (¬ ∃ s, i = K2DoubleShadow46R5.u s) →
    (¬ ∃ m, i = D2Row151LowResidual.index m) →
    (¬ ∃ m, i = D2Row379LowResidual.index m) →
    (¬ ∃ s, i = K2DoubleShadow46R5Complement.selected s) →
    (¬ ∃ r, i = CollatzResidualEight.monksIndex r) →
    ¬ CollatzResidualEleven.Covered65 i →
    ¬ CollatzResidualR5Shadow32.CoveredR5 i → ¬ MonksResiduoUno.Covered i → Transfer i

theorem remaining_iff (base0 : LowResidual0) :
    CollatzResidualR5Shadow32.Remaining65 ↔ Remaining65 := by
  constructor
  · intro remaining i rank phase noK2 noD12 noLong noShadow noRow151 noRow379 no245 no95 noNew noR5 _
    exact remaining i rank phase noK2 noD12 noLong noShadow noRow151 noRow379 no245 no95
      noNew noR5
  · intro remaining i rank phase noK2 noD12 noLong noShadow noRow151 noRow379 no245 no95 noNew noR5
    by_cases covered : MonksResiduoUno.Covered i
    · exact MonksResiduoUno.transfer_of_covered base0 covered
    · exact remaining i rank phase noK2 noD12 noLong noShadow noRow151 noRow379 no245 no95
        noNew noR5 covered

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔
      (CollatzResidualShadow32.Remaining0 ∧ Remaining65) :=
  CollatzResidualR5Shadow32.convergence_iff_remaining.trans
    (and_congr_right (fun rest => remaining_iff (CollatzResidualShadow32.restore rest)))

end CollatzResidualMonks89
