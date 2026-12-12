import CollatzResidualShadow32
import K2DoubleShadow46R5Uniform

namespace CollatzResidualR5Shadow32

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals

/-- The indices of the entire physically activated DoubleShadow46 r = 5 lane. -/
def CoveredR5 (i : Nat) : Prop :=
  ∃ h, i = K2DoubleShadow46R5Complement.u h

def Remaining65 : Prop :=
  ∀ i, LowRank i → Eligible65 i → (¬ ∃ s, i = K2Transfer16.u s) →
    (¬ ∃ h, i = K2D12LowResidual.u h) →
    (¬ ∃ t, t % 4096 = 3293 ∧ i = Base65K2.originalIndex t) →
    (¬ ∃ s, i = K2DoubleShadow46R5.u s) →
    (¬ ∃ m, i = D2Row151LowResidual.index m) →
    (¬ ∃ m, i = D2Row379LowResidual.index m) →
    (¬ ∃ s, i = K2DoubleShadow46R5Complement.selected s) →
    (¬ ∃ r, i = CollatzResidualEight.monksIndex r) →
    ¬ CollatzResidualEleven.Covered65 i → ¬ CoveredR5 i → Transfer i

theorem remaining_iff (base0 : LowResidual0) :
    CollatzResidualEleven.Remaining65 ↔ Remaining65 := by
  constructor
  · intro remaining i rank phase noK2 noD12 noLong noShadow noRow151 noRow379 no245 no95 noNew _
    exact remaining i rank phase noK2 noD12 noLong noShadow noRow151 noRow379 no245 no95 noNew
  · intro remaining i rank phase noK2 noD12 noLong noShadow noRow151 noRow379 no245 no95 noNew
    by_cases covered : CoveredR5 i
    · obtain ⟨h, rfl⟩ := covered
      exact K2DoubleShadow46R5Uniform.transferAt base0 h
    · exact remaining i rank phase noK2 noD12 noLong noShadow noRow151 noRow379 no245 no95
        noNew covered

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔
      (CollatzResidualShadow32.Remaining0 ∧ Remaining65) :=
  CollatzResidualShadow32.convergence_iff_remaining.trans
    (and_congr_right (fun rest => remaining_iff (CollatzResidualShadow32.restore rest)))

end CollatzResidualR5Shadow32
