import Base0DRExit
import K2DoubleShadow46R5
import D2Row151LowResidual

namespace Base65FiveResidual

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals

theorem new_families_disjoint (s m : Nat) :
    K2DoubleShadow46R5.u s ≠ D2Row151LowResidual.index m := by
  have k2Phase : K2DoubleShadow46R5.u s % 165888 = 42104 := by
    unfold K2DoubleShadow46R5.u
    omega
  have d2Phase : D2Row151LowResidual.index m % 165888 = 30764 := by
    unfold D2Row151LowResidual.index
    omega
  intro same
  rw [same, d2Phase] at k2Phase
  omega

def Remaining65 : Prop :=
  ∀ i, LowRank i → Eligible65 i → (¬ ∃ s, i = K2Transfer16.u s) →
    (¬ ∃ h, i = K2D12LowResidual.u h) →
    (¬ ∃ t, t % 4096 = 3293 ∧ i = Base65K2.originalIndex t) →
    (¬ ∃ s, i = K2DoubleShadow46R5.u s) →
    (¬ ∃ m, i = D2Row151LowResidual.index m) → Transfer i

theorem remaining_iff (base0 : LowResidual0) :
    K2LongParameter.Remaining65 ↔ Remaining65 := by
  constructor
  · intro remaining i rank phase noK2 noD12 noLong _ _
    exact remaining i rank phase noK2 noD12 noLong
  · intro remaining i rank phase noK2 noD12 noLong
    by_cases inShadow : ∃ s, i = K2DoubleShadow46R5.u s
    · obtain ⟨s, rfl⟩ := inShadow
      exact K2DoubleShadow46R5.transferOfLow0 base0 s
    · by_cases inRow151 : ∃ m, i = D2Row151LowResidual.index m
      · obtain ⟨m, rfl⟩ := inRow151
        exact D2Row151LowResidual.transfer_family base0 m
      · exact remaining i rank phase noK2 noD12 noLong inShadow inRow151

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ (Base0DRExit.Remaining0 ∧ Remaining65) := by
  rw [Base0DRExit.convergence_iff_remaining]
  constructor
  · rintro ⟨remaining0, remaining65⟩
    have base0 := Base0DRExit.remaining_iff.mpr remaining0
    exact ⟨remaining0, (remaining_iff base0).mp remaining65⟩
  · rintro ⟨remaining0, remaining65⟩
    have base0 := Base0DRExit.remaining_iff.mpr remaining0
    exact ⟨remaining0, (remaining_iff base0).mpr remaining65⟩

end Base65FiveResidual
