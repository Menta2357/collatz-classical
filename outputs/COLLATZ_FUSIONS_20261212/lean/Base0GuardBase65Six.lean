import Base0WholeGuard
import D2Row379LowResidual

namespace Base0GuardBase65Six

open CollatzCharacterBridge.CoberturaInverted
open Base0Regional574 VecinosResiduals

theorem guard_contains_dr (s : Nat) :
    Base0DRExit.index s = w (Base0Immediate46.aux (44525 + 524288 * s)) := by
  unfold Base0DRExit.index Base0DRExit.parameter w Base0Immediate46.aux
  omega

theorem guard_contains_immediate (t : Nat) (phase : t % 524288 = 434796) :
    w t = w (Base0Immediate46.aux (3 + 4 * (t / 524288))) := by
  have entry : t = Base0Immediate46.aux (3 + 4 * (t / 524288)) := by
    unfold Base0Immediate46.aux
    omega
  exact congrArg w entry

def Remaining65 : Prop :=
  ∀ i, LowRank i → Eligible65 i → (¬ ∃ s, i = K2Transfer16.u s) →
    (¬ ∃ h, i = K2D12LowResidual.u h) →
    (¬ ∃ t, t % 4096 = 3293 ∧ i = Base65K2.originalIndex t) →
    (¬ ∃ s, i = K2DoubleShadow46R5.u s) →
    (¬ ∃ m, i = D2Row151LowResidual.index m) →
    (¬ ∃ m, i = D2Row379LowResidual.index m) → Transfer i

theorem remaining_iff (base0 : LowResidual0) :
    Base65FiveResidual.Remaining65 ↔ Remaining65 := by
  constructor
  · intro remaining i rank phase noK2 noD12 noLong noShadow noRow151 _
    exact remaining i rank phase noK2 noD12 noLong noShadow noRow151
  · intro remaining i rank phase noK2 noD12 noLong noShadow noRow151
    by_cases inRow379 : ∃ m, i = D2Row379LowResidual.index m
    · obtain ⟨m, rfl⟩ := inRow379
      exact D2Row379LowResidual.transfer_local m (fun i _ => base0 i)
    · exact remaining i rank phase noK2 noD12 noLong noShadow noRow151 inRow379

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ (Base0WholeGuard.Remaining0 ∧ Remaining65) := by
  rw [Base0WholeGuard.equivalence]
  constructor
  · rintro ⟨remaining0, remaining65⟩
    exact ⟨remaining0, (remaining_iff (Base0WholeGuard.restore remaining0)).mp remaining65⟩
  · rintro ⟨remaining0, remaining65⟩
    exact ⟨remaining0, (remaining_iff (Base0WholeGuard.restore remaining0)).mpr remaining65⟩

end Base0GuardBase65Six
