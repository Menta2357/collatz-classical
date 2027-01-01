import Base0GuardBase65Six
import Base0Orders10To12
import K2DoubleShadow46R5Complement
import EncuentroAntecedentes

namespace CollatzResidualEight

open CollatzCharacterBridge.CoberturaInverted
open Base0Regional574 Base0Variable620 VecinosResiduals

theorem prior_base0_guard_covered (j : Nat) :
    Base0Orders10To12.Covered (w (Base0Immediate46.aux j)) := by
  obtain ⟨entry, odd⟩ := Base0Immediate46.exactOrder j
  refine ⟨Base0Immediate46.aux j, 11, Base0Immediate46.d j, rfl, ?_,
    by decide, by decide, entry, odd, ?_⟩
  · unfold Base0Immediate46.aux
    omega
  · have pivot : Base0Orders10To12.pivotIndex 11 (Base0Immediate46.d j) =
        Base0WholeGuard.v j := by
      unfold Base0Orders10To12.pivotIndex
      rw [(Base0RouteResidual.pivotValue j).1, ← (Base0WholeGuard.labels j).1]
      unfold X
      omega
    unfold Base0Orders10To12.Admitted
    rw [pivot]
    by_cases phase : j % 4 = 3
    · exact Or.inl ((Base0WholeGuard.neighbor j).mpr phase)
    · obtain ⟨rank, eligible⟩ := Base0WholeGuard.vBase j phase
      exact Or.inr (Or.inl ⟨rank, eligible.2.1⟩)

theorem new_orders_case :
    Base0Orders10To12.Covered (w 620) ∧ ¬ ∃ j, w 620 = w (Base0Immediate46.aux j) := by
  constructor
  · refine ⟨620, 11, 663, rfl, by decide, by decide, by decide, by decide, by decide, ?_⟩
    apply Or.inr
    apply Or.inl
    change LowRank 1087485 ∧ ¬8192 ∣ 1087486
    exact ⟨⟨0, 1087487, by decide, by decide, by decide⟩, by decide⟩
  · rintro ⟨j, equal⟩
    unfold w Base0Immediate46.aux at equal
    omega

def monksIndex (r : Nat) : Nat := EncuentroAntecedentes.u (EncuentroAntecedentes.parameter r)

theorem monks_odd (r : Nat) : monksIndex r % 2 = 1 := by
  have oddLeft : EncuentroAntecedentes.left (EncuentroAntecedentes.parameter r) % 2 = 1 := by
    rw [EncuentroAntecedentes.left_shape]
    omega
  change (3 * monksIndex r + 2) % 2 = 1 at oddLeft
  omega

theorem monks_outside_seven (r : Nat) :
    K2DoubleShadow46R5Complement.OutsideSix (monksIndex r) ∧
      (¬ ∃ s, monksIndex r = K2DoubleShadow46R5Complement.selected s) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨s, equal⟩
    have odd := monks_odd r
    rw [equal] at odd
    unfold K2Transfer16.u at odd
    omega
  · rintro ⟨s, equal⟩
    have odd := monks_odd r
    rw [equal, K2D12LowResidual.u_value] at odd
    omega
  · intro member
    obtain ⟨s, equal⟩ := (K2LongParameter.family_iff_parameter _).mpr member
    have odd := monks_odd r
    rw [equal] at odd
    unfold K2LongLowResidual.U at odd
    omega
  · rintro ⟨s, equal⟩
    have odd := monks_odd r
    rw [equal] at odd
    unfold K2DoubleShadow46R5.u at odd
    omega
  · rintro ⟨s, equal⟩
    have odd := monks_odd r
    rw [equal] at odd
    unfold D2Row151LowResidual.index at odd
    omega
  · rintro ⟨s, equal⟩
    have odd := monks_odd r
    rw [equal] at odd
    unfold D2Row379LowResidual.index at odd
    omega
  · rintro ⟨s, equal⟩
    have odd := monks_odd r
    rw [equal] at odd
    unfold K2DoubleShadow46R5Complement.selected K2DoubleShadow46R5Complement.u at odd
    omega

def Remaining65 : Prop :=
  ∀ i, LowRank i → Eligible65 i → (¬ ∃ s, i = K2Transfer16.u s) →
    (¬ ∃ h, i = K2D12LowResidual.u h) →
    (¬ ∃ t, t % 4096 = 3293 ∧ i = Base65K2.originalIndex t) →
    (¬ ∃ s, i = K2DoubleShadow46R5.u s) →
    (¬ ∃ m, i = D2Row151LowResidual.index m) →
    (¬ ∃ m, i = D2Row379LowResidual.index m) →
    (¬ ∃ s, i = K2DoubleShadow46R5Complement.selected s) →
    (¬ ∃ r, i = monksIndex r) → Transfer i

theorem remaining_iff (base0 : LowResidual0) :
    Base0GuardBase65Six.Remaining65 ↔ Remaining65 := by
  constructor
  · intro remaining i rank phase noK2 noD12 noLong noShadow noRow151 noRow379 _ _
    exact remaining i rank phase noK2 noD12 noLong noShadow noRow151 noRow379
  · intro remaining i rank phase noK2 noD12 noLong noShadow noRow151 noRow379
    by_cases inSelected : ∃ s, i = K2DoubleShadow46R5Complement.selected s
    · obtain ⟨s, rfl⟩ := inSelected
      exact K2DoubleShadow46R5Complement.transferOfLow0 base0 s
    · by_cases inMonks : ∃ r, i = monksIndex r
      · obtain ⟨r, rfl⟩ := inMonks
        exact EncuentroAntecedentes.transfer_on_progression base0 r
      · exact remaining i rank phase noK2 noD12 noLong noShadow noRow151 noRow379
          inSelected inMonks

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ (Base0Orders10To12.Remaining0 ∧ Remaining65) := by
  rw [Base0GuardBase65Six.convergence_iff_remaining]
  constructor
  · rintro ⟨remaining0, remaining65⟩
    have base0 := Base0WholeGuard.restore remaining0
    exact ⟨fun i rank phase _ => base0 i rank phase, (remaining_iff base0).mp remaining65⟩
  · rintro ⟨remaining0, remaining65⟩
    have base0 := Base0Orders10To12.restore remaining0
    exact ⟨fun i rank phase _ => base0 i rank phase, (remaining_iff base0).mpr remaining65⟩

end CollatzResidualEight
