import Base65FiveResidual
import Base0Immediate46

namespace Base0TwoResidual

open CollatzCharacterBridge.CoberturaInverted
open Base0Regional574 Base0Variable620 VecinosResiduals

theorem parameter_entry (t : Nat) (phase : t % 524288 = 434796) :
    t = Base0Immediate46.t (t / 524288) := by
  unfold Base0Immediate46.t
  omega

theorem eligible (t : Nat) (phase : t % 524288 = 434796) :
    LowRank (w t) ∧ Eligible0 (w t) := by
  rw [parameter_entry t phase]
  exact Base0Immediate46.eligible _

theorem disjoint (t : Nat) (phase : t % 524288 = 434796) (s : Nat) :
    w t ≠ Base0DRExit.index s := by
  rw [parameter_entry t phase]
  exact Base0Immediate46.disjoint _ s

theorem historical_books (t : Nat) (phase : t % 524288 = 434796) :
    Path (X (w t)) 32 (963874127 + 1162261467 * (t / 524288)) 16 5792792714
      "EOOEOOEOOEOEEEOEEEEOOOOOEEEOOOEE" ∧
    Path (Y (w t)) 32 (963874127 + 1162261467 * (t / 524288)) 14 5783226776
      "EEEOEEEEOOOEEOEOOEOOEOOEEEOEEOEO" := by
  have fromX := Base0Immediate46.fullX (t / 524288)
  have fromY := Base0Immediate46.fullY (t / 524288)
  rw [← parameter_entry t phase] at fromX fromY
  exact ⟨fromX, fromY⟩

theorem transfer_of_parameter (t : Nat) (phase : t % 524288 = 434796) :
    Transfer (w t) := by
  rw [parameter_entry t phase]
  exact Base0Immediate46.physical _

def Remaining0 : Prop :=
  ∀ i, LowRank i → Eligible0 i → (¬ ∃ s, i = Base0DRExit.index s) →
    (¬ ∃ t, t % 524288 = 434796 ∧ i = w t) → Transfer i

theorem remaining_iff : Base0DRExit.Remaining0 ↔ Remaining0 := by
  constructor
  · intro remaining i rank phase noDR _
    exact remaining i rank phase noDR
  · intro remaining i rank phase noDR
    by_cases covered : ∃ t, t % 524288 = 434796 ∧ i = w t
    · obtain ⟨t, residue, rfl⟩ := covered
      exact transfer_of_parameter t residue
    · exact remaining i rank phase noDR covered

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ (Remaining0 ∧ Base65FiveResidual.Remaining65) :=
  Base65FiveResidual.convergence_iff_remaining.trans (and_congr remaining_iff Iff.rfl)

end Base0TwoResidual
