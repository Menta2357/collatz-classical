import K2LongLowResidual

namespace K2LongParameter

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals

theorem original_index (h : Nat) :
    K2LongLowResidual.U h = Base65K2.originalIndex (3293 + 4096 * h) := by
  have entry := Base65K2.inputValue (3293 + 4096 * h)
  unfold Y at entry
  unfold K2LongLowResidual.U
  omega

theorem family_iff_parameter (i : Nat) :
    (∃ h, i = K2LongLowResidual.U h) ↔
      ∃ t, t % 4096 = 3293 ∧ i = Base65K2.originalIndex t := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨3293 + 4096 * h, by omega, original_index h⟩
  · rintro ⟨t, phase, rfl⟩
    have entry : t = 3293 + 4096 * (t / 4096) := by omega
    exact ⟨t / 4096, (congrArg Base65K2.originalIndex entry).trans (original_index _).symm⟩

theorem transfer_of_parameter (base0 : LowResidual0) (t : Nat) (phase : t % 4096 = 3293) :
    Transfer (Base65K2.originalIndex t) := by
  obtain ⟨h, entry⟩ := (family_iff_parameter _).mpr ⟨t, phase, rfl⟩
  rw [entry]
  exact K2LongLowResidual.transferLocal h (fun i _ => base0 i)

def Remaining65 : Prop :=
  ∀ i, LowRank i → Eligible65 i → (¬ ∃ s, i = K2Transfer16.u s) →
    (¬ ∃ h, i = K2D12LowResidual.u h) →
    (¬ ∃ t, t % 4096 = 3293 ∧ i = Base65K2.originalIndex t) → Transfer i

theorem remaining_iff_parameter : K2LongLowResidual.Remaining65 ↔ Remaining65 := by
  constructor
  · intro remaining i rank phase noK2 noD12 noParameter
    exact remaining i rank phase noK2 noD12
      (fun member => noParameter ((family_iff_parameter i).mp member))
  · intro remaining i rank phase noK2 noD12 noFamily
    exact remaining i rank phase noK2 noD12
      (fun member => noFamily ((family_iff_parameter i).mpr member))

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ (LowResidual0 ∧ Remaining65) :=
  K2LongLowResidual.equivalence.trans (and_congr Iff.rfl remaining_iff_parameter)

end K2LongParameter
