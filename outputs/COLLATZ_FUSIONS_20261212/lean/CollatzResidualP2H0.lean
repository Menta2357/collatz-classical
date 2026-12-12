import CollatzResidualBase0Reserve13
import P2H0Transfer

namespace CollatzResidualP2H0

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open P2H0Transfer (t u)

def CoveredP2 (i : Nat) : Prop := ∃ s : Nat, i = u s

private theorem index_odd (s : Nat) : u s % 2 = 1 := by
  unfold u
  omega

private theorem outside_h0_guard {n : Nat} (phase : n % 64 = 23) :
    ¬ Base65H0.Guard n := by
  intro guard
  cases guard <;> omega

theorem original_domains (s : Nat) : LowRank (u s) ∧ Eligible65 (u s) := by
  constructor
  · exact ⟨0, u s + 2, by decide, by have := index_odd s; omega, by simp⟩
  · rw [P2H0Transfer.historical]
    apply (DescensoPosterior.original_eligible65_iff _).mpr
    apply outside_h0_guard
    unfold Base65H0.L t
    simp only [Nat.reducePow]
    omega

private theorem outside_monks (s p : Nat) : u s ≠ EncuentroAntecedentes.u p := by
  intro same
  have parameter : t s = 32768 * p := by
    rw [P2H0Transfer.historical] at same
    unfold EncuentroAntecedentes.u DescensoPosterior.originalIndex Base65H0.seed
      Base65Nexo.seed at same
    omega
  have phase : t s % 32768 = 29824 := by
    unfold t
    simp only [Nat.reducePow]
    omega
  rw [parameter] at phase
  omega

/-- Every P2-H0 index was in the residual before adding this exclusion. -/
theorem outside_previous (s : Nat) :
    K2DoubleShadow46R5Complement.OutsideSix (u s) ∧
    (¬ ∃ j, u s = K2DoubleShadow46R5Complement.selected j) ∧
    (¬ ∃ r, u s = CollatzResidualEight.monksIndex r) ∧
    ¬ CollatzResidualEleven.Covered65 (u s) ∧
    ¬ CollatzResidualR5Shadow32.CoveredR5 (u s) ∧
    ¬ MonksResiduoUno.Covered (u s) ∧ ¬ K2CogenticR26.Covered (u s) := by
  have odd := index_odd s
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨j, same⟩
    rw [same] at odd
    unfold K2Transfer16.u at odd
    omega
  · rintro ⟨j, same⟩
    rw [same, K2D12LowResidual.u_value] at odd
    omega
  · intro member
    obtain ⟨j, same⟩ := (K2LongParameter.family_iff_parameter _).mpr member
    rw [same] at odd
    unfold K2LongLowResidual.U at odd
    omega
  · rintro ⟨j, same⟩
    rw [same] at odd
    unfold K2DoubleShadow46R5.u at odd
    omega
  · rintro ⟨j, same⟩
    rw [same] at odd
    unfold D2Row151LowResidual.index at odd
    omega
  · rintro ⟨j, same⟩
    rw [same] at odd
    unfold D2Row379LowResidual.index at odd
    omega
  · rintro ⟨j, same⟩
    rw [same] at odd
    unfold K2DoubleShadow46R5Complement.selected K2DoubleShadow46R5Complement.u at odd
    omega
  · rintro ⟨r, same⟩
    exact outside_monks s (EncuentroAntecedentes.parameter r) same
  · rintro (⟨e, j, same⟩ | ⟨r, same⟩)
    · rw [same] at odd
      unfold CollatzResidualEleven.k2Index K2DoubleShadow46R5Complement.u at odd
      omega
    · exact outside_monks s (OtroCilindro.parameter r) same
  · rintro ⟨j, same⟩
    rw [same] at odd
    unfold K2DoubleShadow46R5Complement.u at odd
    omega
  · rintro ⟨r, same⟩
    exact outside_monks s (MonksResiduoUno.parameter r) same
  · rintro ⟨j, same⟩
    rw [same, K2CogenticR26.index_value] at odd
    omega

theorem transfer_of_covered (base0 : LowResidual0) {i : Nat} (covered : CoveredP2 i) :
    Transfer i := by
  obtain ⟨s, rfl⟩ := covered
  exact P2H0Transfer.transfer s base0

def Remaining65 : Prop :=
  ∀ i, LowRank i → Eligible65 i → (¬ ∃ s, i = K2Transfer16.u s) →
    (¬ ∃ h, i = K2D12LowResidual.u h) →
    (¬ ∃ t, t % 4096 = 3293 ∧ i = Base65K2.originalIndex t) →
    (¬ ∃ s, i = K2DoubleShadow46R5.u s) →
    (¬ ∃ m, i = D2Row151LowResidual.index m) →
    (¬ ∃ m, i = D2Row379LowResidual.index m) →
    (¬ ∃ s, i = K2DoubleShadow46R5Complement.selected s) →
    (¬ ∃ r, i = CollatzResidualEight.monksIndex r) →
    ¬ CollatzResidualEleven.Covered65 i → ¬ CollatzResidualR5Shadow32.CoveredR5 i →
    ¬ MonksResiduoUno.Covered i → ¬ K2CogenticR26.Covered i → ¬ CoveredP2 i → Transfer i

theorem remaining_iff (base0 : LowResidual0) :
    CollatzResidualK2R26.Remaining65 ↔ Remaining65 := by
  constructor
  · intro remaining i rank phase noK2 noD12 noLong noShadow noRow151 noRow379 no245 no95 noNew
      noR5 no89 no26 _
    exact remaining i rank phase noK2 noD12 noLong noShadow noRow151 noRow379 no245 no95 noNew
      noR5 no89 no26
  · intro remaining i rank phase noK2 noD12 noLong noShadow noRow151 noRow379 no245 no95 noNew
      noR5 no89 no26
    by_cases covered : CoveredP2 i
    · exact transfer_of_covered base0 covered
    · exact remaining i rank phase noK2 noD12 noLong noShadow noRow151 noRow379 no245 no95 noNew
        noR5 no89 no26 covered

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔
      (CollatzResidualBase0Reserve13.Remaining0 ∧ Remaining65) :=
  CollatzResidualBase0Reserve13.convergence_iff_remaining.trans
    (and_congr_right (fun rest => remaining_iff (CollatzResidualBase0Reserve13.restore rest)))

end CollatzResidualP2H0
