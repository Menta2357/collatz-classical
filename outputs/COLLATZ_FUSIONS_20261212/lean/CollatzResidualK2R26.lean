import CollatzResidualMonks89
import K2CogenticR26

namespace CollatzResidualK2R26

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open K2CogenticR26 (index index_value parameter sourceIndex)
open FuenteEtiquetada (Book)

def historicalIndex (j : Nat) :=
  50326221554861330179030910 + 70663864180791861451948032 * j

set_option maxRecDepth 8192 in
/-- The original 32-step book factors through the historical label at step 25. -/
theorem historical_books (j : Nat) :
    Book (Y (index j)) (Y (historicalIndex j)) 25 15 157852012 ∧
      Book (Y (historicalIndex j)) (Y (sourceIndex j)) 7 5 454 := by
  constructor
  · have base : Book 3177526346253918634282715324 1358807981981255914833834590
        25 15 157852012 := by
      unfold Book
      exact ⟨by decide, by decide, by decide⟩
    rw [show Y (index j) = 3177526346253918634282715324 + 2^25*(132966527198300209152*j) by
      rw [index_value]; unfold Y; omega,
      show Y (historicalIndex j) =
        1358807981981255914833834590 + 3^15*(132966527198300209152*j) by
        unfold Y historicalIndex; omega]
    exact Base65K2.liftBook base _
  · have base : Book 1358807981981255914833834590 2579612028292540525817357858 7 5 454 := by
      unfold Book
      exact ⟨by decide, by decide, by decide⟩
    rw [show Y (historicalIndex j) =
        1358807981981255914833834590 + 2^7*(14905658850635783275020288*j) by
        unfold Y historicalIndex; omega,
      show Y (sourceIndex j) =
        2579612028292540525817357858 + 3^5*(14905658850635783275020288*j) by
        unfold Y sourceIndex; omega]
    exact Base65K2.liftBook base _

private theorem parameter_injective {t s : Nat}
    (same : Base65K2.originalIndex t = Base65K2.originalIndex s) : t = s := by
  have value := congrArg Y same
  rw [Base65K2.inputValue, Base65K2.inputValue] at value
  omega

theorem outside_r5 (j : Nat) :
    ¬ CollatzResidualR5Shadow32.CoveredR5 (index j) := by
  rintro ⟨h, same⟩
  have original := K2DoubleShadow46R5Complement.original h
  have param := parameter_injective (same.trans original.2.1)
  rw [original.1] at param
  unfold parameter at param
  simp only [Nat.reducePow] at param
  omega

private theorem outside_monks (j p : Nat) :
    index j ≠ EncuentroAntecedentes.u p := by
  intro same
  have shape := EncuentroAntecedentes.left_shape p
  change 3 * EncuentroAntecedentes.u p + 2 = _ at shape
  rw [← same, index_value] at shape
  simp only [Nat.reducePow, Nat.reduceMul] at shape
  omega

/-- Every reserve-26 index in this progression belongs to the previous complement. -/
theorem outside_previous (j : Nat) :
    K2DoubleShadow46R5Complement.OutsideSix (index j) ∧
    (¬ ∃ s, index j = K2DoubleShadow46R5Complement.selected s) ∧
    (¬ ∃ r, index j = CollatzResidualEight.monksIndex r) ∧
    ¬ CollatzResidualEleven.Covered65 (index j) ∧
    ¬ CollatzResidualR5Shadow32.CoveredR5 (index j) ∧
    ¬ MonksResiduoUno.Covered (index j) := by
  have noR5 := outside_r5 j
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, noR5, ?_⟩
  · rintro ⟨s, same⟩
    rw [K2Transfer16.producer] at same
    have param := parameter_injective same
    unfold parameter K2Transfer16.t at param
    simp only [Nat.reducePow] at param
    omega
  · rintro ⟨h, same⟩
    refine noR5 ⟨8*h, ?_⟩
    rw [same, K2D12LowResidual.u_value]
    unfold K2DoubleShadow46R5Complement.u
    omega
  · rintro ⟨t, phase, same⟩
    have param := parameter_injective same
    rw [← param] at phase
    unfold parameter at phase
    simp only [Nat.reducePow] at phase
    omega
  · rintro ⟨s, same⟩
    refine noR5 ⟨35+128*s, ?_⟩
    rw [same]
    unfold K2DoubleShadow46R5.u K2DoubleShadow46R5Complement.u
    omega
  · rintro ⟨m, same⟩
    rw [index_value] at same
    unfold D2Row151LowResidual.index at same
    omega
  · rintro ⟨m, same⟩
    rw [index_value] at same
    unfold D2Row379LowResidual.index at same
    omega
  · rintro ⟨s, same⟩
    exact noR5 ⟨1+128*s, same⟩
  · rintro ⟨r, same⟩
    exact outside_monks j (EncuentroAntecedentes.parameter r) same
  · rintro (⟨e, s, same⟩ | ⟨r, same⟩)
    · exact noR5 ⟨K2DoubleShadow46R5Next.h e s, same⟩
    · exact outside_monks j (OtroCilindro.parameter r) same
  · rintro ⟨r, same⟩
    exact outside_monks j (MonksResiduoUno.parameter r) same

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
    ¬ CollatzResidualR5Shadow32.CoveredR5 i → ¬ MonksResiduoUno.Covered i →
    ¬ K2CogenticR26.Covered i → Transfer i

theorem remaining_iff (base0 : LowResidual0) :
    CollatzResidualMonks89.Remaining65 ↔ Remaining65 := by
  constructor
  · intro remaining i rank phase noK2 noD12 noLong noShadow noRow151 noRow379 no245 no95 noNew noR5
      no89 _
    exact remaining i rank phase noK2 noD12 noLong noShadow noRow151 noRow379 no245 no95
      noNew noR5 no89
  · intro remaining i rank phase noK2 noD12 noLong noShadow noRow151 noRow379 no245 no95 noNew noR5
      no89
    by_cases covered : K2CogenticR26.Covered i
    · exact K2CogenticR26.transfer_of_covered base0 covered
    · exact remaining i rank phase noK2 noD12 noLong noShadow noRow151 noRow379 no245 no95
        noNew noR5 no89 covered

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔
      (CollatzResidualShadow32.Remaining0 ∧ Remaining65) :=
  CollatzResidualMonks89.convergence_iff_remaining.trans
    (and_congr_right (fun rest => remaining_iff (CollatzResidualShadow32.restore rest)))

end CollatzResidualK2R26
