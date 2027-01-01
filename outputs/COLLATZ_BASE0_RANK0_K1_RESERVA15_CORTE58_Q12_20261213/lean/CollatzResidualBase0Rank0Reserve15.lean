import Base0Reserve15

namespace CollatzResidualBase0Rank0Reserve15

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0Reserve15 (a Removed)

def Remaining0 : Prop := Base0Reserve15.Remaining0

theorem remaining_iff : CollatzResidualBase0Rank0K1Q9.Remaining0 ↔ Remaining0 :=
  ⟨fun old i odd eligible no15 noDirect no45 no103 noOld noQ0 noQ3 noQ6
      noDirect17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 _ =>
    old i odd eligible no15 noDirect no45 no103 noOld noQ0 noQ3 noQ6
      noDirect17 noL15 noOdds no24 noAdaptive no12 noExit noQ9,
    Base0Reserve15.restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0K1Q9.convergence_iff_remaining.trans remaining_iff

theorem convergence_iff_exterior :
    (∀ n : Nat, 0<n → Converges n) ↔
      (∀ i, i%2=1 → Eligible0 i → i%32≠15 → ¬Base0Direct27.Direct i →
        ¬Excluded i → i%128≠103 → ¬Base0K1FirstCut.Retired i →
        ¬Base0K1Q0.Removed i → ¬Base0K1Q3.Removed i → ¬Base0K1Q6.Removed i →
        ¬Base0K1Direct17.Removed i → ¬Base0K1L15.Removed i →
        ¬Base0K1L15Odds.Removed i → ¬Base0K1L15Even24.Removed i →
        ¬CollatzResidualBase0Rank0K1L15Adaptive.Removed i →
        ¬Base0K1L15Even12.Removed i →
        ¬CollatzResidualBase0Rank0K1L15Exit147.Removed i →
        ¬Base0K1Q9.Removed i → ¬Removed i → Transfer i) :=
  convergence_iff_remaining

theorem reserve15_iff (q : Nat) :
    32768 ∣ 687+729*q ↔ ∃ j, q=21305+32768*j :=
  Base0Reserve15.reserve15_iff q

theorem fresh300125745 :
    300125745%2=1 ∧ Eligible0 (300125745) ∧ 300125745%32≠15 ∧
    ¬Base0Direct27.Direct (300125745) ∧ ¬Excluded (300125745) ∧ 300125745%128≠103 ∧
    ¬Base0K1FirstCut.Retired (300125745) ∧ ¬Base0K1Q0.Removed (300125745) ∧
    ¬Base0K1Q3.Removed (300125745) ∧ ¬Base0K1Q6.Removed (300125745) ∧
    ¬Base0K1Direct17.Removed (300125745) ∧ ¬Base0K1L15.Removed (300125745) ∧
    ¬Base0K1L15Odds.Removed (300125745) ∧ ¬Base0K1L15Even24.Removed (300125745) ∧
    ¬CollatzResidualBase0Rank0K1L15Adaptive.Removed (300125745) ∧
    ¬Base0K1L15Even12.Removed (300125745) ∧
    ¬CollatzResidualBase0Rank0K1L15Exit147.Removed (300125745) ∧
    ¬Base0K1Q9.Removed (300125745) ∧ Removed (300125745) :=
  Base0Reserve15.fresh2

theorem pending44721 :
    let i := 44721
    i%2=1 ∧ Eligible0 i ∧ i%32≠15 ∧ ¬Base0Direct27.Direct i ∧
      ¬Excluded i ∧ i%128≠103 ∧ ¬Base0K1FirstCut.Retired i ∧
      ¬Base0K1Q0.Removed i ∧ ¬Base0K1Q3.Removed i ∧ ¬Base0K1Q6.Removed i ∧
      ¬Base0K1Direct17.Removed i ∧ ¬Base0K1L15.Removed i ∧
      ¬Base0K1L15Odds.Removed i ∧ ¬Base0K1L15Even24.Removed i ∧
      ¬CollatzResidualBase0Rank0K1L15Adaptive.Removed i ∧
      ¬Base0K1L15Even12.Removed i ∧ ¬CollatzResidualBase0Rank0K1L15Exit147.Removed i ∧
      ¬Base0K1Q9.Removed i ∧ ¬Removed i := by
  obtain ⟨odd,eligible,no15,noDirect,no45,no103,noOld,noQ0,noQ3,noQ6,
    noDirect17,noL15,noOdds,no24,noAdaptive,no12,noExit,noQ9⟩ :=
    CollatzResidualBase0Rank0K1Q9.pending44721
  refine ⟨odd,eligible,no15,noDirect,no45,no103,noOld,noQ0,noQ3,noQ6,
    noDirect17,noL15,noOdds,no24,noAdaptive,no12,noExit,noQ9,?_⟩
  rintro ⟨j,eq⟩
  unfold a at eq
  omega

end CollatzResidualBase0Rank0Reserve15
