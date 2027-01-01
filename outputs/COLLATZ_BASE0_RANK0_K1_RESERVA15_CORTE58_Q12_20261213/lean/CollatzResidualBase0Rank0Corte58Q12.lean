import CollatzResidualBase0Rank0Reserve15
import Base0Corte58Q12

namespace CollatzResidualBase0Rank0Corte58Q12

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0Corte58Q12 (aQ qQ V z13 z12 Removed58 RemovedQ12 PriorFresh)

def Remaining0 : Prop := Base0Corte58Q12.Remaining0

theorem remaining_iff : CollatzResidualBase0Rank0Reserve15.Remaining0 ↔ Remaining0 :=
  ⟨fun old i odd eligible no15 noDirect no45 no103 noOld noQ0 noQ3 noQ6
      noDirect17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve15 _ _ =>
    old i odd eligible no15 noDirect no45 no103 noOld noQ0 noQ3 noQ6
      noDirect17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve15,
    Base0Corte58Q12.restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0Reserve15.convergence_iff_remaining.trans remaining_iff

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
        ¬Base0K1Q9.Removed i → ¬Base0Reserve15.Removed i →
        ¬Removed58 i → ¬RemovedQ12 i → Transfer i) :=
  convergence_iff_remaining

theorem removedQ12_iff (z : Nat) : RemovedQ12 (aQ z) ↔ 4096 ∣ V z := by
  constructor
  · intro hit
    apply (Base0Corte58Q12.reserve12_iff z).mpr
    rcases hit with ⟨j,eq⟩ | ⟨j,eq⟩
    · rw [Base0Corte58Q12.a13FromQ] at eq
      unfold aQ z13 at eq
      exact ⟨2*j,by omega⟩
    · rw [Base0Corte58Q12.a12FromQ] at eq
      unfold aQ z12 at eq
      exact ⟨2*j+1,by omega⟩
  · exact Base0Corte58Q12.removedQ12_of_high z

theorem noRemoved58 (z : Nat) : ¬Removed58 (aQ z) := by
  rintro ⟨s,noOverlap,eq⟩
  apply noOverlap
  apply (Base0Corte58Q12.overlapK1 s).mp
  exact ⟨qQ z,eq.symm.trans (Base0Corte58Q12.aQIndex z)⟩

theorem pending44721 : PriorFresh 44721 ∧ ¬Removed58 44721 ∧ ¬RemovedQ12 44721 := by
  change PriorFresh (aQ 0) ∧ ¬Removed58 (aQ 0) ∧ ¬RemovedQ12 (aQ 0)
  refine ⟨Base0Corte58Q12.priorFreshQ 0,noRemoved58 0,?_⟩
  intro hit
  have high := (removedQ12_iff 0).mp hit
  obtain ⟨n,eq⟩ := (Base0Corte58Q12.reserve12_iff 0).mp high
  omega

end CollatzResidualBase0Rank0Corte58Q12
