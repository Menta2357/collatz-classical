import Base0Q12H1Exterior

namespace CollatzResidualBase0Rank0Q12H1Complete

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0Corte58Q12 (aQ PriorFresh Removed58 RemovedQ12)
open Base0Q12H3_52 (z)
open Base0Q12H3Leaves (OutsideQ)

def Removed (index : Nat) : Prop := ∃ z, index=aQ z ∧ z%4=0

def Remaining0 : Prop :=
  ∀ i, i%2=1 → Eligible0 i → i%32≠15 → ¬Base0Direct27.Direct i →
    ¬Excluded i → i%128≠103 → ¬Base0K1FirstCut.Retired i →
    ¬Base0K1Q0.Removed i → ¬Base0K1Q3.Removed i → ¬Base0K1Q6.Removed i →
    ¬Base0K1Direct17.Removed i → ¬Base0K1L15.Removed i →
    ¬Base0K1L15Odds.Removed i → ¬Base0K1L15Even24.Removed i →
    ¬CollatzResidualBase0Rank0K1L15Adaptive.Removed i →
    ¬Base0K1L15Even12.Removed i →
    ¬CollatzResidualBase0Rank0K1L15Exit147.Removed i →
    ¬Base0K1Q9.Removed i → ¬Base0Reserve15.Removed i →
    ¬Base0Corte58Q12.Removed58 i → ¬Base0Corte58Q12.RemovedQ12 i →
    ¬Base0Q12H5H4R0.Removed i → ¬Base0Q12H4RPos.Removed i →
    ¬Base0Q12H3_52.Removed i → ¬CollatzResidualBase0Rank0Q12H3Odd.Removed i → ¬CollatzResidualBase0Rank0Q12H3Complete.Removed i → ¬CollatzResidualBase0Rank0Q12H2Complete.Removed i → ¬Removed i → Transfer i

theorem outsideQ (rem : Remaining0) : OutsideQ := by
  intro i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
    noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
    no58 noQ12 noPrior noH4 noH3 noQ
  refine rem i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
    noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
    no58 noQ12 noPrior noH4 noH3 ?_ ?_ ?_ ?_
  · rintro ⟨j,h,u,k,eq,_⟩
    exact noQ (z j) (eq.trans (Base0Q12H3_52.aIndex j))
  · rintro ⟨j,h,u,k,⟨eq,_,_,_⟩,_⟩
    exact noQ (z j) (eq.trans (Base0Q12H3_52.aIndex j))

  · rintro ⟨w,eq,_⟩
    exact noQ w eq

  · rintro ⟨w,eq,_⟩
    exact noQ w eq

theorem transferRemoved (rem : OutsideQ) {index : Nat} (hit : Removed index) :
    Transfer index := by
  rcases hit with ⟨w,rfl,guard⟩
  exact Base0Q12H1Exterior.transferMod rem w guard

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0Q12H2Complete.Remaining0 := by
  intro i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
    noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
    no58 noQ12 noPrior noH4 noH3 noOdd noH3Complete noH2
  by_cases hit : Removed i
  · exact transferRemoved (outsideQ rem) hit
  · exact rem i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
      noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
      no58 noQ12 noPrior noH4 noH3 noOdd noH3Complete noH2 hit

theorem remaining_iff : CollatzResidualBase0Rank0Q12H2Complete.Remaining0 ↔ Remaining0 :=
  ⟨fun old i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
      noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
      no58 noQ12 noPrior noH4 noH3 noOdd noH3Complete noH2 _ =>
    old i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
      noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
      no58 noQ12 noPrior noH4 noH3 noOdd noH3Complete noH2,
    restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0Q12H2Complete.convergence_iff_remaining.trans remaining_iff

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
        ¬Base0Corte58Q12.Removed58 i → ¬Base0Corte58Q12.RemovedQ12 i →
        ¬Base0Q12H5H4R0.Removed i → ¬Base0Q12H4RPos.Removed i →
        ¬Base0Q12H3_52.Removed i → ¬CollatzResidualBase0Rank0Q12H3Odd.Removed i → ¬CollatzResidualBase0Rank0Q12H3Complete.Removed i → ¬CollatzResidualBase0Rank0Q12H2Complete.Removed i → ¬Removed i → Transfer i) :=
  convergence_iff_remaining

theorem removed_iff (w : Nat) : Removed (aQ w) ↔ w%4=0 := by
  constructor
  · rintro ⟨v,eq,guard⟩
    have same : w=v := by unfold aQ at eq; omega
    simpa only [same] using guard
  · exact fun guard => ⟨w,rfl,guard⟩

theorem disjointH3 {index : Nat} (hit : Removed index) :
    ¬(Base0Q12H3_52.Removed index ∨ CollatzResidualBase0Rank0Q12H3Odd.Removed index ∨
      CollatzResidualBase0Rank0Q12H3Complete.Removed index) := by
  rcases hit with ⟨w,rfl,guard⟩
  intro old
  obtain ⟨j,h,u,i,first⟩ := (CollatzResidualBase0Rank0Q12H3Complete.removed_union_iff _).mp old
  obtain ⟨eq,_,_,_⟩ := first
  rw [Base0Q12H3_52.aIndex] at eq
  unfold aQ z at eq
  omega

theorem disjointH2 {index : Nat} (hit : Removed index) :
    ¬CollatzResidualBase0Rank0Q12H2Complete.Removed index := by
  rcases hit with ⟨w,rfl,guard⟩
  intro old
  have two := (CollatzResidualBase0Rank0Q12H2Complete.removed_iff w).mp old
  omega

theorem fresh (w : Nat) (guard : w%4=0) :
    PriorFresh (aQ w) ∧ ¬Removed58 (aQ w) ∧ ¬RemovedQ12 (aQ w) ∧
      ¬Base0Q12H5H4R0.Removed (aQ w) ∧ ¬Base0Q12H4RPos.Removed (aQ w) ∧
      ¬Base0Q12H3_52.Removed (aQ w) ∧ ¬CollatzResidualBase0Rank0Q12H3Odd.Removed (aQ w) ∧
      ¬CollatzResidualBase0Rank0Q12H3Complete.Removed (aQ w) ∧
      ¬CollatzResidualBase0Rank0Q12H2Complete.Removed (aQ w) ∧ Removed (aQ w) := by
  have hit := (removed_iff w).mpr guard
  have noH3 := disjointH3 hit
  refine ⟨Base0Corte58Q12.priorFreshQ w,CollatzResidualBase0Rank0Corte58Q12.noRemoved58 w,
    ?_,?_,?_,fun h => noH3 (Or.inl h),fun h => noH3 (Or.inr (Or.inl h)),
    fun h => noH3 (Or.inr (Or.inr h)),disjointH2 hit,hit⟩
  · intro old
    have div := (CollatzResidualBase0Rank0Corte58Q12.removedQ12_iff w).mp old
    obtain ⟨n,eq⟩ := (Base0Corte58Q12.reserve12_iff w).mp div
    omega
  · intro old
    have delta := (CollatzResidualBase0Rank0Q12H5H4R0.removed_iff w).mp old
    unfold Base0Q12H5H4R0.Delta at delta
    omega
  · intro old
    have phase := (CollatzResidualBase0Rank0Q12H4H3_52.h4_iff w).mp old
    omega

theorem fresh44721 :
    PriorFresh 44721 ∧ ¬Removed58 44721 ∧ ¬RemovedQ12 44721 ∧
      ¬Base0Q12H5H4R0.Removed 44721 ∧ ¬Base0Q12H4RPos.Removed 44721 ∧
      ¬Base0Q12H3_52.Removed 44721 ∧ ¬CollatzResidualBase0Rank0Q12H3Odd.Removed 44721 ∧
      ¬CollatzResidualBase0Rank0Q12H3Complete.Removed 44721 ∧
      ¬CollatzResidualBase0Rank0Q12H2Complete.Removed 44721 ∧ Removed 44721 :=
  fresh 0 (by decide)

private theorem notH3Z1 :
    ¬(Base0Q12H3_52.Removed (aQ 1) ∨ CollatzResidualBase0Rank0Q12H3Odd.Removed (aQ 1) ∨
      CollatzResidualBase0Rank0Q12H3Complete.Removed (aQ 1)) := by
  intro hit
  obtain ⟨j,h,u,i,first⟩ := (CollatzResidualBase0Rank0Q12H3Complete.removed_union_iff _).mp hit
  obtain ⟨eq,_,_,_⟩ := first
  rw [Base0Q12H3_52.aIndex] at eq
  unfold aQ z at eq
  omega

theorem pendingZ1 :
    PriorFresh (aQ 1) ∧ ¬Removed58 (aQ 1) ∧ ¬RemovedQ12 (aQ 1) ∧
      ¬Base0Q12H5H4R0.Removed (aQ 1) ∧ ¬Base0Q12H4RPos.Removed (aQ 1) ∧
      ¬Base0Q12H3_52.Removed (aQ 1) ∧ ¬CollatzResidualBase0Rank0Q12H3Odd.Removed (aQ 1) ∧
      ¬CollatzResidualBase0Rank0Q12H3Complete.Removed (aQ 1) ∧
      ¬CollatzResidualBase0Rank0Q12H2Complete.Removed (aQ 1) ∧ ¬Removed (aQ 1) := by
  refine ⟨Base0Corte58Q12.priorFreshQ 1,CollatzResidualBase0Rank0Corte58Q12.noRemoved58 1,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro old
    have div := (CollatzResidualBase0Rank0Corte58Q12.removedQ12_iff 1).mp old
    obtain ⟨n,eq⟩ := (Base0Corte58Q12.reserve12_iff 1).mp div
    omega
  · intro old
    have delta := (CollatzResidualBase0Rank0Q12H5H4R0.removed_iff 1).mp old
    unfold Base0Q12H5H4R0.Delta at delta
    omega
  · exact fun old => (by decide : (1:Nat)%64≠46)
      ((CollatzResidualBase0Rank0Q12H4H3_52.h4_iff 1).mp old)
  · exact fun old => notH3Z1 (Or.inl old)
  · exact fun old => notH3Z1 (Or.inr (Or.inl old))
  · exact fun old => notH3Z1 (Or.inr (Or.inr old))
  · rw [CollatzResidualBase0Rank0Q12H2Complete.removed_iff]
    decide
  · rw [removed_iff]
    decide

end CollatzResidualBase0Rank0Q12H1Complete
