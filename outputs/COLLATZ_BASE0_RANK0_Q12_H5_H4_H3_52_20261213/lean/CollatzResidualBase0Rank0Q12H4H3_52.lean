import Base0Q12H3_52

namespace CollatzResidualBase0Rank0Q12H4H3_52

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0Corte58Q12 (aQ PriorFresh Removed58 RemovedQ12)

def Remaining0 : Prop := Base0Q12H3_52.Remaining0

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0Q12H5H4R0.Remaining0 :=
  Base0Q12H4RPos.restore (Base0Q12H3_52.restore rem)

theorem remaining_iff : CollatzResidualBase0Rank0Q12H5H4R0.Remaining0 ↔ Remaining0 :=
  ⟨fun old i odd eligible no15 noDirect no45 no103 noOld noQ0 noQ3 noQ6
      noDirect17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve no58 noQ12 noPrior _ _ =>
    old i odd eligible no15 noDirect no45 no103 noOld noQ0 noQ3 noQ6
      noDirect17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve no58 noQ12 noPrior,
    restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0Q12H5H4R0.convergence_iff_remaining.trans remaining_iff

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
        ¬Base0Q12H3_52.Removed i → Transfer i) :=
  convergence_iff_remaining

theorem h4_iff (z : Nat) : Base0Q12H4RPos.Removed (aQ z) ↔ z%64=46 := by
  constructor
  · rintro ⟨n,eq⟩
    rw [Base0Q12H4RPos.aIndex] at eq
    unfold aQ Base0Q12H4RPos.z at eq
    omega
  · intro phase
    refine ⟨z/64,?_⟩
    rw [Base0Q12H4RPos.aIndex]
    congr 1
    unfold Base0Q12H4RPos.z
    omega

theorem h3_iff (z : Nat) :
    Base0Q12H3_52.Removed (aQ z) ↔
      ∃ j h u i, z=6+16*j ∧ Base0Q12H3_52.t j+1=2^(h+3)*u ∧
        u%2=1 ∧ 3^(h+1)*u=4*i+3 ∧ Base0Q12H3_52.G i := by
  constructor
  · rintro ⟨j,h,u,i,eq,entry,odd,phase,guard⟩
    rw [Base0Q12H3_52.aIndex] at eq
    unfold aQ Base0Q12H3_52.z at eq
    exact ⟨j,h,u,i,by omega,entry,odd,phase,guard⟩
  · rintro ⟨j,h,u,i,eq,entry,odd,phase,guard⟩
    refine ⟨j,h,u,i,?_,entry,odd,phase,guard⟩
    rw [Base0Q12H3_52.aIndex, eq]
    rfl

theorem disjoint {i : Nat} (hit : Base0Q12H3_52.Removed i) :
    ¬Base0Q12H4RPos.Removed i :=
  (Base0Q12H3_52.fresh hit).2.2.2.2

theorem freshH4 (z : Nat) (phase : z%64=46) :
    PriorFresh (aQ z) ∧ ¬Removed58 (aQ z) ∧ ¬RemovedQ12 (aQ z) ∧
      ¬Base0Q12H5H4R0.Removed (aQ z) ∧ Base0Q12H4RPos.Removed (aQ z) := by
  obtain ⟨j,eq⟩ := (h4_iff z).mpr phase
  rw [eq]
  exact Base0Q12H4RPos.fresh j

theorem freshH3 {i : Nat} (hit : Base0Q12H3_52.Removed i) :
    PriorFresh i ∧ ¬Removed58 i ∧ ¬RemovedQ12 i ∧
      ¬Base0Q12H5H4R0.Removed i ∧ ¬Base0Q12H4RPos.Removed i ∧ Base0Q12H3_52.Removed i := by
  obtain ⟨prior,no58,noQ12,noPrior,noH4⟩ := Base0Q12H3_52.fresh hit
  exact ⟨prior,no58,noQ12,noPrior,noH4,hit⟩

theorem pending44721 :
    PriorFresh 44721 ∧ ¬Removed58 44721 ∧ ¬RemovedQ12 44721 ∧
      ¬Base0Q12H5H4R0.Removed 44721 ∧ ¬Base0Q12H4RPos.Removed 44721 ∧
      ¬Base0Q12H3_52.Removed 44721 := by
  obtain ⟨prior,no58,noQ12,noPrior⟩ := CollatzResidualBase0Rank0Q12H5H4R0.pending44721
  refine ⟨prior,no58,noQ12,noPrior,?_,?_⟩
  · change ¬Base0Q12H4RPos.Removed (aQ 0)
    rw [h4_iff]
    decide
  · change ¬Base0Q12H3_52.Removed (aQ 0)
    rintro hit
    obtain ⟨j,h,u,i,eq,_⟩ := (h3_iff 0).mp hit
    omega

end CollatzResidualBase0Rank0Q12H4H3_52
