import Base0Q12H3Leaves
import Base0Q12H3Edges

namespace CollatzResidualBase0Rank0Q12H3Odd

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0Corte58Q12 (aQ PriorFresh Removed58 RemovedQ12)
open Base0Q12H3_52 (a t z G)
open Base0Q12H3Leaves (OutsideQ)

def Phase (i : Nat) : Prop :=
  i%128=17 ∨ i%128=45 ∨ i%128=49 ∨ i%128=81 ∨
    i%128=103 ∨ i%128=109 ∨ i%128=113 ∨ i%128=127

theorem phase_iff (i : Nat) : Phase i ↔ i%2=1 ∧ i%32≠15 ∧ ¬G i := by
  unfold Phase G
  omega

def Removed (index : Nat) : Prop :=
  ∃ j h u i, index=a j ∧ t j+1=2^(h+3)*u ∧ u%2=1 ∧
    3^(h+1)*u=4*i+3 ∧ Phase i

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
    ¬Base0Q12H3_52.Removed i → ¬Removed i → Transfer i

theorem outsideQ (rem : Remaining0) : OutsideQ := by
  intro i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
    noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
    no58 noQ12 noPrior noH4 noH3 noQ
  refine rem i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
    noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
    no58 noQ12 noPrior noH4 noH3 ?_
  rintro ⟨j,h,u,k,eq,_⟩
  exact noQ (z j) (eq.trans (Base0Q12H3_52.aIndex j))

theorem transferRemoved (rem : OutsideQ) {index : Nat} (hit : Removed index) :
    Transfer index := by
  rcases hit with ⟨j,h,u,i,rfl,entry,odd,orientation,ph⟩
  have leaves : Base0Q12H3Edges.Leaves := Base0Q12H3Leaves.underOutside rem
  obtain ⟨three,_,noQ⟩ := Base0Q12H3Edges.terminal entry orientation
  obtain ⟨oddI,no15,_⟩ := (phase_iff i).mp ph
  exact Base0Q12H3Edges.transport leaves entry odd orientation
    (Base0Q12H3Edges.payNon15 leaves oddI three noQ no15)

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0Q12H4H3_52.Remaining0 := by
  intro i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
    noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
    no58 noQ12 noPrior noH4 noH3
  by_cases hit : Removed i
  · exact transferRemoved (outsideQ rem) hit
  · exact rem i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
      noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
      no58 noQ12 noPrior noH4 noH3 hit

theorem remaining_iff : CollatzResidualBase0Rank0Q12H4H3_52.Remaining0 ↔ Remaining0 :=
  ⟨fun old i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
      noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
      no58 noQ12 noPrior noH4 noH3 _ =>
    old i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
      noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
      no58 noQ12 noPrior noH4 noH3,
    restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0Q12H4H3_52.convergence_iff_remaining.trans remaining_iff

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
        ¬Base0Q12H3_52.Removed i → ¬Removed i → Transfer i) :=
  convergence_iff_remaining

theorem disjoint {index : Nat} (hit : Removed index) : ¬Base0Q12H3_52.Removed index := by
  rcases hit with ⟨j,h,u,i,rfl,entry,odd,orientation,ph⟩
  rintro ⟨j',k,v,w,eq,entry',odd',orientation',guard⟩
  have jj : j=j' := by unfold a at eq; omega
  subst j'
  have eqPow : 2^(h+3)*u=2^(k+3)*v := entry.symm.trans entry'
  have eqExp := Base0K1L15.uniqueOddPow (h+3) (k+3) u v odd odd' eqPow
  have hk : h=k := by omega
  subst k
  have uv : u=v := Nat.mul_left_cancel (Nat.pow_pos (by decide)) eqPow
  subst v
  have iw : i=w := by omega
  exact ((phase_iff i).mp ph).2.2 (iw.symm ▸ guard)

theorem fresh {index : Nat} (hit : Removed index) :
    PriorFresh index ∧ ¬Removed58 index ∧ ¬RemovedQ12 index ∧
      ¬Base0Q12H5H4R0.Removed index ∧ ¬Base0Q12H4RPos.Removed index ∧
      ¬Base0Q12H3_52.Removed index ∧ Removed index := by
  have separated := disjoint hit
  have original := hit
  rcases hit with ⟨j,h,u,i,rfl,entry,odd,orientation,ph⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, separated,original⟩
  · rw [Base0Q12H3_52.aIndex]
    exact Base0Corte58Q12.priorFreshQ (z j)
  · rw [Base0Q12H3_52.aIndex]
    exact CollatzResidualBase0Rank0Corte58Q12.noRemoved58 (z j)
  · intro old
    rw [Base0Q12H3_52.aIndex] at old
    have div := (CollatzResidualBase0Rank0Corte58Q12.removedQ12_iff (z j)).mp old
    obtain ⟨n,eq⟩ := (Base0Corte58Q12.reserve12_iff (z j)).mp div
    unfold z at eq
    omega
  · intro old
    rw [Base0Q12H3_52.aIndex] at old
    have delta := (CollatzResidualBase0Rank0Q12H5H4R0.removed_iff (z j)).mp old
    unfold Base0Q12H5H4R0.Delta z at delta
    omega
  · intro old
    rw [Base0Q12H3_52.aIndex] at old
    have phase := (CollatzResidualBase0Rank0Q12H4H3_52.h4_iff (z j)).mp old
    unfold z at phase
    omega

theorem pending44721 :
    PriorFresh 44721 ∧ ¬Removed58 44721 ∧ ¬RemovedQ12 44721 ∧
      ¬Base0Q12H5H4R0.Removed 44721 ∧ ¬Base0Q12H4RPos.Removed 44721 ∧
      ¬Base0Q12H3_52.Removed 44721 ∧ ¬Removed 44721 := by
  obtain ⟨prior,no58,noQ12,noPrior,noH4,noH3⟩ :=
    CollatzResidualBase0Rank0Q12H4H3_52.pending44721
  refine ⟨prior,no58,noQ12,noPrior,noH4,noH3,?_⟩
  rintro ⟨j,h,u,i,eq,_⟩
  unfold a at eq
  omega

end CollatzResidualBase0Rank0Q12H3Odd
