import Base0Q12H3Inputs

namespace CollatzResidualBase0Rank0Q12H3Complete

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0Corte58Q12 (aQ PriorFresh Removed58 RemovedQ12)
open Base0Q12H3_52 (a t z G)
open Base0Q12H3Leaves (OutsideQ)

open CollatzResidualBase0Rank0Q12H3Odd (Phase phase_iff)

def LastPhase (i : Nat) : Prop := i%2=0 ∨ i%32=15

def Oriented (index j h u i : Nat) : Prop :=
  index=a j ∧ t j+1=2^(h+3)*u ∧ u%2=1 ∧ 3^(h+1)*u=4*i+3

def Removed (index : Nat) : Prop :=
  ∃ j h u i, Oriented index j h u i ∧ LastPhase i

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
    ¬Base0Q12H3_52.Removed i → ¬CollatzResidualBase0Rank0Q12H3Odd.Removed i → ¬Removed i → Transfer i

theorem outsideQ (rem : Remaining0) : OutsideQ := by
  intro i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
    noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
    no58 noQ12 noPrior noH4 noH3 noQ
  refine rem i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
    noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
    no58 noQ12 noPrior noH4 noH3 ?_ ?_
  · rintro ⟨j,h,u,k,eq,_⟩
    exact noQ (z j) (eq.trans (Base0Q12H3_52.aIndex j))
  · rintro ⟨j,h,u,k,⟨eq,_,_,_⟩,_⟩
    exact noQ (z j) (eq.trans (Base0Q12H3_52.aIndex j))

theorem transferRemoved (rem : OutsideQ) {index : Nat} (hit : Removed index) :
    Transfer index := by
  rcases hit with ⟨j,h,u,i,⟨rfl,entry,odd,orientation⟩,_⟩
  exact Base0Q12H3Inputs.whole rem entry odd orientation

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0Q12H3Odd.Remaining0 := by
  intro i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
    noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
    no58 noQ12 noPrior noH4 noH3 noOdd
  by_cases hit : Removed i
  · exact transferRemoved (outsideQ rem) hit
  · exact rem i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
      noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
      no58 noQ12 noPrior noH4 noH3 noOdd hit

theorem remaining_iff : CollatzResidualBase0Rank0Q12H3Odd.Remaining0 ↔ Remaining0 :=
  ⟨fun old i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
      noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
      no58 noQ12 noPrior noH4 noH3 noOdd _ =>
    old i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
      noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
      no58 noQ12 noPrior noH4 noH3 noOdd,
    restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0Q12H3Odd.convergence_iff_remaining.trans remaining_iff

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
        ¬Base0Q12H3_52.Removed i → ¬CollatzResidualBase0Rank0Q12H3Odd.Removed i → ¬Removed i → Transfer i) :=
  convergence_iff_remaining

theorem phases_exhaustive (i : Nat) : G i ∨ Phase i ∨ LastPhase i := by
  by_cases good : G i
  · exact Or.inl good
  by_cases last : LastPhase i
  · exact Or.inr (Or.inr last)
  unfold LastPhase at last
  exact Or.inr (Or.inl ((phase_iff i).mpr ⟨by omega,by omega,good⟩))

theorem phases_disjoint {i : Nat} (last : LastPhase i) : ¬G i ∧ ¬Phase i := by
  constructor
  · intro good
    have odd := good.1
    have not15 := good.2.1
    unfold LastPhase at last
    omega
  · intro phase
    obtain ⟨odd,not15,_⟩ := (phase_iff i).mp phase
    unfold LastPhase at last
    omega

private theorem terminal_unique {index j h u i j' k v w : Nat}
    (first : Oriented index j h u i) (other : Oriented index j' k v w) : i=w := by
  obtain ⟨eq,entry,odd,orientation⟩ := first
  obtain ⟨eq',entry',odd',orientation'⟩ := other
  have jj : j=j' := by unfold a at eq eq'; omega
  subst j'
  have eqPow : 2^(h+3)*u=2^(k+3)*v := entry.symm.trans entry'
  have eqExp := Base0K1L15.uniqueOddPow (h+3) (k+3) u v odd odd' eqPow
  have hk : h=k := by omega
  subst k
  have uv : u=v := Nat.mul_left_cancel (Nat.pow_pos (by decide)) eqPow
  subst v
  omega

theorem disjoint {index : Nat} (hit : Removed index) :
    ¬Base0Q12H3_52.Removed index ∧ ¬CollatzResidualBase0Rank0Q12H3Odd.Removed index := by
  rcases hit with ⟨j,h,u,i,first,last⟩
  obtain ⟨noG,noPhase⟩ := phases_disjoint last
  constructor
  · rintro ⟨j',k,v,w,eq,entry,odd,orientation,guard⟩
    have same := terminal_unique first (show Oriented index j' k v w from ⟨eq,entry,odd,orientation⟩)
    exact noG (same.symm ▸ guard)
  · rintro ⟨j',k,v,w,eq,entry,odd,orientation,guard⟩
    have same := terminal_unique first (show Oriented index j' k v w from ⟨eq,entry,odd,orientation⟩)
    exact noPhase (same.symm ▸ guard)

theorem removed_union_iff (index : Nat) :
    (Base0Q12H3_52.Removed index ∨ CollatzResidualBase0Rank0Q12H3Odd.Removed index ∨
      Removed index) ↔ ∃ j h u i, Oriented index j h u i := by
  constructor
  · rintro (⟨j,h,u,i,eq,entry,odd,orientation,_⟩ |
      ⟨j,h,u,i,eq,entry,odd,orientation,_⟩ | ⟨j,h,u,i,entry,_⟩)
    · exact ⟨j,h,u,i,eq,entry,odd,orientation⟩
    · exact ⟨j,h,u,i,eq,entry,odd,orientation⟩
    · exact ⟨j,h,u,i,entry⟩
  · rintro ⟨j,h,u,i,first⟩
    obtain ⟨eq,entry,odd,orientation⟩ := first
    rcases phases_exhaustive i with g | p | last
    · exact Or.inl ⟨j,h,u,i,eq,entry,odd,orientation,g⟩
    · exact Or.inr (Or.inl ⟨j,h,u,i,eq,entry,odd,orientation,p⟩)
    · exact Or.inr (Or.inr ⟨j,h,u,i,⟨eq,entry,odd,orientation⟩,last⟩)

theorem fresh {index : Nat} (hit : Removed index) :
    PriorFresh index ∧ ¬Removed58 index ∧ ¬RemovedQ12 index ∧
      ¬Base0Q12H5H4R0.Removed index ∧ ¬Base0Q12H4RPos.Removed index ∧
      ¬Base0Q12H3_52.Removed index ∧
      ¬CollatzResidualBase0Rank0Q12H3Odd.Removed index ∧ Removed index := by
  obtain ⟨separated,noOdd⟩ := disjoint hit
  have original := hit
  rcases hit with ⟨j,h,u,i,⟨rfl,_,_,_⟩,_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, separated,noOdd,original⟩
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
      ¬Base0Q12H3_52.Removed 44721 ∧
      ¬CollatzResidualBase0Rank0Q12H3Odd.Removed 44721 ∧ ¬Removed 44721 := by
  obtain ⟨prior,no58,noQ12,noPrior,noH4,noH3,noOdd⟩ :=
    CollatzResidualBase0Rank0Q12H3Odd.pending44721
  refine ⟨prior,no58,noQ12,noPrior,noH4,noH3,noOdd,?_⟩
  rintro ⟨j,h,u,i,⟨eq,_,_,_⟩,_⟩
  unfold a at eq
  omega

end CollatzResidualBase0Rank0Q12H3Complete
