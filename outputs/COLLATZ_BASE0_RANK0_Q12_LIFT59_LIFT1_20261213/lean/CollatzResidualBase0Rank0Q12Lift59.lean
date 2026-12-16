import Base0Lift59Direct

namespace CollatzResidualBase0Rank0Q12Lift59

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0Corte58Q12 (aQ)
open Base0Lift59Direct (a59 Removed59)

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def Remaining0 : Prop := Base0Lift59Direct.Exterior59

theorem old_included (z : Nat) : aQ z = a59 (2*z) := by
  unfold aQ a59
  simp only [Nat.reducePow]
  omega

theorem restrict (old : CollatzResidualBase0Rank0Q12Uniforme.Remaining0) : Remaining0 := by
  intro i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
    noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
    no58 noQ12 noPrior noH4 noH3 no59
  refine old i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
    noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
    no58 noQ12 noPrior noH4 noH3 ?_
  intro z eq
  exact no59 (2*z) (eq.trans (old_included z))

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0Q12Uniforme.Remaining0 := by
  intro i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
    noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
    no58 noQ12 noPrior noH4 noH3 _
  by_cases hit : Removed59 i
  · rcases hit with ⟨p,rfl⟩
    exact Base0Lift59Direct.transferFamily rem p
  · exact rem i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
      noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
      no58 noQ12 noPrior noH4 noH3 (fun p eq => hit ⟨p,eq⟩)

theorem remaining_iff : CollatzResidualBase0Rank0Q12Uniforme.Remaining0 ↔ Remaining0 :=
  ⟨restrict,restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0Q12Uniforme.convergence_iff_remaining.trans remaining_iff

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
        ¬Base0Q12H3_52.Removed i → (∀ p, i≠a59 p) → Transfer i) :=
  convergence_iff_remaining

private theorem one_not_phase {q : Nat} (eq : 46693320936577347249=Base0K1FirstCut.a q)
    (phase : q%196608=86841) : False := by
  unfold Base0K1FirstCut.a at eq
  omega

private theorem one_not_reserve {q n d t : Nat}
    (eq : 46693320936577347249=Base0K1FirstCut.a q)
    (reserve : Base0K1L15.Reserve q n d t) : False :=
  one_not_phase eq (Base0K1Direct17.qPhase3 reserve.2.2.1 reserve.1)

theorem freshOne :
    Base0Corte58Q12.PriorFresh (a59 1) ∧ ¬Base0Corte58Q12.Removed58 (a59 1) ∧
      ¬Base0Corte58Q12.RemovedQ12 (a59 1) ∧ ¬Base0Q12H5H4R0.Removed (a59 1) ∧
      ¬Base0Q12H4RPos.Removed (a59 1) ∧ ¬Base0Q12H3_52.Removed (a59 1) ∧
      (∀ z, a59 1≠aQ z) ∧ Removed59 (a59 1) := by
  refine ⟨?_,?_,?_,?_,?_,?_,Base0Lift59Direct.oneNotOldQ,Base0Lift59Direct.removedOne⟩
  · change Base0Corte58Q12.PriorFresh 46693320936577347249
    unfold Base0Corte58Q12.PriorFresh
    refine ⟨by decide,Base0K1FirstCut.aEligible 13510798882111500,
      by decide,Base0K1FirstCut.aNotDirect 13510798882111500,?_,by decide,
      ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro hit
      have := CollatzResidualBase0Rank0Phase103.excluded_mod64 hit
      omega
    · rintro ⟨q,nonzero,eq⟩
      unfold Base0K1FirstCut.a at eq
      exact nonzero (by omega)
    · rintro ⟨j,eq⟩
      unfold Base0K1Q0.a at eq
      omega
    · rintro ⟨j,eq⟩
      unfold Base0K1Q3.a at eq
      omega
    · rintro ⟨j,eq⟩
      unfold Base0K1Q6.a at eq
      omega
    · rintro ⟨q,n,d,M,eq,good⟩
      exact one_not_phase eq (Base0K1Direct17.qPhase3 good.2.2.1 good.1)
    · rintro ⟨q,n,d,t,h,δ,eq,good⟩
      exact one_not_reserve eq good.1
    · rintro ⟨q,n,d,t,h,δ,eq,good⟩
      exact one_not_reserve eq good.1
    · rintro ⟨q,n,d,t,h,δ,eq,good⟩
      exact one_not_reserve eq good.1
    · rintro ⟨q,n,d,t,h,δ,eq,good⟩
      exact one_not_reserve eq good.1
    · rintro ⟨q,n,d,t,h,δ,eq,good⟩
      exact one_not_reserve eq good.1
    · rintro ⟨q,n,d,t,h,δ,eq,good⟩
      exact one_not_reserve eq good.1
    · rintro ⟨j,eq⟩
      unfold Base0K1Q9.a at eq
      omega
    · rintro ⟨j,eq⟩
      unfold Base0Reserve15.a at eq
      omega
  · rintro ⟨s,noOverlap,eq⟩
    exact noOverlap ((Base0Corte58Q12.overlapK1 s).mp ⟨13510798882111500,eq.symm⟩)
  · rintro (⟨j,eq⟩ | ⟨j,eq⟩)
    · exact Base0Lift59Direct.oneNotOldQ _ (eq.trans (Base0Corte58Q12.a13FromQ j))
    · exact Base0Lift59Direct.oneNotOldQ _ (eq.trans (Base0Corte58Q12.a12FromQ j))
  · rintro ⟨z,eq,_⟩
    exact Base0Lift59Direct.oneNotOldQ z eq
  · rintro ⟨j,eq⟩
    exact Base0Lift59Direct.oneNotOldQ _ (eq.trans (Base0Q12H4RPos.aIndex j))
  · rintro ⟨j,h,u,i,eq,_⟩
    exact Base0Lift59Direct.oneNotOldQ _ (eq.trans (Base0Q12H3_52.aIndex j))

theorem pending9 :
    let i := 9
    i%2=1 ∧ Eligible0 i ∧ i%32≠15 ∧ ¬Base0Direct27.Direct i ∧
    ¬Excluded i ∧ i%128≠103 ∧ ¬Base0K1FirstCut.Retired i ∧
    ¬Base0K1Q0.Removed i ∧ ¬Base0K1Q3.Removed i ∧ ¬Base0K1Q6.Removed i ∧
    ¬Base0K1Direct17.Removed i ∧ ¬Base0K1L15.Removed i ∧
    ¬Base0K1L15Odds.Removed i ∧ ¬Base0K1L15Even24.Removed i ∧
    ¬CollatzResidualBase0Rank0K1L15Adaptive.Removed i ∧
    ¬Base0K1L15Even12.Removed i ∧
    ¬CollatzResidualBase0Rank0K1L15Exit147.Removed i ∧
    ¬Base0K1Q9.Removed i ∧ ¬Base0Reserve15.Removed i ∧
    ¬Base0Corte58Q12.Removed58 i ∧ ¬Base0Corte58Q12.RemovedQ12 i ∧
    ¬Base0Q12H5H4R0.Removed i ∧ ¬Base0Q12H4RPos.Removed i ∧
    ¬Base0Q12H3_52.Removed i ∧ ((∀ z, i ≠ a59 z)) := by
  obtain ⟨odd,eligible,no15,direct,no45,no103,noOld,noQ0,noQ3,noQ6,
    noD17,noL15,noOdds,no24,noAdaptive,no12,noExit,noQ9,noReserve,
    no58,noQ12,noPrior,noH4,noH3,_⟩ := CollatzResidualBase0Rank0Q12Uniforme.pending9
  refine ⟨odd,eligible,no15,direct,no45,no103,noOld,noQ0,noQ3,noQ6,
    noD17,noL15,noOdds,no24,noAdaptive,no12,noExit,noQ9,noReserve,
    no58,noQ12,noPrior,noH4,noH3,?_⟩
  intro p eq
  unfold a59 at eq
  simp only [Nat.reducePow] at eq
  omega

end CollatzResidualBase0Rank0Q12Lift59
