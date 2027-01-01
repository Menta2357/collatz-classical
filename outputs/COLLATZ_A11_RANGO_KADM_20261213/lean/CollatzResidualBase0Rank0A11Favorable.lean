import A11Favorable

namespace CollatzResidualBase0Rank0A11Favorable

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0Lift1Direct (a1)
open A11Favorable (Bank)

set_option maxRecDepth 8192

def Removed (i : Nat) : Prop :=
  i%3≠2 ∧ i%27≠9 ∧
    ∃ s h u, Bank i s ∧ s+1=2^h*u ∧ u%2=1 ∧ (3^h*u)%4=3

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
    ¬Base0Q12H3_52.Removed i →
    (∀ p, i≠Base0Lift59Direct.a59 p) → (∀ n, i≠a1 n) → ¬CollatzResidualBase0Rank0Phase63.Removed i → ¬CollatzResidualBase0Rank0Phase117.Removed i → ¬Removed i → Transfer i

theorem transferRemoved {i : Nat} (hit : Removed i) : Transfer i := by
  rcases hit with ⟨_,_,s,h,u,row,entry,odd,phase⟩
  exact A11Favorable.bankTransfer row entry odd phase

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0Phase117.Remaining0 := by
  intro i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
    noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
    no58 noQ12 noPrior noH4 noH3 no59 no1 no63 no117
  by_cases hit : Removed i
  · exact transferRemoved hit
  · exact rem i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
      noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
      no58 noQ12 noPrior noH4 noH3 no59 no1 no63 no117 hit

theorem remaining_iff : CollatzResidualBase0Rank0Phase117.Remaining0 ↔ Remaining0 :=
  ⟨fun old i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
      noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
      no58 noQ12 noPrior noH4 noH3 no59 no1 no63 no117 _ =>
    old i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
      noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
      no58 noQ12 noPrior noH4 noH3 no59 no1 no63 no117,
    restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0Phase117.convergence_iff_remaining.trans remaining_iff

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
        ¬Base0Q12H3_52.Removed i →
        (∀ p, i≠Base0Lift59Direct.a59 p) → (∀ n, i≠a1 n) → ¬CollatzResidualBase0Rank0Phase63.Removed i → ¬CollatzResidualBase0Rank0Phase117.Removed i → ¬Removed i → Transfer i) :=
  convergence_iff_remaining

private theorem origin117_mod54 (j : Nat) : CollatzResidualBase0Rank0Phase117.a j%54=9 := by
  unfold CollatzResidualBase0Rank0Phase117.a
  omega

private theorem origin63_mod54 (j : Nat) : CollatzResidualBase0Rank0Phase63.a j%54=9 := by
  unfold CollatzResidualBase0Rank0Phase63.a
  omega

private theorem origin59_mod54 (j : Nat) : Base0Lift59Direct.a59 j%54=9 := by
  unfold Base0Lift59Direct.a59
  simp only [Nat.reducePow]
  omega

private theorem origin1_mod54 (j : Nat) : a1 j%54=9 := by
  unfold a1
  omega

private theorem qOriginPhase (q : Nat) : Base0K1L15.a q%32=17 := by
  unfold Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a
  omega

private theorem noCylinder45 {i : Nat} (phase : i%196608≠45) : ¬Excluded i := by
  intro hit
  rcases hit with ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ <;>
    (unfold Base0Return45.originalA at eq; omega)

private theorem bank973_terminal {i s : Nat} (row : Bank i s) (eq : i=973) :
    s=1040 := by
  cases row <;> unfold A11Favorable.a at eq <;> omega

theorem negative973 : ¬Removed 973 := by
  rintro ⟨_,_,s,h,u,row,entry,odd,phase⟩
  have terminal := bank973_terminal row rfl
  exact A11Favorable.negative973 ⟨h,u,by rwa [←terminal],odd,phase⟩

def PriorAdmitted (i : Nat) : Prop :=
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
    ¬Base0Q12H3_52.Removed i ∧
    ((∀ p, i≠Base0Lift59Direct.a59 p)) ∧ ((∀ n, i≠a1 n)) ∧ ¬CollatzResidualBase0Rank0Phase63.Removed i ∧ ¬CollatzResidualBase0Rank0Phase117.Removed i

private theorem guardedAdmitted {i : Nat} (odd : i%2=1) (eligible : Eligible0 i)
    (no15 : i%32≠15) (direct : ¬Base0Direct27.Direct i) (no45 : i%196608≠45)
    (no103 : i%128≠103) (no17 : i%32≠17) (no54 : i%54≠9) : PriorAdmitted i := by
  refine ⟨odd,eligible,no15,direct,noCylinder45 no45,no103,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun hit => no17 (Base0K1FirstCut.retired_phase hit)
  · exact fun hit => no17 (Base0K1Q0.removed_phase hit)
  · exact fun hit => no17 (Base0K1Q3.removed_phase hit)
  · exact fun hit => no17 (Base0K1Q6.removed_phase hit)
  · exact fun hit => no17 (Base0K1L15.direct17_phase hit)
  · exact fun hit => no17 (Base0K1L15.removed_phase hit)
  · exact fun hit => no17 (Base0K1L15Odds.removed_phase hit)
  · rintro ⟨q,_,_,_,_,_,rfl,_⟩
    exact no17 (qOriginPhase q)
  · rintro ⟨q,_,_,_,_,_,rfl,_⟩
    exact no17 (qOriginPhase q)
  · rintro ⟨q,_,_,_,_,_,rfl,_⟩
    exact no17 (qOriginPhase q)
  · rintro ⟨q,_,_,_,_,_,rfl,_⟩
    exact no17 (qOriginPhase q)
  · exact fun hit => no17 (Base0K1Q9.removedPhase hit)
  · exact fun hit => no17 (Base0Reserve15.removedPhase hit)
  · exact fun hit => no17 (Base0Corte58Q12.removed58Phase hit)
  · exact fun hit => no17 (Base0Corte58Q12.removedQ12Phase hit)
  · exact fun hit => no17 (Base0Q12H5H4R0.removedPhase hit)
  · exact fun hit => no17 (Base0Q12H4RPos.removedPhase hit)
  · exact fun hit => no17 (Base0Q12H3_52.removedPhase hit)
  · intro p eq
    exact no54 (eq.symm ▸ origin59_mod54 p)
  · intro n eq
    exact no54 (eq.symm ▸ origin1_mod54 n)
  · rintro ⟨n,eq⟩
    exact no54 (eq.symm ▸ origin63_mod54 n)
  · rintro ⟨n,eq⟩
    exact no54 (eq.symm ▸ origin117_mod54 n)

private theorem controlsNoPrefix {i s : Nat} {rev : Bool}
    (pre : Base0Direct27.Prefix i s rev) (seed : i=973 ∨ i=1387) : False := by
  cases pre <;> omega

private theorem eligibleControls {i : Nat} (seed : i=973 ∨ i=1387) : Eligible0 i := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨k,eq⟩
    omega
  · rintro ⟨k,eq⟩
    omega
  · rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,k,e,eq,book,_⟩)
    · omega
    · have multiple : 81*b+25=32*(4^k*e) := by simpa [Nat.mul_assoc] using book
      omega

private theorem controlsAdmitted {i : Nat} (seed : i=973 ∨ i=1387) : PriorAdmitted i := by
  refine guardedAdmitted (by omega) (eligibleControls seed) (by omega) ?_
    (by omega) (by omega) (by omega) (by omega)
  rintro ⟨_,_,_,_,pre,_,_,_⟩
  exact controlsNoPrefix pre seed

theorem pending973 : PriorAdmitted 973 ∧ ¬Removed 973 :=
  ⟨controlsAdmitted (Or.inl rfl),negative973⟩

theorem fresh1387 : PriorAdmitted 1387 ∧ Removed 1387 := by
  refine ⟨controlsAdmitted (Or.inr rfl),by decide,by decide,494,0,495,?_,by decide,by decide,by decide⟩
  exact Bank.r1387 0

end CollatzResidualBase0Rank0A11Favorable
