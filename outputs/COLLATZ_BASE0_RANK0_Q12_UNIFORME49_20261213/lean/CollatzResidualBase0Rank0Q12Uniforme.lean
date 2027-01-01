import Base0Q12Uniforme49

namespace CollatzResidualBase0Rank0Q12Uniforme

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0Corte58Q12 (aQ)

def Remaining0 : Prop := Base0Q12H3Leaves.OutsideQ

def Removed (i : Nat) : Prop := ∃ z, i=aQ z

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0Q12H1Complete.Remaining0 := by
  intro i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
    noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
    no58 noQ12 noPrior noH4 noH3 _ _ _ _
  by_cases hit : Removed i
  · rcases hit with ⟨z,rfl⟩
    exact Base0Q12Uniforme49.transferFamily rem z
  · exact rem i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
      noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
      no58 noQ12 noPrior noH4 noH3 (fun z eq => hit ⟨z,eq⟩)

theorem remaining_iff : CollatzResidualBase0Rank0Q12H1Complete.Remaining0 ↔ Remaining0 :=
  ⟨CollatzResidualBase0Rank0Q12H1Complete.outsideQ,restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0Q12H1Complete.convergence_iff_remaining.trans remaining_iff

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
        ¬Base0Q12H3_52.Removed i → (∀ z, i ≠ aQ z) → Transfer i) :=
  convergence_iff_remaining

theorem transferFamily (rem : Remaining0) (z : Nat) : Transfer (aQ z) :=
  Base0Q12Uniforme49.transferFamily rem z

theorem removed44721 : Removed 44721 := ⟨0,rfl⟩

theorem removedZ1 : Removed (aQ 1) := ⟨1,rfl⟩

private theorem prefix9 {i s : Nat} {rev : Bool}
    (pre : Base0Direct27.Prefix i s rev) (eq : i=9) : False := by
  cases pre <;> omega

private theorem first_phase (q : Nat) : Base0K1L15.a q%32=17 := by
  unfold Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a
  omega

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
    ¬Base0Q12H3_52.Removed i ∧ ((∀ z, i ≠ aQ z)) := by
  dsimp only
  refine ⟨by decide, ?_, by decide, ?_, ?_, by decide,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rintro ⟨m,eq⟩
      omega
    · rintro ⟨m,eq⟩
      omega
    · rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,k,d,eq,book,_⟩)
      · omega
      · have multiple : 81*b+25=32*(4^k*d) := by simpa [Nat.mul_assoc] using book
        omega
  · rintro ⟨_,_,_,_,pre,_,_,_⟩
    exact prefix9 pre rfl
  · intro hit
    have := CollatzResidualBase0Rank0Phase103.excluded_mod64 hit
    omega
  · intro hit
    have := Base0K1FirstCut.retired_phase hit
    omega
  · intro hit
    have := Base0K1Q0.removed_phase hit
    omega
  · intro hit
    have := Base0K1Q3.removed_phase hit
    omega
  · intro hit
    have := Base0K1Q6.removed_phase hit
    omega
  · intro hit
    have := Base0K1L15.direct17_phase hit
    omega
  · intro hit
    have := Base0K1L15.removed_phase hit
    omega
  · intro hit
    have := Base0K1L15Odds.removed_phase hit
    omega
  · rintro ⟨q,_,_,_,_,_,eq,_⟩
    change 9=Base0K1L15.a q at eq
    have phase := first_phase q
    rw [←eq] at phase
    omega
  · rintro ⟨q,_,_,_,_,_,eq,_⟩
    change 9=Base0K1L15.a q at eq
    have phase := first_phase q
    rw [←eq] at phase
    omega
  · rintro ⟨q,_,_,_,_,_,eq,_⟩
    change 9=Base0K1L15.a q at eq
    have phase := first_phase q
    rw [←eq] at phase
    omega
  · rintro ⟨q,_,_,_,_,_,eq,_⟩
    change 9=Base0K1L15.a q at eq
    have phase := first_phase q
    rw [←eq] at phase
    omega
  · intro hit
    have := Base0K1Q9.removedPhase hit
    omega
  · intro hit
    have := Base0Reserve15.removedPhase hit
    omega
  · intro hit
    have := Base0Corte58Q12.removed58Phase hit
    omega
  · intro hit
    have := Base0Corte58Q12.removedQ12Phase hit
    omega
  · intro hit
    have := Base0Q12H5H4R0.removedPhase hit
    omega
  · intro hit
    have := Base0Q12H4RPos.removedPhase hit
    omega
  · intro hit
    have := Base0Q12H3_52.removedPhase hit
    omega
  · intro z eq
    unfold aQ at eq
    omega

end CollatzResidualBase0Rank0Q12Uniforme
