import CollatzResidualBase0Rank0Q12Lift59
import Base0Lift1Direct

namespace CollatzResidualBase0Rank0Q12Lift1

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0Lift59Direct (a59)
open Base0Lift1Direct (a1 Removed1)

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def Remaining0 : Prop := Base0Lift1Direct.Exterior1

theorem support_iff (i : Nat) : Removed1 i ↔ i%2=1 ∧ i%81=9 := by
  constructor
  · rintro ⟨n,rfl⟩
    unfold a1
    omega
  · rintro ⟨odd,phase⟩
    refine ⟨i/162,?_⟩
    unfold a1
    omega

theorem outside_support_iff {i : Nat} (odd : i%2=1) :
    (∀ n, i≠a1 n) ↔ i%81≠9 := by
  constructor
  · intro out phase
    obtain ⟨n,eq⟩ := (support_iff i).mpr ⟨odd,phase⟩
    exact out n eq
  · intro out n eq
    exact out ((support_iff i).mp ⟨n,eq⟩).2

theorem restrict (old : CollatzResidualBase0Rank0Q12Lift59.Remaining0) : Remaining0 := by
  intro i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
    noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
    no58 noQ12 noPrior noH4 noH3 no59 _
  exact old i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
    noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
    no58 noQ12 noPrior noH4 noH3 no59

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0Q12Lift59.Remaining0 := by
  intro i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
    noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
    no58 noQ12 noPrior noH4 noH3 no59
  by_cases hit : Removed1 i
  · rcases hit with ⟨n,rfl⟩
    exact Base0Lift1Direct.transferFamily rem n
  · exact rem i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
      noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
      no58 noQ12 noPrior noH4 noH3 no59 (fun n eq => hit ⟨n,eq⟩)

theorem remaining_iff : CollatzResidualBase0Rank0Q12Lift59.Remaining0 ↔ Remaining0 :=
  ⟨restrict,restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0Q12Lift59.convergence_iff_remaining.trans remaining_iff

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
        (∀ p, i≠Base0Lift59Direct.a59 p) → (∀ n, i≠a1 n) → Transfer i) :=
  convergence_iff_remaining

theorem fresh9 :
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
    ¬Base0Q12H3_52.Removed i ∧ (∀ z, i ≠ a59 z) ∧ Removed1 i := by
  obtain ⟨odd,eligible,no15,direct,no45,no103,noOld,noQ0,noQ3,noQ6,
    noD17,noL15,noOdds,no24,noAdaptive,no12,noExit,noQ9,noReserve,
    no58,noQ12,noPrior,noH4,noH3,no59⟩ := CollatzResidualBase0Rank0Q12Lift59.pending9
  exact ⟨odd,eligible,no15,direct,no45,no103,noOld,noQ0,noQ3,noQ6,
    noD17,noL15,noOdds,no24,noAdaptive,no12,noExit,noQ9,noReserve,
    no58,noQ12,noPrior,noH4,noH3,no59,⟨0,rfl⟩⟩

private theorem prefix63 {i s : Nat} {rev : Bool}
    (pre : Base0Direct27.Prefix i s rev) (eq : i=63) : False := by
  cases pre <;> omega

private theorem first_phase (q : Nat) : Base0K1L15.a q%32=17 := by
  unfold Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a
  omega

theorem pending63 :
    let i := 63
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
    ¬Base0Q12H3_52.Removed i ∧ (∀ p, i ≠ a59 p) ∧ (∀ n, i ≠ a1 n) := by
  dsimp only
  refine ⟨by decide, ?_, by decide, ?_, ?_, by decide,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    exact prefix63 pre rfl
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
    change 63=Base0K1L15.a q at eq
    have phase := first_phase q
    rw [←eq] at phase
    omega
  · rintro ⟨q,_,_,_,_,_,eq,_⟩
    change 63=Base0K1L15.a q at eq
    have phase := first_phase q
    rw [←eq] at phase
    omega
  · rintro ⟨q,_,_,_,_,_,eq,_⟩
    change 63=Base0K1L15.a q at eq
    have phase := first_phase q
    rw [←eq] at phase
    omega
  · rintro ⟨q,_,_,_,_,_,eq,_⟩
    change 63=Base0K1L15.a q at eq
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
  · intro p eq
    unfold a59 at eq
    simp only [Nat.reducePow] at eq
    omega
  · exact (outside_support_iff (i:=63) (by decide)).mpr (by decide)

end CollatzResidualBase0Rank0Q12Lift1
