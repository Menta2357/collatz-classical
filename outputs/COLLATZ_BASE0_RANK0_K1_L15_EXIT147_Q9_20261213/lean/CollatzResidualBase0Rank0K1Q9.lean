import Base0K1Q9

namespace CollatzResidualBase0Rank0K1Q9

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0K1Q9 (a Removed)

def Remaining0 : Prop := Base0K1Q9.Remaining0

theorem remaining_iff : CollatzResidualBase0Rank0K1L15Exit147.Remaining0 ↔ Remaining0 :=
  ⟨fun old i odd eligible no15 noDirect no45 no103 noOld noQ0 noQ3 noQ6
      noDirect17 noL15 noOdds no24 noAdaptive no12 noExit _ =>
    old i odd eligible no15 noDirect no45 no103 noOld noQ0 noQ3 noQ6
      noDirect17 noL15 noOdds no24 noAdaptive no12 noExit,
    Base0K1Q9.restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0K1L15Exit147.convergence_iff_remaining.trans remaining_iff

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
        ¬Removed i → Transfer i) :=
  convergence_iff_remaining

theorem fresh (z : Nat) :
    a z%2=1 ∧ Eligible0 (a z) ∧ a z%32≠15 ∧
    ¬Base0Direct27.Direct (a z) ∧ ¬Excluded (a z) ∧ a z%128≠103 ∧
    ¬Base0K1FirstCut.Retired (a z) ∧ ¬Base0K1Q0.Removed (a z) ∧
    ¬Base0K1Q3.Removed (a z) ∧ ¬Base0K1Q6.Removed (a z) ∧
    ¬Base0K1Direct17.Removed (a z) ∧ ¬Base0K1L15.Removed (a z) ∧
    ¬Base0K1L15Odds.Removed (a z) ∧ ¬Base0K1L15Even24.Removed (a z) ∧
    ¬CollatzResidualBase0Rank0K1L15Adaptive.Removed (a z) ∧
    ¬Base0K1L15Even12.Removed (a z) ∧
    ¬CollatzResidualBase0Rank0K1L15Exit147.Removed (a z) ∧ Removed (a z) :=
  Base0K1Q9.fresh z

theorem fresh34353 :
    34353%2=1 ∧ Eligible0 34353 ∧ 34353%32≠15 ∧
    ¬Base0Direct27.Direct 34353 ∧ ¬Excluded 34353 ∧ 34353%128≠103 ∧
    ¬Base0K1FirstCut.Retired 34353 ∧ ¬Base0K1Q0.Removed 34353 ∧
    ¬Base0K1Q3.Removed 34353 ∧ ¬Base0K1Q6.Removed 34353 ∧
    ¬Base0K1Direct17.Removed 34353 ∧ ¬Base0K1L15.Removed 34353 ∧
    ¬Base0K1L15Odds.Removed 34353 ∧ ¬Base0K1L15Even24.Removed 34353 ∧
    ¬CollatzResidualBase0Rank0K1L15Adaptive.Removed 34353 ∧
    ¬Base0K1L15Even12.Removed 34353 ∧
    ¬CollatzResidualBase0Rank0K1L15Exit147.Removed 34353 ∧ Removed 34353 :=
  Base0K1Q9.fresh34353

private theorem q12_not_phase {q : Nat} (eq : 44721=Base0K1FirstCut.a q)
    (phase : q%196608=86841) : False := by
  unfold Base0K1FirstCut.a at eq
  omega

private theorem q12_not_reserve {q n d t : Nat} (eq : 44721=Base0K1FirstCut.a q)
    (reserve : Base0K1L15.Reserve q n d t) : False :=
  q12_not_phase eq (Base0K1Direct17.qPhase3 reserve.2.2.1 reserve.1)

theorem pending44721 :
    let i := 44721
    i%2=1 ∧ Eligible0 i ∧ i%32≠15 ∧ ¬Base0Direct27.Direct i ∧
      ¬Excluded i ∧ i%128≠103 ∧ ¬Base0K1FirstCut.Retired i ∧
      ¬Base0K1Q0.Removed i ∧ ¬Base0K1Q3.Removed i ∧ ¬Base0K1Q6.Removed i ∧
      ¬Base0K1Direct17.Removed i ∧ ¬Base0K1L15.Removed i ∧
      ¬Base0K1L15Odds.Removed i ∧ ¬Base0K1L15Even24.Removed i ∧
      ¬CollatzResidualBase0Rank0K1L15Adaptive.Removed i ∧
      ¬Base0K1L15Even12.Removed i ∧ ¬CollatzResidualBase0Rank0K1L15Exit147.Removed i ∧
      ¬Removed i := by
  refine ⟨by decide, Base0K1FirstCut.aEligible 12, by decide, Base0K1FirstCut.aNotDirect 12,
    ?_, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hit
    have := CollatzResidualBase0Rank0Phase103.excluded_mod64 hit
    omega
  · rintro ⟨q,nonzero,eq⟩
    unfold Base0K1FirstCut.a at eq
    exact nonzero (by omega)
  · rintro ⟨z,eq⟩
    unfold Base0K1Q0.a at eq
    omega
  · rintro ⟨z,eq⟩
    unfold Base0K1Q3.a at eq
    omega
  · rintro ⟨z,eq⟩
    unfold Base0K1Q6.a at eq
    omega
  · rintro ⟨q,n,d,M,eq,good⟩
    exact q12_not_phase eq (Base0K1Direct17.qPhase3 good.2.2.1 good.1)
  · rintro ⟨q,n,d,t,h,δ,eq,good⟩
    exact q12_not_reserve eq good.1
  · rintro ⟨q,n,d,t,h,δ,eq,good⟩
    exact q12_not_reserve eq good.1
  · rintro ⟨q,n,d,t,h,δ,eq,good⟩
    exact q12_not_reserve eq good.1
  · rintro ⟨q,n,d,t,h,δ,eq,good⟩
    exact q12_not_reserve eq good.1
  · rintro ⟨q,n,d,t,h,δ,eq,good⟩
    exact q12_not_reserve eq good.1
  · rintro ⟨q,n,d,t,h,δ,eq,good⟩
    exact q12_not_reserve eq good.1
  · rintro ⟨z,eq⟩
    unfold a at eq
    omega

end CollatzResidualBase0Rank0K1Q9
