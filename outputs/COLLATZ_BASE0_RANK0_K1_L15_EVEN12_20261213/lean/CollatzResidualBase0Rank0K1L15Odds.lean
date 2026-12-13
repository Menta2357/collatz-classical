import Base0K1L15Odds

namespace CollatzResidualBase0Rank0K1L15Odds

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0K1FirstCut (Retired)
open Base0K1L15Odds (a Good Removed)

def Remaining0 : Prop := Base0K1L15Odds.Remaining0

theorem remaining_iff : CollatzResidualBase0Rank0K1L15.Remaining0 ↔ Remaining0 :=
  ⟨fun old i odd eligible no15 noDirect outside no103 noOld noQ0 noQ3 noQ6 noDirect17 noL15 _ =>
      old i odd eligible no15 noDirect outside no103 noOld noQ0 noQ3 noQ6 noDirect17 noL15,
    Base0K1L15Odds.restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0K1L15.convergence_iff_remaining.trans remaining_iff

theorem convergence_iff_exterior :
    (∀ n : Nat, 0 < n → Converges n) ↔
      (∀ i, i%2=1 → Eligible0 i → i%32≠15 → ¬Base0Direct27.Direct i →
        ¬Excluded i → i%128≠103 → ¬Retired i → ¬Base0K1Q0.Removed i →
        ¬Base0K1Q3.Removed i → ¬Base0K1Q6.Removed i →
        ¬Base0K1Direct17.Removed i → ¬Base0K1L15.Removed i → ¬Removed i → Transfer i) :=
  convergence_iff_remaining

theorem fresh {q n d t h δ : Nat} (good : Good q n d t h δ) :
    a q%2=1 ∧ Eligible0 (a q) ∧ a q%32≠15 ∧ ¬Base0Direct27.Direct (a q) ∧
      ¬Excluded (a q) ∧ a q%128≠103 ∧ ¬Retired (a q) ∧
      ¬Base0K1Q0.Removed (a q) ∧ ¬Base0K1Q3.Removed (a q) ∧
      ¬Base0K1Q6.Removed (a q) ∧ ¬Base0K1Direct17.Removed (a q) ∧
      ¬Base0K1L15.Removed (a q) ∧ Removed (a q) :=
  Base0K1L15Odds.fresh good

theorem fresh152377911371075121 :
    152377911371075121%2=1 ∧ Eligible0 152377911371075121 ∧
      152377911371075121%32≠15 ∧ ¬Base0Direct27.Direct 152377911371075121 ∧
      ¬Excluded 152377911371075121 ∧ 152377911371075121%128≠103 ∧
      ¬Retired 152377911371075121 ∧ ¬Base0K1Q0.Removed 152377911371075121 ∧
      ¬Base0K1Q3.Removed 152377911371075121 ∧ ¬Base0K1Q6.Removed 152377911371075121 ∧
      ¬Base0K1Direct17.Removed 152377911371075121 ∧
      ¬Base0K1L15.Removed 152377911371075121 ∧ Removed 152377911371075121 :=
  fresh Base0K1L15Odds.controlGood

theorem pending34353 :
    34353%2=1 ∧ Eligible0 34353 ∧ 34353%32≠15 ∧ ¬Base0Direct27.Direct 34353 ∧
      ¬Excluded 34353 ∧ 34353%128≠103 ∧ ¬Retired 34353 ∧
      ¬Base0K1Q0.Removed 34353 ∧ ¬Base0K1Q3.Removed 34353 ∧
      ¬Base0K1Q6.Removed 34353 ∧ ¬Base0K1Direct17.Removed 34353 ∧
      ¬Base0K1L15.Removed 34353 ∧ ¬Removed 34353 := by
  obtain ⟨odd,eligible,no15,noDirect,outside,no103,noOld,noQ0,noQ3,noQ6,noDirect17,noL15⟩ :=
    CollatzResidualBase0Rank0K1L15.pending34353
  refine ⟨odd,eligible,no15,noDirect,outside,no103,noOld,noQ0,noQ3,noQ6,noDirect17,noL15,?_⟩
  rintro ⟨q,n,d,t,h,δ,eq,good⟩
  have phase := Base0K1Direct17.qPhase3 good.1.2.2.1 good.1.1
  unfold a Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a at eq
  omega

end CollatzResidualBase0Rank0K1L15Odds
