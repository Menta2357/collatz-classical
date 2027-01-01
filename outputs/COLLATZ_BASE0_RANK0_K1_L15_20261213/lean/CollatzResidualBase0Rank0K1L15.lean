import Base0K1L15

namespace CollatzResidualBase0Rank0K1L15

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0K1FirstCut (Retired)
open Base0K1L15 (a Good Removed)

def Remaining0 : Prop := Base0K1L15.Remaining0

theorem remaining_iff : CollatzResidualBase0Rank0K1Direct17.Remaining0 ↔ Remaining0 :=
  ⟨fun old i odd eligible no15 noDirect outside no103 noOld noQ0 noQ3 noQ6 noDirect17 _ =>
      old i odd eligible no15 noDirect outside no103 noOld noQ0 noQ3 noQ6 noDirect17,
    Base0K1L15.restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0K1Direct17.convergence_iff_remaining.trans remaining_iff

theorem convergence_iff_exterior :
    (∀ n : Nat, 0 < n → Converges n) ↔
      (∀ i, i%2=1 → Eligible0 i → i%32≠15 → ¬Base0Direct27.Direct i →
        ¬Excluded i → i%128≠103 → ¬Retired i → ¬Base0K1Q0.Removed i →
        ¬Base0K1Q3.Removed i → ¬Base0K1Q6.Removed i →
        ¬Base0K1Direct17.Removed i → ¬Removed i → Transfer i) :=
  convergence_iff_remaining

theorem fresh {q n d t h δ : Nat} (good : Good q n d t h δ) :
    a q%2=1 ∧ Eligible0 (a q) ∧ a q%32≠15 ∧ ¬Base0Direct27.Direct (a q) ∧
      ¬Excluded (a q) ∧ a q%128≠103 ∧ ¬Retired (a q) ∧
      ¬Base0K1Q0.Removed (a q) ∧ ¬Base0K1Q3.Removed (a q) ∧
      ¬Base0K1Q6.Removed (a q) ∧ ¬Base0K1Direct17.Removed (a q) ∧ Removed (a q) :=
  Base0K1L15.fresh good

theorem witnessDirectGood : Good 30690532873017 0 85347741945 230699103429 1 252269469599745 := by
  unfold Good Base0K1L15.Reserve Base0K1L15.M Base0K1L15.e Base0K1L15.Branch
    Base0K1L15.b Base0K1L15.R
  decide +kernel

theorem fresh106066481609150001 :
    106066481609150001%2=1 ∧ Eligible0 106066481609150001 ∧ 106066481609150001%32≠15 ∧
      ¬Base0Direct27.Direct 106066481609150001 ∧ ¬Excluded 106066481609150001 ∧
      106066481609150001%128≠103 ∧ ¬Retired 106066481609150001 ∧ ¬Base0K1Q0.Removed 106066481609150001 ∧
      ¬Base0K1Q3.Removed 106066481609150001 ∧ ¬Base0K1Q6.Removed 106066481609150001 ∧
      ¬Base0K1Direct17.Removed 106066481609150001 ∧ Removed 106066481609150001 :=
  fresh witnessDirectGood

theorem witnessReturnGood : Good 46564731999033 0 129492529401 350024614041 1 382751915453967 := by
  unfold Good Base0K1L15.Reserve Base0K1L15.M Base0K1L15.e Base0K1L15.Branch
    Base0K1L15.b Base0K1L15.R
  decide +kernel

theorem fresh160927713788661297 :
    160927713788661297%2=1 ∧ Eligible0 160927713788661297 ∧ 160927713788661297%32≠15 ∧
      ¬Base0Direct27.Direct 160927713788661297 ∧ ¬Excluded 160927713788661297 ∧
      160927713788661297%128≠103 ∧ ¬Retired 160927713788661297 ∧ ¬Base0K1Q0.Removed 160927713788661297 ∧
      ¬Base0K1Q3.Removed 160927713788661297 ∧ ¬Base0K1Q6.Removed 160927713788661297 ∧
      ¬Base0K1Direct17.Removed 160927713788661297 ∧ Removed 160927713788661297 :=
  fresh witnessReturnGood

theorem pending34353 :
    34353%2=1 ∧ Eligible0 34353 ∧ 34353%32≠15 ∧ ¬Base0Direct27.Direct 34353 ∧
      ¬Excluded 34353 ∧ 34353%128≠103 ∧ ¬Retired 34353 ∧
      ¬Base0K1Q0.Removed 34353 ∧ ¬Base0K1Q3.Removed 34353 ∧
      ¬Base0K1Q6.Removed 34353 ∧ ¬Base0K1Direct17.Removed 34353 ∧ ¬Removed 34353 := by
  obtain ⟨odd,eligible,no15,noDirect,outside,no103,noOld,noQ0,noQ3,noQ6,noDirect17⟩ :=
    CollatzResidualBase0Rank0K1Direct17.pending34353
  refine ⟨odd,eligible,no15,noDirect,outside,no103,noOld,noQ0,noQ3,noQ6,noDirect17,?_⟩
  rintro ⟨q,n,d,t,h,δ,eq,good⟩
  have phase := Base0K1Direct17.qPhase3 good.1.2.2.1 good.1.1
  unfold a Base0K1Direct17.a Base0K1FirstCut.a at eq
  omega

end CollatzResidualBase0Rank0K1L15
