import Base0K1Q6

namespace CollatzResidualBase0Rank0K1Q6

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0K1FirstCut (Retired)
open Base0K1Q6 (a Removed)

def Remaining0 : Prop := Base0K1Q6.Remaining0

theorem remaining_iff : CollatzResidualBase0Rank0K1Q3.Remaining0 ↔ Remaining0 :=
  ⟨fun old i odd eligible no15 noDirect outside no103 noOld noQ0 noQ3 _ =>
      old i odd eligible no15 noDirect outside no103 noOld noQ0 noQ3,
    Base0K1Q6.restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0K1Q3.convergence_iff_remaining.trans remaining_iff

theorem convergence_iff_exterior :
    (∀ n : Nat, 0 < n → Converges n) ↔
      (∀ i, i%2=1 → Eligible0 i → i%32≠15 → ¬Base0Direct27.Direct i →
        ¬Excluded i → i%128≠103 → ¬Retired i → ¬Base0K1Q0.Removed i → ¬Base0K1Q3.Removed i →
        ¬Removed i → Transfer i) :=
  convergence_iff_remaining

theorem fresh (z : Nat) :
    a z%2=1 ∧ Eligible0 (a z) ∧ a z%32≠15 ∧ ¬Base0Direct27.Direct (a z) ∧
      ¬Excluded (a z) ∧ a z%128≠103 ∧ ¬Retired (a z) ∧
      ¬Base0K1Q0.Removed (a z) ∧ ¬Base0K1Q3.Removed (a z) ∧ Removed (a z) :=
  Base0K1Q6.fresh z

theorem fresh23985 :
    23985%2=1 ∧ Eligible0 23985 ∧ 23985%32≠15 ∧ ¬Base0Direct27.Direct 23985 ∧
      ¬Excluded 23985 ∧ 23985%128≠103 ∧ ¬Retired 23985 ∧
      ¬Base0K1Q0.Removed 23985 ∧ ¬Base0K1Q3.Removed 23985 ∧ Removed 23985 :=
  fresh 0

theorem pending34353 :
    34353%2=1 ∧ Eligible0 34353 ∧ 34353%32≠15 ∧ ¬Base0Direct27.Direct 34353 ∧
      ¬Excluded 34353 ∧ 34353%128≠103 ∧ ¬Retired 34353 ∧
      ¬Base0K1Q0.Removed 34353 ∧ ¬Base0K1Q3.Removed 34353 ∧ ¬Removed 34353 := by
  refine ⟨by decide, Base0K1FirstCut.aEligible 9, by decide,
    Base0K1FirstCut.aNotDirect 9, ?_, by decide, ?_, ?_, ?_, ?_⟩
  · intro hit
    have := CollatzResidualBase0Rank0Phase103.excluded_mod64 hit
    omega
  · rintro ⟨q, nonzero, eq⟩
    unfold Base0K1FirstCut.a at eq
    exact nonzero (by omega)
  · rintro ⟨z, eq⟩
    unfold Base0K1Q0.a at eq
    omega
  · rintro ⟨z, eq⟩
    unfold Base0K1Q3.a at eq
    omega
  · rintro ⟨z, eq⟩
    unfold a at eq
    omega

end CollatzResidualBase0Rank0K1Q6
