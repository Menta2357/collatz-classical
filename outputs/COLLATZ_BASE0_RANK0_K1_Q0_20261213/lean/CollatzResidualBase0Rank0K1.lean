import Base0K1FirstCut

namespace CollatzResidualBase0Rank0K1

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0K1FirstCut (a Retired)

def Remaining0 : Prop := Base0K1FirstCut.Remaining0

theorem remaining_iff : CollatzResidualBase0Rank0Phase103.Remaining0 ↔ Remaining0 :=
  ⟨fun old i odd eligible no15 noDirect outside no103 _ =>
      old i odd eligible no15 noDirect outside no103,
    Base0K1FirstCut.restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0Phase103.convergence_iff_remaining.trans remaining_iff

theorem convergence_iff_exterior :
    (∀ n : Nat, 0 < n → Converges n) ↔
      (∀ i, i%2=1 → Eligible0 i → i%32≠15 → ¬Base0Direct27.Direct i →
        ¬Excluded i → i%128≠103 → ¬Retired i → Transfer i) :=
  convergence_iff_remaining

theorem fresh (q : Nat) (nonzero : q%3≠0) :
    a q%2=1 ∧ Eligible0 (a q) ∧ a q%32≠15 ∧ ¬Base0Direct27.Direct (a q) ∧
      ¬Excluded (a q) ∧ a q%128≠103 ∧ Retired (a q) :=
  Base0K1FirstCut.fresh q nonzero

theorem pending3249 :
    3249%2=1 ∧ Eligible0 3249 ∧ 3249%32≠15 ∧ ¬Base0Direct27.Direct 3249 ∧
      ¬Excluded 3249 ∧ 3249%128≠103 ∧ ¬Retired 3249 := by
  refine ⟨by decide, Base0K1FirstCut.aEligible 0, by decide,
    Base0K1FirstCut.aNotDirect 0, ?_, by decide, ?_⟩
  · intro hit
    have := CollatzResidualBase0Rank0Phase103.excluded_mod64 hit
    omega
  · rintro ⟨q,nonzero,eq⟩
    unfold a at eq
    exact nonzero (by omega)

end CollatzResidualBase0Rank0K1
