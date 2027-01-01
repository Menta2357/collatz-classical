import Base0K1Q0

namespace CollatzResidualBase0Rank0K1Q0

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0K1FirstCut (Retired)
open Base0K1Q0 (a Removed)

def Remaining0 : Prop := Base0K1Q0.Remaining0

theorem remaining_iff : CollatzResidualBase0Rank0K1.Remaining0 ↔ Remaining0 :=
  ⟨fun old i odd eligible no15 noDirect outside no103 noOld _ =>
      old i odd eligible no15 noDirect outside no103 noOld,
    Base0K1Q0.restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0K1.convergence_iff_remaining.trans remaining_iff

theorem convergence_iff_exterior :
    (∀ n : Nat, 0 < n → Converges n) ↔
      (∀ i, i%2=1 → Eligible0 i → i%32≠15 → ¬Base0Direct27.Direct i →
        ¬Excluded i → i%128≠103 → ¬Retired i → ¬Removed i → Transfer i) :=
  convergence_iff_remaining

theorem fresh (z : Nat) :
    a z%2=1 ∧ Eligible0 (a z) ∧ a z%32≠15 ∧ ¬Base0Direct27.Direct (a z) ∧
      ¬Excluded (a z) ∧ a z%128≠103 ∧ ¬Retired (a z) ∧ Removed (a z) :=
  Base0K1Q0.fresh z

theorem fresh3249 :
    3249%2=1 ∧ Eligible0 3249 ∧ 3249%32≠15 ∧ ¬Base0Direct27.Direct 3249 ∧
      ¬Excluded 3249 ∧ 3249%128≠103 ∧ ¬Retired 3249 ∧ Removed 3249 :=
  fresh 0

theorem pending13617 :
    13617%2=1 ∧ Eligible0 13617 ∧ 13617%32≠15 ∧ ¬Base0Direct27.Direct 13617 ∧
      ¬Excluded 13617 ∧ 13617%128≠103 ∧ ¬Retired 13617 ∧ ¬Removed 13617 := by
  refine ⟨by decide, Base0K1FirstCut.aEligible 3, by decide,
    Base0K1FirstCut.aNotDirect 3, ?_, by decide, Base0K1Q0.q3_outside.1,
    Base0K1Q0.q3_outside.2⟩
  intro hit
  have := CollatzResidualBase0Rank0Phase103.excluded_mod64 hit
  omega

end CollatzResidualBase0Rank0K1Q0
