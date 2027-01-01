import Base0SeventyThree

namespace CollatzResidualBase0Three70

open CollatzCharacterBridge.CoberturaInverted
open Base0SeventyThree

def Remaining0 : Prop := Base0SeventyThree.Outside70

theorem families_disjoint (t u : Nat) :
    A t ≠ B u ∧ A t ≠ D u ∧ B t ≠ D u := by
  unfold A B D
  omega

theorem restore (rem : Remaining0) : CollatzResidualBase0Six84.Remaining0 := by
  intro i low eligible outside no15 noDirect noNexo noMonks noSix no84
  by_cases hit : Excluded i
  · rcases hit with ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact transferA t
    · exact transferB rem t
    · exact transferD rem t
  · exact rem i low eligible outside no15 noDirect noNexo noMonks noSix no84 hit

theorem remaining_iff : CollatzResidualBase0Six84.Remaining0 ↔ Remaining0 := by
  constructor
  · intro old i low eligible outside no15 noDirect noNexo noMonks noSix no84 _
    exact old i low eligible outside no15 noDirect noNexo noMonks noSix no84
  · exact restore

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Six84.convergence_iff_remaining.trans remaining_iff

theorem convergence_iff_outside70 :
    (∀ n : Nat, 0 < n → Converges n) ↔ Base0SeventyThree.Outside70 :=
  convergence_iff_remaining

end CollatzResidualBase0Three70
