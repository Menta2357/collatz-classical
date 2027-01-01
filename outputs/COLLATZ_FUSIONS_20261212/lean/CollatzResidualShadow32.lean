import CollatzResidualFirstRupture
import Base0Shadow32

namespace CollatzResidualShadow32

open CollatzCharacterBridge.CoberturaInverted
open Base0Regional574 VecinosResiduals

/-- Exactly the historical cylinder certified by Base0Shadow32. -/
def Shadow32 (i : Nat) : Prop :=
  ∃ j : Nat, i = w (Base0Shadow32.t j)

def Covered0 (i : Nat) : Prop :=
  CollatzResidualFirstRupture.Covered0 i ∨ Shadow32 i

def Remaining0 : Prop :=
  ∀ i, LowRank i → Eligible0 i → ¬ Covered0 i → Transfer i

theorem shadow32_of_parameter (j : Nat) : Shadow32 (w (Base0Shadow32.t j)) :=
  ⟨j, rfl⟩

/-- The new branch consumes exactly the local induction at its original index. -/
theorem restore (remaining : Remaining0) : LowResidual0 := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro rank eligible
    by_cases covered : Covered0 i
    · rcases covered with old | ⟨j, rfl⟩
      · rcases old with (reserve | ⟨f, a, t, d, rfl, phase, entry, odd, pivot⟩)
        · rcases reserve with (earlier | ⟨j, rfl⟩)
          · obtain ⟨t, h, d, rfl, phase, lo, hi, entry, odd, guard⟩ := earlier
            rcases guard with admitted | exception
            · exact Base0Orders10To12.edge t h d phase lo hi entry odd admitted ih
            · exact Base0TwoExceptions.edge t h d phase lo hi entry odd ih exception
          · exact Base0Reserve67.transfer j ih
        · exact Base0FirstRupture.edge f a t d phase entry odd pivot ih
      · exact Base0Shadow32.transfer j (fun k hk rk ek => ih k hk rk ek)
    · exact remaining i rank eligible covered

theorem remaining_iff : CollatzResidualFirstRupture.Remaining0 ↔ Remaining0 := by
  constructor
  · intro old i rank eligible uncovered
    exact old i rank eligible (fun earlier => uncovered (Or.inl earlier))
  · intro new i rank eligible _
    exact restore new i rank eligible

/-- All eleven Base65 exclusions are inherited unchanged. -/
theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔
      (Remaining0 ∧ CollatzResidualEleven.Remaining65) :=
  CollatzResidualFirstRupture.convergence_iff_remaining.trans
    (and_congr remaining_iff Iff.rfl)

end CollatzResidualShadow32
