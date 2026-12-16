import CollatzResidualReserve67
import Base0FirstRupture

namespace CollatzResidualFirstRupture

open CollatzCharacterBridge.CoberturaInverted Base0Regional574 VecinosResiduals
open Base0Orders10To12 (pivotIndex)

/-- The first-rupture certificate applies at the original index, with its local induction. -/
def FirstRupture (index : Nat) : Prop :=
  ∃ (f : Base0FirstRupture.Phase) (a t d : Nat),
    index = w t ∧ t % 1024 = 620 ∧ B t + 1 = 2^10 * d ∧ d % 2 = 1 ∧
      pivotIndex 10 d = Base0FirstRupture.v f a

theorem first_rupture_of_parameter (f : Base0FirstRupture.Phase) (j : Nat) :
    FirstRupture (w (Base0FirstRupture.t f j)) := by
  obtain ⟨phase, entry, odd, _, pivot, _⟩ := Base0FirstRupture.producer f j
  exact ⟨f, Base0FirstRupture.iAt f j, Base0FirstRupture.t f j,
    Base0FirstRupture.d f j, rfl, phase, entry, odd, pivot⟩

def Covered0 (i : Nat) : Prop := CollatzResidualReserve67.Covered0 i ∨ FirstRupture i

def Remaining0 : Prop := ∀ i, LowRank i → Eligible0 i → ¬ Covered0 i → Transfer i

theorem restore (remaining : Remaining0) : LowResidual0 := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro rank eligible
    by_cases covered : Covered0 i
    · rcases covered with (old | ⟨j, rfl⟩) | ⟨f, a, t, d, rfl, phase, entry, odd, pivot⟩
      · obtain ⟨t, h, d, rfl, phase, lo, hi, entry, odd, guard⟩ := old
        rcases guard with admitted | exception
        · exact Base0Orders10To12.edge t h d phase lo hi entry odd admitted ih
        · exact Base0TwoExceptions.edge t h d phase lo hi entry odd ih exception
      · exact Base0Reserve67.transfer j ih
      · exact Base0FirstRupture.edge f a t d phase entry odd pivot ih
    · exact remaining i rank eligible covered

theorem remaining_iff : CollatzResidualReserve67.Remaining0 ↔ Remaining0 := by
  constructor
  · intro remaining i rank eligible _
    exact CollatzResidualReserve67.restore remaining i rank eligible
  · intro remaining i rank eligible _
    exact restore remaining i rank eligible

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ (Remaining0 ∧ CollatzResidualEleven.Remaining65) :=
  CollatzResidualReserve67.convergence_iff_remaining.trans (and_congr remaining_iff Iff.rfl)

end CollatzResidualFirstRupture
