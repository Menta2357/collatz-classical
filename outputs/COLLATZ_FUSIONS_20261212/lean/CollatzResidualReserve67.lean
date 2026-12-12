import CollatzResidualEleven
import Base0Reserve67

namespace CollatzResidualReserve67

open CollatzCharacterBridge.CoberturaInverted Base0Regional574 VecinosResiduals

def Covered0 (i : Nat) : Prop :=
  CollatzExceptionsResidual.Covered i ∨ ∃ j, i = w (Base0Reserve67.t j)

def Remaining0 : Prop := ∀ i, LowRank i → Eligible0 i → ¬ Covered0 i → Transfer i

theorem restore (remaining : Remaining0) : LowResidual0 := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro rank eligible
    by_cases covered : Covered0 i
    · rcases covered with old | ⟨j, rfl⟩
      · obtain ⟨t, h, d, rfl, phase, lo, hi, entry, odd, guard⟩ := old
        rcases guard with admitted | exception
        · exact Base0Orders10To12.edge t h d phase lo hi entry odd admitted ih
        · exact Base0TwoExceptions.edge t h d phase lo hi entry odd ih exception
      · exact Base0Reserve67.transfer j ih
    · exact remaining i rank eligible covered

theorem remaining_iff : CollatzExceptionsResidual.Remaining0 ↔ Remaining0 := by
  constructor
  · intro remaining i rank eligible _
    exact CollatzExceptionsResidual.restore remaining i rank eligible
  · intro remaining i rank eligible _
    exact restore remaining i rank eligible

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ (Remaining0 ∧ CollatzResidualEleven.Remaining65) :=
  CollatzResidualEleven.convergence_iff_remaining.trans (and_congr remaining_iff Iff.rfl)

end CollatzResidualReserve67
