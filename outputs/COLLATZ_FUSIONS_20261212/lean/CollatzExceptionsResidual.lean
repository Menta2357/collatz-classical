import CollatzResidualEight
import Base0TwoExceptions

namespace CollatzExceptionsResidual

open CollatzCharacterBridge.CoberturaInverted
open Base0Regional574 VecinosResiduals
open Base0Orders10To12 (pivotIndex Admitted)

def ExceptionGuard (h d : Nat) : Prop :=
  (∃ k e, k ≤ 10 ∧ e % 2 = 1 ∧ pivotIndex h d = VecinosRank.index k e ∧
    Base0TwoExceptions.highG k e % 16384 = 2431) ∨
  (∃ e, pivotIndex h d + 1 = 8192 * e ∧ e % 512 = 319)

def Covered (i : Nat) : Prop :=
  ∃ t h d, i = w t ∧ t % 1024 = 620 ∧ 10 ≤ h ∧ h ≤ 12 ∧
    B t + 1 = 2^h * d ∧ d % 2 = 1 ∧ (Admitted h d ∨ ExceptionGuard h d)

def Remaining0 : Prop := ∀ i, LowRank i → Eligible0 i → ¬Covered i → Transfer i

theorem restore (remaining : Remaining0) : LowResidual0 := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro rank eligible
    by_cases covered : Covered i
    · obtain ⟨t, h, d, rfl, phase, lo, hi, entry, odd, guard⟩ := covered
      rcases guard with admitted | exception
      · exact Base0Orders10To12.edge t h d phase lo hi entry odd admitted ih
      · exact Base0TwoExceptions.edge t h d phase lo hi entry odd ih exception
    · exact remaining i rank eligible covered

theorem remaining_iff : Base0Orders10To12.Remaining0 ↔ Remaining0 := by
  constructor
  · intro remaining i rank eligible _
    exact Base0Orders10To12.restore remaining i rank eligible
  · intro remaining i rank eligible _
    exact restore remaining i rank eligible

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ (Remaining0 ∧ CollatzResidualEight.Remaining65) :=
  CollatzResidualEight.convergence_iff_remaining.trans (and_congr remaining_iff Iff.rfl)

end CollatzExceptionsResidual
