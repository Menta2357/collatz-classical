import CollatzResidualBase0Reserve14
import Base0Reserve14Gap7

namespace CollatzResidualBase0Gap7
open CollatzCharacterBridge.CoberturaInverted Base0Regional574 VecinosResiduals

def Gap7 (i : Nat) : Prop :=
  ∃ j : Nat, i = w (Base0Reserve14Gap7.t j) ∧ Base0Reserve14Gap7.Resolves (Base0Reserve14Gap7.A j)

theorem subsumes {i : Nat} (old : CollatzResidualBase0Reserve14.Reserve14 i) : Gap7 i := by
  obtain ⟨j,rfl⟩ := old
  refine ⟨128*j,?_,?_⟩
  · congr 1
    unfold Base0Reserve14Order10.t Base0Reserve14Gap7.t
    omega
  · have h := Base0Reserve14Gap7.Resolves.exit0 (16575293955+7625597484987*j)
    rw [show Base0Reserve14Gap7.A (128*j)=106+128*(16575293955+7625597484987*j) by unfold Base0Reserve14Gap7.A; omega]
    exact h

def Covered0 (i : Nat) : Prop :=
  CollatzResidualBase0Reserve13.Covered0 i ∨ Gap7 i

theorem covered_iff (i : Nat) :
    Covered0 i ↔ CollatzResidualBase0Reserve14.Covered0 i ∨ Gap7 i := by
  constructor
  · rintro (old | gap)
    · exact Or.inl (Or.inl old)
    · exact Or.inr gap
  · rintro ((old | narrow) | gap)
    · exact Or.inl old
    · exact Or.inr (subsumes narrow)
    · exact Or.inr gap

def Remaining0 : Prop :=
  ∀ i, LowRank i → Eligible0 i → ¬ Covered0 i → Transfer i

private theorem previous {i : Nat} (covered : CollatzResidualBase0Reserve13.Covered0 i)
    (ih : ∀ k, k<i → LowRank k → Eligible0 k → Transfer k) : Transfer i := by
  rcases covered with early | ⟨t, h, p, d, e, rfl, hr, pr, guard⟩
  · rcases early with rupture | ⟨j, rfl⟩
    · rcases rupture with reserve | ⟨f, a, t, d, rfl, phase, entry, odd, pivot⟩
      · rcases reserve with oldest | ⟨j, rfl⟩
        · obtain ⟨t, h, d, rfl, phase, lo, hi, entry, odd, guard⟩ := oldest
          rcases guard with admitted | exception
          · exact Base0Orders10To12.edge t h d phase lo hi entry odd admitted ih
          · exact Base0TwoExceptions.edge t h d phase lo hi entry odd ih exception
        · exact Base0Reserve67.transfer j ih
      · exact Base0FirstRupture.edge f a t d phase entry odd pivot ih
    · exact Base0Shadow32.transfer j (fun k hk rk ek => ih k hk rk ek)
  · exact Base0Reserve13Complete.selector hr pr guard ih

theorem restore (remaining : Remaining0) : LowResidual0 := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro rank eligible
    by_cases covered : Covered0 i
    · rcases covered with old | ⟨j, rfl, h⟩
      · exact previous old ih
      · exact Base0Reserve14Gap7.transfer_of_resolves j ih h
    · exact remaining i rank eligible covered

theorem remaining_iff : CollatzResidualBase0Reserve14.Remaining0 ↔ Remaining0 := by
  constructor
  · intro old i rank eligible outside
    exact old i rank eligible (fun covered => outside ((covered_iff i).mpr (Or.inl covered)))
  · intro rest i rank eligible _
    exact restore rest i rank eligible

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ (Remaining0 ∧ CollatzResidualP2H0.Remaining65) :=
  CollatzResidualBase0Reserve14.convergence_iff_remaining.trans (and_congr remaining_iff Iff.rfl)

end CollatzResidualBase0Gap7
