import CollatzResidualBase0TwoSources
import Base0L14Selector

namespace CollatzResidualBase0L14

open CollatzCharacterBridge.CoberturaInverted Base0Regional574 VecinosResiduals
open Base0L14Selector (Phase height sign modulus representative)

/-- The six certified congruences for the historical Base0 length-14 producer. -/
def L14 (i : Nat) : Prop :=
  ∃ (t : Nat) (phase : Phase), i = w t ∧ t % modulus phase = representative phase

theorem l14_iff_guard (i : Nat) :
    L14 i ↔ ∃ t h p d e, i = w t ∧ (h = 10 ∨ h = 11 ∨ h = 12) ∧
      (p = 1 ∨ p = 3) ∧ Base0L14Phases.Guard t h p d e := by
  constructor
  · rintro ⟨t, phase, index, residue⟩
    obtain ⟨d, e, guard⟩ := (Base0L14Selector.coverage phase t).mpr residue
    have hr : height phase = 10 ∨ height phase = 11 ∨ height phase = 12 := by
      cases phase <;> decide
    have pr : sign phase = 1 ∨ sign phase = 3 := by
      cases phase <;> decide
    exact ⟨t, height phase, sign phase, d, e, index, hr, pr, guard⟩
  · rintro ⟨t, h, p, d, e, index, hr, pr, guard⟩
    obtain ⟨phase, _, _, residue, _⟩ := Base0L14Selector.selector hr pr guard
    exact ⟨t, phase, index, residue⟩

def Covered0 (i : Nat) : Prop :=
  CollatzResidualBase0TwoSources.Covered0 i ∨ L14 i

def Remaining0 : Prop :=
  ∀ i, LowRank i → Eligible0 i → ¬Covered0 i → Transfer i

/-- All handlers consume only the induction hypotheses below the original index. -/
theorem restore (remaining : Remaining0) : LowResidual0 := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro rank eligible
    by_cases covered : Covered0 i
    · rcases covered with old | ⟨t, phase, rfl, residue⟩
      · rcases old with earlier | ⟨j, rfl⟩
        · rcases earlier with rupture | ⟨j, rfl⟩
          · rcases rupture with reserve | ⟨f, a, t, d, rfl, phase, entry, odd, pivot⟩
            · rcases reserve with oldest | ⟨j, rfl⟩
              · obtain ⟨t, h, d, rfl, phase, lo, hi, entry, odd, guard⟩ := oldest
                rcases guard with admitted | exception
                · exact Base0Orders10To12.edge t h d phase lo hi entry odd admitted ih
                · exact Base0TwoExceptions.edge t h d phase lo hi entry odd ih exception
              · exact Base0Reserve67.transfer j ih
            · exact Base0FirstRupture.edge f a t d phase entry odd pivot ih
          · exact Base0Shadow32.transfer j (fun k hk rk ek => ih k hk rk ek)
        · exact Base0TwoSources32769.transfer j (fun k hk rk ek => ih k hk rk ek)
      · obtain ⟨d, e, guard⟩ := (Base0L14Selector.coverage phase t).mpr residue
        exact Base0L14Selector.transferPhase phase guard ih
    · exact remaining i rank eligible covered

theorem remaining_iff : CollatzResidualBase0TwoSources.Remaining0 ↔ Remaining0 := by
  constructor
  · intro old i rank eligible uncovered
    exact old i rank eligible (fun earlier => uncovered (Or.inl earlier))
  · intro new i rank eligible _
    exact restore new i rank eligible

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔
      (Remaining0 ∧ CollatzResidualK2R26.Remaining65) :=
  CollatzResidualBase0TwoSources.convergence_iff_remaining.trans
    (and_congr remaining_iff Iff.rfl)

end CollatzResidualBase0L14
