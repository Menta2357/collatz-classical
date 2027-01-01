import CollatzResidualBase0L14
import Base0LongSelector

namespace CollatzResidualBase0Long

open CollatzCharacterBridge.CoberturaInverted Base0Regional574 VecinosResiduals
open Base0L14Selector (Phase height sign)
open Base0LongSelector (modulus representative)

/-- Length at least six for the historical Base0 producer, in its six phases. -/
def Long (i : Nat) : Prop :=
  ∃ (t : Nat) (phase : Phase), i = w t ∧ t % modulus phase = representative phase

theorem long_iff_guard (i : Nat) :
    Long i ↔ ∃ t h p d e, i = w t ∧ (h = 10 ∨ h = 11 ∨ h = 12) ∧
      (p = 1 ∨ p = 3) ∧ Base0LongGuardCheck.Guard t h p d e := by
  constructor
  · rintro ⟨t, phase, index, residue⟩
    obtain ⟨d, e, guard⟩ := (Base0LongSelector.coverage phase t).mpr residue
    have hr : height phase = 10 ∨ height phase = 11 ∨ height phase = 12 := by
      cases phase <;> decide
    have pr : sign phase = 1 ∨ sign phase = 3 := by
      cases phase <;> decide
    exact ⟨t, height phase, sign phase, d, e, index, hr, pr, guard⟩
  · rintro ⟨t, h, p, d, e, index, hr, pr, guard⟩
    obtain ⟨phase, _, _, residue, _⟩ := Base0LongSelector.selector hr pr guard
    exact ⟨t, phase, index, residue⟩

theorem l14_subsumed {i : Nat} (old : CollatzResidualBase0L14.L14 i) : Long i := by
  obtain ⟨t, h, p, d, e, index, hr, pr, entry, reserve, odd, phase, pivot, eOdd, exact14⟩ :=
    (CollatzResidualBase0L14.l14_iff_guard i).mp old
  have long : (3^12 * e) % 64 = 1 := by
    rw [← Nat.mod_mod_of_dvd (3^12 * e) (by decide : 64 ∣ 32768), exact14] <;> decide
  exact (long_iff_guard i).mpr
    ⟨t, h, p, d, e, index, hr, pr, entry, reserve, odd, phase, pivot, eOdd, long⟩

theorem two_sources_subsumed {i : Nat}
    (old : CollatzResidualBase0TwoSources.TwoSources i) : Long i := by
  obtain ⟨j, rfl⟩ := old
  obtain ⟨entry, reserve, odd, phase, pivot, vBook, eOdd, exact15⟩ :=
    Base0TwoSources32769.producer j
  have long : (3^12 * Base0TwoSources32769.e j) % 64 = 1 := by
    rw [← Nat.mod_mod_of_dvd (3^12 * Base0TwoSources32769.e j) (by decide : 64 ∣ 65536),
      exact15] <;> decide
  exact (long_iff_guard _).mpr
    ⟨_, 10, 3, _, _, rfl, Or.inl rfl, Or.inr rfl,
      entry, reserve, odd, phase, by simpa only [pivot] using vBook, eOdd, long⟩

def Covered0 (i : Nat) : Prop :=
  CollatzResidualShadow32.Covered0 i ∨ Long i

theorem covered_iff_previous_or_long (i : Nat) :
    Covered0 i ↔ CollatzResidualBase0L14.Covered0 i ∨ Long i := by
  constructor
  · rintro (early | long)
    · exact Or.inl (Or.inl (Or.inl early))
    · exact Or.inr long
  · rintro (((early | narrow15) | narrow14) | long)
    · exact Or.inl early
    · exact Or.inr (two_sources_subsumed narrow15)
    · exact Or.inr (l14_subsumed narrow14)
    · exact Or.inr long

def Remaining0 : Prop :=
  ∀ i, LowRank i → Eligible0 i → ¬Covered0 i → Transfer i

theorem restore (remaining : Remaining0) : LowResidual0 := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro rank eligible
    by_cases covered : Covered0 i
    · rcases covered with early | ⟨t, phase, rfl, residue⟩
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
      · obtain ⟨d, e, guard⟩ := (Base0LongSelector.coverage phase t).mpr residue
        exact Base0LongSelector.transferPhase phase guard ih
    · exact remaining i rank eligible covered

theorem remaining_iff : CollatzResidualBase0L14.Remaining0 ↔ Remaining0 := by
  constructor
  · intro old i rank eligible uncovered
    exact old i rank eligible (fun earlier =>
      uncovered ((covered_iff_previous_or_long i).mpr (Or.inl earlier)))
  · intro new i rank eligible _
    exact restore new i rank eligible

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔
      (Remaining0 ∧ CollatzResidualK2R26.Remaining65) :=
  CollatzResidualBase0L14.convergence_iff_remaining.trans
    (and_congr remaining_iff Iff.rfl)

end CollatzResidualBase0Long
