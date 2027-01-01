import CollatzResidualBase0Long
import Base0SevenSelector

namespace CollatzResidualBase0Seven

open CollatzCharacterBridge.CoberturaInverted Base0Regional574 VecinosResiduals

def Seven (i : Nat) : Prop :=
  ∃ t : Nat, i = w t ∧ Base0SevenSelector.Covered t

theorem long_subsumed {i : Nat} (old : CollatzResidualBase0Long.Long i) : Seven i := by
  obtain ⟨t, h, p, d, e, index, hr, pr, entry, reserve, odd, phase, pivot, eOdd, long⟩ :=
    (CollatzResidualBase0Long.long_iff_guard i).mp old
  have historical : Base0SevenReserve.Historical t h p d e :=
    ⟨entry, reserve, odd, phase, pivot, eOdd⟩
  rcases Base0SevenSelector.classify hr pr historical with covered | ⟨_, _, _, short⟩
  · exact ⟨t, index, covered⟩
  · have one : (3^12 * e) % 4 = 1 := by
      rw [← Nat.mod_mod_of_dvd (3^12 * e) (by decide : 4 ∣ 64), long] <;> decide
    omega

def Covered0 (i : Nat) : Prop :=
  CollatzResidualShadow32.Covered0 i ∨ Seven i

theorem covered_iff_previous_or_seven (i : Nat) :
    Covered0 i ↔ CollatzResidualBase0Long.Covered0 i ∨ Seven i := by
  constructor
  · rintro (early | seven)
    · exact Or.inl (Or.inl early)
    · exact Or.inr seven
  · rintro ((early | long) | seven)
    · exact Or.inl early
    · exact Or.inr (long_subsumed long)
    · exact Or.inr seven

/-- Inside the historical guard, the selector's omitted class is exactly this progression. -/
theorem historical_complement {t h p d e : Nat}
    (hr : h = 10 ∨ h = 11 ∨ h = 12) (pr : p = 1 ∨ p = 3)
    (guard : Base0SevenReserve.Historical t h p d e) :
    (¬ Base0SevenSelector.Covered t) ↔ ∃ j : Nat, t = 162802284 + 2^29 * j := by
  constructor
  · intro missing
    obtain ⟨_, hh, hp, short⟩ := (Base0SevenSelector.classify hr pr guard).resolve_left missing
    subst h
    subst p
    exact Base0SevenSelector.complement.mp ⟨d, e, guard, short⟩
  · rintro ⟨j, rfl⟩
    apply Base0SevenSelector.disjoint
    change (162802284 + 536870912 * j) % 536870912 = 162802284
    rw [Nat.add_mul_mod_self_left] <;> decide

theorem historical_remaining {t h p d e : Nat}
    (hr : h = 10 ∨ h = 11 ∨ h = 12) (pr : p = 1 ∨ p = 3)
    (guard : Base0SevenReserve.Historical t h p d e) (missing : ¬ Covered0 (w t)) :
    ∃ j : Nat, t = 162802284 + 2^29 * j :=
  (historical_complement hr pr guard).mp (fun covered => missing (Or.inr ⟨t, rfl, covered⟩))

def Remaining0 : Prop :=
  ∀ i, LowRank i → Eligible0 i → ¬Covered0 i → Transfer i

theorem restore (remaining : Remaining0) : LowResidual0 := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro rank eligible
    by_cases covered : Covered0 i
    · rcases covered with early | ⟨t, rfl, seven⟩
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
      · exact Base0SevenSelector.transfer seven ih
    · exact remaining i rank eligible covered

theorem remaining_iff : CollatzResidualBase0Long.Remaining0 ↔ Remaining0 := by
  constructor
  · intro old i rank eligible uncovered
    exact old i rank eligible (fun earlier =>
      uncovered ((covered_iff_previous_or_seven i).mpr (Or.inl earlier)))
  · intro new i rank eligible _
    exact restore new i rank eligible

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔
      (Remaining0 ∧ CollatzResidualK2R26.Remaining65) :=
  CollatzResidualBase0Long.convergence_iff_remaining.trans
    (and_congr remaining_iff Iff.rfl)

end CollatzResidualBase0Seven
