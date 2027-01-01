import CollatzResidualBase0Seven
import Base0Reserve13Complete

namespace CollatzResidualBase0Reserve13

open CollatzCharacterBridge.CoberturaInverted Base0Regional574 VecinosResiduals
open Base0SevenReserve

/-- Full historical reserve-13 producer at the original index. -/
def Reserve13 (i : Nat) : Prop :=
  ∃ t h p d e : Nat, i = w t ∧ (h = 10 ∨ h = 11 ∨ h = 12) ∧
    (p = 1 ∨ p = 3) ∧ Historical t h p d e

def LastClass (i : Nat) : Prop :=
  ∃ j : Nat, i = w (162802284 + 2^29 * j)

private theorem from_residue {t modulus residue h p : Nat}
    (same : t % modulus = residue) (hr : h = 10 ∨ h = 11 ∨ h = 12)
    (pr : p = 1 ∨ p = 3)
    (producer : ∀ j, ∃ d e, Historical (residue + modulus * j) h p d e) :
    Reserve13 (w t) := by
  obtain ⟨d, e, guard⟩ := producer (t / modulus)
  rw [← same, Nat.mod_add_div] at guard
  exact ⟨t, h, p, d, e, rfl, hr, pr, guard⟩

theorem seven_subsumed {i : Nat} (old : CollatzResidualBase0Seven.Seven i) : Reserve13 i := by
  obtain ⟨t, rfl, residues⟩ := old
  rcases residues with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact from_residue h1 (Or.inl rfl) (Or.inl rfl) (fun j => ⟨_, _, (Family1.producer j).1⟩)
  · exact from_residue h2 (Or.inl rfl) (Or.inr rfl) (fun j => ⟨_, _, (Family2.producer j).1⟩)
  · exact from_residue h3 (Or.inr (Or.inl rfl)) (Or.inr rfl)
      (fun j => ⟨_, _, (Family3.producer j).1⟩)
  · exact from_residue h4 (Or.inr (Or.inr rfl)) (Or.inl rfl)
      (fun j => ⟨_, _, (Family4.producer j).1⟩)
  · exact from_residue h5 (Or.inr (Or.inl rfl)) (Or.inl rfl)
      (fun j => ⟨_, _, (Family5.producer j).1⟩)
  · exact from_residue h6 (Or.inr (Or.inr rfl)) (Or.inr rfl)
      (fun j => ⟨_, _, (Family6.producer j).1⟩)
  · exact from_residue h7 (Or.inr (Or.inl rfl)) (Or.inl rfl)
      (fun j => ⟨_, _, (Family7.producer j).1⟩)

theorem reserve13_iff_seven_or_last (i : Nat) :
    Reserve13 i ↔ CollatzResidualBase0Seven.Seven i ∨ LastClass i := by
  constructor
  · rintro ⟨t, h, p, d, e, rfl, hr, pr, guard⟩
    rcases Base0SevenSelector.classify hr pr guard with seven | ⟨_, hh, hp, phase⟩
    · exact Or.inl ⟨t, rfl, seven⟩
    · subst h
      subst p
      obtain ⟨j, rfl⟩ := Base0SevenSelector.complement.mp ⟨d, e, guard, phase⟩
      exact Or.inr ⟨j, rfl⟩
  · rintro (seven | ⟨j, rfl⟩)
    · exact seven_subsumed seven
    · obtain ⟨d, e, guard, _⟩ := Base0SevenSelector.complement.mpr ⟨j, rfl⟩
      exact ⟨_, 12, 3, d, e, rfl, Or.inr (Or.inr rfl), Or.inr rfl, guard⟩

def Covered0 (i : Nat) : Prop :=
  CollatzResidualShadow32.Covered0 i ∨ Reserve13 i

theorem covered_iff_previous_or_last (i : Nat) :
    Covered0 i ↔ CollatzResidualBase0Seven.Covered0 i ∨ LastClass i := by
  change (CollatzResidualShadow32.Covered0 i ∨ Reserve13 i) ↔
    (CollatzResidualShadow32.Covered0 i ∨ CollatzResidualBase0Seven.Seven i) ∨ LastClass i
  rw [reserve13_iff_seven_or_last, or_assoc]

def Remaining0 : Prop :=
  ∀ i, LowRank i → Eligible0 i → ¬Covered0 i → Transfer i

theorem restore (remaining : Remaining0) : LowResidual0 := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro rank eligible
    by_cases covered : Covered0 i
    · rcases covered with early | ⟨t, h, p, d, e, rfl, hr, pr, guard⟩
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
    · exact remaining i rank eligible covered

theorem remaining_iff : CollatzResidualBase0Seven.Remaining0 ↔ Remaining0 := by
  constructor
  · intro old i rank eligible uncovered
    exact old i rank eligible (fun earlier =>
      uncovered ((covered_iff_previous_or_last i).mpr (Or.inl earlier)))
  · intro new i rank eligible _
    exact restore new i rank eligible

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔
      (Remaining0 ∧ CollatzResidualK2R26.Remaining65) :=
  CollatzResidualBase0Seven.convergence_iff_remaining.trans
    (and_congr remaining_iff Iff.rfl)

end CollatzResidualBase0Reserve13
