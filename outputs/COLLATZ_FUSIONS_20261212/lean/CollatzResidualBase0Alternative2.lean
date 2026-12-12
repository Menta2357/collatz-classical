import CollatzResidualBase0Gap7
import Base0Reserve14Alternative2

namespace CollatzResidualBase0Alternative2

open CollatzCharacterBridge.CoberturaInverted Base0Regional574 VecinosResiduals
open Base0Reserve14Alternative2 (q)

def Alternative2 (i : Nat) : Prop :=
  ∃ u : Nat, i = w (Base0Reserve14Gap7.t (2+2^27*u))

def Covered0 (i : Nat) : Prop :=
  CollatzResidualBase0Gap7.Covered0 i ∨ Alternative2 i

def Remaining0 : Prop :=
  ∀ i, LowRank i → Eligible0 i → ¬ Covered0 i → Transfer i

theorem residual_iff :
    Remaining0 ↔
      ∀ i, LowRank i → Eligible0 i → ¬ CollatzResidualBase0Gap7.Covered0 i →
        ¬ Alternative2 i → Transfer i := by
  constructor
  · intro h i rank eligible old alt
    exact h i rank eligible (fun c => c.elim old alt)
  · intro h i rank eligible outside
    exact h i rank eligible (fun c => outside (Or.inl c)) (fun c => outside (Or.inr c))

private theorem parameter (u : Nat) : q (8*u)=2+2^27*u := by
  unfold q
  omega

theorem disjoint_gap7 {i : Nat} (alt : Alternative2 i) :
    ¬ CollatzResidualBase0Gap7.Gap7 i := by
  obtain ⟨u,rfl⟩ := alt
  rintro ⟨j,eq,h⟩
  have same : j=q (8*u) := by
    rw [parameter]
    unfold w Base0Reserve14Gap7.t at eq
    omega
  subst j
  exact Base0Reserve14Alternative2.outside (8*u) h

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
    · rcases covered with (old | ⟨j,rfl,h⟩) | ⟨u,rfl⟩
      · exact previous old ih
      · exact Base0Reserve14Gap7.transfer_of_resolves j ih h
      · rw [← parameter u] at ih ⊢
        exact Base0Reserve14Alternative2.transfer_two u ih
    · exact remaining i rank eligible covered

theorem remaining_iff : CollatzResidualBase0Gap7.Remaining0 ↔ Remaining0 := by
  constructor
  · intro old i rank eligible outside
    exact old i rank eligible (fun c => outside (Or.inl c))
  · intro rest i rank eligible _
    exact restore rest i rank eligible

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ (Remaining0 ∧ CollatzResidualP2H0.Remaining65) :=
  CollatzResidualBase0Gap7.convergence_iff_remaining.trans (and_congr remaining_iff Iff.rfl)

end CollatzResidualBase0Alternative2
