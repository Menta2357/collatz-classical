import CollatzResidualK2R26
import Base0TwoSources32769

namespace CollatzResidualBase0TwoSources

open CollatzCharacterBridge.CoberturaInverted Base0Regional574 VecinosResiduals

/-- Exactly the historical progression supplied by the two-source certificate. -/
def TwoSources (i : Nat) : Prop :=
  ∃ j : Nat, i=w (Base0TwoSources32769.t j)

def Covered0 (i : Nat) : Prop :=
  CollatzResidualShadow32.Covered0 i ∨ TwoSources i

def Remaining0 : Prop :=
  ∀ i, LowRank i → Eligible0 i → ¬Covered0 i → Transfer i

theorem two_sources_of_parameter (j : Nat) :
    TwoSources (w (3761656942188+2^100*j)) := by
  exact ⟨j,rfl⟩

/-- Every producer is consumed with the induction hypothesis below the same original index. -/
theorem restore (remaining : Remaining0) : LowResidual0 := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro rank eligible
    by_cases covered : Covered0 i
    · rcases covered with old | ⟨j,rfl⟩
      · rcases old with earlier | ⟨j,rfl⟩
        · rcases earlier with reserve | ⟨f,a,t,d,rfl,phase,entry,odd,pivot⟩
          · rcases reserve with oldest | ⟨j,rfl⟩
            · obtain ⟨t,h,d,rfl,phase,lo,hi,entry,odd,guard⟩ := oldest
              rcases guard with admitted | exception
              · exact Base0Orders10To12.edge t h d phase lo hi entry odd admitted ih
              · exact Base0TwoExceptions.edge t h d phase lo hi entry odd ih exception
            · exact Base0Reserve67.transfer j ih
          · exact Base0FirstRupture.edge f a t d phase entry odd pivot ih
        · exact Base0Shadow32.transfer j (fun k hk rk ek => ih k hk rk ek)
      · exact Base0TwoSources32769.transfer j (fun k hk rk ek => ih k hk rk ek)
    · exact remaining i rank eligible covered

theorem remaining_iff : CollatzResidualShadow32.Remaining0 ↔ Remaining0 := by
  constructor
  · intro old i rank eligible uncovered
    exact old i rank eligible (fun earlier => uncovered (Or.inl earlier))
  · intro new i rank eligible _
    exact restore new i rank eligible

/-- The complete Base65 residual of the previous equivalence is preserved literally. -/
theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔
      (Remaining0 ∧ CollatzResidualK2R26.Remaining65) :=
  CollatzResidualK2R26.convergence_iff_remaining.trans
    (and_congr remaining_iff Iff.rfl)

end CollatzResidualBase0TwoSources
