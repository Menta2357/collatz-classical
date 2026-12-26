import Forward1175V146Delta
import Shadow1175DifferenceFour

namespace Forward1175PointDelta
open CentralBridge CollatzCharacterBridge.CoberturaInverted

def Added (i : Nat) : Prop := i = 49448809036951
def Updated (i : Nat) : Prop := Forward1175V146Delta.Updated i ∨ Added i
def RemainingCandidateLocal : Prop := Rest Updated

theorem fresh : LiveNow 49448809036951 ∧ ¬Forward1175V146Delta.Updated 49448809036951 :=
  Forward1175V146Delta.reserved

theorem paid (i : Nat) (added : Added i) : Transfer i := by
  change i = 49448809036951 at added
  rw [added]
  exact Shadow1175DifferenceFour.point

theorem restore (rem : RemainingCandidateLocal) : Forward1175V146Delta.RemainingCandidateLocal := by
  intro i live prior
  by_cases hit : Added i
  · exact paid i hit
  · exact rem i live (fun h => h.elim prior hit)

theorem after_active : Forward1175V146Delta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun rem i live out => rem i live (fun old => out (.inl old)), restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ RemainingCandidateLocal :=
  Forward1175V146Delta.convergence_iff_remaining.trans after_active

theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬Forward1175V146Delta.Updated i ∧ Updated i) ↔ i = 49448809036951 := by
  constructor
  · rintro ⟨_, out, old | hit⟩
    · exact (out old).elim
    · exact hit
  · rintro rfl
    exact ⟨fresh.1, fresh.2, .inr rfl⟩

theorem witness :
    LiveNow 49448809036951 ∧ ¬Forward1175V146Delta.Updated 49448809036951 ∧ Updated 49448809036951 :=
  (exact_delta_after_active _).mpr rfl
end Forward1175PointDelta
