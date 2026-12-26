import Forward1175PointDelta
import Shadow1175DifferenceFourProgression

namespace Forward1175V80Delta
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open Forward1175V146Delta (index)

def Added (i : Nat) : Prop := ∃ v : Nat, v % 131072 = 80 ∧ i = index v
def Updated (i : Nat) : Prop := Forward1175PointDelta.Updated i ∨ Added i
def RemainingCandidateLocal : Prop := Rest Updated

private theorem index_injective {v w : Nat} (h : index v = index w) : v = w := by
  unfold index Forward1175ThreeDelta.a Forward1175T24Delta.u at h
  omega

theorem separate_from_point (v : Nat) (chosen : v % 131072 = 80) :
    ¬Forward1175PointDelta.Added (index v) := by
  intro hit
  change index v = index 0 at hit
  have zero := index_injective hit
  omega

theorem separate_from_v146 (v : Nat) (chosen : v % 131072 = 80) :
    ¬Forward1175V146Delta.Added (index v) := by
  rintro ⟨w, hw, eq⟩
  have same := index_injective eq
  omega

theorem fresh (v : Nat) (chosen : v % 131072 = 80) :
    LiveNow (index v) ∧ ¬Forward1175PointDelta.Updated (index v) := by
  obtain ⟨live, prior⟩ := Forward1175V146Delta.fresh v
  refine ⟨live, ?_⟩
  rintro ((old | v146) | point)
  · exact prior old
  · exact separate_from_v146 v chosen v146
  · exact separate_from_point v chosen point

theorem paid (i : Nat) (added : Added i) : Transfer i := by
  obtain ⟨v, h, rfl⟩ := added
  have eq : v = 80 + 131072*(v/131072) := by omega
  rw [eq]
  exact Shadow1175DifferenceFourProgression.transfer (v/131072)

theorem restore (rem : RemainingCandidateLocal) : Forward1175PointDelta.RemainingCandidateLocal := by
  intro i live prior
  by_cases hit : Added i
  · exact paid i hit
  · exact rem i live (fun h => h.elim prior hit)

theorem after_active : Forward1175PointDelta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun rem i live out => rem i live (fun old => out (.inl old)), restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ RemainingCandidateLocal :=
  Forward1175PointDelta.convergence_iff_remaining.trans after_active

theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬Forward1175PointDelta.Updated i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_, out, old | hit⟩
    · exact (out old).elim
    · exact hit
  · rintro ⟨v, chosen, rfl⟩
    exact ⟨(fresh v chosen).1, (fresh v chosen).2, .inr ⟨v, chosen, rfl⟩⟩

theorem witness80 : LiveNow 3365715269155783081111 ∧
    ¬Forward1175PointDelta.Updated 3365715269155783081111 ∧ Updated 3365715269155783081111 :=
  (exact_delta_after_active _).mpr ⟨80, by decide, rfl⟩
end Forward1175V80Delta
