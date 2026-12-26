import Forward1175NeighborDelta
import Shadow1175Terminal1607V3

namespace Forward1175T24Delta
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open Forward1175ThreeDelta (a)

def u (t : Nat) : Nat := 19 + 256*t
def Added (i : Nat) : Prop := ∃ t : Nat, t % 256 = 24 ∧ i = a (u t)
def Updated (i : Nat) : Prop := Forward1175NeighborDelta.Updated i ∨ Added i
def RemainingCandidateLocal : Prop := Rest Updated

theorem fresh (t : Nat) : LiveNow (a (u t)) ∧ ¬Forward1175NeighborDelta.Updated (a (u t)) := by
  obtain ⟨live, prior⟩ := Forward1175ThreeDelta.fresh (u t)
  refine ⟨live, ?_⟩
  rintro ((old | selected) | neighbor)
  · exact prior old
  · obtain ⟨v, h, eq⟩ := selected
    have same : v = u t := by unfold a at eq; omega
    subst v
    unfold u at h
    rcases h with first | second | third <;> omega
  · exact Forward1175NeighborDelta.reserved (u t) (by unfold u; omega) neighbor

theorem reserved (t : Nat) (h : t % 65536 = 0) :
    LiveNow (a (u t)) ∧ ¬Updated (a (u t)) := by
  refine ⟨(fresh t).1, ?_⟩
  rintro (old | ⟨v, chosen, eq⟩)
  · exact (fresh t).2 old
  · have same : v = t := by unfold a u at eq; omega
    omega

theorem paid (i : Nat) (added : Added i) : Transfer i := by
  obtain ⟨t, h, rfl⟩ := added
  have eq : t = 24 + 256*(t/256) := by omega
  unfold a u
  rw [eq]
  exact Shadow1175Terminal1607V3.original _ (Shadow1175Terminal1607V3.sample (t/256))

theorem restore (rem : RemainingCandidateLocal) : Forward1175NeighborDelta.RemainingCandidateLocal := by
  intro i live prior
  by_cases hit : Added i
  · exact paid i hit
  · exact rem i live (fun h => h.elim prior hit)

theorem after_active : Forward1175NeighborDelta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun rem i live out => rem i live (fun old => out (.inl old)), restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ RemainingCandidateLocal :=
  Forward1175NeighborDelta.convergence_iff_remaining.trans after_active

theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬Forward1175NeighborDelta.Updated i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_, out, old | hit⟩
    · exact (out old).elim
    · exact hit
  · rintro ⟨t, chosen, rfl⟩
    exact ⟨(fresh t).1, (fresh t).2, .inr ⟨t, chosen, rfl⟩⟩

theorem witness24 : LiveNow 15456470383623319 ∧
    ¬Forward1175NeighborDelta.Updated 15456470383623319 ∧ Updated 15456470383623319 :=
  (exact_delta_after_active _).mpr ⟨24, by decide, rfl⟩
end Forward1175T24Delta
