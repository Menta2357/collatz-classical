import BurdaAdjacentEvenDelta
import Nine1175H8

namespace Nine1175H8Delta
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open Forward1175V146Delta (index)
open Shadow1175InverseNineV2 (w)

def origin (t : Nat) := index (8*w (Nine1175H8.k t))
def Added (i : Nat) : Prop := ∃ t : Nat, i = origin t
def Updated (i : Nat) := BurdaAdjacentEvenDelta.Updated i ∨ Added i
def RemainingCandidateLocal := Rest Updated

theorem fresh (t : Nat) : LiveNow (origin t) ∧ ¬BurdaAdjacentEvenDelta.Updated (origin t) := by
  obtain ⟨_, noNine, noFour⟩ := Nine1175H8.cylinder t
  obtain ⟨live, prior⟩ := Forward1175InverseNineDelta.fresh (Nine1175H8.k t) noFour
  refine ⟨live, ?_⟩
  rintro ((old | nine) | even)
  · exact prior old
  · obtain ⟨k, hit, _, eq⟩ := nine
    have same : Nine1175H8.k t = k := by
      unfold origin index Forward1175ThreeDelta.a Forward1175T24Delta.u w at eq
      omega
    subst k
    rcases hit with zero | hit
    · unfold Nine1175H8.k at zero
      omega
    · exact noNine hit
  · apply (ShadowBurdaAdjacentEvenV2.net _ even).2.2.2.2.2.1
    exact Forward1175ThreeDelta.phase _

theorem paid (i : Nat) (added : Added i) : Transfer i := by
  obtain ⟨t,rfl⟩ := added
  exact (Nine1175H8.cylinder t).1

theorem restore (rem : RemainingCandidateLocal) : BurdaAdjacentEvenDelta.RemainingCandidateLocal := by
  intro i l o
  by_cases h : Added i
  · exact paid i h
  · exact rem i l (fun hit => hit.elim o h)

theorem after_active : BurdaAdjacentEvenDelta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun rem i l o => rem i l (fun h => o (.inl h)),restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ RemainingCandidateLocal :=
  BurdaAdjacentEvenDelta.convergence_iff_remaining.trans after_active


theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬BurdaAdjacentEvenDelta.Updated i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_,out,old|hit⟩
    · exact (out old).elim
    · exact hit
  · rintro ⟨t,rfl⟩
    exact ⟨(fresh t).1,(fresh t).2,.inr ⟨t,rfl⟩⟩

theorem witness : LiveNow (origin 0) ∧ ¬BurdaAdjacentEvenDelta.Updated (origin 0) ∧ Updated (origin 0) :=
  (exact_delta_after_active _).mpr ⟨0,rfl⟩
end Nine1175H8Delta
