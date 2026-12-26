import BurdaAdjacentDelta
import Shadow1175InverseNineV2

namespace Forward1175InverseNineDelta
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open Forward1175V146Delta (index)
open Shadow1175InverseNineV2 (w Guard)

def Added (i : Nat) : Prop :=
  ∃ k : Nat, (k=0 ∨ Guard k) ∧ ¬Shadow1175DifferenceFourSelectorV2.Guard (w k) ∧
    i=index (8*w k)

def Updated (i : Nat) : Prop := BurdaAdjacentDelta.Updated i ∨ Added i
def RemainingCandidateLocal : Prop := Rest Updated

private theorem index_injective {v u : Nat} (h : index v=index u) : v=u := by
  unfold index Forward1175ThreeDelta.a Forward1175T24Delta.u at h
  omega

theorem fresh (k : Nat) (out : ¬Shadow1175DifferenceFourSelectorV2.Guard (w k)) :
    LiveNow (index (8*w k)) ∧ ¬BurdaAdjacentDelta.Updated (index (8*w k)) := by
  obtain ⟨live, prior⟩ := Forward1175V146Delta.fresh (8*w k)
  refine ⟨live,?_⟩
  rintro ((((((((old|v146)|point)|v80)|selector)|bank)|adaptive)|minus)|adjacent)
  · exact prior old
  · obtain ⟨v,h,eq⟩ := v146
    have same := index_injective eq
    have decomp : v=146+131072*(v/131072) := by omega
    omega
  · change index (8*w k)=index 0 at point
    have hz := index_injective point
    unfold w at hz
    omega
  · obtain ⟨v,h,eq⟩ := v80
    have same := index_injective eq
    have decomp : v=80+131072*(v/131072) := by omega
    apply Shadow1175InverseNineV2.outside80 k
    omega
  · obtain ⟨u,h,_,eq⟩ := selector
    have same : w k=u := by have H := index_injective eq; omega
    rw [←same] at h
    exact out h
  · apply (ShadowBurdaThreeBank.net _ bank).2.2.2.2.2.1
    exact Forward1175ThreeDelta.phase _
  · obtain ⟨u,h,eq⟩ := adaptive
    have same : w k=u := by have H := index_injective eq; omega
    rw [←same] at h
    exact Shadow1175InverseNineV2.outsideAdaptive k h
  · obtain ⟨u,h,_,eq⟩ := minus
    have same : w k=u := by have H := index_injective eq; omega
    rw [←same] at h
    exact Shadow1175InverseNineV2.outsideMinus k h
  · apply (ShadowBurdaAdjacentAdaptiveV3.net _ adjacent).2.2.2.2.2.1
    exact Forward1175ThreeDelta.phase _

theorem paid (i : Nat) (h : Added i) : Transfer i := by
  obtain ⟨k,g,_,rfl⟩ := h
  have eq : index (8*w k)=Shadow1175DifferenceFourSelectorV2.index (w k) := by
    unfold index Forward1175ThreeDelta.a Forward1175T24Delta.u Shadow1175DifferenceFourSelectorV2.index
    omega
  rw [eq]
  rcases g with rfl|g
  · exact Shadow1175InverseNineV2.point
  · exact Shadow1175InverseNineV2.transfer k g

theorem restore (rem : RemainingCandidateLocal) : BurdaAdjacentDelta.RemainingCandidateLocal := by
  intro i l o
  by_cases h : Added i
  · exact paid i h
  · exact rem i l (fun hit => hit.elim o h)

theorem after_active : BurdaAdjacentDelta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun rem i l o => rem i l (fun h => o (.inl h)),restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ RemainingCandidateLocal :=
  BurdaAdjacentDelta.convergence_iff_remaining.trans after_active

theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬BurdaAdjacentDelta.Updated i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_,out,old|hit⟩
    · exact (out old).elim
    · exact hit
  · rintro ⟨k,g,out,rfl⟩
    obtain ⟨live,prior⟩ := fresh k out
    exact ⟨live,prior,.inr ⟨k,g,out,rfl⟩⟩

theorem witnessPoint : Added (index (8*6)) :=
  ⟨0,.inl rfl,Shadow1175InverseNineV2.pointOutsideFixed,rfl⟩

theorem witnessFamily : Added (index (8*2070)) :=
  ⟨129,.inr (by simpa using Shadow1175InverseNineV2.sample 0),
    Shadow1175InverseNineV2.sampleOutsideFixed,rfl⟩
end Forward1175InverseNineDelta
