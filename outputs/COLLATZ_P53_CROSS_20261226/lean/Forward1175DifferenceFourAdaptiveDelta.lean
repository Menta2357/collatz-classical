import BurdaThreeDelta
import Shadow1175DifferenceFourAdaptiveV3

namespace Forward1175DifferenceFourAdaptiveDelta
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open Forward1175V146Delta (index)
open Shadow1175DifferenceFourAdaptiveV3 (Guard)

def Added (i : Nat) : Prop := ∃ w : Nat, Guard w ∧ i=index (8*w)
def Updated (i : Nat) : Prop := BurdaThreeDelta.Updated i ∨ Added i
def RemainingCandidateLocal : Prop := Rest Updated

private theorem index_injective {v w : Nat} (h : index v=index w) : v=w := by
  unfold index Forward1175ThreeDelta.a Forward1175T24Delta.u at h
  omega

private theorem freshBeforeBurda (w : Nat) (g : Guard w) :
    LiveNow (index (8*w)) ∧ ¬Forward1175DifferenceFourSelectorDelta.Updated (index (8*w)) := by
  obtain ⟨live, prior⟩ := Forward1175V146Delta.fresh (8*w)
  refine ⟨live,?_⟩
  rintro ((((old|v146)|point)|v80)|selector)
  · exact prior old
  · obtain ⟨v,h,eq⟩ := v146
    have same := index_injective eq
    have decomp : v=146+131072*(v/131072) := by omega
    omega
  · change index (8*w)=index 0 at point
    have hz : w=0 := by have H := index_injective point; omega
    exact Shadow1175DifferenceFourAdaptiveV3.zeroVeto (hz ▸ g)
  · obtain ⟨v,h,eq⟩ := v80
    have same := index_injective eq
    have decomp : v=80+131072*(v/131072) := by omega
    apply Shadow1175DifferenceFourAdaptiveV3.outside80 w g
    omega
  · obtain ⟨v,h,_,eq⟩ := selector
    have same : w=v := by have H := index_injective eq; omega
    rw [←same] at h
    exact Shadow1175DifferenceFourAdaptiveV3.outsideSelector w g h

theorem fresh (w : Nat) (g : Guard w) :
    LiveNow (index (8*w)) ∧ ¬BurdaThreeDelta.Updated (index (8*w)) := by
  obtain ⟨live, prior⟩ := freshBeforeBurda w g
  refine ⟨live, fun h => h.elim prior ?_⟩
  intro bank
  apply (ShadowBurdaThreeBank.net _ bank).2.2.2.2.2.1
  exact Forward1175ThreeDelta.phase _

theorem paid (i : Nat) (h : Added i) : Transfer i := by
  obtain ⟨w,g,rfl⟩ := h
  have eq : index (8*w)=Shadow1175DifferenceFourSelectorV2.index w := by
    unfold index Forward1175ThreeDelta.a Forward1175T24Delta.u Shadow1175DifferenceFourSelectorV2.index
    omega
  rw [eq]
  exact Shadow1175DifferenceFourAdaptiveV3.transfer w g

theorem restore (rem : RemainingCandidateLocal) :
    BurdaThreeDelta.RemainingCandidateLocal := by
  intro i l o
  by_cases h : Added i
  · exact paid i h
  · exact rem i l (fun hit => hit.elim o h)

theorem after_active : BurdaThreeDelta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun rem i l o => rem i l (fun h => o (.inl h)), restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ RemainingCandidateLocal :=
  BurdaThreeDelta.convergence_iff_remaining.trans after_active

theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬BurdaThreeDelta.Updated i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_,out,old|hit⟩
    · exact (out old).elim
    · exact hit
  · rintro ⟨w,g,rfl⟩
    obtain ⟨live,prior⟩ := fresh w g
    exact ⟨live,prior,.inr ⟨w,g,rfl⟩⟩

theorem witness :
    LiveNow (index (8*124514)) ∧ ¬BurdaThreeDelta.Updated (index (8*124514)) ∧
      Updated (index (8*124514)) := by
  apply (exact_delta_after_active _).mpr
  exact ⟨124514,by simpa using Shadow1175DifferenceFourAdaptiveV3.witness13 0,rfl⟩
end Forward1175DifferenceFourAdaptiveDelta
