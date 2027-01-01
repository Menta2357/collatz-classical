import Forward1175DifferenceFourAdaptiveDelta
import Shadow1175DifferenceFourMinus

namespace Forward1175DifferenceFourMinusDelta
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open Forward1175V146Delta (index)
open Shadow1175DifferenceFourMinus (Guard)

def Added (i : Nat) : Prop := ∃ w : Nat, Guard w ∧ ¬Shadow1175DifferenceFourSelectorV2.Guard w ∧ i=index (8*w)
def Updated (i : Nat) : Prop := Forward1175DifferenceFourAdaptiveDelta.Updated i ∨ Added i
def RemainingCandidateLocal : Prop := Rest Updated

private theorem index_injective {v w : Nat} (h : index v=index w) : v=w := by
  unfold index Forward1175ThreeDelta.a Forward1175T24Delta.u at h
  omega

private theorem freshBeforeBurda (w : Nat) (g : Guard w)
    (out : ¬Shadow1175DifferenceFourSelectorV2.Guard w) :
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
    exact Shadow1175DifferenceFourMinus.zeroVeto (hz ▸ g)
  · obtain ⟨v,h,eq⟩ := v80
    have same := index_injective eq
    have decomp : v=80+131072*(v/131072) := by omega
    apply Shadow1175DifferenceFourMinus.outside80 w g
    omega
  · obtain ⟨v,h,_,eq⟩ := selector
    have same : w=v := by have H := index_injective eq; omega
    rw [←same] at h
    exact out h

theorem fresh (w : Nat) (g : Guard w) (out : ¬Shadow1175DifferenceFourSelectorV2.Guard w) :
    LiveNow (index (8*w)) ∧ ¬Forward1175DifferenceFourAdaptiveDelta.Updated (index (8*w)) := by
  obtain ⟨live, prior⟩ := freshBeforeBurda w g out
  refine ⟨live, ?_⟩
  rintro ((old|bank)|adaptive)
  · exact prior old
  · apply (ShadowBurdaThreeBank.net _ bank).2.2.2.2.2.1
    exact Forward1175ThreeDelta.phase _
  · obtain ⟨u,h,eq⟩ := adaptive
    have same : w=u := by have H := index_injective eq; omega
    rw [←same] at h
    exact Shadow1175DifferenceFourMinus.outsideAdaptive w g h

theorem paid (i : Nat) (h : Added i) : Transfer i := by
  obtain ⟨w,g,out,rfl⟩ := h
  have eq : index (8*w)=Shadow1175DifferenceFourSelectorV2.index w := by
    unfold index Forward1175ThreeDelta.a Forward1175T24Delta.u Shadow1175DifferenceFourSelectorV2.index
    omega
  rw [eq]
  exact Shadow1175DifferenceFourMinus.transfer w g

theorem restore (rem : RemainingCandidateLocal) :
    Forward1175DifferenceFourAdaptiveDelta.RemainingCandidateLocal := by
  intro i l o
  by_cases h : Added i
  · exact paid i h
  · exact rem i l (fun hit => hit.elim o h)

theorem after_active : Forward1175DifferenceFourAdaptiveDelta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun rem i l o => rem i l (fun h => o (.inl h)), restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ RemainingCandidateLocal :=
  Forward1175DifferenceFourAdaptiveDelta.convergence_iff_remaining.trans after_active

theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬Forward1175DifferenceFourAdaptiveDelta.Updated i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_,out,old|hit⟩
    · exact (out old).elim
    · exact hit
  · rintro ⟨w,g,out,rfl⟩
    obtain ⟨live,prior⟩ := fresh w g out
    exact ⟨live,prior,.inr ⟨w,g,out,rfl⟩⟩

theorem witness :
    LiveNow (index (8*2009422)) ∧ ¬Forward1175DifferenceFourAdaptiveDelta.Updated (index (8*2009422)) ∧
      Updated (index (8*2009422)) := by
  apply (exact_delta_after_active _).mpr
  exact ⟨2009422,by simpa using (Shadow1175DifferenceFourMinus.sample7 0).1,by simpa using (Shadow1175DifferenceFourMinus.sample7 0).2,rfl⟩
end Forward1175DifferenceFourMinusDelta
