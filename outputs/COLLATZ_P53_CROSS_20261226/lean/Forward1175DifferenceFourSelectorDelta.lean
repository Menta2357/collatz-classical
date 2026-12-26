import Forward1175V80Delta
import Shadow1175DifferenceFourSelectorV2

namespace Forward1175DifferenceFourSelectorDelta
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open Forward1175V146Delta (index)
open Shadow1175DifferenceFourSelectorV2 (Guard)

def Added (i : Nat) : Prop :=
  ∃ w : Nat, Guard w ∧ w%16384≠10 ∧ i=index (8*w)

def Updated (i : Nat) : Prop := Forward1175V80Delta.Updated i ∨ Added i
def RemainingCandidateLocal : Prop := Rest Updated

private theorem index_injective {v w : Nat} (h : index v=index w) : v=w := by
  unfold index Forward1175ThreeDelta.a Forward1175T24Delta.u at h
  omega

theorem fresh (w : Nat) (g : Guard w) (off : w%16384≠10) :
    LiveNow (index (8*w)) ∧ ¬Forward1175V80Delta.Updated (index (8*w)) := by
  obtain ⟨live, prior⟩ := Forward1175V146Delta.fresh (8*w)
  refine ⟨live,?_⟩
  rintro (((old|v146)|point)|v80)
  · exact prior old
  · obtain ⟨v,h,eq⟩ := v146
    have same := index_injective eq
    have decomp : v=146+131072*(v/131072) := by omega
    omega
  · change index (8*w)=index 0 at point
    have hz : w=0 := by have H := index_injective point; omega
    exact Shadow1175DifferenceFourSelectorV2.zeroVeto (hz ▸ g)
  · obtain ⟨v,h,eq⟩ := v80
    have same := index_injective eq
    have decomp : v=80+131072*(v/131072) := by omega
    apply off
    omega

theorem paid (i : Nat) (h : Added i) : Transfer i := by
  obtain ⟨w,g,_,rfl⟩ := h
  have eq : index (8*w)=Shadow1175DifferenceFourSelectorV2.index w := by
    unfold index Forward1175ThreeDelta.a Forward1175T24Delta.u Shadow1175DifferenceFourSelectorV2.index
    omega
  rw [eq]
  exact Shadow1175DifferenceFourSelectorV2.transfer w g

theorem restore (rem : RemainingCandidateLocal) : Forward1175V80Delta.RemainingCandidateLocal := by
  intro i l o
  by_cases h : Added i
  · exact paid i h
  · exact rem i l (fun hit => hit.elim o h)

theorem after_active : Forward1175V80Delta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun rem i l o => rem i l (fun h => o (.inl h)), restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ RemainingCandidateLocal :=
  Forward1175V80Delta.convergence_iff_remaining.trans after_active

theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬Forward1175V80Delta.Updated i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_,out,old|hit⟩
    · exact (out old).elim
    · exact hit
  · rintro ⟨w,g,off,rfl⟩
    obtain ⟨live,prior⟩ := fresh w g off
    exact ⟨live,prior,.inr ⟨w,g,off,rfl⟩⟩

theorem witness :
    LiveNow (index (8*137)) ∧ ¬Forward1175V80Delta.Updated (index (8*137)) ∧
      Updated (index (8*137)) := by
  apply (exact_delta_after_active _).mpr
  exact ⟨137,by simpa using Shadow1175DifferenceFourSelectorV2.witness 0,by decide,rfl⟩
end Forward1175DifferenceFourSelectorDelta
