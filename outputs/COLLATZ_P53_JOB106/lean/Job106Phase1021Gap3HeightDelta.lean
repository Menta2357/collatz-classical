import Job105Phase1021Gap3ProjectionDelta
import NexoPhase1021Gap3HeightProjection
import NexoPhase1021Gap3HeightFresh105
namespace Job106Phase1021Gap3HeightDelta
open CentralBridge CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
abbrev Support := NexoPhase1021Gap3HeightProjection.Support
def Added (i : Nat) := Support i ∧ LiveNow i ∧ ¬Job105Phase1021Gap3ProjectionDelta.Updated i
def Updated (i : Nat) := Job105Phase1021Gap3ProjectionDelta.Updated i ∨ Added i
def RemainingCandidateLocal := Rest Updated
theorem direct (i : Nat) (hit : Added i) : Transfer i := NexoPhase1021Gap3HeightProjection.whole i hit.1
theorem paid (i : Nat) (hit : Added i) (_ : Rest28Triple.Get i) : Transfer i := direct i hit
theorem restore (rem : RemainingCandidateLocal) : Job105Phase1021Gap3ProjectionDelta.RemainingCandidateLocal := by
  intro i live outside
  by_cases hit : Added i
  · exact direct i hit
  · exact rem i live (fun h => h.elim outside hit)
theorem after_active : Job105Phase1021Gap3ProjectionDelta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun rem i l o => rem i l (fun h => o (.inl h)),restore⟩
theorem restore_local (rem : RemainingCandidateLocal) : K17FirstTwo.Remaining0 :=
  Job105Phase1021Gap3ProjectionDelta.restore_local (restore rem)
theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ RemainingCandidateLocal :=
  Job105Phase1021Gap3ProjectionDelta.convergence_iff_remaining.trans after_active
theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬Job105Phase1021Gap3ProjectionDelta.Updated i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_,outside,old|hit⟩
    · exact (outside old).elim
    · exact hit
  · intro hit
    exact ⟨hit.2.1,hit.2.2,.inr hit⟩
theorem witness : Added 2729636819965 := by
  refine ⟨⟨10412738,1,461146329638,1351014637,3,5770837915,30777802213,
      by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩,?_⟩
  exact NexoPhase1021Gap3HeightFresh105.after105
#print axioms witness
#print axioms convergence_iff_remaining
#print axioms exact_delta_after_active
end Job106Phase1021Gap3HeightDelta
