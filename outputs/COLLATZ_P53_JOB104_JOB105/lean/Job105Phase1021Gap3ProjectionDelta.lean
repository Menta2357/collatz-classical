import Job104Phase1021Gap15EvenDelta
import NexoPhase1021Gap3Projection
import NexoPhase1021Gap3ProjectionFresh104
namespace Job105Phase1021Gap3ProjectionDelta
open CentralBridge CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
abbrev Support := NexoPhase1021Gap3Projection.Support
def Added (i : Nat) := Support i ∧ LiveNow i ∧ ¬Job104Phase1021Gap15EvenDelta.Updated i
def Updated (i : Nat) := Job104Phase1021Gap15EvenDelta.Updated i ∨ Added i
def RemainingCandidateLocal := Rest Updated
theorem direct (i : Nat) (hit : Added i) : Transfer i := NexoPhase1021Gap3Projection.whole i hit.1
theorem paid (i : Nat) (hit : Added i) (_ : Rest28Triple.Get i) : Transfer i := direct i hit
theorem restore (rem : RemainingCandidateLocal) : Job104Phase1021Gap15EvenDelta.RemainingCandidateLocal := by
  intro i live outside
  by_cases hit : Added i
  · exact direct i hit
  · exact rem i live (fun h => h.elim outside hit)
theorem after_active : Job104Phase1021Gap15EvenDelta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun rem i l o => rem i l (fun h => o (.inl h)),restore⟩
theorem restore_local (rem : RemainingCandidateLocal) : K17FirstTwo.Remaining0 :=
  Job104Phase1021Gap15EvenDelta.restore_local (restore rem)
theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ RemainingCandidateLocal :=
  Job104Phase1021Gap15EvenDelta.convergence_iff_remaining.trans after_active
theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬Job104Phase1021Gap15EvenDelta.Updated i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_,outside,old|hit⟩
    · exact (outside old).elim
    · exact hit
  · intro hit
    exact ⟨hit.2.1,hit.2.2,.inr hit⟩
theorem witness : Added 200466789373 := by
  exact ⟨NexoPhase1021Gap3Projection.sample,NexoPhase1021Gap3ProjectionFresh104.after104⟩
#print axioms witness
#print axioms convergence_iff_remaining
#print axioms exact_delta_after_active
end Job105Phase1021Gap3ProjectionDelta
