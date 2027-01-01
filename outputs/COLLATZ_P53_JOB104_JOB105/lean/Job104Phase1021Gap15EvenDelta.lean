import Job103Phase1021Gap15Delta
import NexoPhase1021Gap15EvenHeight
import NexoPhase1021Gap15EvenFresh103
namespace Job104Phase1021Gap15EvenDelta
open CentralBridge CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
abbrev Support := NexoPhase1021Gap15EvenHeight.Support
def Added (i : Nat) := Support i ∧ LiveNow i ∧ ¬Job103Phase1021Gap15Delta.Updated i
def Updated (i : Nat) := Job103Phase1021Gap15Delta.Updated i ∨ Added i
def RemainingCandidateLocal := Rest Updated
theorem direct (i : Nat) (hit : Added i) : Transfer i := NexoPhase1021Gap15EvenHeight.whole i hit.1
theorem paid (i : Nat) (hit : Added i) (_ : Rest28Triple.Get i) : Transfer i := direct i hit
theorem restore (rem : RemainingCandidateLocal) : Job103Phase1021Gap15Delta.RemainingCandidateLocal := by
  intro i live outside
  by_cases hit : Added i
  · exact direct i hit
  · exact rem i live (fun h => h.elim outside hit)
theorem after_active : Job103Phase1021Gap15Delta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun rem i l o => rem i l (fun h => o (.inl h)),restore⟩
theorem restore_local (rem : RemainingCandidateLocal) : K17FirstTwo.Remaining0 :=
  Job103Phase1021Gap15Delta.restore_local (restore rem)
theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ RemainingCandidateLocal :=
  Job103Phase1021Gap15Delta.convergence_iff_remaining.trans after_active
theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬Job103Phase1021Gap15Delta.Updated i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_,outside,old|hit⟩
    · exact (outside old).elim
    · exact hit
  · intro hit
    exact ⟨hit.2.1,hit.2.2,.inr hit⟩
theorem witness : Added 5629572093 := by
  refine ⟨⟨21475,0,NexoPhase1021Gap15Direct.M 21475,232193,by decide,by decide,by decide⟩,?_⟩
  exact NexoPhase1021Gap15EvenFresh103.after103
#print axioms witness
#print axioms convergence_iff_remaining
#print axioms exact_delta_after_active
end Job104Phase1021Gap15EvenDelta
