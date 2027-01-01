import Job102Phase1021SignedGap6Delta
import NexoPhase1021Gap15Direct
import NexoPhase1021Gap15Fresh102
namespace Job103Phase1021Gap15Delta
open CentralBridge CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
abbrev Support := NexoPhase1021Gap15Direct.Support
def Added (i : Nat) := Support i ∧ LiveNow i ∧ ¬Job102Phase1021SignedGap6Delta.Updated i
def Updated (i : Nat) := Job102Phase1021SignedGap6Delta.Updated i ∨ Added i
def RemainingCandidateLocal := Rest Updated
theorem direct (i : Nat) (hit : Added i) : Transfer i := NexoPhase1021Gap15Direct.whole i hit.1
theorem paid (i : Nat) (hit : Added i) (_ : Rest28Triple.Get i) : Transfer i := direct i hit
theorem restore (rem : RemainingCandidateLocal) : Job102Phase1021SignedGap6Delta.RemainingCandidateLocal := by
  intro i live outside
  by_cases hit : Added i
  · exact direct i hit
  · exact rem i live (fun h => h.elim outside hit)
theorem after_active : Job102Phase1021SignedGap6Delta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun rem i l o => rem i l (fun h => o (.inl h)),restore⟩
theorem restore_local (rem : RemainingCandidateLocal) : K17FirstTwo.Remaining0 :=
  Job102Phase1021SignedGap6Delta.restore_local (restore rem)
theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ RemainingCandidateLocal :=
  Job102Phase1021SignedGap6Delta.convergence_iff_remaining.trans after_active
theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬Job102Phase1021SignedGap6Delta.Updated i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_,outside,old|hit⟩
    · exact (outside old).elim
    · exact hit
  · intro hit
    exact ⟨hit.2.1,hit.2.2,.inr hit⟩
theorem witness : Added 329282557 := by
  refine ⟨⟨1256,0,NexoPhase1021Gap15Direct.M 1256,217301,by decide,by decide,by decide⟩,?_⟩
  exact NexoPhase1021Gap15Fresh102.after102
#print axioms witness
#print axioms convergence_iff_remaining
#print axioms exact_delta_after_active
end Job103Phase1021Gap15Delta
