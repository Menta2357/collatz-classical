import Job101Phase1021Shadow39Delta
import NexoPhase1021SignedGap6Direct
import NexoPhase1021SignedGap6Fresh101
namespace Job102Phase1021SignedGap6Delta
open CentralBridge CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
def origin (v : Nat) := NexoPhase1021SignedGap6Direct.O.at v
def Support (i : Nat) := ∃ v, i=origin v
def Added (i : Nat) := Support i ∧ LiveNow i ∧ ¬Job101Phase1021Shadow39Delta.Updated i
def Updated (i : Nat) := Job101Phase1021Shadow39Delta.Updated i ∨ Added i
def RemainingCandidateLocal := Rest Updated
theorem direct (i : Nat) (hit : Added i) : Transfer i := by
  obtain ⟨v,rfl⟩:=hit.1
  exact NexoPhase1021SignedGap6Direct.whole v
theorem paid (i : Nat) (hit : Added i) (_ : Rest28Triple.Get i) : Transfer i := direct i hit
theorem restore (rem : RemainingCandidateLocal) : Job101Phase1021Shadow39Delta.RemainingCandidateLocal := by
  intro i live outside
  by_cases hit : Added i
  · exact direct i hit
  · exact rem i live (fun h => h.elim outside hit)
theorem after_active : Job101Phase1021Shadow39Delta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun rem i l o => rem i l (fun h => o (.inl h)),restore⟩
theorem restore_local (rem : RemainingCandidateLocal) : K17FirstTwo.Remaining0 :=
  Job101Phase1021Shadow39Delta.restore_local (restore rem)
theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ RemainingCandidateLocal :=
  Job101Phase1021Shadow39Delta.convergence_iff_remaining.trans after_active
theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬Job101Phase1021Shadow39Delta.Updated i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_,outside,old|hit⟩
    · exact (outside old).elim
    · exact hit
  · intro hit
    exact ⟨hit.2.1,hit.2.2,.inr hit⟩
theorem witness : Added (origin 0) := by
  refine ⟨⟨0,rfl⟩,?_⟩
  exact NexoPhase1021SignedGap6Fresh101.after101
#print axioms witness
#print axioms convergence_iff_remaining
#print axioms exact_delta_after_active
end Job102Phase1021SignedGap6Delta
