import NexoR7Rows
import FreshR7AfterRows
namespace NexoR7Delta
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open K16Rest28Q19LastThreeOneUnion
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def Added (i : Nat) := ∃ t, NexoR7Rows.Guard t ∧ i=Q19Second.org t
def Updated (i : Nat) := LastEvenDelta.Updated i ∨ Added i
def RemainingCandidateLocal := Rest Updated

theorem paid (i : Nat) (add : Added i) (get : Rest28Triple.Get i) : Transfer i := by
  obtain ⟨t,g,rfl⟩ := add
  exact NexoR7Rows.transfer t g get
theorem inclusion (i : Nat) (add : Added i) : LiveNow i ∧ ¬K17FirstTwo.Candidate i := by
  obtain ⟨t,g,rfl⟩ := add
  exact ⟨(NexoR7Rows.result _ g).1,(NexoR7Rows.result _ g).2.1⟩

theorem restore_local (rem : RemainingCandidateLocal) : K17FirstTwo.Remaining0 := by
  apply LastEvenDelta.restoreWith (fun i => LastEvenDelta.Added i ∨ Added i)
  · intro i h get
    exact h.elim (fun a => LastEvenDelta.paid i a get) (fun a => paid i a get)
  · intro i live out
    apply rem i live
    rintro ((prev|last)|r7)
    · exact out (.inl prev)
    · exact out (.inr (.inl last))
    · exact out (.inr (.inr r7))

theorem after_previous : LastEvenDelta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun prev i live out => prev i live (fun h => out (.inl h)),
   fun rem => LastEvenDelta.after_active.mp (K16Rest28Q19LastThreeOneUnion.remaining_iff.mp (restore_local rem))⟩
theorem after_active : RemainingCandidate ↔ RemainingCandidateLocal :=
  LastEvenDelta.after_active.trans after_previous
theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ RemainingCandidateLocal :=
  LastEvenDelta.convergence_iff_remaining.trans after_previous

theorem exact_delta_after_previous (i : Nat) :
    (LiveNow i ∧ ¬LastEvenDelta.Updated i ∧ Updated i) ↔ (Added i ∧ ¬LastEvenDelta.Updated i) := by
  constructor
  · rintro ⟨_,out,old|added⟩
    · exact (out old).elim
    · exact ⟨added,out⟩
  · rintro ⟨added,out⟩
    exact ⟨(inclusion i added).1,out,.inr added⟩

theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬Candidate i ∧ Updated i) ↔
      ((LastEvenDelta.Added i ∨ Added i) ∧ ¬Candidate i) := by
  constructor
  · rintro ⟨_,out,(old|last)|r7⟩
    · exact (out old).elim
    · exact ⟨.inl last,out⟩
    · exact ⟨.inr r7,out⟩
  · rintro ⟨last|r7,out⟩
    · exact ⟨(LastEvenDelta.inclusion i last).1,out,.inl (.inr last)⟩
    · exact ⟨(inclusion i r7).1,out,.inr r7⟩

theorem retain {i : Nat} (old : ¬K17FirstTwo.Candidate i)
    (off167 : i%2048≠167) (off1021 : i%2048≠1021) : ¬Updated i := by
  rintro (prev|⟨t,_,rfl⟩)
  · exact LastEvenDelta.retain old off167 off1021 prev
  · exact off1021 (by unfold Q19Second.org Q19Mask.org Rest28Shadow34.a Rest28Shadow34.ad; omega)

theorem guard3 (n : Nat) : NexoR7Rows.Guard (32734593860226+140737488355328*n) := by
  refine ⟨⟨4091824232528,11,1291713426957679282203152938837453355914703298795128,5553528605276473204245389010679907424975865887326208⟩,by decide +kernel,n,?_⟩
  dsimp [NexoR7Rows.idx,Q19PairHeight.T]
  omega

theorem witness3 :
    LiveNow (Q19Second.org 32734593860226) ∧ ¬LastEvenDelta.Updated (Q19Second.org 32734593860226) ∧
    Updated (Q19Second.org 32734593860226) :=
  (exact_delta_after_previous _).mpr ⟨⟨_,guard3 0,rfl⟩,NexoR7FreshAfterRows.witness3.2⟩
#print axioms witness3

theorem guard4 (n : Nat) : NexoR7Rows.Guard (24990687535610+1125899906842624*n) := by
  refine ⟨⟨3123835941951,14,123267172553323741746309845248162555365617198274980,5553528605276473204245389010679907424975865887326208⟩,by decide +kernel,n,?_⟩
  dsimp [NexoR7Rows.idx,Q19PairHeight.T]
  omega

theorem witness4 :
    LiveNow (Q19Second.org 24990687535610) ∧ ¬LastEvenDelta.Updated (Q19Second.org 24990687535610) ∧
    Updated (Q19Second.org 24990687535610) :=
  (exact_delta_after_previous _).mpr ⟨⟨_,guard4 0,rfl⟩,NexoR7FreshAfterRows.witness4.2⟩
#print axioms witness4

theorem guard5 (n : Nat) : NexoR7Rows.Guard (23500860476778+70368744177664*n) := by
  refine ⟨⟨2937607559597,10,618232343689832606871086437892607127678019628777764,1851176201758824401415129670226635808325288629108736⟩,by decide +kernel,n,?_⟩
  dsimp [NexoR7Rows.idx,Q19PairHeight.T]
  omega

theorem witness5 :
    LiveNow (Q19Second.org 23500860476778) ∧ ¬LastEvenDelta.Updated (Q19Second.org 23500860476778) ∧
    Updated (Q19Second.org 23500860476778) :=
  (exact_delta_after_previous _).mpr ⟨⟨_,guard5 0,rfl⟩,NexoR7FreshAfterRows.witness5.2⟩
#print axioms witness5
#print axioms restore_local
#print axioms after_previous
#print axioms after_active
#print axioms convergence_iff_remaining
#print axioms exact_delta_after_previous
#print axioms exact_delta_after_active
#print axioms retain
end NexoR7Delta
