import ShadowOrientedForwardActive1037V3

namespace Forward1037Delta
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open ShadowOrientedForwardFresh1037 (a)

def Added (i : Nat) : Prop := ∃ t, i = 2334134123533 + 2507653251072*t
def Updated (i : Nat) : Prop := CompressionDelta.Updated i ∨ Added i
def RemainingCandidateLocal : Prop := Rest Updated

theorem net (t : Nat) :
    LiveNow (2334134123533 + 2507653251072*t) ∧
      ¬CompressionDelta.Updated (2334134123533 + 2507653251072*t) ∧
      Transfer (2334134123533 + 2507653251072*t) :=
  ShadowOrientedForwardActive1037V3.net t

theorem restore (rem : RemainingCandidateLocal) : CompressionDelta.RemainingCandidateLocal := by
  intro i live prior
  by_cases hit : Added i
  · obtain ⟨t,rfl⟩ := hit
    exact (net t).2.2
  · exact rem i live (fun h => h.elim prior hit)

theorem after_active : CompressionDelta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun rem i live outside => rem i live (fun prev => outside (Or.inl prev)), restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ RemainingCandidateLocal :=
  CompressionDelta.convergence_iff_remaining.trans after_active

theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬CompressionDelta.Updated i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_,out,prior|added⟩
    · exact (out prior).elim
    · exact added
  · rintro ⟨t,rfl⟩
    exact ⟨(net t).1,(net t).2.1,Or.inr ⟨t,rfl⟩⟩
end Forward1037Delta
