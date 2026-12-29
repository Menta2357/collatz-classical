import NexoPhase1021Gap3PrincipalProjection
import NexoPhase1021Gap3PrincipalFresh106
import Job106Phase1021Gap3HeightDelta
namespace NexoGap3PrincipalHPBridge232
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def C1 (i : Nat) := ∃ t, i=41589053708906265597+630359832643793584128*t
def C2 (i : Nat) := ∃ t, i=1131099875562376657917+1891079497931380752384*t
def Prior (i : Nat) := (Job106Phase1021Gap3HeightDelta.Updated i ∨ C1 i) ∨ C2 i
abbrev Support := NexoPhase1021Gap3PrincipalProjection.Support
def Added (i : Nat) := Support i ∧ LiveNow i ∧ ¬Prior i
def Updated (i : Nat) := Prior i ∨ Added i
def RemainingCandidateLocal := Rest Updated
theorem direct (i : Nat) (hit : Added i) : Transfer i := NexoPhase1021Gap3PrincipalProjection.whole i hit.1
theorem restore (rem : RemainingCandidateLocal) : Rest Prior := by
  intro i live outside
  by_cases hit : Added i
  · exact direct i hit
  · exact rem i live (fun h => h.elim outside hit)
theorem after_active : Rest Prior ↔ RemainingCandidateLocal :=
  ⟨fun rem i l o => rem i l (fun h => o (.inl h)),restore⟩
theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬Prior i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_,outside,old|hit⟩
    · exact (outside old).elim
    · exact hit
  · intro h
    exact ⟨h.2.1,h.2.2,.inr h⟩
theorem witness : Added 80207705085 := by
  have E := NexoPhase1021Gap3PrincipalFresh106.after106
  change LiveNow 80207705085 ∧ ¬Job106Phase1021Gap3HeightDelta.Updated 80207705085 at E
  refine ⟨⟨305968,0,54201333362,206761,by decide,by decide,by decide⟩,E.1,?_⟩
  rintro ((old|⟨t,eq⟩)|⟨t,eq⟩)
  · exact E.2 old
  · change 80207705085=41589053708906265597+630359832643793584128*t at eq
    omega
  · change 80207705085=1131099875562376657917+1891079497931380752384*t at eq
    omega
#print axioms witness
#print axioms after_active
#print axioms exact_delta_after_active
end NexoGap3PrincipalHPBridge232
