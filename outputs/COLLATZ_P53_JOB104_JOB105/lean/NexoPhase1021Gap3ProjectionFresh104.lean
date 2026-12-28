import Job104Phase1021Gap15EvenDelta
import NexoPhase1021Gap3ProjectionFresh103
namespace NexoPhase1021Gap3ProjectionFresh104
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open NexoPhase1021Gap3ProjectionFresh103 (i after103)
set_option maxHeartbeats 6000000
theorem after104 : LiveNow i ∧ ¬Job104Phase1021Gap15EvenDelta.Updated i := by
  refine ⟨after103.1,?_⟩
  rintro (old|hit)
  · exact after103.2 old
  · obtain ⟨v,a,z,q,E,F,G⟩ := hit.1
    have V : v=764720 := by dsimp [i,NexoPhase1021Gap15Direct.O,Prog.at] at E; omega
    subst v
    change 135467873906=4^a*z at F
    cases a with
    | zero =>
      simp at F G
      omega
    | succ a =>
      rw [Nat.pow_succ] at F
      have H : 135467873906 = 4*(4^a*z) := by
        simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using F
      omega
#print axioms after104
end NexoPhase1021Gap3ProjectionFresh104
