import R370Y58Physical
import NexoR370Job101ActualSource

namespace R370Y58
open CentralBridge Phase85Unweighted

theorem originLive (t : Nat) : LiveNow (a.at t) := by
  exact (NexoPhase1021Live.livePhase a t (by decide +kernel) (by decide +kernel) (aPhase t)).1

theorem sourceHistory (t : Nat) :
    LiveNow (j.at t) ∧ ¬Joint1001.Candidate (j.at t) := by
  obtain ⟨neighbor, direct, favorable⟩ :=
    NexoR370Job101ActualSource.exclusions (j.at t) (jPhase t)
  exact NexoPhase1021Live.alive (p := j) (w := t) (by decide +kernel)
    (by decide +kernel) neighbor direct favorable

theorem sourceLive (t : Nat) : LiveNow (j.at t) := (sourceHistory t).1

end R370Y58
