import Phase85UnweightedCore
import CentralBridge
import NexoR370Job101ActualSource

namespace R370Y58Height
open CentralBridge CollatzCharacterBridge.CoberturaInverted Phase85Unweighted TerrasClock

def a : Prog := ⟨1131099875562376657917,7387029288794456064⟩
def j : Prog := ⟨134207651250809339781,876488338465357824⟩
def q : Prog := ⟨22982448920914237358,150094635296999121⟩
def highQ : Prog := ⟨9*q.a+2,9*q.d⟩

theorem xMeet (t : Nat) : orbit (X (a.at t)) 17 = orbit (X (j.at t)) 6 := by
  have book := meet_sound (xp a) 17 (xp j) 6 (by decide +kernel) t
  rwa [xp_at,xp_at] at book

theorem ySource (t : Nat) : orbit (Y (j.at t)) 39 = q.at t := by
  have book := meet_sound (yp j) 39 q 0 (by decide +kernel) t
  rwa [yp_at] at book

theorem yOrigin (t : Nat) : orbit (Y (a.at t)) 50 = 9*q.at t+2 := by
  have book := meet_sound (yp a) 50 highQ 0 (by decide +kernel) t
  rw [yp_at] at book
  change _ = highQ.at t at book
  rw [book]
  simp only [highQ, Prog.at, Nat.mul_add, Nat.mul_assoc]
  omega

theorem aPhase (t : Nat) : a.at t % 2048 = 1021 := by
  dsimp [a,Prog.at]; omega

theorem jPhase (t : Nat) : j.at t % 2048 = 1925 := by
  dsimp [j,Prog.at]; omega

theorem originLive (t : Nat) : LiveNow (a.at t) := by
  exact (NexoPhase1021Live.livePhase a t (by decide +kernel) (by decide +kernel) (aPhase t)).1

theorem sourceHistory (t : Nat) :
    LiveNow (j.at t) ∧ ¬Joint1001.Candidate (j.at t) := by
  obtain ⟨neighbor, direct, favorable⟩ :=
    NexoR370Job101ActualSource.exclusions (j.at t) (jPhase t)
  exact NexoPhase1021Live.alive (p := j) (w := t) (by decide +kernel)
    (by decide +kernel) neighbor direct favorable

theorem sourceLive (t : Nat) : LiveNow (j.at t) := (sourceHistory t).1

end R370Y58Height
