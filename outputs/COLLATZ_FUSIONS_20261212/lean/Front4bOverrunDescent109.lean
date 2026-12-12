import Front4bShortConnectorsFusion

namespace CollatzCharacterBridge.Front4bOverrunDescent109

open StagedCylinder (Segment compose)
open Front4bShortTwosFollowup (original firstCut firstCost firstCutHistory)
open A2SecondSwitchWordCompiler (ValWord compile_word)

set_option maxHeartbeats 450000

abbrev entry (t : Nat) : Nat := 443+524288*t

def terminal (t : Nat) : Nat :=
  107756278616486590541478648947172137267706659684015+2*3^110*t

private theorem descentFromBook {N Y Q : Nat} (_large : 32≤N) (high : Y<8*N)
    (book : 524288*Q=59049*Y+183277) : Q<N := by omega

/-- The prior overrun witness, and its entire lift, descend at return 109. -/
theorem descent109 (t : Nat) :
    terminal t<original (entry t) ∧
      Segment (original (entry t)) (terminal t) 109 173
        (59049*firstCost+2^154*183277) := by
  obtain ⟨large,low,high,_,odd,history⟩ := firstCutHistory (entry t)
  have book : 524288*terminal t=59049*firstCut (entry t)+183277 := by
    simp only [terminal,firstCut,entry,Nat.mul_add,Nat.reducePow,Nat.reduceMul,Nat.mul_assoc]
    omega
  have qp : 0<terminal t := by
    simp only [terminal,Nat.reducePow,Nat.reduceMul]
    omega
  have qo : terminal t%2=1 := by
    simp only [terminal,Nat.reducePow,Nat.reduceMul]
    omega
  have yp : 0<firstCut (entry t) := by
    clear large low high history book qp qo
    omega
  have tail : Segment (firstCut (entry t)) (terminal t) 10 19 183277 :=
    compile_word [1,2,1,1,2,1,3,1,4,3] yp odd qp qo (by simp [ValWord]) book
  exact ⟨descentFromBook large high book,compose history tail⟩

end CollatzCharacterBridge.Front4bOverrunDescent109
