import TailGateMatureScope
import TailGateLastBounded
import TailV7Bounded
namespace TailGateLiveScope
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown)
open Rest28Triple (Get)
open TailGateExtend

def Covered (i : Nat) : Prop := Mature i ∨ JointGate92V7Last22Guard.Candidate i ∨ PortV7TerminalWideUnion.Candidate i
theorem solves : Solves Covered := by
  intro i live h get
  rcases h with m|l|v
  · exact solveMature i live m get
  · exact TailGateLastBounded.restore i l get
  · exact TailV7Bounded.restore i v get

theorem oldOnly {i : Nat} (old : Gate92V7OnMature.Candidate i) (notPaid : ¬Covered i) :
    Joint1001.Candidate i := by
  rcases TailGateMatureScope.oldOnly old (fun m=>notPaid (.inl m)) with h|v|l
  · exact h
  · exact (notPaid (.inr (.inr v))).elim
  · exact (notPaid (.inr (.inl l))).elim

theorem lowerBad (t H d : Nat) (hh : 200≤H) (even : H%2=0)
    (hd : 0<d) (line : OriginJ5.RealLine t H d)
    (get : Get (Q19Second.org t)) (bad : ¬Transfer (Q19Second.org t)) :
    ∃ j, NewDown (Q19Second.org t) j ∧ ¬Transfer j ∧
       (¬LiveNow j ∨ Joint1001.Candidate j) := by
  rcases reduce Covered solves t H d hh even hd line get bad with live|out
  · obtain ⟨j,_,price,fail,old,notPaid⟩ := live
    exact ⟨j,price,fail,.inr (oldOnly old notPaid)⟩
  · obtain ⟨j,price,fail,out⟩ := out
    exact ⟨j,price,fail,.inl out⟩
#print axioms solves
#print axioms lowerBad
end TailGateLiveScope
