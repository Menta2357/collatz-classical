import TailGateExtend
namespace TailGateMatureScope
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown)
open Rest28Triple (Get)
open TailGateExtend
open RebaseJointLast22GuardNo1873 (Delta)
theorem oldOnly {i : Nat} (old : Gate92V7OnMature.Candidate i) (notPaid : ¬Mature i) :
    Joint1001.Candidate i ∨ PortV7TerminalWideUnion.Candidate i ∨ JointGate92V7Last22Guard.Candidate i := by
  rcases old with (((c|lag)|m20|m28)|delta)
  · rcases LTwoK17.splitAll c with hist|fam
    · exact .inl hist
    · exact (notPaid (.inr (.inl fam))).elim
  · exact (notPaid (.inr (.inr lag))).elim
  · exact (notPaid (.inl (.inr (.inr (.inr (.inl m20)))))).elim
  · exact (notPaid (.inl (.inr (.inr (.inr (.inr (.inl m28))))))).elim
  · rcases delta with (v7|six|nine)|recent
    · exact .inr (.inl v7)
    · exact (notPaid (.inl (.inr (.inr (.inr (.inr (.inr (.inl six)))))))).elim
    · exact (notPaid (.inl (.inr (.inr (.inr (.inr (.inr (.inr nine)))))))).elim
    · exact .inr (.inr recent)

theorem lowerBad (t H d : Nat) (hh : 200≤H) (even : H%2=0)
    (hd : 0<d) (line : OriginJ5.RealLine t H d)
    (get : Get (Q19Second.org t)) (bad : ¬Transfer (Q19Second.org t)) :
    ∃ j, NewDown (Q19Second.org t) j ∧ ¬Transfer j ∧
       (¬LiveNow j ∨ Joint1001.Candidate j ∨ PortV7TerminalWideUnion.Candidate j ∨ JointGate92V7Last22Guard.Candidate j) := by
  rcases reduce Mature solveMature t H d hh even hd line get bad with live|out
  · obtain ⟨j,_,price,fail,old,notPaid⟩ := live
    exact ⟨j,price,fail,.inr (oldOnly old notPaid)⟩
  · obtain ⟨j,price,fail,out⟩ := out
    exact ⟨j,price,fail,.inl out⟩
#print axioms oldOnly
#print axioms lowerBad
end TailGateMatureScope
