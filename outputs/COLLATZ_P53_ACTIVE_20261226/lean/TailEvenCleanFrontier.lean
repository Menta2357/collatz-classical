import TailEvenCleanDirect
namespace TailEvenCleanFrontier
open CollatzCharacterBridge.CoberturaInverted
open TailEvenCleanDirect (Clean BoundedClean)
open TailBudget (Slack)
def Three (i : Nat) : Prop := i%128=103 ∨ i%54=9 ∨ i%2048=1585
theorem oldWall (i : Nat) (clean : Clean i) (bad : ¬Transfer i)
    (prior : ¬CollatzResidualBase0Rank0A11Favorable.PriorAdmitted i) : Three i := by
  have w := TailSmallOrbitFrontier.wall i bad prior
  unfold TailSmallOrbitFrontier.Wall at w
  unfold Clean at clean
  unfold Three
  rcases w with h|h|h|h|h|h|h|h
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
theorem failEither (B C outer a : Nat) (s : Slack (B*(2^36*C)) outer a)
    (rule : BoundedClean C a) (bad : ¬Transfer a) :
    ∃ i, Clean i ∧ Slack B outer i ∧ ¬Transfer i ∧
      (CollatzResidualBase0Rank0A11Favorable.PriorAdmitted i ∨ Three i) := by
  obtain ⟨i,cl,sl,b⟩ := TailEvenCleanDirect.failure B C outer a s rule bad
  refine ⟨i,cl,sl,b,?_⟩
  by_cases p : CollatzResidualBase0Rank0A11Favorable.PriorAdmitted i
  · exact Or.inl p
  · exact Or.inr (oldWall i cl b p)
#print axioms oldWall
#print axioms failEither
end TailEvenCleanFrontier
