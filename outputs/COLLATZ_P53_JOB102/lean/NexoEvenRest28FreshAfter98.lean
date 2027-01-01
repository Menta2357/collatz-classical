import Job98WholeOddRest28Delta1021
import NexoEvenRest28FreshW0
namespace NexoEvenRest28FreshAfter98
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
def i : Nat := 5139679450293955581
theorem fresh : LiveNow i ∧ ¬Job98WholeOddRest28Delta1021.Updated i := by
  refine ⟨NexoEvenRest28FreshW0.after97.1,?_⟩
  rintro (old|hit)
  · exact NexoEvenRest28FreshW0.after97.2 old
  · obtain ⟨w,E⟩:=hit.1
    change i=NexoShared29Bank.O.at w at E
    dsimp [i,NexoShared29Bank.O,Prog.at] at E
    omega
#print axioms fresh
end NexoEvenRest28FreshAfter98
