import R370Y58_7046
import Job99LocalPay
namespace NexoPay7046
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted P53Balance
theorem localPay (x : Nat) (_live : LiveNow x) (old : ¬R370Y58Return1414.Updated x)
    (updated : R370Y58_7046.Updated x)
    (ih : ∀ y, LiveNow y → ¬R370Y58Return1414.Updated y → newRank y < newRank x → Transfer y) :
    Transfer x := by
  rcases updated with hit | hit
  · exact (old hit).elim
  · obtain ⟨h,r,_,g,rfl⟩ := hit
    have H := R370Y58_7046.sourceRetained (4*r)
    exact R370Y58_7046.transfer h r g
      (ih _ H.1 (fun t => H.2 (.inl t)) (NexoY58LocalPay.strict _))
theorem restoreSixteen {i : Nat}
    (get : NexoConeRestore.Cone newRank LiveNow R370Y58_7046.Updated Transfer i) :
    NexoConeRestore.Cone newRank LiveNow Job98WholeOddRest28Delta1021.Updated Transfer i :=
  NexoJob99LocalPay.restoreFifteen (NexoConeRestore.restore localPay get)
end NexoPay7046
#print axioms NexoJob99LocalPay.retained
#print axioms NexoJob99LocalPay.localPay
#print axioms NexoPay7046.restoreSixteen
