import R370Y58Return1414
import Job101LocalPay
namespace NexoReturn1414Pay
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted P53Balance
theorem localPay (x : Nat) (_live : LiveNow x) (old : ¬R370Y58Residue6.Updated x)
    (updated : R370Y58Return1414.Updated x)
    (ih : ∀ y, LiveNow y → ¬R370Y58Residue6.Updated y → newRank y < newRank x → Transfer y) :
    Transfer x := by
  rcases updated with hit | hit
  · exact (old hit).elim
  · obtain ⟨h,l,r,z,_,hz,g,rfl⟩ := hit
    have H := R370Y58Return1414.sourceRetained (4*r)
    exact R370Y58Return1414.transfer h l r z hz g
      (ih _ H.1 (fun t => H.2 (.inl t)) (NexoY58LocalPay.strict _))
theorem restoreSeven {i : Nat}
    (get : NexoConeRestore.Cone newRank LiveNow R370Y58Return1414.Updated Transfer i) :
    NexoConeRestore.Cone newRank LiveNow R370Y58Job106.Prior Transfer i :=
  NexoY58LocalPayChain.restoreSix (NexoConeRestore.restore localPay get)
theorem restoreThirteen {i : Nat}
    (get : NexoConeRestore.Cone newRank LiveNow R370Y58Return1414.Updated Transfer i) :
    NexoConeRestore.Cone newRank LiveNow Job100Phase1021Gap6Delta.Updated Transfer i :=
  NexoJob101LocalPay.restoreTwelve (NexoConeRestore.restore localPay get)
end NexoReturn1414Pay
#print axioms NexoJob101LocalPay.retained
#print axioms NexoJob101LocalPay.localPay
#print axioms NexoJob101LocalPay.restoreTwelve
#print axioms NexoReturn1414Pay.restoreThirteen
#print axioms NexoReturn1414Pay.restoreSeven
