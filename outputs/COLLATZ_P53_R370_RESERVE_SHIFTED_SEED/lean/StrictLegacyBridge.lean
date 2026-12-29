import StrictLegacyCone
import R370Anchor7Height69
namespace NexoStrictLegacyBridge
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted P53Balance
theorem restoreFromCurrent {i : Nat}
    (get : NexoStrictCone.Cone newRank LiveNow R370Anchor7Height69.Updated Transfer i) :
    NexoStrictCone.Cone newRank LiveNow K17FirstTwo.Candidate Transfer i := by
  apply NexoStrictLegacy.restoreJob100 i
  apply NexoStrictCone.restore NexoJob101LocalPay.localPay
  apply NexoStrictCone.restore NexoJob101LocalPay.pay102
  apply NexoStrictCone.restore NexoJob101LocalPay.pay103
  apply NexoStrictCone.restore NexoJob101LocalPay.pay104
  apply NexoStrictCone.restore NexoJob101LocalPay.pay105
  apply NexoStrictCone.restore NexoJob101LocalPay.pay106
  apply NexoStrictCone.restore NexoY58LocalPayChain.row58Pay
  apply NexoStrictCone.restore NexoY58LocalPayChain.row232Pay
  apply NexoStrictCone.restore NexoY58LocalPayChain.heightPay
  apply NexoStrictCone.restore NexoY58LocalPayChain.gapPay
  apply NexoStrictCone.restore NexoY58LocalPay.complementPay
  apply NexoStrictCone.restore NexoY58LocalPay.residuePay
  apply NexoStrictCone.restore NexoReturn1414Pay.localPay
  apply NexoStrictCone.restore NexoPay7046.localPay
  apply NexoStrictCone.restore R370Anchor7H94.localPay
  apply NexoStrictCone.restore R370Anchor7Height69.localPay
  exact get
def Get (i : Nat) := NexoStrictCone.Cone newRank LiveNow Rest28Triple.Candidate Transfer i
theorem getHistorical {i : Nat}
    (get : NexoStrictCone.Cone newRank LiveNow R370Anchor7Height69.Updated Transfer i) : Get i := by
  intro j live outside down
  exact restoreFromCurrent get j live (fun old => outside (.inl old)) down
end NexoStrictLegacyBridge
#print axioms NexoStrictLegacyBridge.getHistorical
