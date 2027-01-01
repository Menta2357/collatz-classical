import LegacyConeRestore
import Pay7046
namespace NexoLegacyConeBridge
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted P53Balance
theorem restoreFromCurrent {i : Nat}
    (get : NexoConeRestore.Cone newRank LiveNow R370Y58_7046.Updated Transfer i) :
    NexoConeRestore.Cone newRank LiveNow K17FirstTwo.Candidate Transfer i :=
  NexoLegacyCone.restoreJob100 i
    (NexoReturn1414Pay.restoreThirteen (NexoConeRestore.restore NexoPay7046.localPay get))
theorem getHistorical {i : Nat}
    (get : NexoConeRestore.Cone newRank LiveNow R370Y58_7046.Updated Transfer i) :
    Rest28Triple.Get i := by
  intro j live outside down
  exact restoreFromCurrent get j live (fun old => outside (.inl old)) down
end NexoLegacyConeBridge
#check NexoLegacyConeBridge.restoreFromCurrent
#check NexoLegacyConeBridge.getHistorical
#print axioms NexoLegacyCone.restoreWith
#print axioms NexoLegacyCone.restoreJob100
#print axioms NexoLegacyConeBridge.restoreFromCurrent
#print axioms NexoLegacyConeBridge.getHistorical
