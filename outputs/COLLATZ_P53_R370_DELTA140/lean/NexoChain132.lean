import NexoSkip129
import NexoPay126
namespace NexoChain132
open CentralBridge CollatzCharacterBridge.CoberturaInverted NexoFree121
set_option exponentiation.threshold 8192
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768
theorem rows : NexoSkip113.pending.all (fun n => decide (n ∈ NexoLower125.rows ∨ n ∈ NexoPay126.rows))=true := by decide +kernel
theorem ledger (i z : Nat) (e : 9*i+7=2^5335*(K2Period.r+K2Period.M*z)) :
    (9*i+7)*2^99=NexoBridge71.A*z+NexoBridge71.B := by
  have a : 2^5335*K2Period.M*2^99=NexoBridge71.A := by decide +kernel
  have b : 2^5335*K2Period.r*2^99=NexoBridge71.B := by decide +kernel
  rw [e,←a,←b]
  ring
theorem chain (i z : Nat) (e : 9*i+7=2^5335*(K2Period.r+K2Period.M*z))
    (cone : NexoStrictCone.Cone P53Balance.newRank LiveNow K17FirstTwo.Candidate Transfer i)
    (ht : Converges (X (idxA 824 z))) : Converges (X (idxA 0 z)) := by
  apply start z ht
  apply payOne z
  intro n hn
  have a := of_decide_eq_true (List.all_eq_true.mp rows n hn)
  rcases a with l|r
  · exact NexoLower125.pay i z n e cone (List.all_eq_true.mp NexoLower125.valid n l)
  · exact NexoPay126.allPaid n r i z (ledger i z e) cone
end NexoChain132
