import NexoUnion120
import NexoGuard134
namespace NexoUnion135
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open K2Origin112 (Root Below)
open P53Balance (newRank)
open NexoRest51 (Corridor Outside)
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 8192
def Local (i : Nat) := ∃ z m a n : Nat, 9*i+7=2^5335*NexoOrigin133.u z ∧ 9*i+7=2^m*a ∧ 0<a ∧ n≤12 ∧ NexoFoldBridge131.Fold (3^m*a) n
def Both (i : Nat) := NexoUnion120.Both i ∨ Local i
def Remaining := Rest (fun j => K2Golden149.Updated j ∨ Both j)
theorem phase (i : Nat) (h : Both i) : i%2048=1137 := by
  rcases h with old|⟨z,m,a,n,e,_⟩
  · exact NexoUnion120.phase i old
  · exact K2Admit1137.phase i (by rw [e];exact dvd_mul_of_dvd_left (by decide +kernel : 2^28 ∣ 2^5335) _)
theorem restore (rem : Remaining) : K2Golden149.Remaining := by
  have aux : ∀ b i, LiveNow i → Both i → newRank i < b → Transfer i := by
    intro b
    induction b with
    | zero => intro i _ _ hi; exact (Nat.not_lt_zero _ hi).elim
    | succ b ih =>
      intro i _ ci hi
      have low : Below Both i := fun j lj cj lt => ih j lj cj (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ hi))
      have cone := K2Band.cone Both phase (K2Old117.extra Both rem) i low
      rcases ci with (⟨z,h⟩|⟨z,h⟩)|⟨z,m,a,n,e,f,p,_,fold⟩
      · exact K2Old117.step Both phase rem i z h low (NexoUnion120.oldPay i z h cone)
      · exact NexoUnion120.newPay i z h cone
      · exact NexoGuard134.pay i ⟨z,m,a,n,e,f,p,fold⟩ cone
  intro i li old
  by_cases ci : Both i
  · exact aux (newRank i+1) i li ci (Nat.lt_succ_self _)
  · exact rem i li (fun bad => bad.elim old ci)
theorem remaining_iff : NexoUnion120.Remaining ↔ Remaining := by
  constructor
  · intro old i li off
    exact old i li (fun bad => bad.elim (fun h => off (.inl h)) (fun h => off (.inr (.inl h))))
  · intro h i li off
    exact restore h i li (fun p => off (.inl p))
end NexoUnion135
