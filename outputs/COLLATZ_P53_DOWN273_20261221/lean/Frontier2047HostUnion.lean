import Frontier2047Ternary
import Entrada545875Both

namespace Frontier2047HostUnion
open CollatzCharacterBridge.CoberturaInverted
open CentralBridge (Below LiveNow Rest)
open P53Balance (newRank NewDown)
open CollatzResidualBase0Rank0P53Phase1107Nine (Remaining0)
set_option maxHeartbeats 150000000

def Cut (i : Nat) : Prop := Frontier2047Ternary.Cut i ∨ Entrada545875Both.Extra i

theorem pay (i : Nat) (h : Cut i) (ih : Below i) : Transfer i := by
  rcases h with h | h
  · exact Frontier2047Ternary.pay i h ih
  · rcases h with ⟨t,rfl⟩ | ⟨t,rfl,g⟩
    · exact Entrada545875Wide.finishWide t (CentralBridge.below _ ih)
    · exact Entrada545875Sibling.finishSibling t g (CentralBridge.below _ ih)

theorem remaining_iff : Remaining0 ↔ Rest Cut := by
  refine ⟨fun rem i hl _ => rem i hl.1 hl.2, ?_⟩
  intro ext
  have aux : ∀ n : Nat, ∀ i, newRank i=n → LiveNow i → Transfer i := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n rec i hr live
    by_cases hit : Cut i
    · apply pay i hit
      intro j hj down
      have low : newRank j<n := by unfold NewDown at down; omega
      exact rec _ low j rfl hj
    · exact ext i live hit
  exact fun i hp hn => aux _ i rfl ⟨hp,hn⟩

#print axioms remaining_iff
end Frontier2047HostUnion
