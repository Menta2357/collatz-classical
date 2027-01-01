import FrontierQuarterBase
import FrontierQuarterFull
namespace FrontierQuarterCanonical
open CollatzCharacterBridge.CoberturaInverted
open CentralBridge (Below LiveNow Rest)
open P53Balance (newRank NewDown)
open CollatzResidualBase0Rank0P53Phase1107Nine (Remaining0)
def origin (q : Nat) := 33667736358376531+54780521154084864*q
def Cut (i : Nat) : Prop := ∃ q, i=origin q

theorem pending (q : Nat) : Salida545875.Pending (origin q) := by
  have e : origin q=Salida545875.a (5351342576+8707129344*q) := by unfold origin Salida545875.a; omega
  rw [e]
  exact Salida545875.activeA _
theorem pay (q : Nat) (ih : Below (origin q)) : Transfer (origin q) := by
  cases q with
  | zero => exact FrontierQuarterBase.point ih
  | succ v =>
    have e : origin (v+1)=FrontierQuarterFull.whole v := by
      unfold origin FrontierQuarterFull.whole
      omega
    rw [e] at ih ⊢
    exact FrontierQuarterFull.all _ ih

theorem remaining_iff : Remaining0 ↔ Rest Cut := by
  refine ⟨fun rem i hl _ => rem i hl.1 hl.2, ?_⟩
  intro ext
  have aux : ∀ n : Nat, ∀ i, newRank i=n → LiveNow i → Transfer i := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n rec i hr live
    by_cases hit : Cut i
    · obtain ⟨u,rfl⟩ := hit
      apply pay u
      intro j hj down
      have low : newRank j<n := by unfold NewDown at down; omega
      exact rec _ low j rfl hj
    · exact ext i live hit
  exact fun i hp hn => aux _ i rfl ⟨hp,hn⟩

theorem strict_base : Cut (origin 0) ∧ LiveNow (origin 0) ∧ ¬FrontierQuarterFull.Cut (origin 0) := by
  refine ⟨⟨0,rfl⟩,⟨pending 0,?_⟩,?_⟩
  · rintro ⟨v,_,_,e⟩
    unfold origin NineCRT.origin NineCRT.idx at e
    omega
  · rintro ⟨v,e⟩
    unfold origin FrontierQuarterFull.whole at e
    omega
#print axioms pay
#print axioms remaining_iff
#print axioms strict_base
end FrontierQuarterCanonical
