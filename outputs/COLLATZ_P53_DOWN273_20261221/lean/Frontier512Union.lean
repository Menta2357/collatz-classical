import Frontier512Repair
import Frontier512Reversed
namespace Frontier512Union
open CollatzCharacterBridge.CoberturaInverted
open CentralBridge (Below LiveNow Rest)
open P53Balance (newRank NewDown)
open CollatzResidualBase0Rank0P53Phase1107Nine (Remaining0)
def Extra (i : Nat) : Prop :=
  (∃ t, i=Frontier512Repair.origin t) ∨ (∃ t, i=Frontier512Reversed.origin6261 t) ∨
    ∃ t, i=Frontier512Reversed.origin9333 t
def Cut (i : Nat) : Prop := FrontierQuarterCanonical.Cut i ∨ Extra i

theorem pay (i : Nat) (cut : Cut i) : Below i → Transfer i := by
  rcases cut with ⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩
  · exact FrontierQuarterCanonical.pay t
  · exact Frontier512Repair.pay t
  · exact Frontier512Reversed.pay6261 t
  · exact Frontier512Reversed.pay9333 t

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

theorem strict_over_canonical :
    Cut (Frontier512Repair.origin 0) ∧ LiveNow (Frontier512Repair.origin 0) ∧
        ¬FrontierQuarterCanonical.Cut (Frontier512Repair.origin 0) := by
  refine ⟨Or.inr (Or.inl ⟨0,rfl⟩),⟨?_,?_⟩,?_⟩
  · exact Salida545875.activeA 35826295280
  · rintro ⟨v,_,_,e⟩
    unfold Frontier512Repair.origin NineCRT.origin NineCRT.idx at e
    omega
  · rintro ⟨v,e⟩
    unfold Frontier512Repair.origin FrontierQuarterCanonical.origin at e
    omega
#print axioms pay
#print axioms remaining_iff
#print axioms strict_over_canonical
end Frontier512Union
