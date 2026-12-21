import Frontier512Veto
namespace Frontier512Expanded
open CollatzCharacterBridge.CoberturaInverted
open CentralBridge (Below LiveNow Rest)
open P53Balance (newRank NewDown)
open CollatzResidualBase0Rank0P53Phase1107Nine (Remaining0)
def Cut (i : Nat) : Prop :=
  FrontierQuarterCanonical.Cut i ∨ (∃ t, i=Frontier512Repair.origin t) ∨
    (∃ t, i=Frontier512Periodic.origin6261 t) ∨ (∃ t, i=Frontier512Periodic.origin9333 t)

theorem all6261 (t : Nat) (ih : Below (Frontier512Periodic.origin6261 t)) :
    Transfer (Frontier512Periodic.origin6261 t) := by
  by_cases z : t%9=6
  · have eq : t = 6+9*(t/9) := by have h := Nat.mod_add_div t 9; omega
    have e : Frontier512Periodic.origin6261 t = Frontier512Veto.origin55413 (t/9) := by
      unfold Frontier512Periodic.origin6261 Frontier512Veto.origin55413
      omega
    rw [e] at ih ⊢
    exact Frontier512Veto.pay55413 _ ih
  · exact Frontier512Periodic.pay6261 t z ih

theorem all9333 (t : Nat) (ih : Below (Frontier512Periodic.origin9333 t)) :
    Transfer (Frontier512Periodic.origin9333 t) := by
  by_cases z : t%9=0
  · have eq : t=9*(t/9) := by have h := Nat.mod_add_div t 9; omega
    have e : Frontier512Periodic.origin9333 t = Frontier512Veto.origin9333 (t/9) := by
      unfold Frontier512Periodic.origin9333 Frontier512Veto.origin9333
      omega
    rw [e] at ih ⊢
    exact Frontier512Veto.pay9333 _ ih
  · exact Frontier512Periodic.pay9333 t z ih

theorem pay (i : Nat) (cut : Cut i) : Below i → Transfer i := by
  rcases cut with ⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩
  · exact FrontierQuarterCanonical.pay t
  · exact Frontier512Repair.pay t
  · exact all6261 t
  · exact all9333 t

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

theorem strict_over_narrow :
    Cut (Frontier512Periodic.origin9333 0) ∧ LiveNow (Frontier512Periodic.origin9333 0) ∧
        ¬Frontier512Union.Cut (Frontier512Periodic.origin9333 0) := by
  refine ⟨Or.inr (Or.inr (Or.inr ⟨0,rfl⟩)),⟨?_,?_⟩,?_⟩
  · exact Salida545875.activeA 79361942000
  · rintro ⟨v,_,_,e⟩
    unfold Frontier512Periodic.origin9333 NineCRT.origin NineCRT.idx at e
    omega
  · rintro (⟨v,e⟩|⟨v,e⟩|⟨v,e⟩|⟨v,e⟩)
    · unfold Frontier512Periodic.origin9333 FrontierQuarterCanonical.origin at e; omega
    · unfold Frontier512Periodic.origin9333 Frontier512Repair.origin at e; omega
    · unfold Frontier512Periodic.origin9333 Frontier512Reversed.origin6261 at e; omega
    · unfold Frontier512Periodic.origin9333 Frontier512Reversed.origin9333 at e; omega
#print axioms all6261
#print axioms all9333
#print axioms remaining_iff
#print axioms strict_over_narrow
end Frontier512Expanded
